import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import TruthMines.FewFacetPolytopeDiameter.DiameterReductions

/-!
# Polarity and Two-Stage Perturbation for Arbitrary Bounded Convex H-Polytopes

`few_facet_hirsch_points_le_five` and `klee_walkup_five_step_points_unconditional` bound the
facet-ridge diameter of `chirotopeOfPoints hgp` for general-position point configurations
`p : Fin n → (Fin (m + 1) → ℝ)`. To carry any such general-position polar diameter bound back to
the 1-skeleton (vertex-edge graph) of an **arbitrary** bounded convex H-polytope
`hPolytope A b = {x : Fin (m + 1) → ℝ | ∀ i : Fin n, ⟨A_i, x⟩ ≤ b_i}` — with **zero** general-
position, simplicity, or interior-point assumptions — this module formalizes the full two-stage
perturbation and polarity reduction in Lean 4:

1. **Right-hand-side power perturbation (`b_i ↦ b_i + t₁^{i + 1}`) to simplicity**:
   Choosing `t₁ > 0` outside the finitely many positive roots of linear dependence polynomials
   ensures that every active constraint set on `P' = hPolytope A b'` has linearly independent rows
   (in particular cardinality at most `m + 1`), makes `u ∈ P` a strict interior point of `P'`,
   excludes all infeasible `(m + 1)`-bases of `P`, and preserves the unique objective gap at `u`
   and `v`. Elementary active-set ascent from `u` and `v` produces `(m + 1)`-element vertex bases
   `B_u, B_v` of `P'` whose unperturbed basis solutions are `u` and `v`.
2. **Moment-curve normal perturbation and polarity (`p_i(s) = (1 - s) p₀_i + s q_i`)**:
   Translating `u` to the origin and rescaling by `(b'_i - ⟨A_i, u⟩)⁻¹ > 0` puts `P'` in canonical
   polar form `{z | ∀ i, ⟨p₀_i, z⟩ ≤ 1}`. Perturbing `p₀` slightly toward the Vandermonde moment
   curve `q_i = (i^{j + 1})_j` places `p(s)` into `InGeneralPosition` while keeping `Q(s)`
   uniformly bounded, preserving the strict supporting-hyperplane facets `B_u` and `B_v` of
   `chirotopeOfPoints (hgp s)`, and ensuring that every facet `F` of `chirotopeOfPoints (hgp s)`
   is a feasible `(m + 1)`-basis of `P` whose unperturbed solution lies in
   `(hPolytope A b).extremePoints ℝ`.
3. **Edge projection (`eq_or_isPolytopeEdge_of_ridge_inter`)**:
   Every ridge step `|F_r ∩ F_{r + 1}| = m` in `chirotopeOfPoints (hgp s)` maps under the
   unperturbed basis-solution map either to the same vertex of `hPolytope A b` (`0` steps) or to
   two distinct extreme points sharing `m` linearly independent active inequalities, whose exposed
   intersection with `hPolytope A b` equals `segment ℝ x_r x_{r + 1}` and hence satisfies
   `IsExtreme ℝ (hPolytope A b) (segment ℝ x_r x_{r + 1})` (`IsPolytopeEdge`).
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

open scoped Matrix

/-! ## Section 1: H-Polytopes, Extreme Vertices, 1-Skeleton Edges, and Edge Walks -/

/-- Standard Euclidean dot product on `Fin d → ℝ`. -/
def dotVec {d : ℕ} (a x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, a j * x j

lemma dotVec_add_right {d : ℕ} (a x y : Fin d → ℝ) :
    dotVec a (x + y) = dotVec a x + dotVec a y := by
  unfold dotVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  ring

lemma dotVec_sub_right {d : ℕ} (a x y : Fin d → ℝ) :
    dotVec a (x - y) = dotVec a x - dotVec a y := by
  unfold dotVec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring

lemma dotVec_smul_right {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    dotVec a (c • x) = c * dotVec a x := by
  unfold dotVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma dotVec_smul_left {d : ℕ} (c : ℝ) (a x : Fin d → ℝ) :
    dotVec (c • a) x = c * dotVec a x := by
  unfold dotVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

@[simp]
lemma dotVec_zero_right {d : ℕ} (a : Fin d → ℝ) : dotVec a 0 = 0 := by
  simp [dotVec]

@[simp]
lemma dotVec_zero_left {d : ℕ} (x : Fin d → ℝ) : dotVec 0 x = 0 := by
  simp [dotVec]

lemma dotVec_neg_right {d : ℕ} (a x : Fin d → ℝ) : dotVec a (-x) = -dotVec a x := by
  have h := dotVec_smul_right a (-1 : ℝ) x
  simpa using h

/-- Convex H-polyhedron in `ℝ^d` defined by `n` linear inequalities `⟨A_i, x⟩ ≤ b_i`. -/
def hPolytope {d n : ℕ} (A : Fin n → Fin d → ℝ) (b : Fin n → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin n, dotVec (A i) x ≤ b i}

lemma convex_hPolytope {d n : ℕ} (A : Fin n → Fin d → ℝ) (b : Fin n → ℝ) :
    Convex ℝ (hPolytope A b) := by
  intro x hx y hy α β hα hβ hsum i
  rw [dotVec_add_right, dotVec_smul_right, dotVec_smul_right]
  calc α * dotVec (A i) x + β * dotVec (A i) y
      ≤ α * b i + β * b i := add_le_add
        (mul_le_mul_of_nonneg_left (hx i) hα)
        (mul_le_mul_of_nonneg_left (hy i) hβ)
    _ = (α + β) * b i := by ring
    _ = b i := by rw [hsum, one_mul]

/-- Two vertices `u, v` of `P` form a 1-skeleton edge of `P` when both are extreme points of `P`,
`u ≠ v`, and the closed segment `segment ℝ u v` is an extreme 1-face of `P`. -/
def IsPolytopeEdge {d : ℕ} (P : Set (Fin d → ℝ)) (u v : Fin d → ℝ) : Prop :=
  u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ ∧ u ≠ v ∧ IsExtreme ℝ P (segment ℝ u v)

/-- Vertex `v` is reachable from `u` in at most `k` steps along 1-skeleton edges of `P`. -/
def EdgeReachWithin {d : ℕ} (P : Set (Fin d → ℝ)) (u : Fin d → ℝ) : ℕ → (Fin d → ℝ) → Prop
  | 0, v => v = u
  | k + 1, v => EdgeReachWithin P u k v ∨ ∃ w, EdgeReachWithin P u k w ∧ IsPolytopeEdge P w v

lemma EdgeReachWithin.refl {d : ℕ} (P : Set (Fin d → ℝ)) (u : Fin d → ℝ) :
    ∀ k : ℕ, EdgeReachWithin P u k u
  | 0 => rfl
  | k + 1 => Or.inl (EdgeReachWithin.refl P u k)

lemma EdgeReachWithin.mono {d : ℕ} {P : Set (Fin d → ℝ)} {u v : Fin d → ℝ} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : EdgeReachWithin P u k₁ v) : EdgeReachWithin P u k₂ v := by
  induction hle with
  | refl => exact h
  | @step m _ ih => exact Or.inl ih

lemma EdgeReachWithin.step_eq_or_edge {d : ℕ} {P : Set (Fin d → ℝ)} {u w v : Fin d → ℝ} {k : ℕ}
    (hw : EdgeReachWithin P u k w) (hstep : v = w ∨ IsPolytopeEdge P w v) :
    EdgeReachWithin P u (k + 1) v := by
  rcases hstep with rfl | hedge
  · exact Or.inl hw
  · exact Or.inr ⟨w, hw, hedge⟩

/-- Active inequality index set `{i : Fin n | ⟨A_i, x⟩ = b_i}` of `x`. -/
noncomputable def activeSet {d n : ℕ} (A : Fin n → Fin d → ℝ) (b : Fin n → ℝ)
    (x : Fin d → ℝ) : Finset (Fin n) :=
  letI := Classical.dec
  Finset.univ.filter fun i : Fin n => dotVec (A i) x = b i

lemma mem_activeSet_iff {d n : ℕ} {A : Fin n → Fin d → ℝ} {b : Fin n → ℝ}
    {x : Fin d → ℝ} {i : Fin n} :
    i ∈ activeSet A b x ↔ dotVec (A i) x = b i := by
  classical
  simp [activeSet]

/-- Every extreme point `u` of `hPolytope A b` is the strict unique maximizer on `hPolytope A b`
of the sum of its active normals `c_u = ∑_{i ∈ activeSet A b u} A_i`. -/
lemma unique_max_of_mem_extremePoints {d n : ℕ} {A : Fin n → Fin d → ℝ} {b : Fin n → ℝ}
    {u : Fin d → ℝ} (hu : u ∈ (hPolytope A b).extremePoints ℝ) :
    let c : Fin d → ℝ := fun j => ∑ i ∈ activeSet A b u, A i j
    ∀ x ∈ hPolytope A b, x ≠ u → dotVec c x < dotVec c u := by
  classical
  intro c x hx hxu
  have huP : u ∈ hPolytope A b := hu.1
  have hdot_sum : ∀ z : Fin d → ℝ, dotVec c z = ∑ i ∈ activeSet A b u, dotVec (A i) z := by
    intro z
    unfold dotVec
    dsimp [c]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hle : dotVec c x ≤ dotVec c u := by
    rw [hdot_sum x, hdot_sum u]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mem_activeSet_iff.mp hi]
    exact hx i
  refine lt_of_le_of_ne hle fun heq => ?_
  have hall_eq : ∀ i ∈ activeSet A b u, dotVec (A i) x = b i := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀, hne₀⟩ := hnot
    have hlt₀ : dotVec (A i₀) x < dotVec (A i₀) u := by
      rw [mem_activeSet_iff.mp hi₀]
      exact lt_of_le_of_ne (hx i₀) hne₀
    have hsum_lt : ∑ i ∈ activeSet A b u, dotVec (A i) x <
        ∑ i ∈ activeSet A b u, dotVec (A i) u :=
      Finset.sum_lt_sum
        (fun i hi => by rw [mem_activeSet_iff.mp hi]; exact hx i)
        ⟨i₀, hi₀, hlt₀⟩
    rw [← hdot_sum x, ← hdot_sum u] at hsum_lt
    exact ne_of_lt hsum_lt heq
  -- Perturb `u` by `± δ • (x - u)` inside `hPolytope A b`
  let w : Fin d → ℝ := x - u
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hxu
  have hw_zero_on : ∀ i ∈ activeSet A b u, dotVec (A i) w = 0 := by
    intro i hi
    rw [dotVec_sub_right, hall_eq i hi, mem_activeSet_iff.mp hi, sub_self]
  let S_off : Finset (Fin n) := (Finset.univ \ activeSet A b u).filter
    fun i => dotVec (A i) w ≠ 0
  have hex_delta : ∃ δ : ℝ, 0 < δ ∧
      ∀ i ∈ S_off, δ * |dotVec (A i) w| ≤ b i - dotVec (A i) u := by
    by_cases hne : S_off.Nonempty
    · let ratio : Fin n → ℝ := fun i => (b i - dotVec (A i) u) / |dotVec (A i) w|
      obtain ⟨i_min, himin_mem, himin_le⟩ := S_off.exists_min_image ratio hne
      have hi_not_act : i_min ∉ activeSet A b u :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp himin_mem).1).2
      have hi_w_ne : dotVec (A i_min) w ≠ 0 := (Finset.mem_filter.mp himin_mem).2
      have hgap_pos : 0 < b i_min - dotVec (A i_min) u := by
        have hlt := lt_of_le_of_ne (huP i_min) (mt mem_activeSet_iff.mpr hi_not_act)
        linarith
      have hrat_pos : 0 < ratio i_min := div_pos hgap_pos (abs_pos.mpr hi_w_ne)
      refine ⟨ratio i_min, hrat_pos, fun i hi => ?_⟩
      have hiw : 0 < |dotVec (A i) w| := abs_pos.mpr (Finset.mem_filter.mp hi).2
      have hle_i := himin_le i hi
      exact (le_div_iff₀ hiw).mp hle_i
    · refine ⟨1, zero_lt_one, fun i hi => (hne ⟨i, hi⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hex_delta
  have hminus_mem : u - δ • w ∈ hPolytope A b := by
    intro i
    have hsub : u - δ • w = u + (-δ) • w := by ext j; simp; ring
    rw [hsub, dotVec_add_right, dotVec_smul_right]
    by_cases hact : i ∈ activeSet A b u
    · rw [hw_zero_on i hact, mul_zero, add_zero, mem_activeSet_iff.mp hact]
    · by_cases hw0 : dotVec (A i) w = 0
      · rw [hw0, mul_zero, add_zero]; exact huP i
      · have hiS : i ∈ S_off :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hact⟩, hw0⟩
        have hb := hδ_bound i hiS
        have habs : (-δ) * dotVec (A i) w ≤ δ * |dotVec (A i) w| := by
          have h1 : -(dotVec (A i) w) ≤ |dotVec (A i) w| := neg_le_abs _
          nlinarith
        linarith
  have hplus_mem : u + δ • w ∈ hPolytope A b := by
    intro i
    rw [dotVec_add_right, dotVec_smul_right]
    by_cases hact : i ∈ activeSet A b u
    · rw [hw_zero_on i hact, mul_zero, add_zero, mem_activeSet_iff.mp hact]
    · by_cases hw0 : dotVec (A i) w = 0
      · rw [hw0, mul_zero, add_zero]; exact huP i
      · have hiS : i ∈ S_off :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hact⟩, hw0⟩
        have hb := hδ_bound i hiS
        have habs : δ * dotVec (A i) w ≤ δ * |dotVec (A i) w| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hδ_pos)
        linarith
  have hseg : u ∈ openSegment ℝ (u - δ • w) (u + δ • w) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext j; simp; ring⟩
  have heq_left : u - δ • w = u := hu.2 hminus_mem hplus_mem hseg
  have hδw_zero : δ • w = 0 := sub_eq_self.mp heq_left
  exact hw_ne ((smul_eq_zero.mp hδw_zero).resolve_left (ne_of_gt hδ_pos))

/-! ## Section 2: Boundedness, Recession Cone, Minimum Facet Count, and Coercivity -/

/-- A nonempty bounded H-polytope admits no nonzero recession ray `w` with `∀ i, ⟨A_i, w⟩ ≤ 0`. -/
lemma no_recession_ray_of_isBounded {d n : ℕ} {A : Fin n → Fin d → ℝ} {b : Fin n → ℝ}
    (hBdd : Bornology.IsBounded (hPolytope A b))
    {u : Fin d → ℝ} (hu : u ∈ hPolytope A b)
    {w : Fin d → ℝ} (hw : w ≠ 0) :
    ∃ i : Fin n, 0 < dotVec (A i) w := by
  by_contra hnot
  push Not at hnot
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hBdd
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let t : ℝ := (max R 0 + ‖u‖ + 1) / ‖w‖
  have ht_pos : 0 < t := by
    have hnum : 0 < max R 0 + ‖u‖ + 1 := by
      have h1 : (0 : ℝ) ≤ max R 0 := le_max_right R 0
      have h2 : (0 : ℝ) ≤ ‖u‖ := norm_nonneg u
      linarith
    exact div_pos hnum hw_norm_pos
  have hmem : u + t • w ∈ hPolytope A b := by
    intro i
    rw [dotVec_add_right, dotVec_smul_right]
    have h1 := hu i
    have h2 : t * dotVec (A i) w ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (hnot i)
    linarith
  have hnorm_le : ‖u + t • w‖ ≤ R := hR (u + t • w) hmem
  have htw_le : ‖t • w‖ ≤ ‖u + t • w‖ + ‖u‖ := by
    calc ‖t • w‖ = ‖(u + t • w) - u‖ := by simp
      _ ≤ ‖u + t • w‖ + ‖u‖ := norm_sub_le _ _
  have htw_eq : ‖t • w‖ = max R 0 + ‖u‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
    exact div_mul_cancel₀ _ (ne_of_gt hw_norm_pos)
  have hR_le : R ≤ max R 0 := le_max_left R 0
  linarith

/-- Every nonempty bounded H-polytope in `ℝ^{m + 1}` has at least `m + 2` inequalities. -/
lemma card_ge_dim_add_one_of_isBounded {m n : ℕ} {A : Fin n → Fin (m + 1) → ℝ} {b : Fin n → ℝ}
    (hBdd : Bornology.IsBounded (hPolytope A b))
    {u : Fin (m + 1) → ℝ} (hu : u ∈ hPolytope A b) :
    m + 2 ≤ n := by
  by_contra hlt
  have hle : n ≤ m + 1 := by omega
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun r j => if h : r.val < n then A ⟨r.val, h⟩ j else 0
  by_cases hdet : M.det = 0
  · obtain ⟨w, hw_ne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨i, hi_pos⟩ := no_recession_ray_of_isBounded hBdd hu hw_ne
    have hi_lt : i.val < m + 1 := lt_of_lt_of_le i.isLt hle
    have hrow := congr_fun hMw ⟨i.val, hi_lt⟩
    change ∑ j : Fin (m + 1), M ⟨i.val, hi_lt⟩ j * w j = 0 at hrow
    have hMeq : ∀ j, M ⟨i.val, hi_lt⟩ j = A i j := fun j => by
      dsimp [M]
      simp [i.isLt]
    simp_rw [hMeq] at hrow
    change dotVec (A i) w = 0 at hrow
    linarith
  · have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    let negOne : Fin (m + 1) → ℝ := fun _ => -1
    let w : Fin (m + 1) → ℝ := M⁻¹ *ᵥ negOne
    have hMw : M *ᵥ w = negOne := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h0 : (M *ᵥ w) 0 = 0 := by rw [hw0, Matrix.mulVec_zero]; rfl
      rw [hMw] at h0
      norm_num [negOne] at h0
    obtain ⟨i, hi_pos⟩ := no_recession_ray_of_isBounded hBdd hu hw_ne
    have hi_lt : i.val < m + 1 := lt_of_lt_of_le i.isLt hle
    have hrow := congr_fun hMw ⟨i.val, hi_lt⟩
    change ∑ j : Fin (m + 1), M ⟨i.val, hi_lt⟩ j * w j = -1 at hrow
    have hMeq : ∀ j, M ⟨i.val, hi_lt⟩ j = A i j := fun j => by
      dsimp [M]
      simp [i.isLt]
    simp_rw [hMeq] at hrow
    change dotVec (A i) w = -1 at hrow
    linarith

/-- Positive coercivity of `max_i ⟨A_i, x⟩` on the sup-norm of `ℝ^{m + 1}` for any nonempty
bounded H-polytope. -/
lemma exists_pos_coercivity_of_isBounded {m n : ℕ} {A : Fin n → Fin (m + 1) → ℝ} {b : Fin n → ℝ}
    (hBdd : Bornology.IsBounded (hPolytope A b))
    {u : Fin (m + 1) → ℝ} (hu : u ∈ hPolytope A b)
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) :
    ∃ α : ℝ, 0 < α ∧
      ∀ x : Fin (m + 1) → ℝ,
        α * ‖x‖ ≤ Finset.univ.sup' hne (fun i : Fin n => dotVec (A i) x) := by
  classical
  let g : (Fin (m + 1) → ℝ) → ℝ := fun x =>
    Finset.univ.sup' hne (fun i : Fin n => dotVec (A i) x)
  have hg_cont : Continuous g :=
    Continuous.finset_sup'_apply hne fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  let K : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hK_comp : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hface_ex : ∀ p : Fin (m + 1) × Bool,
      ∃ m_p : ℝ, 0 < m_p ∧
        ∀ w ∈ K, w p.1 = (if p.2 then (1 : ℝ) else -1) → m_p ≤ g w := by
    rintro ⟨j₀, sgn⟩
    let val : ℝ := if sgn then 1 else -1
    let F : Set (Fin (m + 1) → ℝ) := K ∩ {w | w j₀ = val}
    have hF_comp : IsCompact F :=
      hK_comp.inter_right (isClosed_eq (continuous_apply j₀) continuous_const)
    have hF_ne : F.Nonempty := by
      refine ⟨fun j => if j = j₀ then val else 0, ?_, by simp⟩
      intro j _
      by_cases hj : j = j₀
      · subst hj; cases sgn <;> simp [val]
      · simp [hj]
    obtain ⟨w₀, hw₀_F, hw₀_min⟩ := hF_comp.exists_isMinOn hF_ne hg_cont.continuousOn
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have hj : w₀ j₀ = val := hw₀_F.2
      rw [h0] at hj
      cases sgn <;> simp [val] at hj
    obtain ⟨i, hi_pos⟩ := no_recession_ray_of_isBounded hBdd hu hw₀_ne
    have hgw₀_pos : 0 < g w₀ :=
      lt_of_lt_of_le hi_pos (Finset.le_sup' (fun k : Fin n => dotVec (A k) w₀) (Finset.mem_univ i))
    exact ⟨g w₀, hgw₀_pos, fun w hwK hwj => hw₀_min ⟨hwK, hwj⟩⟩
  let faceMin : Fin (m + 1) × Bool → ℝ := fun p => Classical.choose (hface_ex p)
  have huniv_p : (Finset.univ : Finset (Fin (m + 1) × Bool)).Nonempty :=
    ⟨(0, true), Finset.mem_univ _⟩
  let α : ℝ := Finset.univ.inf' huniv_p faceMin
  have hα_pos : 0 < α :=
    (Finset.lt_inf'_iff huniv_p).mpr fun p _ => (Classical.choose_spec (hface_ex p)).1
  refine ⟨α, hα_pos, fun x => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [norm_zero, mul_zero]
    obtain ⟨i₀, hi₀⟩ := hne
    have h0 : dotVec (A i₀) 0 = 0 := dotVec_zero_right (A i₀)
    rw [← h0]
    exact Finset.le_sup' (fun i : Fin n => dotVec (A i) 0) hi₀
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnorm_ne : ‖x‖ ≠ 0 := ne_of_gt hnorm_pos
    have hex_coord : ∃ j₀ : Fin (m + 1), |x j₀| = ‖x‖ := by
      have hne_fin : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      obtain ⟨j₀, _, hj₀_max⟩ := Finset.univ.exists_max_image (fun j => |x j|) hne_fin
      have h1 : ‖x j₀‖ ≤ ‖x‖ := norm_le_pi_norm x j₀
      rw [Real.norm_eq_abs] at h1
      refine ⟨j₀, le_antisymm h1 ?_⟩
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg (x j₀))).mpr fun j => ?_
      rw [Real.norm_eq_abs]
      exact hj₀_max j (Finset.mem_univ j)
    obtain ⟨j₀, hj₀⟩ := hex_coord
    let sgn : Bool := decide (0 ≤ x j₀)
    let w : Fin (m + 1) → ℝ := ‖x‖⁻¹ • x
    have hw_mem_K : w ∈ K := by
      intro j _
      have hle_j : |x j| ≤ ‖x‖ := by
        have h := norm_le_pi_norm x j
        rwa [Real.norm_eq_abs] at h
      have habs_w : |w j| ≤ 1 := by
        dsimp [w]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)]
        exact (inv_mul_le_one₀ hnorm_pos).mpr hle_j
      exact abs_le.mp habs_w
    have hw_j₀ : w j₀ = (if sgn then (1 : ℝ) else -1) := by
      dsimp [w, sgn]
      by_cases hnonneg : 0 ≤ x j₀
      · simp only [decide_eq_true hnonneg, ↓reduceIte]
        rw [abs_of_nonneg hnonneg] at hj₀
        rw [hj₀, inv_mul_cancel₀ hnorm_ne]
      · simp only [decide_eq_false hnonneg, Bool.false_eq_true, ↓reduceIte]
        have hneg : x j₀ < 0 := lt_of_not_ge hnonneg
        rw [abs_of_neg hneg] at hj₀
        have hxj : x j₀ = -‖x‖ := by linarith
        rw [hxj, mul_neg, inv_mul_cancel₀ hnorm_ne]
    have hα_le_face : α ≤ faceMin (j₀, sgn) := Finset.inf'_le faceMin (Finset.mem_univ _)
    have hface_le_gw : faceMin (j₀, sgn) ≤ g w :=
      (Classical.choose_spec (hface_ex (j₀, sgn))).2 w hw_mem_K hw_j₀
    have hgw_eq : g w = ‖x‖⁻¹ * g x := by
      dsimp [g, w]
      apply le_antisymm
      · refine (Finset.sup'_le_iff hne _).mpr fun i _ => ?_
        rw [dotVec_smul_right]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k : Fin n => dotVec (A k) x) (Finset.mem_univ i))
          (le_of_lt (inv_pos.mpr hnorm_pos))
      · obtain ⟨i_max, _, himax⟩ := Finset.univ.exists_max_image (fun k : Fin n => dotVec (A k) x) hne
        have hsup_eq : Finset.univ.sup' hne (fun k : Fin n => dotVec (A k) x) = dotVec (A i_max) x :=
          le_antisymm
            ((Finset.sup'_le_iff hne _).mpr fun k hk => himax k hk)
            (Finset.le_sup' (fun k : Fin n => dotVec (A k) x) (Finset.mem_univ i_max))
        rw [hsup_eq, ← dotVec_smul_right]
        exact Finset.le_sup' (fun k : Fin n => dotVec (A k) (‖x‖⁻¹ • x)) (Finset.mem_univ i_max)
    have hα_le : α ≤ ‖x‖⁻¹ * g x := le_trans hα_le_face (hgw_eq ▸ hface_le_gw)
    calc α * ‖x‖ ≤ (‖x‖⁻¹ * g x) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hα_le (le_of_lt hnorm_pos)
      _ = g x := by field_simp [hnorm_ne]

/-- Uniform sup-norm bound `‖z‖ ≤ 2 / α` on `hPolytope p' 1` for all `p'` within
`α / (2 * (m + 1))` of `p₀`. -/
lemma norm_le_of_coercivity {m n : ℕ} {p₀ p' : Fin n → Fin (m + 1) → ℝ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ x : Fin (m + 1) → ℝ,
      α * ‖x‖ ≤ Finset.univ.sup' hne (fun i : Fin n => dotVec (p₀ i) x))
    (hclose : ∀ (i : Fin n) (j : Fin (m + 1)),
      |p' i j - p₀ i j| ≤ α / (2 * ((m : ℝ) + 1)))
    {z : Fin (m + 1) → ℝ} (hz : z ∈ hPolytope p' (fun _ => 1)) :
    ‖z‖ ≤ 2 / α := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsup_le : Finset.univ.sup' hne (fun i : Fin n => dotVec (p₀ i) z) ≤
      1 + (α / 2) * ‖z‖ := by
    refine (Finset.sup'_le_iff hne _).mpr fun i _ => ?_
    have hdiff : dotVec (p₀ i) z - dotVec (p' i) z ≤ (α / 2) * ‖z‖ := by
      calc dotVec (p₀ i) z - dotVec (p' i) z
          = ∑ j : Fin (m + 1), (p₀ i j - p' i j) * z j := by
              unfold dotVec; rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j : Fin (m + 1), |p₀ i j - p' i j| * |z j| :=
              Finset.sum_le_sum fun j _ => by
                rw [← abs_mul]; exact le_abs_self _
        _ ≤ ∑ _j : Fin (m + 1), (α / (2 * ((m : ℝ) + 1))) * ‖z‖ :=
              Finset.sum_le_sum fun j _ => by
                rw [abs_sub_comm]
                exact mul_le_mul (hclose i j)
                  (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z j)
                  (abs_nonneg _) (by positivity)
        _ = (α / 2) * ‖z‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              field_simp [ne_of_gt hm1_pos]
    have hp' : dotVec (p' i) z ≤ 1 := hz i
    linarith
  have hmain := le_trans (hcoerc z) hsup_le
  have hhalf : (α / 2) * ‖z‖ ≤ 1 := by linarith
  exact (le_div_iff₀ hα).mpr (by linarith)

/-! ## Section 3: Basis Solutions, Ridge Lines, and Extreme 1-Faces (Edges) -/

/-- `(m + 1) × (m + 1)` row submatrix of `A` indexed by `e : Fin (m + 1) → Fin n`. -/
def subMat {m n : ℕ} (A : Fin n → Fin (m + 1) → ℝ) (e : Fin (m + 1) → Fin n) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun r j => A (e r) j

/-- Canonical `(m + 1)`-subset enumeration `Fin (m + 1) → Fin n` via `orderEmbOfFin`. -/
def enumSubset {m n : ℕ} (B : Finset (Fin n)) (hB : B.card = m + 1) : Fin (m + 1) → Fin n :=
  fun r => B.orderEmbOfFin hB r

lemma enumSubset_injective {m n : ℕ} (B : Finset (Fin n)) (hB : B.card = m + 1) :
    Function.Injective (enumSubset B hB) :=
  (B.orderEmbOfFin hB).injective

lemma enumSubset_mem {m n : ℕ} (B : Finset (Fin n)) (hB : B.card = m + 1) (r : Fin (m + 1)) :
    enumSubset B hB r ∈ B :=
  B.orderEmbOfFin_mem hB r

lemma mem_iff_exists_enumSubset {m n : ℕ} (B : Finset (Fin n)) (hB : B.card = m + 1) (i : Fin n) :
    i ∈ B ↔ ∃ r : Fin (m + 1), enumSubset B hB r = i := by
  constructor
  · intro hi
    have himg : Finset.univ.image (enumSubset B hB) = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
        exact enumSubset_mem B hB r
      · rw [Finset.card_image_of_injective _ (enumSubset_injective B hB), Finset.card_fin, hB]
    rw [← himg] at hi
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact enumSubset_mem B hB r

/-- Unique solution `M_B⁻¹ b_B` to the `(m + 1)` equations `⟨A_{e r}, x⟩ = b_{e r}`. -/
noncomputable def basisSol {m n : ℕ} (A : Fin n → Fin (m + 1) → ℝ) (b : Fin n → ℝ)
    (B : Finset (Fin n)) (hB : B.card = m + 1) : Fin (m + 1) → ℝ :=
  (subMat A (enumSubset B hB))⁻¹ *ᵥ fun r => b (enumSubset B hB r)

lemma dotVec_basisSol {m n : ℕ} {A : Fin n → Fin (m + 1) → ℝ} {b : Fin n → ℝ}
    {B : Finset (Fin n)} {hB : B.card = m + 1}
    (hdet : (subMat A (enumSubset B hB)).det ≠ 0)
    {i : Fin n} (hi : i ∈ B) :
    dotVec (A i) (basisSol A b B hB) = b i := by
  obtain ⟨r, rfl⟩ := (mem_iff_exists_enumSubset B hB i).mp hi
  have hunit : IsUnit (subMat A (enumSubset B hB)).det := isUnit_iff_ne_zero.mpr hdet
  have hmul : subMat A (enumSubset B hB) *ᵥ basisSol A b B hB = fun s => b (enumSubset B hB s) := by
    unfold basisSol
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (subMat A (enumSubset B hB)) hunit, Matrix.one_mulVec]
  exact congr_fun hmul r

lemma eq_basisSol_of_forall_eq {m n : ℕ} {A : Fin n → Fin (m + 1) → ℝ} {b : Fin n → ℝ}
    {B : Finset (Fin n)} {hB : B.card = m + 1}
    (hdet : (subMat A (enumSubset B hB)).det ≠ 0)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i ∈ B, dotVec (A i) x = b i) :
    x = basisSol A b B hB := by
  have hunit : IsUnit (subMat A (enumSubset B hB)).det := isUnit_iff_ne_zero.mpr hdet
  have hmul : subMat A (enumSubset B hB) *ᵥ x = fun r => b (enumSubset B hB r) := by
    ext r
    exact hx (enumSubset B hB r) (enumSubset_mem B hB r)
  unfold basisSol
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (subMat A (enumSubset B hB)) hunit,
    Matrix.one_mulVec]

lemma basisSol_congr_set {m n : ℕ} (A : Fin n → Fin (m + 1) → ℝ) (b : Fin n → ℝ)
    {B₁ B₂ : Finset (Fin n)} (hEq : B₁ = B₂)
    (hB₁ : B₁.card = m + 1) (hB₂ : B₂.card = m + 1) :
    basisSol A b B₁ hB₁ = basisSol A b B₂ hB₂ := by
  subst hEq
  rfl

/-- Whenever a nonsingular `(m + 1)`-basis solution lies in `hPolytope A b`, it is an extreme
point (vertex) of `hPolytope A b`. -/
lemma basisSol_mem_extremePoints {m n : ℕ} {A : Fin n → Fin (m + 1) → ℝ} {b : Fin n → ℝ}
    {B : Finset (Fin n)} {hB : B.card = m + 1}
    (hdet : (subMat A (enumSubset B hB)).det ≠ 0)
    (hmem : basisSol A b B hB ∈ hPolytope A b) :
    basisSol A b B hB ∈ (hPolytope A b).extremePoints ℝ := by
  refine ⟨hmem, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  rcases hseg with ⟨α, β, hα, hβ, hsum, hcomb⟩
  refine eq_basisSol_of_forall_eq hdet fun i hi => ?_
  have h1 : dotVec (A i) x₁ ≤ b i := hx₁ i
  have h2 : dotVec (A i) x₂ ≤ b i := hx₂ i
  have hcomb_i : α * dotVec (A i) x₁ + β * dotVec (A i) x₂ = b i := by
    calc α * dotVec (A i) x₁ + β * dotVec (A i) x₂
        = dotVec (A i) (α • x₁ + β • x₂) := by
            rw [dotVec_add_right, dotVec_smul_right, dotVec_smul_right]
      _ = dotVec (A i) (basisSol A b B hB) := by rw [hcomb]
      _ = b i := dotVec_basisSol hdet hi
  by_contra hne
  have hlt : dotVec (A i) x₁ < b i := lt_of_le_of_ne h1 hne
  have hstrict : α * dotVec (A i) x₁ + β * dotVec (A i) x₂ < (α + β) * b i := by
    have ha_lt : α * dotVec (A i) x₁ < α * b i := mul_lt_mul_of_pos_left hlt hα
    have hb_le : β * dotVec (A i) x₂ ≤ β * b i := mul_le_mul_of_nonneg_left h2 (le_of_lt hβ)
    linarith
  rw [hsum, one_mul, hcomb_i] at hstrict
  exact lt_irrefl _ hstrict

/-- Two feasible `(m + 1)`-basis solutions `x₁, x₂` whose bases share an `m`-element ridge
`R = B₁ ∩ B₂` (`|R| = m`, with `B₁` nonsingular) either coincide (`x₂ = x₁`) or span a 1-skeleton
edge `IsPolytopeEdge (hPolytope A b) x₁ x₂`. -/
lemma eq_or_isPolytopeEdge_of_ridge_inter {m n : ℕ}
    {A : Fin n → Fin (m + 1) → ℝ} {b : Fin n → ℝ}
    {B₁ B₂ : Finset (Fin n)} {hB₁ : B₁.card = m + 1} {hB₂ : B₂.card = m + 1}
    (hdet₁ : (subMat A (enumSubset B₁ hB₁)).det ≠ 0)
    (hdet₂ : (subMat A (enumSubset B₂ hB₂)).det ≠ 0)
    (hinter : (B₁ ∩ B₂).card = m)
    (hmem₁ : basisSol A b B₁ hB₁ ∈ hPolytope A b)
    (hmem₂ : basisSol A b B₂ hB₂ ∈ hPolytope A b) :
    basisSol A b B₂ hB₂ = basisSol A b B₁ hB₁ ∨
      IsPolytopeEdge (hPolytope A b) (basisSol A b B₁ hB₁) (basisSol A b B₂ hB₂) := by
  let P := hPolytope A b
  let x₁ := basisSol A b B₁ hB₁
  let x₂ := basisSol A b B₂ hB₂
  by_cases heq : x₂ = x₁
  · exact Or.inl heq
  · right
    have hx₁_ext : x₁ ∈ P.extremePoints ℝ := basisSol_mem_extremePoints hdet₁ hmem₁
    have hx₂_ext : x₂ ∈ P.extremePoints ℝ := basisSol_mem_extremePoints hdet₂ hmem₂
    refine ⟨hx₁_ext, hx₂_ext, Ne.symm heq, ?_⟩
    let R : Finset (Fin n) := B₁ ∩ B₂
    let F_R : Set (Fin (m + 1) → ℝ) := {x ∈ P | ∀ i ∈ R, dotVec (A i) x = b i}
    -- Step 1: `F_R` is an extreme subset of `P`
    have hFR_ext : IsExtreme ℝ P F_R := by
      refine ⟨fun x hx => hx.1, fun y₁ hy₁ y₂ hy₂ z hz hseg => ?_⟩
      refine ⟨hy₁, fun i hi => ?_⟩
      rcases hseg with ⟨α, β, hα, hβ, hsum, hcomb⟩
      have h1 : dotVec (A i) y₁ ≤ b i := hy₁ i
      have h2 : dotVec (A i) y₂ ≤ b i := hy₂ i
      have hcomb_i : α * dotVec (A i) y₁ + β * dotVec (A i) y₂ = b i := by
        calc α * dotVec (A i) y₁ + β * dotVec (A i) y₂
            = dotVec (A i) (α • y₁ + β • y₂) := by
                rw [dotVec_add_right, dotVec_smul_right, dotVec_smul_right]
          _ = dotVec (A i) z := by rw [hcomb]
          _ = b i := hz.2 i hi
      by_contra hne
      have hlt : dotVec (A i) y₁ < b i := lt_of_le_of_ne h1 hne
      have hstrict : α * dotVec (A i) y₁ + β * dotVec (A i) y₂ < (α + β) * b i := by
        have ha_lt : α * dotVec (A i) y₁ < α * b i := mul_lt_mul_of_pos_left hlt hα
        have hb_le : β * dotVec (A i) y₂ ≤ β * b i := mul_le_mul_of_nonneg_left h2 (le_of_lt hβ)
        linarith
      rw [hsum, one_mul, hcomb_i] at hstrict
      exact lt_irrefl _ hstrict
    -- Step 2: `B₁ = insert i₀ R` for a unique `i₀ ∈ B₁ \ R`, so `L_R` is the affine line `x₁ + ℝ(x₂ - x₁)`
    have hR_sub : R ⊆ B₁ := Finset.inter_subset_left
    have hdiff_card : (B₁ \ R).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hR_sub
      have hR_card : R.card = m := hinter
      omega
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hi₀_mem : i₀ ∈ B₁ \ R := hi₀_eq ▸ Finset.mem_singleton_self i₀
    have hi₀_B₁ : i₀ ∈ B₁ := (Finset.mem_sdiff.mp hi₀_mem).1
    obtain ⟨r₀, hr₀⟩ := (mem_iff_exists_enumSubset B₁ hB₁ i₀).mp hi₀_B₁
    have hother_in_R : ∀ r : Fin (m + 1), r ≠ r₀ → enumSubset B₁ hB₁ r ∈ R := by
      intro r hr
      by_contra hnotR
      have hmem_sdiff : enumSubset B₁ hB₁ r ∈ B₁ \ R :=
        Finset.mem_sdiff.mpr ⟨enumSubset_mem B₁ hB₁ r, hnotR⟩
      rw [hi₀_eq, Finset.mem_singleton] at hmem_sdiff
      exact hr (enumSubset_injective B₁ hB₁ (hmem_sdiff.trans hr₀.symm))
    let M₁ := subMat A (enumSubset B₁ hB₁)
    have hunit₁ : IsUnit M₁.det := isUnit_iff_ne_zero.mpr hdet₁
    have hx₁_R : ∀ i ∈ R, dotVec (A i) x₁ = b i :=
      fun i hi => dotVec_basisSol hdet₁ (Finset.mem_of_mem_inter_left hi)
    have hx₂_R : ∀ i ∈ R, dotVec (A i) x₂ = b i :=
      fun i hi => dotVec_basisSol hdet₂ (Finset.mem_of_mem_inter_right hi)
    have hM_diff_other : ∀ {z : Fin (m + 1) → ℝ},
        (∀ i ∈ R, dotVec (A i) z = b i) →
        ∀ r : Fin (m + 1), r ≠ r₀ → (M₁ *ᵥ (z - x₁)) r = 0 := by
      intro z hz r hr
      change dotVec (A (enumSubset B₁ hB₁ r)) (z - x₁) = 0
      rw [dotVec_sub_right, hz _ (hother_in_R r hr), hx₁_R _ (hother_in_R r hr), sub_self]
    let δ₀ : ℝ := (M₁ *ᵥ (x₂ - x₁)) r₀
    have hδ₀_ne : δ₀ ≠ 0 := by
      intro h0
      have hall0 : M₁ *ᵥ (x₂ - x₁) = 0 := by
        ext r
        by_cases hr : r = r₀
        · subst hr; exact h0
        · exact hM_diff_other hx₂_R r hr
      have hdiff0 : x₂ - x₁ = 0 := by
        calc x₂ - x₁ = (M₁⁻¹ * M₁) *ᵥ (x₂ - x₁) := by
              rw [Matrix.nonsing_inv_mul M₁ hunit₁, Matrix.one_mulVec]
          _ = M₁⁻¹ *ᵥ (M₁ *ᵥ (x₂ - x₁)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hall0, Matrix.mulVec_zero]
      exact heq (sub_eq_zero.mp hdiff0)
    -- Step 3: Show `segment ℝ x₁ x₂ = F_R`
    have hseg_eq : segment ℝ x₁ x₂ = F_R := by
      apply Set.Subset.antisymm
      · rintro _ ⟨α, β, hα, hβ, hsum, rfl⟩
        refine ⟨convex_hPolytope A b hmem₁ hmem₂ hα hβ hsum, fun i hi => ?_⟩
        rw [dotVec_add_right, dotVec_smul_right, dotVec_smul_right, hx₁_R i hi, hx₂_R i hi]
        calc α * b i + β * b i = (α + β) * b i := by ring
          _ = b i := by rw [hsum, one_mul]
      · intro x ⟨hxP, hxR⟩
        let t : ℝ := (M₁ *ᵥ (x - x₁)) r₀ / δ₀
        have hM_eq : M₁ *ᵥ (x - x₁) = M₁ *ᵥ (t • (x₂ - x₁)) := by
          ext r
          rw [Matrix.mulVec_smul]
          by_cases hr : r = r₀
          · subst hr
            change (M₁ *ᵥ (x - x₁)) r = t * δ₀
            dsimp [t]
            exact (div_mul_cancel₀ _ hδ₀_ne).symm
          · rw [hM_diff_other hxR r hr]
            change 0 = t * (M₁ *ᵥ (x₂ - x₁)) r
            rw [hM_diff_other hx₂_R r hr, mul_zero]
        have hx_sub : x - x₁ = t • (x₂ - x₁) := by
          calc x - x₁ = (M₁⁻¹ * M₁) *ᵥ (x - x₁) := by
                rw [Matrix.nonsing_inv_mul M₁ hunit₁, Matrix.one_mulVec]
            _ = M₁⁻¹ *ᵥ (M₁ *ᵥ (x - x₁)) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = M₁⁻¹ *ᵥ (M₁ *ᵥ (t • (x₂ - x₁))) := by rw [hM_eq]
            _ = (M₁⁻¹ * M₁) *ᵥ (t • (x₂ - x₁)) := Matrix.mulVec_mulVec _ _ _
            _ = t • (x₂ - x₁) := by rw [Matrix.nonsing_inv_mul M₁ hunit₁, Matrix.one_mulVec]
        have hx_aff : (1 - t) • x₁ + t • x₂ = x := by
          ext j
          have hj := congr_fun hx_sub j
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
          linarith
        have ht_nonneg : 0 ≤ t := by
          by_contra ht_neg
          push Not at ht_neg
          have hdenom : 0 < 1 - t := by linarith
          let α := (1 - t)⁻¹
          let β := (-t) * (1 - t)⁻¹
          have hseg₁ : x₁ ∈ openSegment ℝ x x₂ := by
            refine ⟨α, β, inv_pos.mpr hdenom, mul_pos (by linarith) (inv_pos.mpr hdenom), ?_, ?_⟩
            · dsimp [α, β]
              have hne_d : 1 - t ≠ 0 := ne_of_gt hdenom
              field_simp [hne_d]
              ring
            · ext j
              have hj := congr_fun hx_aff j
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
              dsimp [α, β]
              rw [← hj]
              have hne_d : 1 - t ≠ 0 := ne_of_gt hdenom
              field_simp [hne_d]
              ring
          have hxx₁ : x = x₁ := hx₁_ext.2 hxP hmem₂ hseg₁
          rw [hxx₁, sub_self] at hx_sub
          have ht0 : t = 0 := (smul_eq_zero.mp hx_sub.symm).resolve_right (sub_ne_zero.mpr heq)
          linarith
        have ht_le_one : t ≤ 1 := by
          by_contra ht_gt
          push Not at ht_gt
          have ht_pos : 0 < t := by linarith
          let α := (t - 1) * t⁻¹
          let β := t⁻¹
          have hseg₂ : x₂ ∈ openSegment ℝ x₁ x := by
            refine ⟨α, β, mul_pos (by linarith) (inv_pos.mpr ht_pos), inv_pos.mpr ht_pos, ?_, ?_⟩
            · dsimp [α, β]
              have hne_t : t ≠ 0 := ne_of_gt ht_pos
              field_simp [hne_t]
              ring
            · ext j
              have hj := congr_fun hx_aff j
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
              dsimp [α, β]
              rw [← hj]
              have hne_t : t ≠ 0 := ne_of_gt ht_pos
              field_simp [hne_t]
              ring
          have hx₁x₂ : x₁ = x₂ := hx₂_ext.2 hmem₁ hxP hseg₂
          exact heq hx₁x₂.symm
        exact ⟨1 - t, t, by linarith, ht_nonneg, by ring, hx_aff⟩
    rwa [hseg_eq]

/-! ## Section 4: Polynomial Root Avoidance, Moment Curve, and Active-Set Ascent -/

/-- Every finite set `bad : Finset ℝ` omits a point in `(0, ε)` for every `ε > 0`. -/
lemma exists_pos_lt_not_mem (bad : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ t ∉ bad := by
  classical
  let posBad : Finset ℝ := bad.filter fun x => 0 < x
  by_cases hne : posBad.Nonempty
  · let m := posBad.min' hne
    have hm_pos : 0 < m := (Finset.mem_filter.mp (Finset.min'_mem posBad hne)).2
    have hmin_pos : 0 < min ε m := lt_min hε hm_pos
    have ht_pos : 0 < min ε m / 2 := half_pos hmin_pos
    refine ⟨min ε m / 2, ht_pos, ?_, fun ht => ?_⟩
    · have h1 : min ε m ≤ ε := min_le_left ε m
      linarith
    · have hm_le : m ≤ min ε m / 2 :=
        Finset.min'_le posBad _ (Finset.mem_filter.mpr ⟨ht, ht_pos⟩)
      have h2 : min ε m ≤ m := min_le_right ε m
      linarith
  · refine ⟨ε / 2, by linarith, by linarith, fun ht => ?_⟩
    exact hne ⟨ε / 2, Finset.mem_filter.mpr ⟨ht, by linarith⟩⟩

/-- Every finite family of nonzero univariate polynomials over `ℝ` is simultaneously nonvanishing
at some `t ∈ (0, ε)` (`ε > 0`). -/
lemma exists_pos_lt_forall_poly_eval_ne_zero {ι : Type*} [Fintype ι]
    (P : ι → Polynomial ℝ) (hP : ∀ k : ι, P k ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∀ k : ι, Polynomial.eval t (P k) ≠ 0 := by
  classical
  let bad : Finset ℝ := Finset.univ.biUnion fun k : ι => (P k).roots.toFinset
  obtain ⟨t, ht_pos, ht_lt, ht_not⟩ := exists_pos_lt_not_mem bad hε
  refine ⟨t, ht_pos, ht_lt, fun k hk0 => ht_not ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨k, Finset.mem_univ k, Multiset.mem_toFinset.mpr ?_⟩
  exact (Polynomial.mem_roots (hP k)).mpr hk0

/-- Nonzero polynomial `c + ∑_r λ_r X^{e_r + 1}` for any injective `e` and nonzero `λ`. -/
noncomputable def powerPerturbPoly {L n : ℕ} (c : ℝ) (e : Fin L → Fin n) (lam : Fin L → ℝ) :
    Polynomial ℝ :=
  Polynomial.C c + ∑ r : Fin L, Polynomial.monomial ((e r).val + 1) (lam r)

lemma eval_powerPerturbPoly {L n : ℕ} (c : ℝ) (e : Fin L → Fin n) (lam : Fin L → ℝ) (t : ℝ) :
    Polynomial.eval t (powerPerturbPoly c e lam) =
      c + ∑ r : Fin L, lam r * t ^ ((e r).val + 1) := by
  unfold powerPerturbPoly
  simp [Polynomial.eval_finsetSum]

lemma powerPerturbPoly_ne_zero {L n : ℕ} {c : ℝ} {e : Fin L → Fin n} {lam : Fin L → ℝ}
    (he : Function.Injective e) (hlam : ∃ r₀ : Fin L, lam r₀ ≠ 0) :
    powerPerturbPoly c e lam ≠ 0 := by
  obtain ⟨r₀, hr₀⟩ := hlam
  intro hzero
  have hc_eq : (powerPerturbPoly c e lam).coeff ((e r₀).val + 1) = 0 := by
    rw [hzero, Polynomial.coeff_zero]
  unfold powerPerturbPoly at hc_eq
  rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero _), zero_add,
    Polynomial.finsetSum_coeff] at hc_eq
  have hsum_eq : (∑ r : Fin L,
      (Polynomial.monomial ((e r).val + 1) (lam r)).coeff ((e r₀).val + 1)) = lam r₀ := by
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hne
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro h
      exact (hne (he (Fin.ext (Nat.succ.inj h)))).elim
    · intro hnot
      exact (hnot (Finset.mem_univ r₀)).elim
  rw [hsum_eq] at hc_eq
  exact hr₀ hc_eq

/-- Standard Vandermonde moment curve `q_v = (v^1, v^2, ..., v^{m + 1})` in `ℝ^{m + 1}`. -/
def momentCurve (m n : ℕ) : Fin n → Fin (m + 1) → ℝ :=
  fun v j => (v.val : ℝ) ^ (j.val + 1)

lemma inGeneralPosition_momentCurve (m n : ℕ) :
    InGeneralPosition (momentCurve m n) := by
  intro τ hτ
  have hmat : homMatrix (momentCurve m n) τ =
      Matrix.vandermonde (fun i : Fin (m + 2) => ((τ i).val : ℝ)) := by
    ext i k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [homMatrix, homVec, Matrix.vandermonde]
    · simp [homMatrix, homVec, momentCurve, Matrix.vandermonde]
  rw [hmat]
  refine Matrix.det_vandermonde_ne_zero_iff.mpr ?_
  intro i₁ i₂ heq
  change ((τ i₁).val : ℝ) = ((τ i₂).val : ℝ) at heq
  exact hτ (Fin.ext (Nat.cast_injective heq))

/-- Perturbing any `p₀ : Fin n → Fin (m + 1) → ℝ` toward `momentCurve m n` yields a configuration
in `InGeneralPosition` for some `s ∈ (0, ε)` (`ε > 0`). -/
lemma exists_perturbed_generalPosition {m n : ℕ} (p₀ : Fin n → Fin (m + 1) → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < ε ∧
      InGeneralPosition (fun v j => p₀ v j * (1 - s) + momentCurve m n v j * s) := by
  classical
  let Idx := {τ : Fin (m + 2) → Fin n // Function.Injective τ}
  let matPoly : Idx → Matrix (Fin (m + 2)) (Fin (m + 2)) (Polynomial ℝ) := fun τ =>
    Matrix.of fun i k =>
      Fin.cases (1 : Polynomial ℝ)
        (fun j =>
          Polynomial.C (p₀ (τ.1 i) j) * (1 - Polynomial.X) +
            Polynomial.C (momentCurve m n (τ.1 i) j) * Polynomial.X) k
  let P : Idx → Polynomial ℝ := fun τ => (matPoly τ).det
  have heval : ∀ (τ : Idx) (s : ℝ),
      Polynomial.eval s (P τ) =
        (homMatrix (fun v j => p₀ v j * (1 - s) + momentCurve m n v j * s) τ.1).det := by
    intro τ s
    dsimp [P]
    change (Polynomial.evalRingHom s) (matPoly τ).det = _
    rw [RingHom.map_det]
    congr 1
    ext i k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [matPoly, homMatrix, homVec]
    · simp [matPoly, homMatrix, homVec]
  have hP_ne : ∀ τ : Idx, P τ ≠ 0 := by
    intro τ h0
    have h1 := heval τ 1
    rw [h0, Polynomial.eval_zero] at h1
    have hmom : (fun v j => p₀ v j * (1 - (1 : ℝ)) + momentCurve m n v j * 1) =
        momentCurve m n := by
      ext v j; ring
    rw [hmom] at h1
    exact inGeneralPosition_momentCurve m n τ.1 τ.2 h1.symm
  obtain ⟨s, hs_pos, hs_lt, hs_ne⟩ := exists_pos_lt_forall_poly_eval_ne_zero P hP_ne hε
  refine ⟨s, hs_pos, hs_lt, fun τ hτ => ?_⟩
  have h := hs_ne ⟨τ, hτ⟩
  rwa [heval ⟨τ, hτ⟩ s] at h

/-- Any `m + 2` vectors in `ℝ^{m + 1}` admit a nontrivial linear dependence. -/
lemma exists_dependence_of_dim_add_two {m : ℕ} (v : Fin (m + 2) → Fin (m + 1) → ℝ) :
    ∃ μ : Fin (m + 2) → ℝ, (∃ r : Fin (m + 2), μ r ≠ 0) ∧
      ∀ j : Fin (m + 1), ∑ r : Fin (m + 2), μ r * v r j = 0 := by
  let N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of fun k r => if h : k.val < m + 1 then v r ⟨k.val, h⟩ else 0
  have hrow_zero : ∀ r : Fin (m + 2), N (Fin.last (m + 1)) r = 0 := by
    intro r
    change (if h : (Fin.last (m + 1)).val < m + 1 then v r ⟨(Fin.last (m + 1)).val, h⟩ else 0) = 0
    simp
  have hdet0 : N.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (Fin.last (m + 1)) hrow_zero
  obtain ⟨μ, hμ_ne, hNμ⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hex_r : ∃ r : Fin (m + 2), μ r ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hμ_ne (funext hnot)
  refine ⟨μ, hex_r, fun j => ?_⟩
  have hj := congr_fun hNμ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  change ∑ r : Fin (m + 2), N ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ r * μ r = 0 at hj
  have hNeq : ∀ r, N ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ r * μ r = μ r * v r j := fun r => by
    have hNval : N ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ r = v r j := by
      change (if h : j.val < m + 1 then v r ⟨j.val, h⟩ else 0) = v r j
      simp [j.isLt]
    rw [hNval, mul_comm]
  simpa [hNeq] using hj

/-- Elementary LP active-set ascent: on a bounded H-polytope `hPolytope A b'` where every active
set has cardinality at most `m + 1`, starting from `x₀ ∈ hPolytope A b'` and any objective `c`
yields `y ∈ hPolytope A b'` with `dotVec c x₀ ≤ dotVec c y` and `(activeSet A b' y).card = m + 1`. -/
lemma exists_active_card_eq_dim_ge_score {m n : ℕ}
    {A : Fin n → Fin (m + 1) → ℝ} {b' : Fin n → ℝ}
    (hBdd : Bornology.IsBounded (hPolytope A b'))
    (hcap : ∀ x ∈ hPolytope A b', (activeSet A b' x).card ≤ m + 1)
    (c : Fin (m + 1) → ℝ)
    {x₀ : Fin (m + 1) → ℝ} (hx₀ : x₀ ∈ hPolytope A b') :
    ∃ y ∈ hPolytope A b',
      dotVec c x₀ ≤ dotVec c y ∧ (activeSet A b' y).card = m + 1 := by
  classical
  have hstep : ∀ (rem : ℕ) {x : Fin (m + 1) → ℝ},
      x ∈ hPolytope A b' →
      m + 1 - (activeSet A b' x).card ≤ rem →
      ∃ y ∈ hPolytope A b',
        dotVec c x ≤ dotVec c y ∧ (activeSet A b' y).card = m + 1 := by
    intro rem
    induction rem with
    | zero =>
        intro x hx hrem
        have hle := hcap x hx
        exact ⟨x, hx, le_refl _, by omega⟩
    | succ rem ih =>
        intro x hx hrem
        by_cases hfull : (activeSet A b' x).card = m + 1
        · exact ⟨x, hx, le_refl _, hfull⟩
        · have hle := hcap x hx
          have hlt : (activeSet A b' x).card < m + 1 := lt_of_le_of_ne hle hfull
          let S := activeSet A b' x
          let k := S.card
          have hk_eq : k = (activeSet A b' x).card := rfl
          have hk_le : k ≤ m := by omega
          let eS : Fin k → Fin n := fun r => S.orderEmbOfFin rfl r
          -- Pad `S` to an `(m + 1) × (m + 1)` matrix with last row `0` to get `w ≠ 0` in `ker`
          let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
            Matrix.of fun r j => if h : r.val < k then A (eS ⟨r.val, h⟩) j else 0
          have hlast0 : ∀ j : Fin (m + 1), M (Fin.last m) j = 0 := by
            intro j
            change (if h : (Fin.last m).val < k then A (eS ⟨(Fin.last m).val, h⟩) j else 0) = 0
            rw [dite_eq_right_iff]
            intro h
            simp only [Fin.val_last] at h
            omega
          have hdet0 : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (Fin.last m) hlast0
          obtain ⟨w₀, hw₀_ne, hMw₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
          have hw₀_orth : ∀ i ∈ S, dotVec (A i) w₀ = 0 := by
            intro i hi
            have himg : Finset.univ.image eS = S := by
              apply Finset.eq_of_subset_of_card_le
              · intro z hz; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
                exact S.orderEmbOfFin_mem rfl r
              · rw [Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective, Finset.card_fin]
            rw [← himg] at hi
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
            have hr_lt : r.val < m + 1 := lt_of_lt_of_le r.isLt (Nat.le_succ_of_le hk_le)
            have hrow := congr_fun hMw₀ ⟨r.val, hr_lt⟩
            change ∑ j : Fin (m + 1), M ⟨r.val, hr_lt⟩ j * w₀ j = 0 at hrow
            have hMeq : ∀ j, M ⟨r.val, hr_lt⟩ j = A (eS r) j := fun j => by
              dsimp [M]; simp [r.isLt]
            simpa [hMeq, dotVec] using hrow
          -- Orient `w` so `0 ≤ dotVec c w`
          let w : Fin (m + 1) → ℝ := if 0 ≤ dotVec c w₀ then w₀ else -w₀
          have hw_ne : w ≠ 0 := by
            dsimp [w]; split_ifs
            · exact hw₀_ne
            · exact neg_ne_zero.mpr hw₀_ne
          have hw_orth : ∀ i ∈ S, dotVec (A i) w = 0 := by
            intro i hi; dsimp [w]; split_ifs
            · exact hw₀_orth i hi
            · rw [dotVec_neg_right, hw₀_orth i hi, neg_zero]
          have hcw_nonneg : 0 ≤ dotVec c w := by
            dsimp [w]; split_ifs with h
            · exact h
            · rw [dotVec_neg_right]; linarith
          -- Step along `x + t* • w` until the first new constraint becomes active
          let Jpos : Finset (Fin n) := Finset.univ.filter fun i => 0 < dotVec (A i) w
          have hJ_ne : Jpos.Nonempty := by
            obtain ⟨i, hi⟩ := no_recession_ray_of_isBounded hBdd hx hw_ne
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          let ratio : Fin n → ℝ := fun i => (b' i - dotVec (A i) x) / dotVec (A i) w
          obtain ⟨i_min, himin_mem, himin_le⟩ := Jpos.exists_min_image ratio hJ_ne
          have hi_w_pos : 0 < dotVec (A i_min) w := (Finset.mem_filter.mp himin_mem).2
          have hi_not_S : i_min ∉ S := fun hmem => by
            have h0 := hw_orth i_min hmem; linarith
          have hi_gap_pos : 0 < b' i_min - dotVec (A i_min) x := by
            have hlt_b := lt_of_le_of_ne (hx i_min) (mt mem_activeSet_iff.mpr hi_not_S)
            linarith
          let t_star := ratio i_min
          have ht_pos : 0 < t_star := div_pos hi_gap_pos hi_w_pos
          let x' : Fin (m + 1) → ℝ := x + t_star • w
          have hx'_mem : x' ∈ hPolytope A b' := by
            intro i
            dsimp [x']
            rw [dotVec_add_right, dotVec_smul_right]
            by_cases hpos : 0 < dotVec (A i) w
            · have hiJ : i ∈ Jpos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
              have hle_i : t_star ≤ (b' i - dotVec (A i) x) / dotVec (A i) w := himin_le i hiJ
              have hmul_le : t_star * dotVec (A i) w ≤ b' i - dotVec (A i) x :=
                (le_div_iff₀ hpos).mp hle_i
              linarith
            · push Not at hpos
              have hmul_nonpos : t_star * dotVec (A i) w ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hpos
              have hxi := hx i
              linarith
          have hcx' : dotVec c x ≤ dotVec c x' := by
            dsimp [x']
            rw [dotVec_add_right, dotVec_smul_right]
            have h1 : 0 ≤ t_star * dotVec c w := mul_nonneg (le_of_lt ht_pos) hcw_nonneg
            linarith
          have hS_sub : insert i_min S ⊆ activeSet A b' x' := by
            intro i hi
            rw [mem_activeSet_iff]
            dsimp [x']
            rw [dotVec_add_right, dotVec_smul_right]
            rcases Finset.mem_insert.mp hi with rfl | hiS
            · dsimp [t_star, ratio]
              rw [div_mul_cancel₀ _ (ne_of_gt hi_w_pos)]
              ring
            · rw [hw_orth i hiS, mul_zero, add_zero]
              exact mem_activeSet_iff.mp hiS
          have hcard_inc : S.card + 1 ≤ (activeSet A b' x').card := by
            rw [← Finset.card_insert_of_notMem hi_not_S]
            exact Finset.card_le_card hS_sub
          have hrem' : m + 1 - (activeSet A b' x').card ≤ rem := by
            dsimp [S] at hcard_inc
            omega
          obtain ⟨y, hy_mem, hcy, hy_card⟩ := ih hx'_mem hrem'
          exact ⟨y, hy_mem, le_trans hcx' hcy, hy_card⟩
  exact hstep (m + 1 - (activeSet A b' x₀).card) hx₀ (le_refl _)

/-! ## Section 5: Polarity-and-Perturbation Transfer and Unconditional H-Polytope Hirsch Bounds -/

private lemma continuous_det_of_entries {k : ℕ} {M : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ (r j : Fin k), Continuous fun s => M s r j) :
    Continuous fun s => (M s).det := by
  have heq : (fun s => (M s).det) =
      fun s => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, M s (σ i) i := by
    ext s
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => hM (σ i) i)

private lemma continuous_cramer_ones_of_entries {k : ℕ} {M : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ (r j : Fin k), Continuous fun s => M s r j) (j₀ : Fin k) :
    Continuous fun s => (M s).cramer (fun _ => (1 : ℝ)) j₀ := by
  have heq : (fun s => (M s).cramer (fun _ => (1 : ℝ)) j₀) =
      fun s => ((M s).updateCol j₀ (fun _ => (1 : ℝ))).det := by
    ext s; exact Matrix.cramer_apply _ _ _
  rw [heq]
  refine continuous_det_of_entries fun r j => ?_
  by_cases hj : j = j₀
  · subst hj; simp [Matrix.updateCol_self]; exact continuous_const
  · simp [Matrix.updateCol_ne hj]; exact hM r j

private lemma exists_pos_forall_pos_of_continuous {ι : Type*} [Fintype ι]
    (g : ι → ℝ → ℝ) (hcont : ∀ k : ι, Continuous (g k)) (hpos : ∀ k : ι, 0 < g k 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε → ∀ k : ι, 0 < g k s := by
  classical
  have hex : ∀ k : ι, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → 0 < g k s := by
    intro k
    have hc : ContinuousAt (g k) 0 := (hcont k).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (g k 0 / 2) (half_pos (hpos k))
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hd : dist s 0 < δ := by simpa [Real.dist_eq] using hs
    have hlt : |g k s - g k 0| < g k 0 / 2 := by simpa [Real.dist_eq] using hball hd
    have h1 := (abs_lt.mp hlt).1
    linarith [hpos k]
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let δ : ι → ℝ := fun k => Classical.choose (hex k)
    let ε : ℝ := Finset.univ.inf' hne δ
    have hε : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun k _ => (Classical.choose_spec (hex k)).1
    refine ⟨ε, hε, fun s hs0 hsε k => ?_⟩
    have hle : ε ≤ δ k := Finset.inf'_le δ (Finset.mem_univ k)
    have habs : |s| < δ k := by rw [abs_of_pos hs0]; exact lt_of_lt_of_le hsε hle
    exact (Classical.choose_spec (hex k)).2 s habs
  · refine ⟨1, zero_lt_one, fun _ _ _ k => (hne ⟨k, Finset.mem_univ k⟩).elim⟩

/-- **Polarity and Two-Stage Perturbation Diameter Transfer Theorem**:
Whenever every general-position configuration of `n` points in `ℝ^{m + 1}` has chirotope
facet-ridge diameter at most `k`, **every** bounded convex H-polytope
`hPolytope A b = {x : Fin (m + 1) → ℝ | ∀ i : Fin n, ⟨A_i, x⟩ ≤ b_i}` (with zero general-position,
simplicity, or interior assumptions) has 1-skeleton vertex-edge diameter at most `k`: every pair of
extreme points `u, v ∈ (hPolytope A b).extremePoints ℝ` satisfies
`EdgeReachWithin (hPolytope A b) u k v`. -/
theorem hPolytope_edgeReachWithin_of_generalPosition_bound {m n k : ℕ}
    (hBound : ∀ {p : Fin n → Fin (m + 1) → ℝ} (hgp : InGeneralPosition p)
      {F G : Finset (Fin n)},
      (chirotopeOfPoints hgp).IsFacet F →
      (chirotopeOfPoints hgp).IsFacet G →
      (chirotopeOfPoints hgp).ReachWithin F k G)
    {A : Fin n → Fin (m + 1) → ℝ} {b : Fin n → ℝ}
    (hBdd : Bornology.IsBounded (hPolytope A b))
    {u v : Fin (m + 1) → ℝ}
    (hu : u ∈ (hPolytope A b).extremePoints ℝ)
    (hv : v ∈ (hPolytope A b).extremePoints ℝ) :
    EdgeReachWithin (hPolytope A b) u k v := by
  classical
  have huP : u ∈ hPolytope A b := hu.1
  have hvP : v ∈ hPolytope A b := hv.1
  have hn : m + 2 ≤ n := card_ge_dim_add_one_of_isBounded hBdd huP
  have hne_n : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨α_A, hα_A_pos, hcoerc_A⟩ := exists_pos_coercivity_of_isBounded hBdd huP hne_n
  let c_u : Fin (m + 1) → ℝ := fun j => ∑ i ∈ activeSet A b u, A i j
  let c_v : Fin (m + 1) → ℝ := fun j => ∑ i ∈ activeSet A b v, A i j
  have hmax_u := unique_max_of_mem_extremePoints hu
  have hmax_v := unique_max_of_mem_extremePoints hv

  -- Stage 1: Right-hand-side power perturbation `b'(t)_i = b_i + t^{i + 1}`
  let bPert : ℝ → Fin n → ℝ := fun t i => b i + t ^ (i.val + 1)
  have hbPert_cont : ∀ i : Fin n, Continuous fun t : ℝ => bPert t i :=
    fun i => continuous_const.add (continuous_pow (i.val + 1))
  have hsol_cont : ∀ (B : Finset (Fin n)) (hB : B.card = m + 1) (j : Fin (m + 1)),
      Continuous fun t : ℝ => basisSol A (bPert t) B hB j := by
    intro B hB j
    have heq : (fun t : ℝ => basisSol A (bPert t) B hB j) =
        fun t => ∑ r : Fin (m + 1),
          (subMat A (enumSubset B hB))⁻¹ j r * bPert t (enumSubset B hB r) := by
      ext t; simp [basisSol, Matrix.mulVec, dotProduct]
    rw [heq]
    exact continuous_finsetSum _ fun r _ =>
      continuous_const.mul (hbPert_cont (enumSubset B hB r))
  have hsol_zero : ∀ (B : Finset (Fin n)) (hB : B.card = m + 1),
      basisSol A (bPert 0) B hB = basisSol A b B hB := by
    intro B hB
    have hb0 : bPert 0 = b := by
      ext i; dsimp [bPert]; rw [zero_pow (Nat.succ_ne_zero _), add_zero]
    rw [hb0]

  -- Continuous positivity guards at `t = 0`:
  -- (a) infeasible bases remain infeasible
  let InfeasIdx := {B : Finset (Fin n) //
    ∃ hB : B.card = m + 1, (subMat A (enumSubset B hB)).det ≠ 0 ∧
      basisSol A b B hB ∉ hPolytope A b}
  have hinfeas_wit : ∀ B : InfeasIdx,
      ∃ i : Fin n, b i < dotVec (A i) (basisSol A b B.1 B.2.choose) := by
    intro B
    by_contra hnot; push Not at hnot
    exact B.2.choose_spec.2 hnot
  let g_infeas : InfeasIdx → ℝ → ℝ := fun B t =>
    let i := Classical.choose (hinfeas_wit B)
    dotVec (A i) (basisSol A (bPert t) B.1 B.2.choose) - bPert t i
  -- (b) strict `c_u` gap on feasible bases `≠ u`
  let GapUIdx := {B : Finset (Fin n) //
    ∃ hB : B.card = m + 1, (subMat A (enumSubset B hB)).det ≠ 0 ∧
      basisSol A b B hB ∈ hPolytope A b ∧ basisSol A b B hB ≠ u}
  let g_gapU : GapUIdx → ℝ → ℝ := fun B t =>
    dotVec c_u u - dotVec c_u (basisSol A (bPert t) B.1 B.2.choose)
  -- (c) strict `c_v` gap on feasible bases `≠ v`
  let GapVIdx := {B : Finset (Fin n) //
    ∃ hB : B.card = m + 1, (subMat A (enumSubset B hB)).det ≠ 0 ∧
      basisSol A b B hB ∈ hPolytope A b ∧ basisSol A b B hB ≠ v}
  let g_gapV : GapVIdx → ℝ → ℝ := fun B t =>
    dotVec c_v v - dotVec c_v (basisSol A (bPert t) B.1 B.2.choose)

  let Guard1 := InfeasIdx ⊕ GapUIdx ⊕ GapVIdx
  let g1 : Guard1 → ℝ → ℝ
    | Sum.inl B => g_infeas B
    | Sum.inr (Sum.inl B) => g_gapU B
    | Sum.inr (Sum.inr B) => g_gapV B
  have hg1_cont : ∀ k1 : Guard1, Continuous (g1 k1) := by
    rintro (B | B | B)
    · dsimp [g1, g_infeas, dotVec]
      exact (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hsol_cont B.1 B.2.choose j)).sub (hbPert_cont _)
    · dsimp [g1, g_gapU, dotVec]
      exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hsol_cont B.1 B.2.choose j))
    · dsimp [g1, g_gapV, dotVec]
      exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hsol_cont B.1 B.2.choose j))
  have hg1_pos : ∀ k1 : Guard1, 0 < g1 k1 0 := by
    rintro (B | B | B)
    · dsimp [g1, g_infeas]
      rw [hsol_zero]
      have hi := Classical.choose_spec (hinfeas_wit B)
      have hb0 : bPert 0 (Classical.choose (hinfeas_wit B)) =
          b (Classical.choose (hinfeas_wit B)) := by
        dsimp [bPert]; rw [zero_pow (Nat.succ_ne_zero _), add_zero]
      rw [hb0]; linarith
    · dsimp [g1, g_gapU]; rw [hsol_zero]
      have hlt := hmax_u _ B.2.choose_spec.2.1 B.2.choose_spec.2.2
      linarith
    · dsimp [g1, g_gapV]; rw [hsol_zero]
      have hlt := hmax_v _ B.2.choose_spec.2.1 B.2.choose_spec.2.2
      linarith
  obtain ⟨ε₁_raw, hε₁_raw_pos, hε₁_guard⟩ :=
    exists_pos_forall_pos_of_continuous g1 hg1_cont hg1_pos

  -- Dependence polynomials for `(m + 2)`-subsets and singular `(m + 1)`-subsets
  let SubM2 := {S : Finset (Fin n) // S.card = m + 2}
  let eM2 : ∀ S : SubM2, Fin (m + 2) → Fin n := fun S r => S.1.orderEmbOfFin S.2 r
  have hdepM2 : ∀ S : SubM2,
      ∃ μ : Fin (m + 2) → ℝ, (∃ r, μ r ≠ 0) ∧
        ∀ j : Fin (m + 1), ∑ r : Fin (m + 2), μ r * A (eM2 S r) j = 0 :=
    fun S => exists_dependence_of_dim_add_two (fun r => A (eM2 S r))
  let SingM1 := {B : Finset (Fin n) //
    ∃ hB : B.card = m + 1, (subMat A (enumSubset B hB)).det = 0}
  have hdepM1 : ∀ D : SingM1,
      ∃ lam : Fin (m + 1) → ℝ, (∃ r, lam r ≠ 0) ∧
        ∀ j : Fin (m + 1), ∑ r : Fin (m + 1), lam r * A (enumSubset D.1 D.2.choose r) j = 0 := by
    intro D
    have hdetT : (subMat A (enumSubset D.1 D.2.choose)).transpose.det = 0 := by
      rw [Matrix.det_transpose]; exact D.2.choose_spec
    obtain ⟨lam, hlam_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hex_r : ∃ r : Fin (m + 1), lam r ≠ 0 := by
      by_contra hnot; push Not at hnot; exact hlam_ne (funext hnot)
    refine ⟨lam, hex_r, fun j => ?_⟩
    have hj := congr_fun hmul0 j
    change ∑ r : Fin (m + 1), A (enumSubset D.1 D.2.choose r) j * lam r = 0 at hj
    have heq : ∀ r, A (enumSubset D.1 D.2.choose r) j * lam r =
        lam r * A (enumSubset D.1 D.2.choose r) j := fun _ => mul_comm _ _
    simpa [heq] using hj

  let PolyIdx1 := SubM2 ⊕ SingM1
  let poly1 : PolyIdx1 → Polynomial ℝ
    | Sum.inl S =>
        let μ := Classical.choose (hdepM2 S)
        powerPerturbPoly (∑ r : Fin (m + 2), μ r * b (eM2 S r)) (eM2 S) μ
    | Sum.inr D =>
        let lam := Classical.choose (hdepM1 D)
        let eD := enumSubset D.1 D.2.choose
        powerPerturbPoly (∑ r : Fin (m + 1), lam r * b (eD r)) eD lam
  have hpoly1_ne : ∀ idx : PolyIdx1, poly1 idx ≠ 0 := by
    rintro (S | D)
    · exact powerPerturbPoly_ne_zero (S.1.orderEmbOfFin S.2).injective
        (Classical.choose_spec (hdepM2 S)).1
    · exact powerPerturbPoly_ne_zero (enumSubset_injective D.1 D.2.choose)
        (Classical.choose_spec (hdepM1 D)).1

  obtain ⟨t₁, ht₁_pos, ht₁_lt, ht₁_poly⟩ :=
    exists_pos_lt_forall_poly_eval_ne_zero poly1 hpoly1_ne (lt_min zero_lt_one hε₁_raw_pos)
  have ht₁_lt_one : t₁ < 1 := lt_of_lt_of_le ht₁_lt (min_le_left _ _)
  have ht₁_lt_ε₁ : t₁ < ε₁_raw := lt_of_lt_of_le ht₁_lt (min_le_right _ _)
  let b' : Fin n → ℝ := bPert t₁
  have hb_lt_b' : ∀ i : Fin n, b i < b' i := by
    intro i; dsimp [b', bPert]
    have hpow : 0 < t₁ ^ (i.val + 1) := pow_pos ht₁_pos _
    linarith

  -- `hPolytope A b'` is bounded, contains `u` and `v`, and has active sets of size `≤ m + 1`
  have hBdd' : Bornology.IsBounded (hPolytope A b') := by
    rw [isBounded_iff_forall_norm_le]
    let Bmax : ℝ := Finset.univ.sup' hne_n (fun i : Fin n => |b' i|)
    have hBmax_nonneg : 0 ≤ Bmax := by
      obtain ⟨i₀, hi₀⟩ := hne_n
      exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i : Fin n => |b' i|) hi₀)
    refine ⟨Bmax / α_A, fun x hx => ?_⟩
    have hsup_le : Finset.univ.sup' hne_n (fun i : Fin n => dotVec (A i) x) ≤ Bmax := by
      refine (Finset.sup'_le_iff hne_n _).mpr fun i _ => ?_
      exact le_trans (hx i) (le_trans (le_abs_self _)
        (Finset.le_sup' (fun k : Fin n => |b' k|) (Finset.mem_univ i)))
    have hαx : α_A * ‖x‖ ≤ Bmax := le_trans (hcoerc_A x) hsup_le
    exact (le_div_iff₀ hα_A_pos).mpr (by linarith)
  have huP' : u ∈ hPolytope A b' := fun i => le_of_lt (lt_of_le_of_lt (huP i) (hb_lt_b' i))
  have hvP' : v ∈ hPolytope A b' := fun i => le_of_lt (lt_of_le_of_lt (hvP i) (hb_lt_b' i))
  have hcap' : ∀ x ∈ hPolytope A b', (activeSet A b' x).card ≤ m + 1 := by
    intro x _
    by_contra hgt; push Not at hgt
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (by omega : m + 2 ≤ (activeSet A b' x).card)
    let S_idx : SubM2 := ⟨S, hS_card⟩
    let μ := Classical.choose (hdepM2 S_idx)
    have hμ_dep := (Classical.choose_spec (hdepM2 S_idx)).2
    have heval_ne := ht₁_poly (Sum.inl S_idx)
    dsimp [poly1] at heval_ne
    rw [eval_powerPerturbPoly] at heval_ne
    have hsum_b' : (∑ r : Fin (m + 2), μ r * b (eM2 S_idx r)) +
        (∑ r : Fin (m + 2), μ r * t₁ ^ ((eM2 S_idx r).val + 1)) =
        ∑ r : Fin (m + 2), μ r * b' (eM2 S_idx r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by dsimp [b', bPert]; ring
    rw [hsum_b'] at heval_ne
    have hact_eq : ∀ r : Fin (m + 2), b' (eM2 S_idx r) = dotVec (A (eM2 S_idx r)) x := by
      intro r
      have hmemS : eM2 S_idx r ∈ S := S.orderEmbOfFin_mem hS_card r
      exact (mem_activeSet_iff.mp (hS_sub hmemS)).symm
    have hzero_sum : ∑ r : Fin (m + 2), μ r * b' (eM2 S_idx r) = 0 := by
      simp_rw [hact_eq, dotVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hfactor : ∑ r : Fin (m + 2), μ r * (A (eM2 S_idx r) j * x j) =
          (∑ r : Fin (m + 2), μ r * A (eM2 S_idx r) j) * x j := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hfactor, hμ_dep j, zero_mul]
    exact heval_ne hzero_sum

  -- Active-set ascent from `u` and `v` in `hPolytope A b'`
  obtain ⟨y_u, hy_u_mem, hy_u_score, hBu_card⟩ :=
    exists_active_card_eq_dim_ge_score hBdd' hcap' c_u huP'
  obtain ⟨y_v, hy_v_mem, hy_v_score, hBv_card⟩ :=
    exists_active_card_eq_dim_ge_score hBdd' hcap' c_v hvP'
  let B_u := activeSet A b' y_u
  let B_v := activeSet A b' y_v

  -- Key property of `b'`: no singular `(m + 1)`-subset `B` can satisfy `∑_r λ_r * b'_{e_B r} = 0`,
  -- and every `b'`-feasible nonsingular `(m + 1)`-basis is `b`-feasible!
  have hdet_ne_of_eq_b' : ∀ (B : Finset (Fin n)) (hB : B.card = m + 1)
      {y : Fin (m + 1) → ℝ}, (∀ i ∈ B, dotVec (A i) y = b' i) →
      (subMat A (enumSubset B hB)).det ≠ 0 := by
    intro B hB y hy hdet0
    let D : SingM1 := ⟨B, hB, hdet0⟩
    have hchoose_eq : D.2.choose = hB := Subsingleton.elim _ _
    let lam := Classical.choose (hdepM1 D)
    have hlam_dep := (Classical.choose_spec (hdepM1 D)).2
    have heval_ne := ht₁_poly (Sum.inr D)
    dsimp [poly1] at heval_ne
    rw [eval_powerPerturbPoly] at heval_ne
    have hsum_b' : (∑ r : Fin (m + 1), lam r * b (enumSubset B D.2.choose r)) +
        (∑ r : Fin (m + 1), lam r * t₁ ^ ((enumSubset B D.2.choose r).val + 1)) =
        ∑ r : Fin (m + 1), lam r * b' (enumSubset B D.2.choose r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by dsimp [b', bPert]; ring
    rw [hsum_b'] at heval_ne
    have hzero_sum : ∑ r : Fin (m + 1), lam r * b' (enumSubset B D.2.choose r) = 0 := by
      have hact_eq : ∀ r : Fin (m + 1),
          b' (enumSubset B D.2.choose r) = dotVec (A (enumSubset B D.2.choose r)) y :=
        fun r => (hy _ (enumSubset_mem B D.2.choose r)).symm
      simp_rw [hact_eq, dotVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hfactor : ∑ r : Fin (m + 1), lam r * (A (enumSubset B D.2.choose r) j * y j) =
          (∑ r : Fin (m + 1), lam r * A (enumSubset B D.2.choose r) j) * y j := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hfactor, hlam_dep j, zero_mul]
    exact heval_ne hzero_sum

  have hfeas_of_feas' : ∀ (B : Finset (Fin n)) (hB : B.card = m + 1)
      (hdet : (subMat A (enumSubset B hB)).det ≠ 0),
      basisSol A b' B hB ∈ hPolytope A b' → basisSol A b B hB ∈ hPolytope A b := by
    intro B hB hdet hmem'
    by_contra hnot
    let idx : InfeasIdx := ⟨B, hB, hdet, hnot⟩
    have hpos := hε₁_guard t₁ ht₁_pos ht₁_lt_ε₁ (Sum.inl idx)
    dsimp [g1, g_infeas] at hpos
    have hch : idx.2.choose = hB := Subsingleton.elim _ _
    rw [hch] at hpos
    have hle := hmem' (Classical.choose (hinfeas_wit idx))
    dsimp [b'] at hle
    linarith

  have hBu_det : (subMat A (enumSubset B_u hBu_card)).det ≠ 0 :=
    hdet_ne_of_eq_b' B_u hBu_card (fun _ hi => mem_activeSet_iff.mp hi)
  have hBv_det : (subMat A (enumSubset B_v hBv_card)).det ≠ 0 :=
    hdet_ne_of_eq_b' B_v hBv_card (fun _ hi => mem_activeSet_iff.mp hi)
  have hy_u_eq : y_u = basisSol A b' B_u hBu_card :=
    eq_basisSol_of_forall_eq hBu_det (fun _ hi => mem_activeSet_iff.mp hi)
  have hy_v_eq : y_v = basisSol A b' B_v hBv_card :=
    eq_basisSol_of_forall_eq hBv_det (fun _ hi => mem_activeSet_iff.mp hi)
  have hBu_feas : basisSol A b B_u hBu_card ∈ hPolytope A b :=
    hfeas_of_feas' B_u hBu_card hBu_det (hy_u_eq ▸ hy_u_mem)
  have hBv_feas : basisSol A b B_v hBv_card ∈ hPolytope A b :=
    hfeas_of_feas' B_v hBv_card hBv_det (hy_v_eq ▸ hy_v_mem)
  have hBu_sol_eq : basisSol A b B_u hBu_card = u := by
    by_contra hne
    let idx : GapUIdx := ⟨B_u, hBu_card, hBu_det, hBu_feas, hne⟩
    have hpos := hε₁_guard t₁ ht₁_pos ht₁_lt_ε₁ (Sum.inr (Sum.inl idx))
    dsimp [g1, g_gapU] at hpos
    have hch : idx.2.choose = hBu_card := Subsingleton.elim _ _
    rw [hch, ← hy_u_eq] at hpos
    linarith
  have hBv_sol_eq : basisSol A b B_v hBv_card = v := by
    by_contra hne
    let idx : GapVIdx := ⟨B_v, hBv_card, hBv_det, hBv_feas, hne⟩
    have hpos := hε₁_guard t₁ ht₁_pos ht₁_lt_ε₁ (Sum.inr (Sum.inr idx))
    dsimp [g1, g_gapV] at hpos
    have hch : idx.2.choose = hBv_card := Subsingleton.elim _ _
    rw [hch, ← hy_v_eq] at hpos
    linarith

  -- Stage 2: Translate `u` to `0`, rescale by `(b'_i - ⟨A_i, u⟩)⁻¹ > 0`, and perturb toward `momentCurve`
  let b_tilde : Fin n → ℝ := fun i => b' i - dotVec (A i) u
  have hb_tilde_pos : ∀ i : Fin n, 0 < b_tilde i := by
    intro i; dsimp [b_tilde]
    have hle := huP i
    have hlt := hb_lt_b' i
    linarith
  have hb_tilde_ne : ∀ i : Fin n, b_tilde i ≠ 0 := fun i => ne_of_gt (hb_tilde_pos i)
  let p₀ : Fin n → Fin (m + 1) → ℝ := fun i j => (b_tilde i)⁻¹ * A i j
  let pPert : ℝ → Fin n → Fin (m + 1) → ℝ :=
    fun s i j => p₀ i j * (1 - s) + momentCurve m n i j * s

  -- `hPolytope p₀ 1` is bounded and contains `0`
  have h0_mem_Q₀ : (0 : Fin (m + 1) → ℝ) ∈ hPolytope p₀ (fun _ => 1) := by
    intro i; simp
  have hQ₀_bdd : Bornology.IsBounded (hPolytope p₀ (fun _ => 1)) := by
    rw [isBounded_iff_forall_norm_le]
    obtain ⟨R', hR'⟩ := isBounded_iff_forall_norm_le.mp hBdd'
    refine ⟨R' + ‖u‖, fun z hz => ?_⟩
    have huz : u + z ∈ hPolytope A b' := by
      intro i
      rw [dotVec_add_right]
      have hz_i : dotVec (p₀ i) z ≤ 1 := hz i
      have hscale : dotVec (A i) z = b_tilde i * dotVec (p₀ i) z := by
        unfold dotVec; dsimp [p₀]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          have hbi : b_tilde i * (b_tilde i)⁻¹ = 1 := mul_inv_cancel₀ (hb_tilde_ne i)
          calc A i j * z j = (b_tilde i * (b_tilde i)⁻¹) * A i j * z j := by rw [hbi, one_mul]
            _ = b_tilde i * ((b_tilde i)⁻¹ * A i j * z j) := by ring
      have hmul : b_tilde i * dotVec (p₀ i) z ≤ b_tilde i * 1 :=
        mul_le_mul_of_nonneg_left hz_i (le_of_lt (hb_tilde_pos i))
      have hbt_eq : b_tilde i = b' i - dotVec (A i) u := rfl
      linarith
    have hnorm1 : ‖z‖ ≤ ‖u + z‖ + ‖u‖ := by
      calc ‖z‖ = ‖(u + z) - u‖ := by simp
        _ ≤ ‖u + z‖ + ‖u‖ := norm_sub_le _ _
    have hnorm2 : ‖u + z‖ ≤ R' := hR' (u + z) huz
    linarith
  obtain ⟨α₀, hα₀_pos, hcoerc₀⟩ := exists_pos_coercivity_of_isBounded hQ₀_bdd h0_mem_Q₀ hne_n
  let R_max : ℝ := 2 / α₀

  -- Relate `subMat p₀` and `basisSol p₀ 1` to `subMat A` and `basisSol A b' - u`
  have hsubMat_p₀_det_ne : ∀ (B : Finset (Fin n)) (hB : B.card = m + 1),
      (subMat A (enumSubset B hB)).det ≠ 0 → (subMat p₀ (enumSubset B hB)).det ≠ 0 := by
    intro B hB hdetA hdet0
    obtain ⟨w, hw_ne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hAw : subMat A (enumSubset B hB) *ᵥ w = 0 := by
      ext r
      have hr := congr_fun hMw r
      change ∑ j : Fin (m + 1), p₀ (enumSubset B hB r) j * w j = 0 at hr
      change ∑ j : Fin (m + 1), A (enumSubset B hB r) j * w j = 0
      have hfactor : ∑ j : Fin (m + 1), p₀ (enumSubset B hB r) j * w j =
          (b_tilde (enumSubset B hB r))⁻¹ *
            ∑ j : Fin (m + 1), A (enumSubset B hB r) j * w j := by
        dsimp [p₀]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor] at hr
      exact (mul_eq_zero.mp hr).resolve_left (inv_ne_zero (hb_tilde_ne _))
    exact hdetA (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hAw⟩)

  have hbasisSol_p₀_eq : ∀ (B : Finset (Fin n)) (hB : B.card = m + 1),
      (subMat A (enumSubset B hB)).det ≠ 0 →
      basisSol p₀ (fun _ => 1) B hB = basisSol A b' B hB - u := by
    intro B hB hdetA
    refine (eq_basisSol_of_forall_eq (hsubMat_p₀_det_ne B hB hdetA) fun i hi => ?_).symm
    rw [dotVec_sub_right]
    have h1 : dotVec (p₀ i) (basisSol A b' B hB) = (b_tilde i)⁻¹ * b' i := by
      have hf : dotVec (p₀ i) (basisSol A b' B hB) =
          (b_tilde i)⁻¹ * dotVec (A i) (basisSol A b' B hB) := by
        unfold dotVec; dsimp [p₀]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hf, dotVec_basisSol hdetA hi]
    have h2 : dotVec (p₀ i) u = (b_tilde i)⁻¹ * dotVec (A i) u := by
      unfold dotVec; dsimp [p₀]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, ← mul_sub]
    exact inv_mul_cancel₀ (hb_tilde_ne i)

  -- Cramer polynomial parametrization of `M_B(s) z = 1` for Stage 2 guards
  let M_s : ∀ (B : Finset (Fin n)) (hB : B.card = m + 1),
      ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun B hB s => subMat (pPert s) (enumSubset B hB)
  have hMs_entry_cont : ∀ (B : Finset (Fin n)) (hB : B.card = m + 1) (r j : Fin (m + 1)),
      Continuous fun s : ℝ => M_s B hB s r j := by
    intro B hB r j
    dsimp [M_s, subMat, pPert]
    exact (continuous_const.mul (continuous_const.sub continuous_id)).add
      (continuous_const.mul continuous_id)
  let d_s : ∀ (B : Finset (Fin n)) (hB : B.card = m + 1), ℝ → ℝ :=
    fun B hB s => (M_s B hB s).det
  let w_s : ∀ (B : Finset (Fin n)) (hB : B.card = m + 1), ℝ → Fin (m + 1) → ℝ :=
    fun B hB s => (M_s B hB s).cramer (fun _ => (1 : ℝ))
  have hd_cont : ∀ B hB, Continuous (d_s B hB) :=
    fun B hB => continuous_det_of_entries (hMs_entry_cont B hB)
  have hw_cont : ∀ B hB j, Continuous fun s : ℝ => w_s B hB s j :=
    fun B hB j => continuous_cramer_ones_of_entries (hMs_entry_cont B hB) j
  have hpPert_cont : ∀ (i : Fin n) (j : Fin (m + 1)), Continuous fun s : ℝ => pPert s i j :=
    fun i j => (continuous_const.mul (continuous_const.sub continuous_id)).add
      (continuous_const.mul continuous_id)
  have hpPert_zero : pPert 0 = p₀ := by ext i j; simp [pPert]
  have hcramer_zero_eq : ∀ (B : Finset (Fin n)) (hB : B.card = m + 1)
      (hdetA : (subMat A (enumSubset B hB)).det ≠ 0),
      (d_s B hB 0)⁻¹ • w_s B hB 0 = basisSol p₀ (fun _ => 1) B hB := by
    intro B hB hdetA
    have hd0 : d_s B hB 0 ≠ 0 := by
      dsimp [d_s, M_s]; rw [hpPert_zero]; exact hsubMat_p₀_det_ne B hB hdetA
    refine eq_basisSol_of_forall_eq (hsubMat_p₀_det_ne B hB hdetA) fun i hi => ?_
    obtain ⟨r, rfl⟩ := (mem_iff_exists_enumSubset B hB i).mp hi
    rw [dotVec_smul_right]
    have hmul := congr_fun (Matrix.mulVec_cramer (subMat p₀ (enumSubset B hB)) (fun _ => (1 : ℝ))) r
    change dotVec (p₀ (enumSubset B hB r))
        ((subMat p₀ (enumSubset B hB)).cramer (fun _ => (1 : ℝ))) =
      (subMat p₀ (enumSubset B hB)).det * 1 at hmul
    have hw0 : w_s B hB 0 = (subMat p₀ (enumSubset B hB)).cramer (fun _ => (1 : ℝ)) := by
      dsimp [w_s, M_s]; rw [hpPert_zero]
    have hd0_eq : d_s B hB 0 = (subMat p₀ (enumSubset B hB)).det := by
      dsimp [d_s, M_s]; rw [hpPert_zero]
    rw [hw0, hmul, ← hd0_eq, mul_one, inv_mul_cancel₀ hd0]

  -- Stage 2 continuous positivity guards at `s = 0`:
  -- (1) Coercivity closeness `|pPert s i j - p₀ i j| < α₀ / (2 * (m + 1))`
  let CloseIdx := Fin n × Fin (m + 1) × Bool
  let g2_close : CloseIdx → ℝ → ℝ := fun ⟨i, j, sgn⟩ s =>
    α₀ / (2 * ((m : ℝ) + 1)) - (if sgn then pPert s i j - p₀ i j else p₀ i j - pPert s i j)
  -- (2) `B_u` and `B_v` remain strict supporting facets (`d_s^2 - d_s * ⟨pPert s i, w_s⟩ > 0` for `i ∉ B`)
  let OffBu := {i : Fin n // i ∉ B_u}
  let g2_Bu : OffBu → ℝ → ℝ := fun i s =>
    (d_s B_u hBu_card s) ^ 2 -
      d_s B_u hBu_card s * dotVec (pPert s i.1) (w_s B_u hBu_card s)
  let OffBv := {i : Fin n // i ∉ B_v}
  let g2_Bv : OffBv → ℝ → ℝ := fun i s =>
    (d_s B_v hBv_card s) ^ 2 -
      d_s B_v hBv_card s * dotVec (pPert s i.1) (w_s B_v hBv_card s)
  -- (3) Nonsingular `(m + 1)`-subsets with `basisSol A b' B hB ∉ hPolytope A b'` stay infeasible in `Q(s)`
  let Infeas2Idx := {B : Finset (Fin n) //
    ∃ hB : B.card = m + 1, (subMat A (enumSubset B hB)).det ≠ 0 ∧
      basisSol A b' B hB ∉ hPolytope A b'}
  have hinfeas2_wit : ∀ B : Infeas2Idx,
      ∃ i : Fin n, 1 < dotVec (p₀ i) (basisSol p₀ (fun _ => 1) B.1 B.2.choose) := by
    intro B
    have hnot' : ¬ (∀ i : Fin n, dotVec (A i) (basisSol A b' B.1 B.2.choose) ≤ b' i) :=
      B.2.choose_spec.2
    push Not at hnot'
    obtain ⟨i, hi⟩ := hnot'
    refine ⟨i, ?_⟩
    rw [hbasisSol_p₀_eq B.1 B.2.choose B.2.choose_spec.1, dotVec_sub_right]
    have hf : dotVec (p₀ i) (basisSol A b' B.1 B.2.choose) - dotVec (p₀ i) u =
        (b_tilde i)⁻¹ * (dotVec (A i) (basisSol A b' B.1 B.2.choose) - dotVec (A i) u) := by
      unfold dotVec; dsimp [p₀]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    rw [hf]
    have hgt : b_tilde i < dotVec (A i) (basisSol A b' B.1 B.2.choose) - dotVec (A i) u := by
      change b' i - dotVec (A i) u < _; linarith
    have hmul := mul_lt_mul_of_pos_left hgt (inv_pos.mpr (hb_tilde_pos i))
    rwa [inv_mul_cancel₀ (hb_tilde_ne i)] at hmul
  let g2_infeas : Infeas2Idx → ℝ → ℝ := fun B s =>
    let i := Classical.choose (hinfeas2_wit B)
    let hB := B.2.choose
    d_s B.1 hB s * dotVec (pPert s i) (w_s B.1 hB s) - (d_s B.1 hB s) ^ 2
  -- (4) Singular `(m + 1)`-subsets cannot hold `z ∈ Q(s)` with `∀ i ∈ F, ⟨pPert s i, z⟩ = 1`
  let g2_sing : SingM1 → ℝ → ℝ := fun D s =>
    let lam := Classical.choose (hdepM1 D)
    let eD := enumSubset D.1 D.2.choose
    let κ : ℝ := ∑ r : Fin (m + 1), lam r * b_tilde (eD r)
    let C_D : ℝ := ∑ j : Fin (m + 1),
      |∑ r : Fin (m + 1), lam r * b_tilde (eD r) * momentCurve m n (eD r) j|
    |κ| - s * (C_D * R_max + 1)

  let Guard2 := CloseIdx ⊕ OffBu ⊕ OffBv ⊕ Infeas2Idx ⊕ SingM1
  let g2 : Guard2 → ℝ → ℝ
    | Sum.inl x => g2_close x
    | Sum.inr (Sum.inl x) => g2_Bu x
    | Sum.inr (Sum.inr (Sum.inl x)) => g2_Bv x
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) => g2_infeas x
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr x))) => g2_sing x

  have hg2_cont : ∀ k2 : Guard2, Continuous (g2 k2) := by
    rintro (⟨i, j, sgn⟩ | i | i | B | D)
    · dsimp [g2, g2_close]
      cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact continuous_const.sub (continuous_const.sub (hpPert_cont i j))
      · exact continuous_const.sub ((hpPert_cont i j).sub continuous_const)
    · dsimp [g2, g2_Bu, dotVec]
      exact ((hd_cont _ _).pow 2).sub ((hd_cont _ _).mul
        (continuous_finsetSum _ fun j _ => (hpPert_cont i.1 j).mul (hw_cont _ _ j)))
    · dsimp [g2, g2_Bv, dotVec]
      exact ((hd_cont _ _).pow 2).sub ((hd_cont _ _).mul
        (continuous_finsetSum _ fun j _ => (hpPert_cont i.1 j).mul (hw_cont _ _ j)))
    · dsimp [g2, g2_infeas, dotVec]
      exact ((hd_cont _ _).mul
        (continuous_finsetSum _ fun j _ => (hpPert_cont _ j).mul (hw_cont _ _ j))).sub
        ((hd_cont _ _).pow 2)
    · dsimp [g2, g2_sing]
      exact continuous_const.sub (continuous_id.mul continuous_const)

  have hg2_pos : ∀ k2 : Guard2, 0 < g2 k2 0 := by
    rintro (⟨i, j, sgn⟩ | i | i | B | D)
    · dsimp [g2, g2_close]
      have h0 : pPert 0 i j = p₀ i j := congr_fun (congr_fun hpPert_zero i) j
      rw [h0]
      cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true, sub_self, sub_zero] <;> positivity
    · dsimp [g2, g2_Bu]
      have hd0 : d_s B_u hBu_card 0 ≠ 0 := by
        dsimp [d_s, M_s]; rw [hpPert_zero]; exact hsubMat_p₀_det_ne B_u hBu_card hBu_det
      have hw_eq : w_s B_u hBu_card 0 = d_s B_u hBu_card 0 • basisSol p₀ (fun _ => 1) B_u hBu_card := by
        rw [← hcramer_zero_eq B_u hBu_card hBu_det, smul_smul, mul_inv_cancel₀ hd0, one_smul]
      rw [hpPert_zero, hw_eq, dotVec_smul_right, hbasisSol_p₀_eq B_u hBu_card hBu_det, ← hy_u_eq]
      have hslack : dotVec (p₀ i.1) (y_u - u) < 1 := by
        have hnot_act : dotVec (A i.1) y_u ≠ b' i.1 := mt mem_activeSet_iff.mpr i.2
        have hlt_b' : dotVec (A i.1) y_u < b' i.1 := lt_of_le_of_ne (hy_u_mem i.1) hnot_act
        rw [dotVec_sub_right]
        have hf : dotVec (p₀ i.1) y_u - dotVec (p₀ i.1) u =
            (b_tilde i.1)⁻¹ * (dotVec (A i.1) y_u - dotVec (A i.1) u) := by
          unfold dotVec; dsimp [p₀]
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
        rw [hf]
        have hlt_bt : dotVec (A i.1) y_u - dotVec (A i.1) u < b_tilde i.1 := by
          change _ < b' i.1 - dotVec (A i.1) u; linarith
        have hmul := mul_lt_mul_of_pos_left hlt_bt (inv_pos.mpr (hb_tilde_pos i.1))
        rwa [inv_mul_cancel₀ (hb_tilde_ne i.1)] at hmul
      have hd_sq : 0 < (d_s B_u hBu_card 0) ^ 2 := sq_pos_of_ne_zero hd0
      nlinarith
    · dsimp [g2, g2_Bv]
      have hd0 : d_s B_v hBv_card 0 ≠ 0 := by
        dsimp [d_s, M_s]; rw [hpPert_zero]; exact hsubMat_p₀_det_ne B_v hBv_card hBv_det
      have hw_eq : w_s B_v hBv_card 0 = d_s B_v hBv_card 0 • basisSol p₀ (fun _ => 1) B_v hBv_card := by
        rw [← hcramer_zero_eq B_v hBv_card hBv_det, smul_smul, mul_inv_cancel₀ hd0, one_smul]
      rw [hpPert_zero, hw_eq, dotVec_smul_right, hbasisSol_p₀_eq B_v hBv_card hBv_det, ← hy_v_eq]
      have hslack : dotVec (p₀ i.1) (y_v - u) < 1 := by
        have hnot_act : dotVec (A i.1) y_v ≠ b' i.1 := mt mem_activeSet_iff.mpr i.2
        have hlt_b' : dotVec (A i.1) y_v < b' i.1 := lt_of_le_of_ne (hy_v_mem i.1) hnot_act
        rw [dotVec_sub_right]
        have hf : dotVec (p₀ i.1) y_v - dotVec (p₀ i.1) u =
            (b_tilde i.1)⁻¹ * (dotVec (A i.1) y_v - dotVec (A i.1) u) := by
          unfold dotVec; dsimp [p₀]
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
        rw [hf]
        have hlt_bt : dotVec (A i.1) y_v - dotVec (A i.1) u < b_tilde i.1 := by
          change _ < b' i.1 - dotVec (A i.1) u; linarith
        have hmul := mul_lt_mul_of_pos_left hlt_bt (inv_pos.mpr (hb_tilde_pos i.1))
        rwa [inv_mul_cancel₀ (hb_tilde_ne i.1)] at hmul
      have hd_sq : 0 < (d_s B_v hBv_card 0) ^ 2 := sq_pos_of_ne_zero hd0
      nlinarith
    · dsimp [g2, g2_infeas]
      let hB := B.2.choose
      have hdetA : (subMat A (enumSubset B.1 hB)).det ≠ 0 := B.2.choose_spec.1
      have hd0 : d_s B.1 hB 0 ≠ 0 := by
        dsimp [d_s, M_s]; rw [hpPert_zero]; exact hsubMat_p₀_det_ne B.1 hB hdetA
      have hw_eq : w_s B.1 hB 0 = d_s B.1 hB 0 • basisSol p₀ (fun _ => 1) B.1 hB := by
        rw [← hcramer_zero_eq B.1 hB hdetA, smul_smul, mul_inv_cancel₀ hd0, one_smul]
      rw [hpPert_zero, hw_eq, dotVec_smul_right]
      have hgt := Classical.choose_spec (hinfeas2_wit B)
      have hd_sq : 0 < (d_s B.1 hB 0) ^ 2 := sq_pos_of_ne_zero hd0
      nlinarith
    · dsimp [g2, g2_sing]
      rw [zero_mul, sub_zero]
      let lam := Classical.choose (hdepM1 D)
      have hlam_dep := (Classical.choose_spec (hdepM1 D)).2
      let eD := enumSubset D.1 D.2.choose
      refine abs_pos.mpr ?_
      have hκ_eq : (∑ r : Fin (m + 1), lam r * b_tilde (eD r)) =
          Polynomial.eval t₁ (poly1 (Sum.inr D)) := by
        dsimp [poly1, b_tilde, b', bPert]
        rw [eval_powerPerturbPoly]
        have hzero_u : ∑ r : Fin (m + 1), lam r * dotVec (A (eD r)) u = 0 := by
          simp_rw [dotVec, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hf : ∑ r : Fin (m + 1), lam r * (A (eD r) j * u j) =
              (∑ r : Fin (m + 1), lam r * A (eD r) j) * u j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [hf, hlam_dep j, zero_mul]
        have hsplit : ∑ r : Fin (m + 1), lam r * (b (eD r) + t₁ ^ ((eD r).val + 1) - dotVec (A (eD r)) u) =
            (∑ r : Fin (m + 1), lam r * b (eD r)) +
              (∑ r : Fin (m + 1), lam r * t₁ ^ ((eD r).val + 1)) -
              (∑ r : Fin (m + 1), lam r * dotVec (A (eD r)) u) := by
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hsplit, hzero_u, sub_zero]
      rw [hκ_eq]
      exact ht₁_poly (Sum.inr D)

  obtain ⟨ε₂_raw, hε₂_raw_pos, hε₂_guard⟩ :=
    exists_pos_forall_pos_of_continuous g2 hg2_cont hg2_pos
  obtain ⟨s, hs_pos, hs_lt, hgp_s⟩ :=
    exists_perturbed_generalPosition p₀ (lt_min zero_lt_one hε₂_raw_pos)
  have hs_lt_one : s < 1 := lt_of_lt_of_le hs_lt (min_le_left _ _)
  have hs_lt_ε₂ : s < ε₂_raw := lt_of_lt_of_le hs_lt (min_le_right _ _)
  let p_s := pPert s
  let C_s := chirotopeOfPoints hgp_s

  -- Uniform norm bound `‖z‖ ≤ R_max` on `Q_s = hPolytope p_s 1`
  have hQs_norm : ∀ z ∈ hPolytope p_s (fun _ => 1), ‖z‖ ≤ R_max := by
    intro z hz
    refine norm_le_of_coercivity hne_n hα₀_pos hcoerc₀ (fun i j => ?_) hz
    have h1 := hε₂_guard s hs_pos hs_lt_ε₂ (Sum.inl (i, j, true))
    have h2 := hε₂_guard s hs_pos hs_lt_ε₂ (Sum.inl (i, j, false))
    dsimp [g2, g2_close, p_s] at h1 h2 ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩

  -- `B_u` and `B_v` are facets of `C_s = chirotopeOfPoints hgp_s`
  have hcompl_Bu_ne : (Finset.univ \ B_u).Nonempty := by
    apply Finset.nonempty_of_ne_empty; intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_fin, hBu_card] at hle; omega
  have hcompl_Bv_ne : (Finset.univ \ B_v).Nonempty := by
    apply Finset.nonempty_of_ne_empty; intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_fin, hBv_card] at hle; omega

  have hBu_facet : C_s.IsFacet B_u := by
    obtain ⟨i₀, hi₀⟩ := hcompl_Bu_ne
    have hi₀_not : i₀ ∉ B_u := (Finset.mem_sdiff.mp hi₀).2
    have hg0 := hε₂_guard s hs_pos hs_lt_ε₂ (Sum.inr (Sum.inl ⟨i₀, hi₀_not⟩))
    dsimp [g2, g2_Bu] at hg0
    have hds_ne : d_s B_u hBu_card s ≠ 0 := fun h0 => by rw [h0] at hg0; norm_num at hg0
    let z_s : Fin (m + 1) → ℝ := (d_s B_u hBu_card s)⁻¹ • w_s B_u hBu_card s
    refine (exists_strict_supporting_hyperplane_iff_isFacet hgp_s hn hBu_card).mpr ⟨-z_s, -1, ?_, ?_⟩
    · intro i hi
      obtain ⟨r, rfl⟩ := (mem_iff_exists_enumSubset B_u hBu_card i).mp hi
      have hmul := congr_fun (Matrix.mulVec_cramer (M_s B_u hBu_card s) (fun _ => (1 : ℝ))) r
      change dotVec (p_s (enumSubset B_u hBu_card r)) (w_s B_u hBu_card s) =
        d_s B_u hBu_card s * 1 at hmul
      have hdot : ∑ j : Fin (m + 1), (-z_s) j * p_s (enumSubset B_u hBu_card r) j =
          -(dotVec (p_s (enumSubset B_u hBu_card r)) z_s) := by
        unfold dotVec; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp; ring
      rw [hdot, dotVec_smul_right, hmul, mul_one, inv_mul_cancel₀ hds_ne]
    · intro x hx
      have hgx := hε₂_guard s hs_pos hs_lt_ε₂ (Sum.inr (Sum.inl ⟨x, hx⟩))
      dsimp [g2, g2_Bu] at hgx
      have hdot : ∑ j : Fin (m + 1), (-z_s) j * p_s x j = -(dotVec (p_s x) z_s) := by
        unfold dotVec; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp; ring
      rw [hdot]
      have hlt1 : dotVec (p_s x) z_s < 1 := by
        dsimp [z_s]; rw [dotVec_smul_right]
        have hds_sq_pos : 0 < (d_s B_u hBu_card s) ^ 2 := sq_pos_of_ne_zero hds_ne
        have hmul : (d_s B_u hBu_card s)⁻¹ ^ 2 *
            (d_s B_u hBu_card s * dotVec (p_s x) (w_s B_u hBu_card s)) <
            (d_s B_u hBu_card s)⁻¹ ^ 2 * (d_s B_u hBu_card s) ^ 2 :=
          mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_ne_zero (inv_ne_zero hds_ne))
        have hlhs : (d_s B_u hBu_card s)⁻¹ ^ 2 *
            (d_s B_u hBu_card s * dotVec (p_s x) (w_s B_u hBu_card s)) =
            (d_s B_u hBu_card s)⁻¹ * dotVec (p_s x) (w_s B_u hBu_card s) := by
          field_simp [hds_ne]
        have hrhs : (d_s B_u hBu_card s)⁻¹ ^ 2 * (d_s B_u hBu_card s) ^ 2 = 1 := by
          field_simp [hds_ne]
        linarith
      linarith

  have hBv_facet : C_s.IsFacet B_v := by
    obtain ⟨i₀, hi₀⟩ := hcompl_Bv_ne
    have hi₀_not : i₀ ∉ B_v := (Finset.mem_sdiff.mp hi₀).2
    have hg0 := hε₂_guard s hs_pos hs_lt_ε₂ (Sum.inr (Sum.inr (Sum.inl ⟨i₀, hi₀_not⟩)))
    dsimp [g2, g2_Bv] at hg0
    have hds_ne : d_s B_v hBv_card s ≠ 0 := fun h0 => by rw [h0] at hg0; norm_num at hg0
    let z_s : Fin (m + 1) → ℝ := (d_s B_v hBv_card s)⁻¹ • w_s B_v hBv_card s
    refine (exists_strict_supporting_hyperplane_iff_isFacet hgp_s hn hBv_card).mpr ⟨-z_s, -1, ?_, ?_⟩
    · intro i hi
      obtain ⟨r, rfl⟩ := (mem_iff_exists_enumSubset B_v hBv_card i).mp hi
      have hmul := congr_fun (Matrix.mulVec_cramer (M_s B_v hBv_card s) (fun _ => (1 : ℝ))) r
      change dotVec (p_s (enumSubset B_v hBv_card r)) (w_s B_v hBv_card s) =
        d_s B_v hBv_card s * 1 at hmul
      have hdot : ∑ j : Fin (m + 1), (-z_s) j * p_s (enumSubset B_v hBv_card r) j =
          -(dotVec (p_s (enumSubset B_v hBv_card r)) z_s) := by
        unfold dotVec; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp; ring
      rw [hdot, dotVec_smul_right, hmul, mul_one, inv_mul_cancel₀ hds_ne]
    · intro x hx
      have hgx := hε₂_guard s hs_pos hs_lt_ε₂ (Sum.inr (Sum.inr (Sum.inl ⟨x, hx⟩)))
      dsimp [g2, g2_Bv] at hgx
      have hdot : ∑ j : Fin (m + 1), (-z_s) j * p_s x j = -(dotVec (p_s x) z_s) := by
        unfold dotVec; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp; ring
      rw [hdot]
      have hlt1 : dotVec (p_s x) z_s < 1 := by
        dsimp [z_s]; rw [dotVec_smul_right]
        have hmul : (d_s B_v hBv_card s)⁻¹ ^ 2 *
            (d_s B_v hBv_card s * dotVec (p_s x) (w_s B_v hBv_card s)) <
            (d_s B_v hBv_card s)⁻¹ ^ 2 * (d_s B_v hBv_card s) ^ 2 :=
          mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_ne_zero (inv_ne_zero hds_ne))
        have hlhs : (d_s B_v hBv_card s)⁻¹ ^ 2 *
            (d_s B_v hBv_card s * dotVec (p_s x) (w_s B_v hBv_card s)) =
            (d_s B_v hBv_card s)⁻¹ * dotVec (p_s x) (w_s B_v hBv_card s) := by
          field_simp [hds_ne]
        have hrhs : (d_s B_v hBv_card s)⁻¹ ^ 2 * (d_s B_v hBv_card s) ^ 2 = 1 := by
          field_simp [hds_ne]
        linarith
      linarith

  -- Every facet `F` of `C_s` is a nonsingular, `b`-feasible `(m + 1)`-basis of `hPolytope A b`!
  have hfacet_valid : ∀ (F : Finset (Fin n)) (hF : C_s.IsFacet F),
      (subMat A (enumSubset F hF.card_eq)).det ≠ 0 ∧
        basisSol A b F hF.card_eq ∈ hPolytope A b := by
    intro F hF
    obtain ⟨ν, c, hFeq, hFgt⟩ :=
      (exists_strict_supporting_hyperplane_iff_isFacet hgp_s hn hF.card_eq).mp hF
    have hcompl_F_ne : (Finset.univ \ F).Nonempty := by
      apply Finset.nonempty_of_ne_empty; intro hemp
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_fin, hF.card_eq] at hle; omega
    -- Show `c < 0` using boundedness of `hPolytope p_s 1`
    have hc_neg : c < 0 := by
      by_contra hc_nonneg; push Not at hc_nonneg
      have hν_ne : ν ≠ 0 := by
        intro hν0
        have hiF : F.Nonempty := Finset.card_pos.mp (by rw [hF.card_eq]; omega)
        obtain ⟨t₀, ht₀⟩ := hiF
        obtain ⟨x₀, hx₀⟩ := hcompl_F_ne
        have hc0 := hFeq t₀ ht₀
        have hcg := hFgt x₀ (Finset.mem_sdiff.mp hx₀).2
        rw [hν0] at hc0 hcg
        simp at hc0 hcg
        linarith
      have hν_norm_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν_ne
      have hR_nonneg : 0 ≤ R_max := by dsimp [R_max]; positivity
      let t_ray : ℝ := (R_max + 1) / ‖ν‖
      have ht_ray_pos : 0 < t_ray := div_pos (by linarith) hν_norm_pos
      have hray_mem : t_ray • (-ν) ∈ hPolytope p_s (fun _ => 1) := by
        intro i
        rw [dotVec_smul_right, dotVec_neg_right]
        have hdot_ge : c ≤ dotVec (p_s i) ν := by
          have hcomm : dotVec (p_s i) ν = ∑ j : Fin (m + 1), ν j * p_s i j := by
            unfold dotVec; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hcomm]
          by_cases hiF : i ∈ F
          · exact le_of_eq (hFeq i hiF).symm
          · exact le_of_lt (hFgt i hiF)
        have hneg_le : -dotVec (p_s i) ν ≤ 0 := by linarith
        exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_ray_pos) hneg_le) zero_le_one
      have hnorm_le := hQs_norm _ hray_mem
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (le_of_lt ht_ray_pos),
        div_mul_cancel₀ _ (ne_of_gt hν_norm_pos)] at hnorm_le
      linarith
    have hc_ne : c ≠ 0 := ne_of_lt hc_neg
    let z_F : Fin (m + 1) → ℝ := c⁻¹ • ν
    have hz_F_on : ∀ i ∈ F, dotVec (p_s i) z_F = 1 := by
      intro i hi
      rw [dotVec_smul_right]
      have hcomm : dotVec (p_s i) ν = ∑ j : Fin (m + 1), ν j * p_s i j := by
        unfold dotVec; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm, hFeq i hi, inv_mul_cancel₀ hc_ne]
    have hz_F_mem : z_F ∈ hPolytope p_s (fun _ => 1) := by
      intro i
      by_cases hi : i ∈ F
      · exact le_of_eq (hz_F_on i hi)
      · rw [dotVec_smul_right]
        have hcomm : dotVec (p_s i) ν = ∑ j : Fin (m + 1), ν j * p_s i j := by
          unfold dotVec; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hcomm]
        have hmul := mul_lt_mul_of_neg_left (hFgt i hi) (inv_lt_zero.mpr hc_neg)
        rw [inv_mul_cancel₀ hc_ne] at hmul
        exact le_of_lt hmul
    have hz_F_norm : ‖z_F‖ ≤ R_max := hQs_norm z_F hz_F_mem
    -- (a) Nonsingularity of `subMat A (enumSubset F hF.card_eq)`
    have hdetA : (subMat A (enumSubset F hF.card_eq)).det ≠ 0 := by
      intro hdet0
      let D : SingM1 := ⟨F, hF.card_eq, hdet0⟩
      have hgs := hε₂_guard s hs_pos hs_lt_ε₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inr D))))
      dsimp [g2, g2_sing] at hgs
      let lam := Classical.choose (hdepM1 D)
      have hlam_dep := (Classical.choose_spec (hdepM1 D)).2
      let eD := enumSubset F D.2.choose
      have hκ_eq : ∑ r : Fin (m + 1), lam r * b_tilde (eD r) =
          s * ∑ j : Fin (m + 1),
            (∑ r : Fin (m + 1), lam r * b_tilde (eD r) * momentCurve m n (eD r) j) * z_F j := by
        calc ∑ r : Fin (m + 1), lam r * b_tilde (eD r)
            = ∑ r : Fin (m + 1), lam r * b_tilde (eD r) * dotVec (p_s (eD r)) z_F := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [hz_F_on (eD r) (enumSubset_mem F D.2.choose r), mul_one]
          _ = (1 - s) * (∑ j : Fin (m + 1), (∑ r : Fin (m + 1), lam r * A (eD r) j) * z_F j) +
                s * ∑ j : Fin (m + 1),
                  (∑ r : Fin (m + 1), lam r * b_tilde (eD r) * momentCurve m n (eD r) j) * z_F j := by
                have hbt_ps : ∀ r j, b_tilde (eD r) * p_s (eD r) j =
                    (1 - s) * A (eD r) j + s * (b_tilde (eD r) * momentCurve m n (eD r) j) := by
                  intro r j; dsimp [p_s, pPert, p₀]
                  have h1 : b_tilde (eD r) * ((b_tilde (eD r))⁻¹ * A (eD r) j) = A (eD r) j := by
                    rw [← mul_assoc, mul_inv_cancel₀ (hb_tilde_ne _), one_mul]
                  calc b_tilde (eD r) * ((b_tilde (eD r))⁻¹ * A (eD r) j * (1 - s) +
                          momentCurve m n (eD r) j * s)
                      = (b_tilde (eD r) * ((b_tilde (eD r))⁻¹ * A (eD r) j)) * (1 - s) +
                          s * (b_tilde (eD r) * momentCurve m n (eD r) j) := by ring
                    _ = (1 - s) * A (eD r) j + s * (b_tilde (eD r) * momentCurve m n (eD r) j) := by
                          rw [h1]; ring
                unfold dotVec
                have hstep1 : (∑ r : Fin (m + 1), lam r * b_tilde (eD r) *
                    ∑ j : Fin (m + 1), p_s (eD r) j * z_F j) =
                    ∑ r : Fin (m + 1), ∑ j : Fin (m + 1),
                      lam r * (b_tilde (eD r) * p_s (eD r) j) * z_F j := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
                rw [hstep1]
                simp_rw [hbt_ps]
                have hstep2 : (∑ r : Fin (m + 1), ∑ j : Fin (m + 1),
                    lam r * ((1 - s) * A (eD r) j + s * (b_tilde (eD r) * momentCurve m n (eD r) j)) *
                      z_F j) =
                    (∑ j : Fin (m + 1), ∑ r : Fin (m + 1), (1 - s) * (lam r * A (eD r) j * z_F j)) +
                      (∑ j : Fin (m + 1), ∑ r : Fin (m + 1),
                        s * (lam r * b_tilde (eD r) * momentCurve m n (eD r) j * z_F j)) := by
                  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun r _ => by ring
                rw [hstep2]
                congr 1
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← Finset.mul_sum, Finset.sum_mul]
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← Finset.mul_sum, Finset.sum_mul]
          _ = s * ∑ j : Fin (m + 1),
                (∑ r : Fin (m + 1), lam r * b_tilde (eD r) * momentCurve m n (eD r) j) * z_F j := by
                have h0 : ∑ j : Fin (m + 1), (∑ r : Fin (m + 1), lam r * A (eD r) j) * z_F j = 0 :=
                  Finset.sum_eq_zero fun j _ => by rw [hlam_dep j, zero_mul]
                rw [h0, mul_zero, zero_add]
      have habs_le : |∑ r : Fin (m + 1), lam r * b_tilde (eD r)| ≤
          s * ((∑ j : Fin (m + 1),
            |∑ r : Fin (m + 1), lam r * b_tilde (eD r) * momentCurve m n (eD r) j|) * R_max) := by
        rw [hκ_eq, abs_mul, abs_of_pos hs_pos]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hs_pos)
        calc |∑ j : Fin (m + 1),
                (∑ r : Fin (m + 1), lam r * b_tilde (eD r) * momentCurve m n (eD r) j) * z_F j|
            ≤ ∑ j : Fin (m + 1),
                |(∑ r : Fin (m + 1), lam r * b_tilde (eD r) * momentCurve m n (eD r) j) * z_F j| :=
                  Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin (m + 1),
                |∑ r : Fin (m + 1), lam r * b_tilde (eD r) * momentCurve m n (eD r) j| * R_max :=
                  Finset.sum_le_sum fun j _ => by
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left
                      (le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z_F j) hz_F_norm)
                      (abs_nonneg _)
          _ = (∑ j : Fin (m + 1),
                |∑ r : Fin (m + 1), lam r * b_tilde (eD r) * momentCurve m n (eD r) j|) * R_max :=
                  (Finset.sum_mul _ _ _).symm
      linarith
    -- (b) `basisSol A b' F hF.card_eq ∈ hPolytope A b'`, hence `basisSol A b F hF.card_eq ∈ hPolytope A b`
    have hfeas' : basisSol A b' F hF.card_eq ∈ hPolytope A b' := by
      by_contra hnot'
      let idx2 : Infeas2Idx := ⟨F, hF.card_eq, hdetA, hnot'⟩
      have hgi := hε₂_guard s hs_pos hs_lt_ε₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inl idx2))))
      dsimp [g2, g2_infeas] at hgi
      have hch : idx2.2.choose = hF.card_eq := Subsingleton.elim _ _
      rw [hch] at hgi
      let i_v := Classical.choose (hinfeas2_wit idx2)
      have hds_ne : d_s F hF.card_eq s ≠ 0 := fun h0 => by rw [h0] at hgi; norm_num at hgi
      have hw_eq : w_s F hF.card_eq s = d_s F hF.card_eq s • z_F := by
        have hunit_s : IsUnit (M_s F hF.card_eq s).det := isUnit_iff_ne_zero.mpr hds_ne
        have hmul1 : M_s F hF.card_eq s *ᵥ w_s F hF.card_eq s =
            d_s F hF.card_eq s • (fun _ => (1 : ℝ)) :=
          Matrix.mulVec_cramer _ _
        have hmul2 : M_s F hF.card_eq s *ᵥ (d_s F hF.card_eq s • z_F) =
            d_s F hF.card_eq s • (fun _ => (1 : ℝ)) := by
          rw [Matrix.mulVec_smul]
          congr 1; ext r
          exact hz_F_on (enumSubset F hF.card_eq r) (enumSubset_mem F hF.card_eq r)
        calc w_s F hF.card_eq s
            = ((M_s F hF.card_eq s)⁻¹ * M_s F hF.card_eq s) *ᵥ w_s F hF.card_eq s := by
                rw [Matrix.nonsing_inv_mul (M_s F hF.card_eq s) hunit_s, Matrix.one_mulVec]
          _ = (M_s F hF.card_eq s)⁻¹ *ᵥ (M_s F hF.card_eq s *ᵥ w_s F hF.card_eq s) :=
                (Matrix.mulVec_mulVec _ _ _).symm
          _ = (M_s F hF.card_eq s)⁻¹ *ᵥ (M_s F hF.card_eq s *ᵥ (d_s F hF.card_eq s • z_F)) := by
                rw [hmul1, hmul2]
          _ = ((M_s F hF.card_eq s)⁻¹ * M_s F hF.card_eq s) *ᵥ (d_s F hF.card_eq s • z_F) :=
                Matrix.mulVec_mulVec _ _ _
          _ = d_s F hF.card_eq s • z_F := by
                rw [Matrix.nonsing_inv_mul (M_s F hF.card_eq s) hunit_s, Matrix.one_mulVec]
      rw [hw_eq, dotVec_smul_right] at hgi
      have hzi_le : dotVec (p_s i_v) z_F ≤ 1 := hz_F_mem i_v
      have hds_sq_nonneg : 0 ≤ (d_s F hF.card_eq s) ^ 2 := sq_nonneg _
      nlinarith
    exact ⟨hdetA, hfeas_of_feas' F hF.card_eq hdetA hfeas'⟩

  -- Step 3: Apply `hBound` on `C_s` from `B_u` to `B_v` and project the facet-ridge walk back to `hPolytope A b`
  have hreach_s : C_s.ReachWithin B_u k B_v := hBound hgp_s hBu_facet hBv_facet
  obtain ⟨L, hLk, W, ⟨hW_fac, hW_adj⟩, hW0, hWlast⟩ :=
    C_s.exists_isFacetWalk_of_reachWithin hBu_facet hreach_s
  let proj : ∀ i : Fin (L + 1), Fin (m + 1) → ℝ :=
    fun i => basisSol A b (W i) (hW_fac i).card_eq
  have hproj0 : proj 0 = u :=
    (basisSol_congr_set A b hW0 (hW_fac 0).card_eq hBu_card).trans hBu_sol_eq
  have hprojLast : proj (Fin.last L) = v :=
    (basisSol_congr_set A b hWlast (hW_fac (Fin.last L)).card_eq hBv_card).trans hBv_sol_eq
  have hwalk : ∀ r : ℕ, (hr : r ≤ L) →
      EdgeReachWithin (hPolytope A b) u r (proj ⟨r, Nat.lt_succ_of_le hr⟩) := by
    intro r
    induction r with
    | zero =>
        intro _
        have h0eq : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 := rfl
        rw [h0eq, hproj0]
        exact rfl
    | succ r ih =>
        intro hr
        have hr_lt : r < L := hr
        have hprev := ih (le_of_lt hr_lt)
        let s_idx : Fin L := ⟨r, hr_lt⟩
        have hadj_r : (W s_idx.castSucc ∩ W s_idx.succ).card = m := hW_adj s_idx
        have hv1 := hfacet_valid (W s_idx.castSucc) (hW_fac s_idx.castSucc)
        have hv2 := hfacet_valid (W s_idx.succ) (hW_fac s_idx.succ)
        have hstep := eq_or_isPolytopeEdge_of_ridge_inter hv1.1 hv2.1 hadj_r hv1.2 hv2.2
        have hcast1 : (⟨r, Nat.lt_succ_of_le (le_of_lt hr_lt)⟩ : Fin (L + 1)) = s_idx.castSucc :=
          Fin.ext rfl
        have hcast2 : (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (L + 1)) = s_idx.succ :=
          Fin.ext rfl
        rw [hcast1] at hprev
        rw [hcast2]
        exact EdgeReachWithin.step_eq_or_edge hprev hstep
  have hreach_L : EdgeReachWithin (hPolytope A b) u L v := by
    have h := hwalk L (le_refl L)
    have hlast_eq : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := Fin.ext rfl
    rw [hlast_eq, hprojLast] at h
    exact h
  exact EdgeReachWithin.mono hLk hreach_L

/-- **Unconditional Few-Facet Hirsch Theorem on Arbitrary Bounded Convex H-Polytopes
(`n - d ≤ 5`, Klee–Walkup 1967)**:
For every dimension `d = m + 1 ≥ 1`, every `n ≤ d + 5`, every `A : Fin n → Fin (m + 1) → ℝ`, and
every `b : Fin n → ℝ`, if `hPolytope A b` is bounded (`Bornology.IsBounded`), then every pair of
extreme points `u, v ∈ (hPolytope A b).extremePoints ℝ` is connected by a walk of at most
`n - (m + 1)` 1-skeleton edges of `hPolytope A b` — with **zero** general-position, simplicity, or
interior assumptions. -/
theorem few_facet_hirsch_hPolytope_le_five {m n : ℕ} (hhi : n ≤ (m + 1) + 5)
    {A : Fin n → Fin (m + 1) → ℝ} {b : Fin n → ℝ}
    (hBdd : Bornology.IsBounded (hPolytope A b))
    {u v : Fin (m + 1) → ℝ}
    (hu : u ∈ (hPolytope A b).extremePoints ℝ)
    (hv : v ∈ (hPolytope A b).extremePoints ℝ) :
    EdgeReachWithin (hPolytope A b) u (n - (m + 1)) v :=
  hPolytope_edgeReachWithin_of_generalPosition_bound
    (fun hgp _ _ hF hG => few_facet_hirsch_points_le_five hhi hgp hF hG)
    hBdd hu hv

/-- **Unconditional Klee–Walkup `d`-Step Theorem on Arbitrary Bounded Convex H-Polytopes (`d ≤ 5`)**:
For every dimension `d = m + 1 ≤ 5` (`m ≤ 4`) and `2d` linear inequalities in `ℝ^d`, if
`hPolytope A b` is bounded, then every pair of vertices `u, v ∈ (hPolytope A b).extremePoints ℝ`
lies at 1-skeleton edge distance at most `d`. -/
theorem klee_walkup_five_step_hPolytope_unconditional {m : ℕ} (hm : m ≤ 4)
    {A : Fin (2 * (m + 1)) → Fin (m + 1) → ℝ} {b : Fin (2 * (m + 1)) → ℝ}
    (hBdd : Bornology.IsBounded (hPolytope A b))
    {u v : Fin (m + 1) → ℝ}
    (hu : u ∈ (hPolytope A b).extremePoints ℝ)
    (hv : v ∈ (hPolytope A b).extremePoints ℝ) :
    EdgeReachWithin (hPolytope A b) u (m + 1) v :=
  hPolytope_edgeReachWithin_of_generalPosition_bound
    (fun hgp _ _ hF hG => klee_walkup_five_step_points_unconditional hm hgp hF hG)
    hBdd hu hv

/-- **Unconditional Six-Dimensional Thirteen-Facet H-Polytope Reduction (`(6, 13) → (5, 12)`)**:
Given the known `Δ(5, 12) ≤ 7` polar bound and exclusion of length-`8` end-disjoint facet geodesics
on `13` general-position points in `ℝ^6`, **every** bounded convex H-polytope in `ℝ^6` defined by
`13` linear inequalities has 1-skeleton vertex-edge diameter at most `7`. -/
theorem six_dim_thirteen_facets_hPolytope_reduction
    (hlink512 : ∀ {p' : Fin 12 → Fin 5 → ℝ} (hgp' : InGeneralPosition p')
      {F₀ G₀ : Finset (Fin 12)},
      (chirotopeOfPoints hgp').IsFacet F₀ →
      (chirotopeOfPoints hgp').IsFacet G₀ →
      (chirotopeOfPoints hgp').ReachWithin F₀ 7 G₀)
    (hnodisj613 : ∀ {p : Fin 13 → Fin 6 → ℝ} (hgp : InGeneralPosition p)
      (P : Fin 9 → Finset (Fin 13)),
      ¬ (chirotopeOfPoints hgp).IsDisjointFacetGeodesic P)
    {A : Fin 13 → Fin 6 → ℝ} {b : Fin 13 → ℝ}
    (hBdd : Bornology.IsBounded (hPolytope A b))
    {u v : Fin 6 → ℝ}
    (hu : u ∈ (hPolytope A b).extremePoints ℝ)
    (hv : v ∈ (hPolytope A b).extremePoints ℝ) :
    EdgeReachWithin (hPolytope A b) u 7 v :=
  hPolytope_edgeReachWithin_of_generalPosition_bound
    (fun hgp _ _ hF hG => six_dim_thirteen_facets_points_reduction hlink512 hnodisj613 hgp hF hG)
    hBdd hu hv

end TruthMines.FewFacetPolytopeDiameter
