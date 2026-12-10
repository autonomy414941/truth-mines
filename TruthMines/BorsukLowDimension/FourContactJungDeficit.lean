import TruthMines.BorsukLowDimension.SimplePolytopeCert
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Minimal-Circumball Contact Stratification, Four-Contact Jung–Gram Deficit, and Hadamard Frames

This module develops the contact-simplex stratification and four-contact hyperplane geometry
for bounded subsets `S ⊆ ℝ⁴` of Euclidean diameter at most `1`:

1. **Minimal-Circumball Contact-Simplex Theorem (`exists_minimal_circumball_contacts`)**:
   Every nonempty set `S ⊆ ℝ⁴` of diameter at most `1` possesses a global minimal enclosing
   closed ball `B̄(c₀, R)` whose center `c₀` lies in the strict interior of an affinely
   independent boundary contact simplex `p : Fin m → closure S` of cardinality `1 ≤ m ≤ 5`
   (`‖pᵢ - c₀‖ = R`, `‖pᵢ - pⱼ‖ ≤ 1`, `0 < λᵢ`, `∑ λᵢ = 1`, `∑ λᵢ pᵢ = c₀`).

2. **General `m`-Contact Jung–Gram Identity (`jung_gram_identity`)**:
   `2 R² = (m - 1) / m - ∑ᵢ (λᵢ - 1 / m)² - ∑_{i ≠ j} λᵢ λⱼ (1 - ‖pᵢ - pⱼ‖²)`,
   yielding `2 R² ≤ (m - 1) / m` (`jung_rad_sq_le_of_contacts`), the elimination of all
   `m ≤ 3` contact simplices on `R² > 1 / 3` (`no_three_contact_of_rad_sq_gt_one_third`),
   and the four-contact ceiling `R² ≤ 3 / 8` (`four_contact_rad_sq_le_three_eighths`).

3. **Sharp Four-Contact Balance, Total-Deficit, Centroid-Shift, and Rigidity Bounds**:
   For `m = 4`, setting `εᵢⱼ := 1 - ‖pᵢ - pⱼ‖² ≥ 0`:
   - `λᵢ + ∑_{j ≠ i} λⱼ εᵢⱼ = 1 - 2 R²` (`four_contact_balance_eq`),
   - `6 R² - 2 ≤ λᵢ ≤ 1 - 2 R²` (`four_contact_weight_bounds`),
   - `∑_{0 ≤ i < j ≤ 3} εᵢⱼ ≤ (3 - 8 R²) / (4 R² - 1)` for `R² > 1 / 4`
     (`four_contact_total_deficit_le`, sharp at both `R² = 1 / 3` and `R² = 3 / 8`),
   - `‖∑_{i=0}^3 (pᵢ - c₀)‖² ≤ (3 - 8 R²)² / (4 R² - 1)` for `R² > 1 / 4`
     (`four_contact_centroid_norm_sq_le`),
   - unit-regular-tetrahedron rigidity at `R² = 3 / 8` (`four_contact_rigidity_three_eighths`).

4. **Ordered Hadamard–Gram–Schmidt Orthonormal Isometry (`four_contact_exists_ordered_hadamard_frame`)**:
   Whenever `11 / 32 < R²`, permuting the four contacts via `S₄ = V₄ ⋊ S₃` orders the three
   matching deficit sums `u₀ ≥ u₁ ≥ u₂ ≥ 0` with nonnegative primary/secondary skews
   `0 ≤ w₀ ≤ u₀`, `0 ≤ w₁ ≤ u₁`, `-u₂ ≤ w₂ ≤ u₂`, and constructs an orthonormal basis
   `(e₀, e₁, e₂, e₃)` of `ℝ⁴` placing all four contacts inside the hyperplane `⟨e₃, · - c₀⟩ = 0`
   with `⟨e₃, x - c₀⟩ ≥ -1 / 2` on `S` and exact Cholesky–Hadamard coordinates.
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.FourContactJungDeficit

open Set
open TruthMines.BorsukLowDimension.SimplePolytopeCert (R4 dotR distSqG dotG linear_width_dichotomy)

abbrev E4 := EuclideanSpace ℝ (Fin 4)

noncomputable section

/-! ## Basic Euclidean Helpers on `ℝ⁴` -/

def mk4 (x0 x1 x2 x3 : ℝ) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![x0, x1, x2, x3]

@[simp] lemma mk4_0 (x0 x1 x2 x3 : ℝ) : mk4 x0 x1 x2 x3 0 = x0 := rfl
@[simp] lemma mk4_1 (x0 x1 x2 x3 : ℝ) : mk4 x0 x1 x2 x3 1 = x1 := rfl
@[simp] lemma mk4_2 (x0 x1 x2 x3 : ℝ) : mk4 x0 x1 x2 x3 2 = x2 := rfl
@[simp] lemma mk4_3 (x0 x1 x2 x3 : ℝ) : mk4 x0 x1 x2 x3 3 = x3 := rfl

lemma eq_of_coords4 {u v : E4}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext k; fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma norm_sq_eq_four (q : E4) :
    ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

lemma inner_eq_four (a b : E4) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp [mul_comm]

lemma inner_self_eq_norm_sq (a : E4) : inner ℝ a a = ‖a‖ ^ 2 := by
  rw [inner_eq_four, norm_sq_eq_four]
  ring

lemma norm_sub_sq_eq_inner (a b : E4) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * inner ℝ a b := by
  rw [norm_sq_eq_four, norm_sq_eq_four, norm_sq_eq_four, inner_eq_four]
  simp only [PiLp.sub_apply]
  ring

lemma norm_add_smul_sq_eq_inner (a b : E4) (t : ℝ) :
    ‖a + t • b‖ ^ 2 = ‖a‖ ^ 2 + 2 * t * inner ℝ a b + t ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_sq_eq_four, norm_sq_eq_four, norm_sq_eq_four, inner_eq_four]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ## Enclosing Balls, Minimal Circumballs, and Contact Simplices -/

/-- `B̄(c, R)` is a closed enclosing ball of `S ⊆ ℝ⁴`. -/
def IsEnclosingBall (S : Set E4) (c : E4) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ x ∈ S, ‖x - c‖ ≤ R

/-- `B̄(c₀, R)` is a minimal-radius enclosing closed ball (circumball) of `S ⊆ ℝ⁴`. -/
def IsMinimalCircumball (S : Set E4) (c0 : E4) (R : ℝ) : Prop :=
  IsEnclosingBall S c0 R ∧ ∀ c r, IsEnclosingBall S c r → R ≤ r

/-- An affinely independent boundary contact simplex of size `m` in `closure S` containing `c₀`
in its strict relative interior. -/
structure IsContactSimplex (S : Set E4) (c0 : E4) (R : ℝ) (m : ℕ)
    (p : Fin m → E4) (lam : Fin m → ℝ) : Prop where
  mem_closure : ∀ i, p i ∈ closure S
  norm_eq : ∀ i, ‖p i - c0‖ = R
  pairwise_le : ∀ i j, ‖p i - p j‖ ≤ 1
  affine_indep : AffineIndependent ℝ p
  lam_pos : ∀ i, 0 < lam i
  lam_sum : ∑ i, lam i = 1
  barycenter_eq : ∑ i, lam i • p i = c0

/-- A (not necessarily affinely independent) 4-contact configuration around `c₀` of radius `R`
for a unit-diameter set `S ⊆ B̄(c₀, R)`. -/
structure IsFourContactConfig (S : Set E4) (c0 : E4) (R : ℝ)
    (p : Fin 4 → E4) (lam : Fin 4 → ℝ) : Prop where
  rad_nonneg : 0 ≤ R
  enclosing : ∀ x ∈ S, ‖x - c0‖ ≤ R
  diam_le : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1
  norm_eq : ∀ i, ‖p i - c0‖ = R
  pairwise_le : ∀ i j, ‖p i - p j‖ ≤ 1
  contact_dist_le : ∀ i, ∀ x ∈ S, ‖x - p i‖ ≤ 1
  lam_nonneg : ∀ i, 0 ≤ lam i
  lam_sum : ∑ i, lam i = 1
  barycenter_eq : ∑ i, lam i • p i = c0

/-! ## Compactness, Existence of Minimal Circumball, and Carathéodory Contact Stratification -/

lemma closure_isCompact_of_diam_le_one {S : Set E4} (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1) :
    IsCompact (closure S) := by
  obtain ⟨s0, hs0⟩ := hne
  have hsub : S ⊆ Metric.closedBall s0 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hdiam x hx s0 hs0
  have hcl : closure S ⊆ Metric.closedBall s0 1 :=
    closure_minimal hsub Metric.isClosed_closedBall
  exact (isCompact_closedBall s0 1).of_isClosed_subset isClosed_closure hcl

lemma closure_diam_le_one {S : Set E4} (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1) :
    ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x - y‖ ≤ 1 := by
  have h1 : ∀ y ∈ S, ∀ x ∈ closure S, ‖x - y‖ ≤ 1 := by
    intro y hy
    have hcl : IsClosed {x : E4 | ‖x - y‖ ≤ 1} :=
      isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    exact closure_minimal (fun x hx => hdiam x hx y hy) hcl
  intro x hx
  have hcl2 : IsClosed {y : E4 | ‖x - y‖ ≤ 1} :=
    isClosed_le (continuous_norm.comp (continuous_const.sub continuous_id)) continuous_const
  exact closure_minimal (fun y hy => h1 y hy x hx) hcl2

lemma IsContactSimplex.toFourContactConfig {S : Set E4} {c0 : E4} {R : ℝ}
    (henc : IsEnclosingBall S c0 R) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1)
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcs : IsContactSimplex S c0 R 4 p lam) :
    IsFourContactConfig S c0 R p lam where
  rad_nonneg := henc.1
  enclosing := henc.2
  diam_le := hdiam
  norm_eq := hcs.norm_eq
  pairwise_le := hcs.pairwise_le
  contact_dist_le := fun i x hx => closure_diam_le_one hdiam x (subset_closure hx) (p i) (hcs.mem_closure i)
  lam_nonneg := fun i => le_of_lt (hcs.lam_pos i)
  lam_sum := hcs.lam_sum
  barycenter_eq := hcs.barycenter_eq

lemma closure_enclosing_of_enclosing {S : Set E4} {c : E4} {R : ℝ}
    (henc : ∀ x ∈ S, ‖x - c‖ ≤ R) :
    ∀ x ∈ closure S, ‖x - c‖ ≤ R := by
  have hcl : IsClosed {x : E4 | ‖x - c‖ ≤ R} :=
    isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  exact closure_minimal henc hcl

/-- Every nonempty set `S ⊆ ℝ⁴` of diameter at most `1` admits a global minimal enclosing
closed ball `B̄(c₀, R)` (`R ≤ 1`). -/
theorem exists_minimal_circumball {S : Set E4} (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1) :
    ∃ c0 : E4, ∃ R : ℝ, IsMinimalCircumball S c0 R := by
  classical
  have hK_comp : IsCompact (closure S) := closure_isCompact_of_diam_le_one hne hdiam
  obtain ⟨s0, hs0S⟩ := hne
  have hs0K : s0 ∈ closure S := subset_closure hs0S
  have hex_max : ∀ c : E4, ∃ xm ∈ closure S, ∀ x ∈ closure S, ‖x - c‖ ≤ ‖xm - c‖ := by
    intro c
    have hcont : Continuous (fun x : E4 => ‖x - c‖) :=
      continuous_norm.comp (continuous_id.sub continuous_const)
    obtain ⟨xm, hxmK, hmax⟩ := hK_comp.exists_isMaxOn ⟨s0, hs0K⟩ hcont.continuousOn
    exact ⟨xm, hxmK, fun x hx => isMaxOn_iff.mp hmax x hx⟩
  choose xm hxm_mem hxm_max using hex_max
  let rad : E4 → ℝ := fun c => ‖xm c - c‖
  have hrad_le_add : ∀ c1 c2 : E4, rad c1 ≤ rad c2 + ‖c1 - c2‖ := by
    intro c1 c2
    have h1 : ‖xm c1 - c1‖ ≤ ‖xm c1 - c2‖ + ‖c2 - c1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (xm c1 - c2) (c2 - c1)
    have h2 : ‖xm c1 - c2‖ ≤ rad c2 := hxm_max c2 (xm c1) (hxm_mem c1)
    rw [norm_sub_rev c2 c1] at h1
    dsimp [rad] at h2 ⊢
    linarith
  have hrad_lip : LipschitzWith 1 rad := by
    refine LipschitzWith.of_dist_le_mul fun c1 c2 => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
    exact ⟨by linarith [hrad_le_add c2 c1, norm_sub_rev c2 c1], by linarith [hrad_le_add c1 c2]⟩
  have hB_comp : IsCompact (Metric.closedBall s0 2) := isCompact_closedBall s0 2
  have hs0B : s0 ∈ Metric.closedBall s0 2 := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨c0, hc0B, hc0_min⟩ :=
    hB_comp.exists_isMinOn ⟨s0, hs0B⟩ hrad_lip.continuous.continuousOn
  have hrad_s0_le : rad s0 ≤ 1 :=
    closure_diam_le_one hdiam (xm s0) (hxm_mem s0) s0 hs0K
  have hrad_c0_le : rad c0 ≤ 1 :=
    le_trans (isMinOn_iff.mp hc0_min s0 hs0B) hrad_s0_le
  refine ⟨c0, rad c0, ⟨norm_nonneg _, fun x hx => hxm_max c0 x (subset_closure hx)⟩, ?_⟩
  intro c r henc
  have hcl_r : ∀ x ∈ closure S, ‖x - c‖ ≤ r := closure_enclosing_of_enclosing henc.2
  have hrad_c_le_r : rad c ≤ r := hcl_r (xm c) (hxm_mem c)
  by_cases hcB : c ∈ Metric.closedBall s0 2
  · exact le_trans (isMinOn_iff.mp hc0_min c hcB) hrad_c_le_r
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hcB
    have hs0c : ‖s0 - c‖ ≤ rad c := hxm_max c s0 hs0K
    rw [norm_sub_rev c s0] at hcB
    linarith

/-- **Directional No-Open-Halfspace Optimality for Minimal Circumballs in `ℝ⁴`**:
For every nonempty set `S ⊆ ℝ⁴` of diameter at most `1`, every minimal circumball `B̄(c₀, R)`,
and every direction `u ∈ ℝ⁴`, there exists a boundary witness `w ∈ closure S` with
`‖w - c₀‖ = R` and `0 ≤ ⟪w - c₀, u⟫`. -/
theorem minimal_circumball_exists_boundary_dot_nonneg {S : Set E4} (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1)
    {c0 : E4} {R : ℝ} (hmin : IsMinimalCircumball S c0 R) (u : E4) :
    ∃ w ∈ closure S, ‖w - c0‖ = R ∧ 0 ≤ inner ℝ (w - c0) u := by
  have hK_comp : IsCompact (closure S) := closure_isCompact_of_diam_le_one hne hdiam
  obtain ⟨s0, hs0S⟩ := hne
  have hKne : (closure S).Nonempty := ⟨s0, subset_closure hs0S⟩
  have hcl_enc : ∀ x ∈ closure S, ‖x - c0‖ ≤ R := closure_enclosing_of_enclosing hmin.1.2
  let f : E4 → ℝ := fun x => ‖x - c0‖
  have hf_cont : Continuous f := continuous_norm.comp (continuous_id.sub continuous_const)
  obtain ⟨x0, hx0K, hx0_max⟩ := hK_comp.exists_isMaxOn hKne hf_cont.continuousOn
  have hfx0_nn : 0 ≤ f x0 := norm_nonneg _
  have hfx0_enc : IsEnclosingBall S c0 (f x0) :=
    ⟨hfx0_nn, fun x hx => isMaxOn_iff.mp hx0_max x (subset_closure hx)⟩
  have hfx0_eq : f x0 = R := le_antisymm (hcl_enc x0 hx0K) (hmin.2 c0 (f x0) hfx0_enc)
  by_cases hR0 : R ≤ 0
  · have hR_eq : R = 0 := le_antisymm hR0 hmin.1.1
    have hx0_sub : x0 - c0 = 0 := norm_eq_zero.mp (hfx0_eq.trans hR_eq)
    exact ⟨x0, hx0K, hfx0_eq, by rw [hx0_sub, inner_zero_left]⟩
  · push Not at hR0
    by_cases hu0 : ‖u‖ ≤ 0
    · have hu_eq : u = 0 := norm_eq_zero.mp (le_antisymm hu0 (norm_nonneg u))
      exact ⟨x0, hx0K, hfx0_eq, by rw [hu_eq, inner_zero_right]⟩
    · push Not at hu0
      have hu2_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu0
      let g : E4 → ℝ := fun x => inner ℝ (x - c0) u
      have hg_cont : Continuous g := by
        have hc : ∀ l : Fin 4, Continuous (fun x : E4 => x l) := fun l =>
          PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) l
        have hgeq : g = fun x =>
            (x 0 - c0 0) * u 0 + (x 1 - c0 1) * u 1 +
            (x 2 - c0 2) * u 2 + (x 3 - c0 3) * u 3 := by
          ext x; dsimp [g]; rw [inner_eq_four]; simp
        rw [hgeq]; fun_prop
      let W : Set E4 := closure S ∩ {x : E4 | f x = R}
      have hW_comp : IsCompact W := hK_comp.inter_right (isClosed_eq hf_cont continuous_const)
      have hW_ne : W.Nonempty := ⟨x0, hx0K, hfx0_eq⟩
      by_contra hno
      push Not at hno
      obtain ⟨xm, hxmW, hxm_max⟩ := hW_comp.exists_isMaxOn hW_ne hg_cont.continuousOn
      have hg_neg : g xm < 0 := hno xm hxmW.1 hxmW.2
      let δ : ℝ := -g xm / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      have hW_lt : ∀ x ∈ W, g x < -δ := by
        intro x hxW
        have hle := isMaxOn_iff.mp hxm_max x hxW
        dsimp [δ]; linarith
      let K' : Set E4 := closure S ∩ {x : E4 | -δ ≤ g x}
      have hK'_comp : IsCompact K' := hK_comp.inter_right (isClosed_le continuous_const hg_cont)
      have hex_R1 : ∃ R1 : ℝ, 0 ≤ R1 ∧ R1 < R ∧ ∀ x ∈ K', f x ≤ R1 := by
        by_cases hK'ne : K'.Nonempty
        · obtain ⟨x1, hx1K', hx1_max⟩ := hK'_comp.exists_isMaxOn hK'ne hf_cont.continuousOn
          have hfx1_le : f x1 ≤ R := hcl_enc x1 hx1K'.1
          have hfx1_ne : f x1 ≠ R := by
            intro heq
            have hlt := hW_lt x1 ⟨hx1K'.1, heq⟩
            have hx1g : -δ ≤ g x1 := hx1K'.2
            linarith
          exact ⟨f x1, norm_nonneg _, lt_of_le_of_ne hfx1_le hfx1_ne,
            fun x hx => isMaxOn_iff.mp hx1_max x hx⟩
        · refine ⟨R / 2, by linarith, by linarith, fun x hx => (hK'ne ⟨x, hx⟩).elim⟩
      obtain ⟨R1, hR1_nn, hR1_lt, hR1_bd⟩ := hex_R1
      have hR1_sq_lt : R1 ^ 2 < R ^ 2 := by nlinarith
      let ε1 : ℝ := δ / ‖u‖ ^ 2
      let ε2 : ℝ := (R ^ 2 - R1 ^ 2) / (4 * R * ‖u‖ + 2 * ‖u‖ ^ 2)
      have hden2_pos : 0 < 4 * R * ‖u‖ + 2 * ‖u‖ ^ 2 := by positivity
      have hε1_pos : 0 < ε1 := div_pos hδ_pos hu2_pos
      have hε2_pos : 0 < ε2 := div_pos (by linarith) hden2_pos
      let ε : ℝ := min 1 (min ε1 ε2)
      have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min hε1_pos hε2_pos)
      have hε_le_one : ε ≤ 1 := min_le_left _ _
      have hε_le1 : ε ≤ ε1 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hε_le2 : ε ≤ ε2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hε_sq_le : ε ^ 2 * ‖u‖ ^ 2 ≤ ε * ‖u‖ ^ 2 := by
        have hmul : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hε_le_one (le_of_lt hε_pos)
        have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hu2_pos)
        linarith
      let c' : E4 := c0 - ε • u
      have hstrict : ∀ x ∈ closure S, ‖x - c'‖ ^ 2 < R ^ 2 := by
        intro x hxK
        have hexp : ‖x - c'‖ ^ 2 = (f x) ^ 2 + 2 * ε * g x + ε ^ 2 * ‖u‖ ^ 2 := by
          have hsub : x - c' = (x - c0) + ε • u := by dsimp [c']; abel
          rw [hsub, norm_add_smul_sq_eq_inner]
        rw [hexp]
        by_cases hxg : -δ ≤ g x
        · have hfx1 : f x ≤ R1 := hR1_bd x ⟨hxK, hxg⟩
          have hfx_sq : (f x) ^ 2 ≤ R1 ^ 2 := by nlinarith [norm_nonneg (x - c0)]
          have hgx_ub : g x ≤ R * ‖u‖ := by
            calc inner ℝ (x - c0) u ≤ ‖x - c0‖ * ‖u‖ := real_inner_le_norm _ _
              _ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right (hcl_enc x hxK) (norm_nonneg u)
          have hmul : ε * (4 * R * ‖u‖ + 2 * ‖u‖ ^ 2) ≤ R ^ 2 - R1 ^ 2 :=
            (le_div_iff₀ hden2_pos).mp hε_le2
          nlinarith [hfx_sq, hgx_ub, hmul, hε_sq_le, hε_pos, hu2_pos, hR0]
        · push Not at hxg
          have hfx_sq : (f x) ^ 2 ≤ R ^ 2 := by nlinarith [hcl_enc x hxK, norm_nonneg (x - c0)]
          have hmul1 : ε * ‖u‖ ^ 2 ≤ δ := (le_div_iff₀ hu2_pos).mp hε_le1
          have hε2_u : ε ^ 2 * ‖u‖ ^ 2 ≤ ε * δ := by
            have := mul_le_mul_of_nonneg_left hmul1 (le_of_lt hε_pos)
            nlinarith
          nlinarith [hfx_sq, hxg, hε2_u, hε_pos, hδ_pos]
      have hf'_cont : Continuous (fun x : E4 => ‖x - c'‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      obtain ⟨x2, hx2K, hx2_max⟩ := hK_comp.exists_isMaxOn hKne hf'_cont.continuousOn
      have hx2_lt : ‖x2 - c'‖ < R := by
        have hsq := hstrict x2 hx2K
        nlinarith [norm_nonneg (x2 - c'), hR0]
      have henc' : IsEnclosingBall S c' ‖x2 - c'‖ :=
        ⟨norm_nonneg _, fun x hx => isMaxOn_iff.mp hx2_max x (subset_closure hx)⟩
      linarith [hmin.2 c' ‖x2 - c'‖ henc']

lemma finrank_E4 : Module.finrank ℝ E4 = 4 := by
  simp [E4]

/-- Carathéodory representation with `5` vertices on `ℝ⁴`: the convex hull of any nonempty
compact set `W ⊆ ℝ⁴` is compact. -/
lemma isCompact_convexHull_E4 {W : Set E4} (hW_ne : W.Nonempty) (hW_comp : IsCompact W) :
    IsCompact (convexHull ℝ W) := by
  obtain ⟨w0, hw0⟩ := hW_ne
  let Δ : Set (Fin 5 → ℝ) :=
    {lam : Fin 5 → ℝ | (∀ i, 0 ≤ lam i) ∧ ∑ i : Fin 5, lam i = 1}
  let box5 : Set (Fin 5 → ℝ) := Set.pi Set.univ (fun _ : Fin 5 => Set.Icc (0 : ℝ) 1)
  have hbox_comp : IsCompact box5 := isCompact_univ_pi fun _ => isCompact_Icc
  have hΔ_sub : Δ ⊆ box5 := by
    intro lam hlam i _
    refine ⟨hlam.1 i, ?_⟩
    have hle : lam i ≤ ∑ j : Fin 5, lam j :=
      Finset.single_le_sum (fun j _ => hlam.1 j) (Finset.mem_univ i)
    linarith [hlam.2]
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {lam : Fin 5 → ℝ | ∀ i : Fin 5, 0 ≤ lam i} := by
      have heq : {lam : Fin 5 → ℝ | ∀ i : Fin 5, 0 ≤ lam i} =
          ⋂ i : Fin 5, {lam : Fin 5 → ℝ | 0 ≤ lam i} := by ext lam; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {lam : Fin 5 → ℝ | ∑ i : Fin 5, lam i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hΔ_comp : IsCompact Δ := hbox_comp.of_isClosed_subset hΔ_closed hΔ_sub
  let P5 : Set (Fin 5 → E4) := Set.pi Set.univ (fun _ : Fin 5 => W)
  have hP5_comp : IsCompact P5 := isCompact_univ_pi fun _ => hW_comp
  let Φ : (Fin 5 → ℝ) × (Fin 5 → E4) → E4 := fun lp => ∑ i : Fin 5, lp.1 i • lp.2 i
  have hΦ_cont : Continuous Φ := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have himg : Φ '' (Δ ×ˢ P5) = convexHull ℝ W := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨lam, pts⟩, hmem, rfl⟩
      rcases hmem with ⟨hlam, hpts⟩
      dsimp [Δ, P5] at hlam hpts
      dsimp [Φ]
      exact (convex_convexHull ℝ W).sum_mem (fun i _ => hlam.1 i) hlam.2
        (fun i _ => subset_convexHull ℝ W (hpts i trivial))
    · intro x hx
      obtain ⟨ι, hfin, z, wt, hz_sub, haff, hwt_pos, hwt_sum, hwt_eq⟩ :=
        eq_pos_convex_span_of_mem_convexHull (𝕜 := ℝ) hx
      let _ : Fintype ι := hfin
      have hcard : Fintype.card ι ≤ 5 := by
        have hc := haff.card_le_finrank_succ
        have hd : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 4 := by
          simpa [finrank_E4] using Submodule.finrank_le (vectorSpan ℝ (Set.range z))
        omega
      let e := Fintype.equivFin ι
      let lam : Fin 5 → ℝ := fun k =>
        if hk : k.val < Fintype.card ι then wt (e.symm ⟨k.val, hk⟩) else 0
      let pts : Fin 5 → E4 := fun k =>
        if hk : k.val < Fintype.card ι then z (e.symm ⟨k.val, hk⟩) else w0
      have hlam_nn : ∀ k, 0 ≤ lam k := by
        intro k; dsimp [lam]
        split_ifs with hk
        · exact le_of_lt (hwt_pos _)
        · exact le_refl 0
      have hpts_mem : pts ∈ P5 := by
        intro k _; dsimp [pts]
        split_ifs with hk
        · exact hz_sub ⟨_, rfl⟩
        · exact hw0
      have hpad : ∀ {M : Type} [AddCommMonoid M] {n : ℕ} (hn : n ≤ 5) (f : Fin n → M),
          (∑ k : Fin 5, if hk : k.val < n then f ⟨k.val, hk⟩ else 0) = ∑ j : Fin n, f j := by
        intro M _ n hn f
        interval_cases n <;>
          simp [Fin.sum_univ_five, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
      have hsum_lam : ∑ k : Fin 5, lam k = 1 := by
        have htr := hpad hcard (fun j => wt (e.symm j))
        dsimp [lam]
        rw [htr, Equiv.sum_comp e.symm wt, hwt_sum]
      have hsum_pts : ∑ k : Fin 5, lam k • pts k = x := by
        have hpt_eq : ∀ k : Fin 5, lam k • pts k =
            if hk : k.val < Fintype.card ι then
              wt (e.symm ⟨k.val, hk⟩) • z (e.symm ⟨k.val, hk⟩)
            else 0 := by
          intro k; dsimp [lam, pts]; split_ifs <;> simp
        simp_rw [hpt_eq]
        rw [hpad hcard (fun j => wt (e.symm j) • z (e.symm j)),
            Equiv.sum_comp e.symm (fun i => wt i • z i), hwt_eq]
      exact ⟨(lam, pts), ⟨⟨hlam_nn, hsum_lam⟩, hpts_mem⟩, hsum_pts⟩
  rw [← himg]
  exact (hΔ_comp.prod hP5_comp).image hΦ_cont

/-- For any minimal circumball `B̄(c₀, R)` of `S ⊆ ℝ⁴`, `c₀` belongs to the convex hull of the
boundary contact set `closure S ∩ {x | ‖x - c₀‖ = R}`. -/
theorem minimal_circumball_center_mem_convexHull {S : Set E4} (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1)
    {c0 : E4} {R : ℝ} (hmin : IsMinimalCircumball S c0 R) :
    c0 ∈ convexHull ℝ (closure S ∩ {x : E4 | ‖x - c0‖ = R}) := by
  let W : Set E4 := closure S ∩ {x : E4 | ‖x - c0‖ = R}
  have hK_comp : IsCompact (closure S) := closure_isCompact_of_diam_le_one hne hdiam
  have hf_cont : Continuous (fun x : E4 => ‖x - c0‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hW_comp : IsCompact W := hK_comp.inter_right (isClosed_eq hf_cont continuous_const)
  obtain ⟨w0, hw0K, hw0R, _⟩ := minimal_circumball_exists_boundary_dot_nonneg hne hdiam hmin 0
  have hW_ne : W.Nonempty := ⟨w0, hw0K, hw0R⟩
  let C : Set E4 := convexHull ℝ W
  have hC_comp : IsCompact C := isCompact_convexHull_E4 hW_ne hW_comp
  have hC_ne : C.Nonempty := ⟨w0, subset_convexHull ℝ W ⟨hw0K, hw0R⟩⟩
  have hC_conv : Convex ℝ C := convex_convexHull ℝ W
  have hsq_cont : Continuous (fun x : E4 => ‖x - c0‖ ^ 2) :=
    (hf_cont.pow 2)
  obtain ⟨q, hqC, hq_min⟩ := hC_comp.exists_isMinOn hC_ne hsq_cont.continuousOn
  by_cases hqc : q = c0
  · subst hqc; exact hqC
  · exfalso
    have hq_pos : 0 < ‖q - c0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hqc))
    obtain ⟨w, hwK, hwR, hw_dot⟩ :=
      minimal_circumball_exists_boundary_dot_nonneg hne hdiam hmin (c0 - q)
    have hwC : w ∈ C := subset_convexHull ℝ W ⟨hwK, hwR⟩
    have hinner_nn : 0 ≤ inner ℝ (q - c0) (w - q) := by
      by_contra hneg
      push Not at hneg
      let s : ℝ := -inner ℝ (q - c0) (w - q)
      have hs_pos : 0 < s := by dsimp [s]; linarith
      let den : ℝ := ‖w - q‖ ^ 2 + 1
      have hden_pos : 0 < den := by dsimp [den]; positivity
      let t : ℝ := min 1 (s / den)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hs_pos hden_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le_div : t ≤ s / den := min_le_right _ _
      have ht_mul : t * den ≤ s := (le_div_iff₀ hden_pos).mp ht_le_div
      have ht_b2 : t * ‖w - q‖ ^ 2 < s := by
        dsimp [den] at ht_mul
        nlinarith [ht_pos]
      let qt : E4 := (1 - t) • q + t • w
      have hqtC : qt ∈ C := hC_conv hqC hwC (by linarith) (le_of_lt ht_pos) (by ring)
      have hsub_eq : qt - c0 = (q - c0) + t • (w - q) := by
        dsimp [qt]; module
      have hnorm_qt : ‖qt - c0‖ ^ 2 < ‖q - c0‖ ^ 2 := by
        rw [hsub_eq, norm_add_smul_sq_eq_inner]
        have hs_def : inner ℝ (q - c0) (w - q) = -s := by dsimp [s]; ring
        rw [hs_def]
        nlinarith [ht_pos, ht_b2]
      linarith [isMinOn_iff.mp hq_min qt hqtC]
    have hexp_inner : inner ℝ (q - c0) (w - q) = -inner ℝ (w - c0) (c0 - q) - ‖q - c0‖ ^ 2 := by
      rw [inner_eq_four, inner_eq_four, norm_sq_eq_four]
      simp only [PiLp.sub_apply]
      ring
    linarith

/-- **Minimal-Circumball Contact-Simplex Stratification in `ℝ⁴`**:
Every nonempty set `S ⊆ ℝ⁴` of diameter at most `1` admits a minimal enclosing closed ball
`B̄(c₀, R)` supported by an affinely independent boundary contact simplex `p : Fin m → closure S`
of cardinality `1 ≤ m ≤ 5` with strictly positive barycentric weights `λ : Fin m → (0, 1]`
summing to `1` and `∑ᵢ λᵢ pᵢ = c₀`. -/
theorem exists_minimal_circumball_contacts_of_isMinimalCircumball {S : Set E4} (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1)
    {c0 : E4} {R : ℝ} (hmin : IsMinimalCircumball S c0 R) :
    ∃ (m : ℕ), 1 ≤ m ∧ m ≤ 5 ∧
      ∃ (p : Fin m → E4) (lam : Fin m → ℝ), IsContactSimplex S c0 R m p lam := by
  have hc_mem := minimal_circumball_center_mem_convexHull hne hdiam hmin
  obtain ⟨ι, hfin, z, wt, hz_sub, haff, hwt_pos, hwt_sum, hwt_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull (𝕜 := ℝ) hc_mem
  let _ : Fintype ι := hfin
  let m : ℕ := Fintype.card ι
  have hm_ge : 1 ≤ m := by
    by_contra hm0
    have hcard0 : Fintype.card ι = 0 := by omega
    have _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    simp at hwt_sum
  have hm_le : m ≤ 5 := by
    have hc := haff.card_le_finrank_succ
    have hd : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 4 := by
      simpa [finrank_E4] using Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    dsimp [m]; omega
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let p : Fin m → E4 := z ∘ e.symm
  let lam : Fin m → ℝ := wt ∘ e.symm
  have hcl_diam := closure_diam_le_one hdiam
  refine ⟨m, hm_ge, hm_le, p, lam, ?_⟩
  refine {
    mem_closure := fun i => (hz_sub ⟨e.symm i, rfl⟩).1
    norm_eq := fun i => (hz_sub ⟨e.symm i, rfl⟩).2
    pairwise_le := fun i j =>
      hcl_diam (p i) (hz_sub ⟨e.symm i, rfl⟩).1 (p j) (hz_sub ⟨e.symm j, rfl⟩).1
    affine_indep := haff.comp_embedding e.symm.toEmbedding
    lam_pos := fun i => hwt_pos (e.symm i)
    lam_sum := by dsimp [lam]; rw [Equiv.sum_comp e.symm wt, hwt_sum]
    barycenter_eq := by
      dsimp [lam, p]
      rw [Equiv.sum_comp e.symm (fun i => wt i • z i), hwt_eq]
  }

theorem exists_minimal_circumball_contacts {S : Set E4} (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1) :
    ∃ (c0 : E4) (R : ℝ) (m : ℕ),
      IsMinimalCircumball S c0 R ∧ 1 ≤ m ∧ m ≤ 5 ∧
      ∃ (p : Fin m → E4) (lam : Fin m → ℝ), IsContactSimplex S c0 R m p lam := by
  obtain ⟨c0, R, hmin⟩ := exists_minimal_circumball hne hdiam
  obtain ⟨m, hm1, hm5, p, lam, hcs⟩ :=
    exists_minimal_circumball_contacts_of_isMinimalCircumball hne hdiam hmin
  exact ⟨c0, R, m, hmin, hm1, hm5, p, lam, hcs⟩

/-! ## General `m`-Contact Jung–Gram Identity and Contact-Support Radius Ceilings -/

lemma sum_smul_sub_center_eq_zero {m : ℕ} {c0 : E4} {p : Fin m → E4} {lam : Fin m → ℝ}
    (hsum : ∑ i, lam i = 1) (hbary : ∑ i, lam i • p i = c0) :
    ∑ i, lam i • (p i - c0) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hbary, hsum, one_smul, sub_self]

lemma two_inner_sub_center_eq {c0 a b : E4} {R : ℝ}
    (ha : ‖a - c0‖ = R) (hb : ‖b - c0‖ = R) :
    2 * inner ℝ (a - c0) (b - c0) = 2 * R ^ 2 - ‖a - b‖ ^ 2 := by
  have hsub : a - b = (a - c0) - (b - c0) := by abel
  have hns := norm_sub_sq_eq_inner (a - c0) (b - c0)
  rw [← hsub, ha, hb] at hns
  linarith

/-- **General `m`-Contact Jung–Gram Identity**:
Whenever `p₀, ..., p_{m-1}` lie on the sphere `∂B(c₀, R)` (`m ≥ 1`) with affine weights
`∑ᵢ λᵢ = 1` and `∑ᵢ λᵢ pᵢ = c₀`,
`2 R² = (m - 1) / m - ∑ᵢ (λᵢ - 1 / m)² - ∑ᵢ ∑_{j ≠ i} λᵢ λⱼ (1 - ‖pᵢ - pⱼ‖²)`. -/
theorem jung_gram_identity {m : ℕ} (hm : 1 ≤ m) {c0 : E4} {R : ℝ}
    (p : Fin m → E4) (lam : Fin m → ℝ)
    (hnorm : ∀ i, ‖p i - c0‖ = R)
    (hsum : ∑ i, lam i = 1)
    (hbary : ∑ i, lam i • p i = c0) :
    2 * R ^ 2 = ((m : ℝ) - 1) / (m : ℝ) -
      ∑ i : Fin m, (lam i - 1 / (m : ℝ)) ^ 2 -
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, lam i * lam j * (1 - ‖p i - p j‖ ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hzero := sum_smul_sub_center_eq_zero hsum hbary
  have hquad : ∑ i : Fin m, ∑ j : Fin m,
      lam i * lam j * (2 * R ^ 2 - ‖p i - p j‖ ^ 2) = 0 := by
    have h0 : 2 * inner ℝ (∑ i : Fin m, lam i • (p i - c0))
        (∑ j : Fin m, lam j • (p j - c0)) = 0 := by
      rw [hzero, inner_zero_left, mul_zero]
    rw [sum_inner] at h0
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right] at h0
    rw [Finset.mul_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij := two_inner_sub_center_eq (hnorm i) (hnorm j)
    linarith [show lam i * (lam j * (2 * inner ℝ (p i - c0) (p j - c0))) =
      lam i * lam j * (2 * R ^ 2 - ‖p i - p j‖ ^ 2) by rw [hij]; ring]
  have hsplit_pair : ∑ i : Fin m, ∑ j : Fin m, lam i * lam j * ‖p i - p j‖ ^ 2 =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, lam i * lam j * ‖p i - p j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp
  have hsum_lam2 : ∑ i : Fin m, ∑ j : Fin m, lam i * lam j = 1 := by
    have h1 : (∑ i : Fin m, lam i) * (∑ j : Fin m, lam j) = 1 := by rw [hsum, mul_one]
    rw [Finset.sum_mul] at h1
    simpa [Finset.mul_sum] using h1
  have hsum_const : ∑ i : Fin m, ∑ j : Fin m, lam i * lam j * (2 * R ^ 2) = 2 * R ^ 2 := by
    simp_rw [← Finset.sum_mul]
    rw [hsum_lam2, one_mul]
  have hpair_eq : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, lam i * lam j * ‖p i - p j‖ ^ 2 =
      2 * R ^ 2 := by
    rw [← hsplit_pair]
    have hsub : (∑ i : Fin m, ∑ j : Fin m, lam i * lam j * (2 * R ^ 2)) -
        (∑ i : Fin m, ∑ j : Fin m, lam i * lam j * ‖p i - p j‖ ^ 2) =
        ∑ i : Fin m, ∑ j : Fin m, lam i * lam j * (2 * R ^ 2 - ‖p i - p j‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hsum_off : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, lam i * lam j =
      1 - ∑ i : Fin m, lam i ^ 2 := by
    have hfull : ∑ i : Fin m, (lam i ^ 2 + ∑ j ∈ Finset.univ.erase i, lam i * lam j) =
        ∑ i : Fin m, ∑ j : Fin m, lam i * lam j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j => lam i * lam j) (Finset.mem_univ i)]
      ring_nf
    rw [Finset.sum_add_distrib, hsum_lam2] at hfull
    linarith
  have hdef_split : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, lam i * lam j * (1 - ‖p i - p j‖ ^ 2) =
      (1 - ∑ i : Fin m, lam i ^ 2) - 2 * R ^ 2 := by
    have h1 : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, lam i * lam j * (1 - ‖p i - p j‖ ^ 2) =
        (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, lam i * lam j) -
        (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, lam i * lam j * ‖p i - p j‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hsum_off, hpair_eq]
  have hvar : ∑ i : Fin m, (lam i - 1 / (m : ℝ)) ^ 2 =
      (∑ i : Fin m, lam i ^ 2) - 1 / (m : ℝ) := by
    have hexp : ∑ i : Fin m, (lam i - 1 / (m : ℝ)) ^ 2 =
        (∑ i : Fin m, lam i ^ 2) - (2 / (m : ℝ)) * (∑ i : Fin m, lam i) +
        ∑ _i : Fin m, (1 / (m : ℝ)) ^ 2 := by
      have hpoint : ∀ i : Fin m, (lam i - 1 / (m : ℝ)) ^ 2 =
          lam i ^ 2 - ((2 / (m : ℝ)) * lam i) + (1 / (m : ℝ)) ^ 2 := fun _ => by ring
      simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hconst_m : ∑ _i : Fin m, (1 / (m : ℝ)) ^ 2 = 1 / (m : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    rw [hexp, hsum, mul_one, hconst_m]
    ring
  have hfrac : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) := by
    field_simp [hm_ne]
  linarith

/-- Any `m`-contact configuration (`m ≥ 1`) of pairwise distance at most `1` satisfies
`2 R² ≤ (m - 1) / m`. -/
theorem jung_rad_sq_le_of_contacts {m : ℕ} (hm : 1 ≤ m) {c0 : E4} {R : ℝ}
    (p : Fin m → E4) (lam : Fin m → ℝ)
    (hnorm : ∀ i, ‖p i - c0‖ = R)
    (hpair : ∀ i j, ‖p i - p j‖ ≤ 1)
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hsum : ∑ i, lam i = 1)
    (hbary : ∑ i, lam i • p i = c0) :
    2 * R ^ 2 ≤ ((m : ℝ) - 1) / (m : ℝ) := by
  rw [jung_gram_identity hm p lam hnorm hsum hbary]
  have h1 : 0 ≤ ∑ i : Fin m, (lam i - 1 / (m : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, lam i * lam j * (1 - ‖p i - p j‖ ^ 2) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hp : ‖p i - p j‖ ^ 2 ≤ 1 := by
      have := hpair i j; nlinarith [norm_nonneg (p i - p j)]
    exact mul_nonneg (mul_nonneg (hlam_nn i) (hlam_nn j)) (by linarith)
  linarith

/-- **Elimination of `≤ 3`-Contact Circumballs Above `R² = 1 / 3`**:
Whenever a contact simplex has radius `R² > 1 / 3`, its contact cardinality satisfies `m ≥ 4`. -/
theorem no_three_contact_of_rad_sq_gt_one_third {S : Set E4} {c0 : E4} {R : ℝ} {m : ℕ}
    (hm : 1 ≤ m) {p : Fin m → E4} {lam : Fin m → ℝ}
    (hcs : IsContactSimplex S c0 R m p lam) (hR : 1 / 3 < R ^ 2) :
    4 ≤ m := by
  by_contra hlt
  have hm3 : m ≤ 3 := by omega
  have hj := jung_rad_sq_le_of_contacts hm p lam hcs.norm_eq hcs.pairwise_le
    (fun i => le_of_lt (hcs.lam_pos i)) hcs.lam_sum hcs.barycenter_eq
  have hfrac : ((m : ℝ) - 1) / (m : ℝ) ≤ 2 / 3 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_le3 : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  linarith

/-- Every four-contact configuration satisfies `R² ≤ 3 / 8 = 0.375`. -/
theorem four_contact_rad_sq_le_three_eighths {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) :
    R ^ 2 ≤ 3 / 8 := by
  have hj := jung_rad_sq_le_of_contacts (by decide : 1 ≤ 4) p lam hcfg.norm_eq hcfg.pairwise_le
    hcfg.lam_nonneg hcfg.lam_sum hcfg.barycenter_eq
  norm_num at hj
  linarith

/-- **Four-Dimensional Jung Ceiling (`R² ≤ 2 / 5`)**:
Every minimal circumball of a nonempty set `S ⊆ ℝ⁴` of diameter at most `1` satisfies
`R² ≤ 2 / 5`. -/
theorem jung_four_dim_rad_sq_le_two_fifths {S : Set E4} (hne : S.Nonempty)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1)
    {c0 : E4} {R : ℝ} (hmin : IsMinimalCircumball S c0 R) :
    R ^ 2 ≤ 2 / 5 := by
  obtain ⟨m, hm1, hm5, p, lam, hcs⟩ :=
    exists_minimal_circumball_contacts_of_isMinimalCircumball hne hdiam hmin
  have hj := jung_rad_sq_le_of_contacts hm1 p lam hcs.norm_eq hcs.pairwise_le
    (fun i => le_of_lt (hcs.lam_pos i)) hcs.lam_sum hcs.barycenter_eq
  have hfrac : ((m : ℝ) - 1) / (m : ℝ) ≤ 4 / 5 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_le5 : (m : ℝ) ≤ 5 := by exact_mod_cast hm5
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 5)]
    linarith
  linarith

/-! ## Sharp Four-Contact Balance, Total-Deficit, Centroid-Shift, and Rigidity Theorems -/

/-- Pairwise squared-edge deficit `εᵢⱼ = 1 - ‖pᵢ - pⱼ‖²`. -/
def edgeDeficit (p : Fin 4 → E4) (i j : Fin 4) : ℝ :=
  1 - ‖p i - p j‖ ^ 2

/-- Total deficit across all six edges of a four-contact configuration. -/
def fourContactTotalDeficit (p : Fin 4 → E4) : ℝ :=
  edgeDeficit p 0 1 + edgeDeficit p 0 2 + edgeDeficit p 0 3 +
  edgeDeficit p 1 2 + edgeDeficit p 1 3 + edgeDeficit p 2 3

lemma edgeDeficit_symm (p : Fin 4 → E4) (i j : Fin 4) :
    edgeDeficit p i j = edgeDeficit p j i := by
  unfold edgeDeficit
  rw [norm_sub_rev]

lemma edgeDeficit_nonneg {S : Set E4} {c0 : E4} {R : ℝ} {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) (i j : Fin 4) :
    0 ≤ edgeDeficit p i j := by
  unfold edgeDeficit
  have h := hcfg.pairwise_le i j
  nlinarith [norm_nonneg (p i - p j)]

/-- **Four-Contact Balance Equation**:
For each contact `i ∈ Fin 4`, `λᵢ + ∑_{j ≠ i} λⱼ (1 - ‖pᵢ - pⱼ‖²) = 1 - 2 R²`. -/
theorem four_contact_balance_eq {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) (i : Fin 4) :
    lam i + ∑ j ∈ Finset.univ.erase i, lam j * edgeDeficit p i j = 1 - 2 * R ^ 2 := by
  have hzero := sum_smul_sub_center_eq_zero hcfg.lam_sum hcfg.barycenter_eq
  have h0 : 2 * inner ℝ (p i - c0) (∑ j : Fin 4, lam j • (p j - c0)) = 0 := by
    rw [hzero, inner_zero_right, mul_zero]
  rw [inner_sum, Finset.mul_sum] at h0
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h0
  have hdiag : 2 * inner ℝ (p i - c0) (lam i • (p i - c0)) = lam i * (2 * R ^ 2) := by
    rw [real_inner_smul_right, inner_self_eq_norm_sq, hcfg.norm_eq i]
    ring
  have hoff : ∑ j ∈ Finset.univ.erase i, 2 * inner ℝ (p i - c0) (lam j • (p j - c0)) =
      ∑ j ∈ Finset.univ.erase i, lam j * (2 * R ^ 2 - 1 + edgeDeficit p i j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]
    have hij := two_inner_sub_center_eq (hcfg.norm_eq i) (hcfg.norm_eq j)
    unfold edgeDeficit
    calc 2 * (lam j * inner ℝ (p i - c0) (p j - c0))
        = lam j * (2 * inner ℝ (p i - c0) (p j - c0)) := by ring
      _ = lam j * (2 * R ^ 2 - ‖p i - p j‖ ^ 2) := by rw [hij]
      _ = lam j * (2 * R ^ 2 - 1 + (1 - ‖p i - p j‖ ^ 2)) := by ring
  rw [hdiag, hoff] at h0
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, lam j = 1 - lam i := by
    have hs := hcfg.lam_sum
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hs
    linarith
  have hsplit : ∑ j ∈ Finset.univ.erase i, lam j * (2 * R ^ 2 - 1 + edgeDeficit p i j) =
      (2 * R ^ 2 - 1) * (∑ j ∈ Finset.univ.erase i, lam j) +
      ∑ j ∈ Finset.univ.erase i, lam j * edgeDeficit p i j := by
    have hp : ∀ j : Fin 4, lam j * (2 * R ^ 2 - 1 + edgeDeficit p i j) =
        (2 * R ^ 2 - 1) * lam j + lam j * edgeDeficit p i j := fun _ => by ring
    simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, hsum_erase] at h0
  linarith

/-- **Sharp Four-Contact Barycentric Weight Enclosure**:
For every `i ∈ Fin 4`, `6 R² - 2 ≤ λᵢ ≤ 1 - 2 R²`. -/
theorem four_contact_weight_bounds {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) (i : Fin 4) :
    6 * R ^ 2 - 2 ≤ lam i ∧ lam i ≤ 1 - 2 * R ^ 2 := by
  have hub : ∀ k : Fin 4, lam k ≤ 1 - 2 * R ^ 2 := by
    intro k
    have hb := four_contact_balance_eq hcfg k
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k, lam j * edgeDeficit p k j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hcfg.lam_nonneg j) (edgeDeficit_nonneg hcfg k j)
    linarith
  refine ⟨?_, hub i⟩
  have hs := hcfg.lam_sum
  rw [Fin.sum_univ_four] at hs
  have h0 := hub 0; have h1 := hub 1; have h2 := hub 2; have h3 := hub 3
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- Weighted sum of edge deficits across all six edges equals `3 - 8 R²`. -/
lemma four_contact_weighted_deficit_sum {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) :
    (lam 0 + lam 1) * edgeDeficit p 0 1 + (lam 0 + lam 2) * edgeDeficit p 0 2 +
    (lam 0 + lam 3) * edgeDeficit p 0 3 + (lam 1 + lam 2) * edgeDeficit p 1 2 +
    (lam 1 + lam 3) * edgeDeficit p 1 3 + (lam 2 + lam 3) * edgeDeficit p 2 3 =
      3 - 8 * R ^ 2 := by
  have b0 := four_contact_balance_eq hcfg 0
  have b1 := four_contact_balance_eq hcfg 1
  have b2 := four_contact_balance_eq hcfg 2
  have b3 := four_contact_balance_eq hcfg 3
  have expand_erase : ∀ (k : Fin 4) (f : Fin 4 → ℝ),
      ∑ j ∈ Finset.univ.erase k, f j = (∑ j : Fin 4, f j) - f k := by
    intro k f
    have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
    linarith
  rw [expand_erase, Fin.sum_univ_four] at b0 b1 b2 b3
  have hs := hcfg.lam_sum
  rw [Fin.sum_univ_four] at hs
  rw [edgeDeficit_symm p 1 0] at b1
  rw [edgeDeficit_symm p 2 0, edgeDeficit_symm p 2 1] at b2
  rw [edgeDeficit_symm p 3 0, edgeDeficit_symm p 3 1, edgeDeficit_symm p 3 2] at b3
  linarith

/-- **Division-Free Sharp Four-Contact Total-Deficit Bound**:
`(4 R² - 1) ∑_{0 ≤ i < j ≤ 3} (1 - ‖pᵢ - pⱼ‖²) ≤ 3 - 8 R²`. -/
theorem four_contact_total_deficit_mul_le {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) :
    (4 * R ^ 2 - 1) * fourContactTotalDeficit p ≤ 3 - 8 * R ^ 2 := by
  have hw := four_contact_weighted_deficit_sum hcfg
  have hs := hcfg.lam_sum; rw [Fin.sum_univ_four] at hs
  have u0 := (four_contact_weight_bounds hcfg 0).2
  have u1 := (four_contact_weight_bounds hcfg 1).2
  have u2 := (four_contact_weight_bounds hcfg 2).2
  have u3 := (four_contact_weight_bounds hcfg 3).2
  have e01 := edgeDeficit_nonneg hcfg 0 1
  have e02 := edgeDeficit_nonneg hcfg 0 2
  have e03 := edgeDeficit_nonneg hcfg 0 3
  have e12 := edgeDeficit_nonneg hcfg 1 2
  have e13 := edgeDeficit_nonneg hcfg 1 3
  have e23 := edgeDeficit_nonneg hcfg 2 3
  have m01 : (4 * R ^ 2 - 1) * edgeDeficit p 0 1 ≤ (lam 0 + lam 1) * edgeDeficit p 0 1 :=
    mul_le_mul_of_nonneg_right (by linarith) e01
  have m02 : (4 * R ^ 2 - 1) * edgeDeficit p 0 2 ≤ (lam 0 + lam 2) * edgeDeficit p 0 2 :=
    mul_le_mul_of_nonneg_right (by linarith) e02
  have m03 : (4 * R ^ 2 - 1) * edgeDeficit p 0 3 ≤ (lam 0 + lam 3) * edgeDeficit p 0 3 :=
    mul_le_mul_of_nonneg_right (by linarith) e03
  have m12 : (4 * R ^ 2 - 1) * edgeDeficit p 1 2 ≤ (lam 1 + lam 2) * edgeDeficit p 1 2 :=
    mul_le_mul_of_nonneg_right (by linarith) e12
  have m13 : (4 * R ^ 2 - 1) * edgeDeficit p 1 3 ≤ (lam 1 + lam 3) * edgeDeficit p 1 3 :=
    mul_le_mul_of_nonneg_right (by linarith) e13
  have m23 : (4 * R ^ 2 - 1) * edgeDeficit p 2 3 ≤ (lam 2 + lam 3) * edgeDeficit p 2 3 :=
    mul_le_mul_of_nonneg_right (by linarith) e23
  unfold fourContactTotalDeficit
  linarith

/-- **Sharp Four-Contact Total-Deficit Inequality**:
Whenever `1 / 4 < R²`, `∑_{0 ≤ i < j ≤ 3} (1 - ‖pᵢ - pⱼ‖²) ≤ (3 - 8 R²) / (4 R² - 1)`. -/
theorem four_contact_total_deficit_le {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) (hR : 1 / 4 < R ^ 2) :
    fourContactTotalDeficit p ≤ (3 - 8 * R ^ 2) / (4 * R ^ 2 - 1) := by
  rw [le_div_iff₀ (by linarith : 0 < 4 * R ^ 2 - 1)]
  linarith [four_contact_total_deficit_mul_le hcfg]

/-- Exact sum-of-vectors norm identity `‖∑_{i=0}^3 (pᵢ - c₀)‖² = 16 R² - 6 + E`. -/
theorem four_contact_sum_norm_sq_eq {c0 : E4} {R : ℝ} {p : Fin 4 → E4}
    (hnorm : ∀ i, ‖p i - c0‖ = R) :
    ‖∑ i : Fin 4, (p i - c0)‖ ^ 2 = 16 * R ^ 2 - 6 + fourContactTotalDeficit p := by
  have n0 : ‖p 0 - c0‖ ^ 2 = R ^ 2 := by rw [hnorm 0]
  have n1 : ‖p 1 - c0‖ ^ 2 = R ^ 2 := by rw [hnorm 1]
  have n2 : ‖p 2 - c0‖ ^ 2 = R ^ 2 := by rw [hnorm 2]
  have n3 : ‖p 3 - c0‖ ^ 2 = R ^ 2 := by rw [hnorm 3]
  have i01 := two_inner_sub_center_eq (hnorm 0) (hnorm 1)
  have i02 := two_inner_sub_center_eq (hnorm 0) (hnorm 2)
  have i03 := two_inner_sub_center_eq (hnorm 0) (hnorm 3)
  have i12 := two_inner_sub_center_eq (hnorm 1) (hnorm 2)
  have i13 := two_inner_sub_center_eq (hnorm 1) (hnorm 3)
  have i23 := two_inner_sub_center_eq (hnorm 2) (hnorm 3)
  rw [norm_sq_eq_four] at n0 n1 n2 n3 ⊢
  rw [inner_eq_four] at i01 i02 i03 i12 i13 i23
  unfold fourContactTotalDeficit edgeDeficit
  simp only [Fin.sum_univ_four, norm_sq_eq_four, PiLp.add_apply, PiLp.sub_apply] at n0 n1 n2 n3 i01 i02 i03 i12 i13 i23 ⊢
  linarith

/-- **Sharp Four-Contact Centroid-Shift Bound**:
Whenever `1 / 4 < R²`, `‖∑_{i=0}^3 (pᵢ - c₀)‖² ≤ (3 - 8 R²)² / (4 R² - 1)`. -/
theorem four_contact_centroid_norm_sq_le {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) (hR : 1 / 4 < R ^ 2) :
    ‖∑ i : Fin 4, (p i - c0)‖ ^ 2 ≤ (3 - 8 * R ^ 2) ^ 2 / (4 * R ^ 2 - 1) := by
  rw [le_div_iff₀ (by linarith : 0 < 4 * R ^ 2 - 1), four_contact_sum_norm_sq_eq hcfg.norm_eq]
  have hdef := four_contact_total_deficit_mul_le hcfg
  nlinarith

/-- **Unit Regular-Tetrahedron Rigidity at `R² = 3 / 8`**:
At `R² = 3 / 8`, every four-contact configuration has uniform barycentric weights `λᵢ = 1 / 4`,
unit pairwise edge lengths `‖pᵢ - pⱼ‖ = 1` (`i ≠ j`), and centered centroid `∑ᵢ (pᵢ - c₀) = 0`. -/
theorem four_contact_rigidity_three_eighths {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) (hR : R ^ 2 = 3 / 8) :
    (∀ i, lam i = 1 / 4) ∧
    (∀ i j, i ≠ j → ‖p i - p j‖ = 1) ∧
    ∑ i : Fin 4, (p i - c0) = 0 := by
  have hlam : ∀ i, lam i = 1 / 4 := by
    intro i
    have hb := four_contact_weight_bounds hcfg i
    rw [hR] at hb
    linarith
  have hE0 : fourContactTotalDeficit p = 0 := by
    have hle := four_contact_total_deficit_mul_le hcfg
    rw [hR] at hle
    have hnn : 0 ≤ fourContactTotalDeficit p := by
      unfold fourContactTotalDeficit
      linarith [edgeDeficit_nonneg hcfg 0 1, edgeDeficit_nonneg hcfg 0 2,
        edgeDeficit_nonneg hcfg 0 3, edgeDeficit_nonneg hcfg 1 2,
        edgeDeficit_nonneg hcfg 1 3, edgeDeficit_nonneg hcfg 2 3]
    linarith
  have hpair_eq : ∀ i j, i ≠ j → ‖p i - p j‖ = 1 := by
    have e01 := edgeDeficit_nonneg hcfg 0 1
    have e02 := edgeDeficit_nonneg hcfg 0 2
    have e03 := edgeDeficit_nonneg hcfg 0 3
    have e12 := edgeDeficit_nonneg hcfg 1 2
    have e13 := edgeDeficit_nonneg hcfg 1 3
    have e23 := edgeDeficit_nonneg hcfg 2 3
    unfold fourContactTotalDeficit at hE0
    have hsq_eq : ∀ i j, i ≠ j → ‖p i - p j‖ ^ 2 = 1 := by
      intro i j hij
      have hdef0 : edgeDeficit p i j = 0 := by
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
        · exact (hij rfl).elim
        · linarith
        · linarith
        · linarith
        · rw [edgeDeficit_symm]; linarith
        · exact (hij rfl).elim
        · linarith
        · linarith
        · rw [edgeDeficit_symm]; linarith
        · rw [edgeDeficit_symm]; linarith
        · exact (hij rfl).elim
        · linarith
        · rw [edgeDeficit_symm]; linarith
        · rw [edgeDeficit_symm]; linarith
        · rw [edgeDeficit_symm]; linarith
        · exact (hij rfl).elim
      unfold edgeDeficit at hdef0
      linarith
    intro i j hij
    have hsq := hsq_eq i j hij
    nlinarith [norm_nonneg (p i - p j)]
  have hsum0 : ∑ i : Fin 4, (p i - c0) = 0 := by
    have hns := four_contact_sum_norm_sq_eq hcfg.norm_eq
    rw [hR, hE0] at hns
    have hn0 : ‖∑ i : Fin 4, (p i - c0)‖ = 0 := by
      nlinarith [norm_nonneg (∑ i : Fin 4, (p i - c0))]
    exact norm_eq_zero.mp hn0
  exact ⟨hlam, hpair_eq, hsum0⟩

/-! ## Ordered Hadamard–Gram–Schmidt Frame and Orthonormal Isometry -/

lemma perm_fourContactConfig {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) (σ : Equiv.Perm (Fin 4)) :
    IsFourContactConfig S c0 R (p ∘ σ) (lam ∘ σ) where
  rad_nonneg := hcfg.rad_nonneg
  enclosing := hcfg.enclosing
  diam_le := hcfg.diam_le
  norm_eq := fun i => hcfg.norm_eq (σ i)
  pairwise_le := fun i j => hcfg.pairwise_le (σ i) (σ j)
  contact_dist_le := fun i => hcfg.contact_dist_le (σ i)
  lam_nonneg := fun i => hcfg.lam_nonneg (σ i)
  lam_sum := (Equiv.sum_comp σ lam).trans hcfg.lam_sum
  barycenter_eq := by simpa using Equiv.sum_comp σ (fun i => lam i • p i) |>.trans hcfg.barycenter_eq

lemma perm_totalDeficit_eq (p : Fin 4 → E4) (σ : Equiv.Perm (Fin 4)) :
    fourContactTotalDeficit (p ∘ σ) = fourContactTotalDeficit p := by
  have hsum : ∀ q : Fin 4 → E4,
      ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, edgeDeficit q i j =
        2 * fourContactTotalDeficit q := by
    intro q
    have expand_erase : ∀ (k : Fin 4) (f : Fin 4 → ℝ),
        ∑ j ∈ Finset.univ.erase k, f j = (∑ j : Fin 4, f j) - f k := by
      intro k f
      have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
      linarith
    simp only [Fin.sum_univ_four, expand_erase]
    rw [edgeDeficit_symm q 1 0, edgeDeficit_symm q 2 0, edgeDeficit_symm q 2 1,
        edgeDeficit_symm q 3 0, edgeDeficit_symm q 3 1, edgeDeficit_symm q 3 2]
    unfold fourContactTotalDeficit
    ring
  have hdouble : ∑ i : Fin 4, ∑ j : Fin 4, edgeDeficit (p ∘ σ) i j =
      ∑ i : Fin 4, ∑ j : Fin 4, edgeDeficit p i j := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j : Fin 4, edgeDeficit p i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp σ (fun j => edgeDeficit p (σ i) j)
  have hdiag : ∀ q : Fin 4 → E4, ∑ i : Fin 4, edgeDeficit q i i = 4 := by
    intro q; simp [edgeDeficit]
  have hoff : ∀ q : Fin 4 → E4,
      ∑ i : Fin 4, ∑ j : Fin 4, edgeDeficit q i j =
        (∑ i : Fin 4, edgeDeficit q i i) +
        ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, edgeDeficit q i j := by
    intro q
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.add_sum_erase Finset.univ (fun j => edgeDeficit q i j) (Finset.mem_univ i)).symm
  linarith [hsum (p ∘ σ), hsum p, hdouble, hdiag (p ∘ σ), hdiag p, hoff (p ∘ σ), hoff p]

/-- 4D triple cross product: signed `3 × 3` cofactors of three vectors in `ℝ⁴`. -/
def cross4 (a b c : E4) : E4 :=
  mk4
    (a 1 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 1 * c 3 - b 3 * c 1) + a 3 * (b 1 * c 2 - b 2 * c 1))
    (-(a 0 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 2 - b 2 * c 0)))
    (a 0 * (b 1 * c 3 - b 3 * c 1) - a 1 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 1 - b 1 * c 0))
    (-(a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)))

lemma cross4_orth_0 (a b c : E4) : inner ℝ a (cross4 a b c) = 0 := by
  rw [inner_eq_four]
  simp only [cross4, mk4_0, mk4_1, mk4_2, mk4_3]
  ring

lemma cross4_orth_1 (a b c : E4) : inner ℝ b (cross4 a b c) = 0 := by
  rw [inner_eq_four]
  simp only [cross4, mk4_0, mk4_1, mk4_2, mk4_3]
  ring

lemma cross4_orth_2 (a b c : E4) : inner ℝ c (cross4 a b c) = 0 := by
  rw [inner_eq_four]
  simp only [cross4, mk4_0, mk4_1, mk4_2, mk4_3]
  ring

lemma cross4_norm_sq_of_orthonormal {e0 e1 e2 : E4}
    (h0 : ‖e0‖ ^ 2 = 1) (h1 : ‖e1‖ ^ 2 = 1) (h2 : ‖e2‖ ^ 2 = 1)
    (h01 : inner ℝ e0 e1 = 0) (h02 : inner ℝ e0 e2 = 0) (h12 : inner ℝ e1 e2 = 0) :
    ‖cross4 e0 e1 e2‖ ^ 2 = 1 := by
  rw [norm_sq_eq_four] at h0 h1 h2 ⊢
  rw [inner_eq_four] at h01 h02 h12
  simp only [cross4, mk4_0, mk4_1, mk4_2, mk4_3]
  calc
    (e0 1 * (e1 2 * e2 3 - e1 3 * e2 2) - e0 2 * (e1 1 * e2 3 - e1 3 * e2 1) +
       e0 3 * (e1 1 * e2 2 - e1 2 * e2 1)) ^ 2 +
    (-(e0 0 * (e1 2 * e2 3 - e1 3 * e2 2) - e0 2 * (e1 0 * e2 3 - e1 3 * e2 0) +
       e0 3 * (e1 0 * e2 2 - e1 2 * e2 0))) ^ 2 +
    (e0 0 * (e1 1 * e2 3 - e1 3 * e2 1) - e0 1 * (e1 0 * e2 3 - e1 3 * e2 0) +
       e0 3 * (e1 0 * e2 1 - e1 1 * e2 0)) ^ 2 +
    (-(e0 0 * (e1 1 * e2 2 - e1 2 * e2 1) - e0 1 * (e1 0 * e2 2 - e1 2 * e2 0) +
       e0 2 * (e1 0 * e2 1 - e1 1 * e2 0))) ^ 2
      = (e0 0 ^ 2 + e0 1 ^ 2 + e0 2 ^ 2 + e0 3 ^ 2) *
          (e1 0 ^ 2 + e1 1 ^ 2 + e1 2 ^ 2 + e1 3 ^ 2) *
          (e2 0 ^ 2 + e2 1 ^ 2 + e2 2 ^ 2 + e2 3 ^ 2) +
        2 * (e0 0 * e1 0 + e0 1 * e1 1 + e0 2 * e1 2 + e0 3 * e1 3) *
            (e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 + e1 3 * e2 3) *
            (e0 0 * e2 0 + e0 1 * e2 1 + e0 2 * e2 2 + e0 3 * e2 3) -
        (e0 0 ^ 2 + e0 1 ^ 2 + e0 2 ^ 2 + e0 3 ^ 2) *
          (e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 + e1 3 * e2 3) ^ 2 -
        (e1 0 ^ 2 + e1 1 ^ 2 + e1 2 ^ 2 + e1 3 ^ 2) *
          (e0 0 * e2 0 + e0 1 * e2 1 + e0 2 * e2 2 + e0 3 * e2 3) ^ 2 -
        (e2 0 ^ 2 + e2 1 ^ 2 + e2 2 ^ 2 + e2 3 ^ 2) *
          (e0 0 * e1 0 + e0 1 * e1 1 + e0 2 * e1 2 + e0 3 * e1 3) ^ 2 := by ring
    _ = 1 := by rw [h0, h1, h2, h01, h02, h12]; ring

/-- Orthonormal coordinate projection `(⟪e₀, v⟫, ⟪e₁, v⟫, ⟪e₂, v⟫, ⟪e₃, v⟫)` preserves squared
Euclidean norms on `ℝ⁴`. -/
lemma orthonormal_parseval_four {e : Fin 4 → E4}
    (horth : ∀ i j : Fin 4, inner ℝ (e i) (e j) = if i = j then 1 else 0) (v : E4) :
    (inner ℝ (e 0) v) ^ 2 + (inner ℝ (e 1) v) ^ 2 +
    (inner ℝ (e 2) v) ^ 2 + (inner ℝ (e 3) v) ^ 2 = ‖v‖ ^ 2 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k => e i k
  have hMMT : M * M.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, M]
    have hij := horth i j
    rw [inner_eq_four] at hij
    rw [Fin.sum_univ_four]
    exact hij
  have hMTM : M.transpose * M = 1 := mul_eq_one_comm.mp hMMT
  have entry : ∀ k l : Fin 4, ∑ i : Fin 4, e i k * e i l = if k = l then 1 else 0 := by
    intro k l
    have h := congrFun (congrFun hMTM k) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, M] using h
  have e00 := entry 0 0; have e11 := entry 1 1; have e22 := entry 2 2; have e33 := entry 3 3
  have e01 := entry 0 1; have e02 := entry 0 2; have e03 := entry 0 3
  have e12 := entry 1 2; have e13 := entry 1 3; have e23 := entry 2 3
  rw [Fin.sum_univ_four] at e00 e11 e22 e33 e01 e02 e03 e12 e13 e23
  simp at e00 e11 e22 e33 e01 e02 e03 e12 e13 e23
  rw [inner_eq_four, inner_eq_four, inner_eq_four, inner_eq_four, norm_sq_eq_four]
  calc
    (e 0 0 * v 0 + e 0 1 * v 1 + e 0 2 * v 2 + e 0 3 * v 3) ^ 2 +
    (e 1 0 * v 0 + e 1 1 * v 1 + e 1 2 * v 2 + e 1 3 * v 3) ^ 2 +
    (e 2 0 * v 0 + e 2 1 * v 1 + e 2 2 * v 2 + e 2 3 * v 3) ^ 2 +
    (e 3 0 * v 0 + e 3 1 * v 1 + e 3 2 * v 2 + e 3 3 * v 3) ^ 2
      = (e 0 0 * e 0 0 + e 1 0 * e 1 0 + e 2 0 * e 2 0 + e 3 0 * e 3 0) * v 0 ^ 2 +
        (e 0 1 * e 0 1 + e 1 1 * e 1 1 + e 2 1 * e 2 1 + e 3 1 * e 3 1) * v 1 ^ 2 +
        (e 0 2 * e 0 2 + e 1 2 * e 1 2 + e 2 2 * e 2 2 + e 3 2 * e 3 2) * v 2 ^ 2 +
        (e 0 3 * e 0 3 + e 1 3 * e 1 3 + e 2 3 * e 2 3 + e 3 3 * e 3 3) * v 3 ^ 2 +
        2 * (e 0 0 * e 0 1 + e 1 0 * e 1 1 + e 2 0 * e 2 1 + e 3 0 * e 3 1) * (v 0 * v 1) +
        2 * (e 0 0 * e 0 2 + e 1 0 * e 1 2 + e 2 0 * e 2 2 + e 3 0 * e 3 2) * (v 0 * v 2) +
        2 * (e 0 0 * e 0 3 + e 1 0 * e 1 3 + e 2 0 * e 2 3 + e 3 0 * e 3 3) * (v 0 * v 3) +
        2 * (e 0 1 * e 0 2 + e 1 1 * e 1 2 + e 2 1 * e 2 2 + e 3 1 * e 3 2) * (v 1 * v 2) +
        2 * (e 0 1 * e 0 3 + e 1 1 * e 1 3 + e 2 1 * e 2 3 + e 3 1 * e 3 3) * (v 1 * v 3) +
        2 * (e 0 2 * e 0 3 + e 1 2 * e 1 3 + e 2 2 * e 2 3 + e 3 2 * e 3 3) * (v 2 * v 3) := by
          ring
    _ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
          rw [e00, e11, e22, e33, e01, e02, e03, e12, e13, e23]; ring

/-- Complete `S₄`-ordered Hadamard–Gram–Schmidt orthonormal frame data for a four-contact
configuration with `11 / 32 < R²`. -/
structure OrderedHadamardFrame (S : Set E4) (c0 : E4) (R : ℝ) where
  q : Fin 4 → E4
  mu : Fin 4 → ℝ
  coords : E4 → R4
  u0 : ℝ
  u1 : ℝ
  u2 : ℝ
  w0 : ℝ
  w1 : ℝ
  w2 : ℝ
  d01 : ℝ
  d12 : ℝ
  Edef : ℝ
  c00 : ℝ
  c10 : ℝ
  c11 : ℝ
  c20 : ℝ
  c21 : ℝ
  c22 : ℝ
  sx : ℝ
  sy : ℝ
  sz : ℝ
  config : IsFourContactConfig S c0 R q mu
  dist_sq_eq : ∀ x y : E4, distSqG (fun _ => 1) (coords x) (coords y) = ‖x - y‖ ^ 2
  norm_sq_eq : ∀ x : E4,
    (coords x 0) ^ 2 + (coords x 1) ^ 2 + (coords x 2) ^ 2 + (coords x 3) ^ 2 = ‖x - c0‖ ^ 2
  lower_halfspace : ∀ x ∈ S, -(1 / 2 : ℝ) ≤ coords x 3
  contact_z3_zero : ∀ i : Fin 4, coords (q i) 3 = 0
  contact_coords_0 :
    coords (q 0) 0 = (sx + c00 + c10 + c20) / 2 ∧
    coords (q 0) 1 = (sy + c11 + c21) / 2 ∧
    coords (q 0) 2 = (sz + c22) / 2
  contact_coords_1 :
    coords (q 1) 0 = (sx + c00 - c10 - c20) / 2 ∧
    coords (q 1) 1 = (sy - c11 - c21) / 2 ∧
    coords (q 1) 2 = (sz - c22) / 2
  contact_coords_2 :
    coords (q 2) 0 = (sx - c00 + c10 - c20) / 2 ∧
    coords (q 2) 1 = (sy + c11 - c21) / 2 ∧
    coords (q 2) 2 = (sz - c22) / 2
  contact_coords_3 :
    coords (q 3) 0 = (sx - c00 - c10 + c20) / 2 ∧
    coords (q 3) 1 = (sy - c11 + c21) / 2 ∧
    coords (q 3) 2 = (sz + c22) / 2
  u2_nonneg : 0 ≤ u2
  d01_nonneg : 0 ≤ d01
  d12_nonneg : 0 ≤ d12
  u1_eq : u1 = u2 + d12
  u0_eq : u0 = u1 + d01
  E_eq : Edef = u0 + u1 + u2
  E_cap : (4 * R ^ 2 - 1) * Edef ≤ 3 - 8 * R ^ 2
  E_raw_lb : 6 - 16 * R ^ 2 ≤ Edef
  w0_bounds : 0 ≤ w0 ∧ w0 ≤ u0
  w1_bounds : 0 ≤ w1 ∧ w1 ≤ u1
  w2_bounds : -u2 ≤ w2 ∧ w2 ≤ u2
  c00_pos : 0 < c00
  c11_pos : 0 < c11
  c22_pos : 0 < c22
  c00_sq : 12 * c00 ^ 2 = 6 + 4 * d01 + 2 * d12 - Edef
  c10_eq : 4 * c00 * c10 = w2
  c11_sq : 12 * c11 ^ 2 = (6 - 2 * d01 + 2 * d12 - Edef) - 12 * c10 ^ 2
  c20_eq : 4 * c00 * c20 = w1
  c21_eq : 4 * c11 * c21 = w0 - 4 * c10 * c20
  c22_sq : 12 * c22 ^ 2 = (6 - 2 * d01 - 4 * d12 - Edef) - 12 * c20 ^ 2 - 12 * c21 ^ 2
  sx_eq : 4 * c00 * sx = -w0
  sy_eq : 4 * c11 * sy = -w1 - 4 * c10 * sx
  sz_eq : 4 * c22 * sz = -w2 - 4 * c20 * sx - 4 * c21 * sy
  parseval_eq : 16 * R ^ 2 = (6 - Edef) + 4 * (sx ^ 2 + sy ^ 2 + sz ^ 2)

private def kleinPerm02 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 1 3

private def kleinPerm01 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private lemma edgeDeficit_comp (q : Fin 4 → E4) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    edgeDeficit (q ∘ σ) i j = edgeDeficit q (σ i) (σ j) := rfl

private lemma exists_s4_ordered_contacts {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (_hcfg : IsFourContactConfig S c0 R p lam) :
    ∃ σ : Equiv.Perm (Fin 4),
      let q := p ∘ σ
      let u0 := edgeDeficit q 2 3 + edgeDeficit q 0 1
      let u1 := edgeDeficit q 1 3 + edgeDeficit q 0 2
      let u2 := edgeDeficit q 1 2 + edgeDeficit q 0 3
      let w0 := edgeDeficit q 2 3 - edgeDeficit q 0 1
      let w1 := edgeDeficit q 1 3 - edgeDeficit q 0 2
      u2 ≤ u1 ∧ u1 ≤ u0 ∧ 0 ≤ w0 ∧ 0 ≤ w1 := by
  let u0_of (q : Fin 4 → E4) := edgeDeficit q 2 3 + edgeDeficit q 0 1
  let u1_of (q : Fin 4 → E4) := edgeDeficit q 1 3 + edgeDeficit q 0 2
  let u2_of (q : Fin 4 → E4) := edgeDeficit q 1 2 + edgeDeficit q 0 3
  let w0_of (q : Fin 4 → E4) := edgeDeficit q 2 3 - edgeDeficit q 0 1
  let w1_of (q : Fin 4 → E4) := edgeDeficit q 1 3 - edgeDeficit q 0 2
  -- Step 1: Sort `(u0, u1, u2)` using swaps on `{1, 2, 3}`
  have hsort : ∃ σ1 : Equiv.Perm (Fin 4),
      u2_of (p ∘ σ1) ≤ u1_of (p ∘ σ1) ∧ u1_of (p ∘ σ1) ≤ u0_of (p ∘ σ1) := by
    let sw12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let sw23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    have h12 : ∀ q : Fin 4 → E4,
        u0_of (q ∘ sw12) = u1_of q ∧ u1_of (q ∘ sw12) = u0_of q ∧ u2_of (q ∘ sw12) = u2_of q := by
      intro q
      dsimp only [u0_of, u1_of, u2_of, sw12]
      have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
      have s1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
      have s2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
      have s3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
      simp only [edgeDeficit_comp, s0, s1, s2, s3]
      rw [edgeDeficit_symm q 2 1]
      exact ⟨trivial, trivial, by ring⟩
    have h23 : ∀ q : Fin 4 → E4,
        u0_of (q ∘ sw23) = u0_of q ∧ u1_of (q ∘ sw23) = u2_of q ∧ u2_of (q ∘ sw23) = u1_of q := by
      intro q
      dsimp only [u0_of, u1_of, u2_of, sw23]
      have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
      have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
      have s2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
      have s3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
      simp only [edgeDeficit_comp, s0, s1, s2, s3]
      rw [edgeDeficit_symm q 3 2]
      exact ⟨by ring, trivial, trivial⟩
    let τa : Equiv.Perm (Fin 4) := if u0_of p < u1_of p then sw12 else 1
    have ha : u1_of (p ∘ τa) ≤ u0_of (p ∘ τa) := by
      dsimp [τa]; split_ifs with h
      · rw [(h12 p).1, (h12 p).2.1]; linarith
      · exact not_lt.mp h
    let qa := p ∘ τa
    let τb : Equiv.Perm (Fin 4) := if u1_of qa < u2_of qa then sw23 else 1
    have hb : u2_of (qa ∘ τb) ≤ u1_of (qa ∘ τb) ∧ u2_of (qa ∘ τb) ≤ u0_of (qa ∘ τb) := by
      dsimp [τb]; split_ifs with h
      · rw [(h23 qa).1, (h23 qa).2.1, (h23 qa).2.2]; exact ⟨by linarith, ha⟩
      · have hle := not_lt.mp h; exact ⟨hle, le_trans hle ha⟩
    let qb := qa ∘ τb
    let τc : Equiv.Perm (Fin 4) := if u0_of qb < u1_of qb then sw12 else 1
    have hc : u2_of (qb ∘ τc) ≤ u1_of (qb ∘ τc) ∧ u1_of (qb ∘ τc) ≤ u0_of (qb ∘ τc) := by
      dsimp [τc]; split_ifs with h
      · rw [(h12 qb).1, (h12 qb).2.1, (h12 qb).2.2]; exact ⟨hb.2, by linarith⟩
      · exact ⟨hb.1, not_lt.mp h⟩
    refine ⟨τa * τb * τc, ?_⟩
    have hcomp : p ∘ (τa * τb * τc) = qb ∘ τc := rfl
    rw [hcomp]; exact hc
  obtain ⟨σ1, hu21, hu10⟩ := hsort
  let q1 := p ∘ σ1
  -- Step 2: Fix signs of `w0` and `w1` using `V₄` without altering `(u0, u1, u2)`
  have hk02 : ∀ q : Fin 4 → E4,
      u0_of (q ∘ kleinPerm02) = u0_of q ∧ u1_of (q ∘ kleinPerm02) = u1_of q ∧
      u2_of (q ∘ kleinPerm02) = u2_of q ∧ w0_of (q ∘ kleinPerm02) = -w0_of q ∧
      w1_of (q ∘ kleinPerm02) = w1_of q := by
    intro q
    dsimp only [u0_of, u1_of, u2_of, w0_of, w1_of]
    have s0 : kleinPerm02 0 = 2 := by decide
    have s1 : kleinPerm02 1 = 3 := by decide
    have s2 : kleinPerm02 2 = 0 := by decide
    have s3 : kleinPerm02 3 = 1 := by decide
    simp only [edgeDeficit_comp, s0, s1, s2, s3]
    rw [edgeDeficit_symm q 3 1, edgeDeficit_symm q 2 0,
        edgeDeficit_symm q 3 0, edgeDeficit_symm q 2 1]
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  have hk01 : ∀ q : Fin 4 → E4,
      u0_of (q ∘ kleinPerm01) = u0_of q ∧ u1_of (q ∘ kleinPerm01) = u1_of q ∧
      u2_of (q ∘ kleinPerm01) = u2_of q ∧ w0_of (q ∘ kleinPerm01) = w0_of q ∧
      w1_of (q ∘ kleinPerm01) = -w1_of q := by
    intro q
    dsimp only [u0_of, u1_of, u2_of, w0_of, w1_of]
    have s0 : kleinPerm01 0 = 1 := by decide
    have s1 : kleinPerm01 1 = 0 := by decide
    have s2 : kleinPerm01 2 = 3 := by decide
    have s3 : kleinPerm01 3 = 2 := by decide
    simp only [edgeDeficit_comp, s0, s1, s2, s3]
    rw [edgeDeficit_symm q 3 2, edgeDeficit_symm q 1 0,
        edgeDeficit_symm q 0 2, edgeDeficit_symm q 0 3]
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  let κa : Equiv.Perm (Fin 4) := if w0_of q1 < 0 then kleinPerm02 else 1
  let q2 := q1 ∘ κa
  have hq2 : u2_of q2 ≤ u1_of q2 ∧ u1_of q2 ≤ u0_of q2 ∧ 0 ≤ w0_of q2 := by
    dsimp [q2, κa]; split_ifs with h
    · rw [(hk02 q1).1, (hk02 q1).2.1, (hk02 q1).2.2.1, (hk02 q1).2.2.2.1]
      exact ⟨hu21, hu10, by linarith⟩
    · exact ⟨hu21, hu10, not_lt.mp h⟩
  let κb : Equiv.Perm (Fin 4) := if w1_of q2 < 0 then kleinPerm01 else 1
  let q3 := q2 ∘ κb
  have hq3 : u2_of q3 ≤ u1_of q3 ∧ u1_of q3 ≤ u0_of q3 ∧ 0 ≤ w0_of q3 ∧ 0 ≤ w1_of q3 := by
    dsimp [q3, κb]; split_ifs with h
    · rw [(hk01 q2).1, (hk01 q2).2.1, (hk01 q2).2.2.1, (hk01 q2).2.2.2.1, (hk01 q2).2.2.2.2]
      exact ⟨hq2.1, hq2.2.1, hq2.2.2, by linarith⟩
    · exact ⟨hq2.1, hq2.2.1, hq2.2.2, not_lt.mp h⟩
  refine ⟨σ1 * κa * κb, ?_⟩
  have hcomp : p ∘ (σ1 * κa * κb) = q3 := rfl
  rw [hcomp]
  exact hq3

private def hadamardA0 (c0 : E4) (q : Fin 4 → E4) : E4 :=
  (1 / 2 : ℝ) • ((q 0 - c0) + (q 1 - c0) - (q 2 - c0) - (q 3 - c0))

private def hadamardA1 (c0 : E4) (q : Fin 4 → E4) : E4 :=
  (1 / 2 : ℝ) • ((q 0 - c0) - (q 1 - c0) + (q 2 - c0) - (q 3 - c0))

private def hadamardA2 (c0 : E4) (q : Fin 4 → E4) : E4 :=
  (1 / 2 : ℝ) • ((q 0 - c0) - (q 1 - c0) - (q 2 - c0) + (q 3 - c0))

private def hadamardAsum (c0 : E4) (q : Fin 4 → E4) : E4 :=
  (1 / 2 : ℝ) • ((q 0 - c0) + (q 1 - c0) + (q 2 - c0) + (q 3 - c0))

private lemma hadamard_gram_identities {c0 : E4} {R : ℝ} {q : Fin 4 → E4}
    (hnorm : ∀ i, ‖q i - c0‖ = R) :
    let u0 := edgeDeficit q 2 3 + edgeDeficit q 0 1
    let u1 := edgeDeficit q 1 3 + edgeDeficit q 0 2
    let u2 := edgeDeficit q 1 2 + edgeDeficit q 0 3
    let w0 := edgeDeficit q 2 3 - edgeDeficit q 0 1
    let w1 := edgeDeficit q 1 3 - edgeDeficit q 0 2
    let w2 := edgeDeficit q 1 2 - edgeDeficit q 0 3
    let d01 := u0 - u1
    let d12 := u1 - u2
    let Edef := u0 + u1 + u2
    12 * ‖hadamardA0 c0 q‖ ^ 2 = 6 + 4 * d01 + 2 * d12 - Edef ∧
    12 * ‖hadamardA1 c0 q‖ ^ 2 = 6 - 2 * d01 + 2 * d12 - Edef ∧
    12 * ‖hadamardA2 c0 q‖ ^ 2 = 6 - 2 * d01 - 4 * d12 - Edef ∧
    4 * ‖hadamardAsum c0 q‖ ^ 2 = 16 * R ^ 2 - 6 + Edef ∧
    4 * inner ℝ (hadamardA0 c0 q) (hadamardA1 c0 q) = w2 ∧
    4 * inner ℝ (hadamardA0 c0 q) (hadamardA2 c0 q) = w1 ∧
    4 * inner ℝ (hadamardA1 c0 q) (hadamardA2 c0 q) = w0 ∧
    4 * inner ℝ (hadamardAsum c0 q) (hadamardA0 c0 q) = -w0 ∧
    4 * inner ℝ (hadamardAsum c0 q) (hadamardA1 c0 q) = -w1 ∧
    4 * inner ℝ (hadamardAsum c0 q) (hadamardA2 c0 q) = -w2 := by
  let v : Fin 4 → E4 := fun i => q i - c0
  have nv0 : ‖v 0‖ ^ 2 = R ^ 2 := by dsimp [v]; rw [hnorm 0]
  have nv1 : ‖v 1‖ ^ 2 = R ^ 2 := by dsimp [v]; rw [hnorm 1]
  have nv2 : ‖v 2‖ ^ 2 = R ^ 2 := by dsimp [v]; rw [hnorm 2]
  have nv3 : ‖v 3‖ ^ 2 = R ^ 2 := by dsimp [v]; rw [hnorm 3]
  have iv01 : 2 * inner ℝ (v 0) (v 1) = 2 * R ^ 2 - 1 + edgeDeficit q 0 1 := by
    have h := two_inner_sub_center_eq (hnorm 0) (hnorm 1); dsimp [v]; unfold edgeDeficit; linarith only [h]
  have iv02 : 2 * inner ℝ (v 0) (v 2) = 2 * R ^ 2 - 1 + edgeDeficit q 0 2 := by
    have h := two_inner_sub_center_eq (hnorm 0) (hnorm 2); dsimp [v]; unfold edgeDeficit; linarith only [h]
  have iv03 : 2 * inner ℝ (v 0) (v 3) = 2 * R ^ 2 - 1 + edgeDeficit q 0 3 := by
    have h := two_inner_sub_center_eq (hnorm 0) (hnorm 3); dsimp [v]; unfold edgeDeficit; linarith only [h]
  have iv12 : 2 * inner ℝ (v 1) (v 2) = 2 * R ^ 2 - 1 + edgeDeficit q 1 2 := by
    have h := two_inner_sub_center_eq (hnorm 1) (hnorm 2); dsimp [v]; unfold edgeDeficit; linarith only [h]
  have iv13 : 2 * inner ℝ (v 1) (v 3) = 2 * R ^ 2 - 1 + edgeDeficit q 1 3 := by
    have h := two_inner_sub_center_eq (hnorm 1) (hnorm 3); dsimp [v]; unfold edgeDeficit; linarith only [h]
  have iv23 : 2 * inner ℝ (v 2) (v 3) = 2 * R ^ 2 - 1 + edgeDeficit q 2 3 := by
    have h := two_inner_sub_center_eq (hnorm 2) (hnorm 3); dsimp [v]; unfold edgeDeficit; linarith only [h]
  have ha0 : hadamardA0 c0 q = (1 / 2 : ℝ) • (v 0 + v 1 - v 2 - v 3) := rfl
  have ha1 : hadamardA1 c0 q = (1 / 2 : ℝ) • (v 0 - v 1 + v 2 - v 3) := rfl
  have ha2 : hadamardA2 c0 q = (1 / 2 : ℝ) • (v 0 - v 1 - v 2 + v 3) := rfl
  have has : hadamardAsum c0 q = (1 / 2 : ℝ) • (v 0 + v 1 + v 2 + v 3) := rfl
  rw [norm_sq_eq_four] at nv0 nv1 nv2 nv3
  rw [inner_eq_four] at iv01 iv02 iv03 iv12 iv13 iv23
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha0, norm_sq_eq_four]; dsimp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring_nf at nv0 nv1 nv2 nv3 iv01 iv02 iv03 iv12 iv13 iv23 ⊢
    linarith only [nv0, nv1, nv2, nv3, iv01, iv02, iv03, iv12, iv13, iv23]
  · rw [ha1, norm_sq_eq_four]; dsimp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring_nf at nv0 nv1 nv2 nv3 iv01 iv02 iv03 iv12 iv13 iv23 ⊢
    linarith only [nv0, nv1, nv2, nv3, iv01, iv02, iv03, iv12, iv13, iv23]
  · rw [ha2, norm_sq_eq_four]; dsimp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring_nf at nv0 nv1 nv2 nv3 iv01 iv02 iv03 iv12 iv13 iv23 ⊢
    linarith only [nv0, nv1, nv2, nv3, iv01, iv02, iv03, iv12, iv13, iv23]
  · rw [has, norm_sq_eq_four]; dsimp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring_nf at nv0 nv1 nv2 nv3 iv01 iv02 iv03 iv12 iv13 iv23 ⊢
    linarith only [nv0, nv1, nv2, nv3, iv01, iv02, iv03, iv12, iv13, iv23]
  · rw [ha0, ha1, inner_eq_four]; dsimp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring_nf at nv0 nv1 nv2 nv3 iv01 iv02 iv03 iv12 iv13 iv23 ⊢
    linarith only [nv0, nv1, nv2, nv3, iv01, iv02, iv03, iv12, iv13, iv23]
  · rw [ha0, ha2, inner_eq_four]; dsimp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring_nf at nv0 nv1 nv2 nv3 iv01 iv02 iv03 iv12 iv13 iv23 ⊢
    linarith only [nv0, nv1, nv2, nv3, iv01, iv02, iv03, iv12, iv13, iv23]
  · rw [ha1, ha2, inner_eq_four]; dsimp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring_nf at nv0 nv1 nv2 nv3 iv01 iv02 iv03 iv12 iv13 iv23 ⊢
    linarith only [nv0, nv1, nv2, nv3, iv01, iv02, iv03, iv12, iv13, iv23]
  · rw [has, ha0, inner_eq_four]; dsimp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring_nf at nv0 nv1 nv2 nv3 iv01 iv02 iv03 iv12 iv13 iv23 ⊢
    linarith only [nv0, nv1, nv2, nv3, iv01, iv02, iv03, iv12, iv13, iv23]
  · rw [has, ha1, inner_eq_four]; dsimp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring_nf at nv0 nv1 nv2 nv3 iv01 iv02 iv03 iv12 iv13 iv23 ⊢
    linarith only [nv0, nv1, nv2, nv3, iv01, iv02, iv03, iv12, iv13, iv23]
  · rw [has, ha2, inner_eq_four]; dsimp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring_nf at nv0 nv1 nv2 nv3 iv01 iv02 iv03 iv12 iv13 iv23 ⊢
    linarith only [nv0, nv1, nv2, nv3, iv01, iv02, iv03, iv12, iv13, iv23]

private lemma cholesky_hadamard_basis
    {a0 a1 a2 asum : E4}
    {u2 w0 w1 w2 d01 d12 Edef : ℝ}
    (hu2_nn : 0 ≤ u2) (hd01_nn : 0 ≤ d01) (hd12_nn : 0 ≤ d12)
    (hE_split : Edef = 3 * u2 + d01 + 2 * d12)
    (hE_lt : Edef < 2 / 3)
    (hw0_nn : 0 ≤ w0) (hw0_ub : w0 ≤ u2 + d12 + d01)
    (hw1_nn : 0 ≤ w1) (hw1_ub : w1 ≤ u2 + d12)
    (hw2_lb : -u2 ≤ w2) (hw2_ub : w2 ≤ u2)
    (ha0_sq : 12 * ‖a0‖ ^ 2 = 6 + 4 * d01 + 2 * d12 - Edef)
    (ha1_sq : 12 * ‖a1‖ ^ 2 = 6 - 2 * d01 + 2 * d12 - Edef)
    (ha2_sq : 12 * ‖a2‖ ^ 2 = 6 - 2 * d01 - 4 * d12 - Edef)
    (ha01 : 4 * inner ℝ a0 a1 = w2)
    (ha02 : 4 * inner ℝ a0 a2 = w1)
    (ha12 : 4 * inner ℝ a1 a2 = w0)
    (has0 : 4 * inner ℝ asum a0 = -w0)
    (has1 : 4 * inner ℝ asum a1 = -w1)
    (has2 : 4 * inner ℝ asum a2 = -w2) :
    ∃ (e0 e1 e2 : E4) (c00 c10 c11 c20 c21 c22 sx sy sz : ℝ),
      ‖e0‖ ^ 2 = 1 ∧ ‖e1‖ ^ 2 = 1 ∧ ‖e2‖ ^ 2 = 1 ∧
      inner ℝ e0 e1 = 0 ∧ inner ℝ e0 e2 = 0 ∧ inner ℝ e1 e2 = 0 ∧
      a0 = c00 • e0 ∧ a1 = c10 • e0 + c11 • e1 ∧ a2 = c20 • e0 + c21 • e1 + c22 • e2 ∧
      sx = inner ℝ e0 asum ∧ sy = inner ℝ e1 asum ∧ sz = inner ℝ e2 asum ∧
      0 < c00 ∧ 0 < c11 ∧ 0 < c22 ∧
      12 * c00 ^ 2 = 6 + 4 * d01 + 2 * d12 - Edef ∧
      4 * c00 * c10 = w2 ∧
      12 * c11 ^ 2 = (6 - 2 * d01 + 2 * d12 - Edef) - 12 * c10 ^ 2 ∧
      4 * c00 * c20 = w1 ∧
      4 * c11 * c21 = w0 - 4 * c10 * c20 ∧
      12 * c22 ^ 2 = (6 - 2 * d01 - 4 * d12 - Edef) - 12 * c20 ^ 2 - 12 * c21 ^ 2 ∧
      4 * c00 * sx = -w0 ∧
      4 * c11 * sy = -w1 - 4 * c10 * sx ∧
      4 * c22 * sz = -w2 - 4 * c20 * sx - 4 * c21 * sy := by
  have hc00_sq_pos : 4 / 9 < ‖a0‖ ^ 2 := by
    linarith only [ha0_sq, hE_lt, hu2_nn, hd01_nn, hd12_nn, hE_split]
  have hc00_pos : 0 < ‖a0‖ := by
    have hnn := norm_nonneg a0
    nlinarith only [hnn, hc00_sq_pos]
  have hc00_ne : ‖a0‖ ≠ 0 := ne_of_gt hc00_pos
  obtain ⟨e0, he0_def⟩ : ∃ v : E4, v = (1 / ‖a0‖) • a0 := ⟨_, rfl⟩
  have he0_norm : ‖e0‖ ^ 2 = 1 := by
    rw [he0_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hc00_ne]
  obtain ⟨c10, hc10_def⟩ : ∃ x : ℝ, x = inner ℝ e0 a1 := ⟨_, rfl⟩
  have hc10_eq : 4 * ‖a0‖ * c10 = w2 := by
    rw [hc10_def, he0_def, real_inner_smul_left]; field_simp [hc00_ne]; linarith only [ha01]
  have hc10_sq_lt : c10 ^ 2 < 1 / 16 := by
    have hw2_lt : |w2| < 2 / 3 :=
      abs_lt.mpr ⟨by linarith only [hw2_lb, hu2_nn, hd01_nn, hd12_nn, hE_split, hE_lt],
                  by linarith only [hw2_ub, hu2_nn, hd01_nn, hd12_nn, hE_split, hE_lt]⟩
    have hw2_sq : w2 ^ 2 < 4 / 9 := by
      have h1 := sq_abs w2; have h2 := abs_nonneg w2
      nlinarith only [h1, h2, hw2_lt]
    have h16 : 16 * (‖a0‖ ^ 2 * c10 ^ 2) = w2 ^ 2 := by
      have hsq : (4 * ‖a0‖ * c10) ^ 2 = w2 ^ 2 := by rw [hc10_eq]
      linarith only [hsq]
    have hlb : (4 / 9) * c10 ^ 2 ≤ ‖a0‖ ^ 2 * c10 ^ 2 :=
      mul_le_mul_of_nonneg_right (le_of_lt hc00_sq_pos) (sq_nonneg c10)
    linarith only [hlb, h16, hw2_sq]
  obtain ⟨b1, hb1_def⟩ : ∃ v : E4, v = a1 - c10 • e0 := ⟨_, rfl⟩
  have hb1_orth0 : inner ℝ e0 b1 = 0 := by
    rw [hb1_def, inner_sub_right, real_inner_smul_right, inner_self_eq_norm_sq, he0_norm, ← hc10_def]
    ring
  have hb1_norm_sq : ‖b1‖ ^ 2 = ‖a1‖ ^ 2 - c10 ^ 2 := by
    have h := norm_sub_sq_eq_inner a1 (c10 • e0)
    have hcomm : inner ℝ a1 e0 = c10 := by rw [hc10_def]; exact real_inner_comm e0 a1
    rw [← hb1_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he0_norm, mul_one,
        real_inner_smul_right, hcomm] at h
    linarith only [h]
  have hc11_sq : 12 * ‖b1‖ ^ 2 = (6 - 2 * d01 + 2 * d12 - Edef) - 12 * c10 ^ 2 := by
    linarith only [hb1_norm_sq, ha1_sq]
  have hc11_sq_pos : 1 / 4 < ‖b1‖ ^ 2 := by
    linarith only [hc11_sq, hE_lt, hc10_sq_lt, hu2_nn, hd01_nn, hd12_nn, hE_split]
  have hc11_pos : 0 < ‖b1‖ := by
    have hnn := norm_nonneg b1
    nlinarith only [hnn, hc11_sq_pos]
  have hc11_ne : ‖b1‖ ≠ 0 := ne_of_gt hc11_pos
  obtain ⟨e1, he1_def⟩ : ∃ v : E4, v = (1 / ‖b1‖) • b1 := ⟨_, rfl⟩
  have he1_norm : ‖e1‖ ^ 2 = 1 := by
    rw [he1_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hc11_ne]
  have he01_orth : inner ℝ e0 e1 = 0 := by
    rw [he1_def, real_inner_smul_right, hb1_orth0, mul_zero]
  have he10_orth : inner ℝ e1 e0 = 0 := by rw [real_inner_comm]; exact he01_orth
  obtain ⟨c20, hc20_def⟩ : ∃ x : ℝ, x = inner ℝ e0 a2 := ⟨_, rfl⟩
  have hc20_eq : 4 * ‖a0‖ * c20 = w1 := by
    rw [hc20_def, he0_def, real_inner_smul_left]; field_simp [hc00_ne]; linarith only [ha02]
  have hc20_sq_lt : c20 ^ 2 < 1 / 16 := by
    have hw1_lt : w1 < 2 / 3 := by
      linarith only [hw1_ub, hu2_nn, hd01_nn, hd12_nn, hE_split, hE_lt]
    have hw1_sq : w1 ^ 2 < 4 / 9 := by nlinarith only [hw1_nn, hw1_lt]
    have h16 : 16 * (‖a0‖ ^ 2 * c20 ^ 2) = w1 ^ 2 := by
      have hsq : (4 * ‖a0‖ * c20) ^ 2 = w1 ^ 2 := by rw [hc20_eq]
      linarith only [hsq]
    have hlb : (4 / 9) * c20 ^ 2 ≤ ‖a0‖ ^ 2 * c20 ^ 2 :=
      mul_le_mul_of_nonneg_right (le_of_lt hc00_sq_pos) (sq_nonneg c20)
    linarith only [hlb, h16, hw1_sq]
  obtain ⟨c21, hc21_def⟩ : ∃ x : ℝ, x = inner ℝ e1 a2 := ⟨_, rfl⟩
  have hc21_eq : 4 * ‖b1‖ * c21 = w0 - 4 * c10 * c20 := by
    have hb1_a2 : inner ℝ b1 a2 = inner ℝ a1 a2 - c10 * c20 := by
      rw [hb1_def, inner_sub_left, real_inner_smul_left, ← hc20_def]
    rw [hc21_def, he1_def, real_inner_smul_left, hb1_a2]
    field_simp [hc11_ne]; linarith only [ha12]
  have hc21_sq_lt : c21 ^ 2 < 1 / 4 := by
    have hw0_lt : w0 < 2 / 3 := by
      linarith only [hw0_ub, hu2_nn, hd01_nn, hd12_nn, hE_split, hE_lt]
    have hc10_abs : |c10| < 1 / 4 := by
      have hsq : |c10| ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [sq_abs]; norm_num; exact hc10_sq_lt
      have hnn := abs_nonneg c10
      nlinarith only [hsq, hnn]
    have hc20_abs : |c20| < 1 / 4 := by
      have hsq : |c20| ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [sq_abs]; norm_num; exact hc20_sq_lt
      have hnn := abs_nonneg c20
      nlinarith only [hsq, hnn]
    have hprod_abs : |c10 * c20| < 1 / 16 := by
      rw [abs_mul]
      have h1 := abs_nonneg c10; have h2 := abs_nonneg c20
      nlinarith only [h1, h2, hc10_abs, hc20_abs]
    have hprod_bd := abs_lt.mp hprod_abs
    have hrhs_abs : |w0 - 4 * c10 * c20| < 11 / 12 :=
      abs_lt.mpr ⟨by linarith only [hw0_nn, hprod_bd.2], by linarith only [hw0_lt, hprod_bd.1]⟩
    have hrhs_sq : (w0 - 4 * c10 * c20) ^ 2 < 121 / 144 := by
      have h1 := sq_abs (w0 - 4 * c10 * c20); have h2 := abs_nonneg (w0 - 4 * c10 * c20)
      nlinarith only [h1, h2, hrhs_abs]
    have h16 : 16 * (‖b1‖ ^ 2 * c21 ^ 2) = (w0 - 4 * c10 * c20) ^ 2 := by
      have hsq : (4 * ‖b1‖ * c21) ^ 2 = (w0 - 4 * c10 * c20) ^ 2 := by rw [hc21_eq]
      linarith only [hsq]
    have hlb : (1 / 4) * c21 ^ 2 ≤ ‖b1‖ ^ 2 * c21 ^ 2 :=
      mul_le_mul_of_nonneg_right (le_of_lt hc11_sq_pos) (sq_nonneg c21)
    linarith only [hlb, h16, hrhs_sq]
  obtain ⟨b2, hb2_def⟩ : ∃ v : E4, v = a2 - (c20 • e0 + c21 • e1) := ⟨_, rfl⟩
  have hb2_orth0 : inner ℝ e0 b2 = 0 := by
    rw [hb2_def, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_self_eq_norm_sq, he0_norm, he01_orth, ← hc20_def]
    ring
  have hb2_orth1 : inner ℝ e1 b2 = 0 := by
    rw [hb2_def, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      he10_orth, inner_self_eq_norm_sq, he1_norm, ← hc21_def]
    ring
  have hproj2_norm_sq : ‖c20 • e0 + c21 • e1‖ ^ 2 = c20 ^ 2 + c21 ^ 2 := by
    have h := norm_add_smul_sq_eq_inner (c20 • e0) e1 c21
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he0_norm, mul_one,
        he1_norm, mul_one, real_inner_smul_left, he01_orth, mul_zero, mul_zero, add_zero] at h
    exact h
  have hb2_norm_sq : ‖b2‖ ^ 2 = ‖a2‖ ^ 2 - c20 ^ 2 - c21 ^ 2 := by
    have h := norm_sub_sq_eq_inner a2 (c20 • e0 + c21 • e1)
    have hc0 : inner ℝ a2 e0 = c20 := by rw [hc20_def]; exact real_inner_comm e0 a2
    have hc1 : inner ℝ a2 e1 = c21 := by rw [hc21_def]; exact real_inner_comm e1 a2
    rw [← hb2_def, hproj2_norm_sq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hc0, hc1] at h
    linarith only [h]
  have hc22_sq : 12 * ‖b2‖ ^ 2 = (6 - 2 * d01 - 4 * d12 - Edef) - 12 * c20 ^ 2 - 12 * c21 ^ 2 := by
    linarith only [hb2_norm_sq, ha2_sq]
  have hc22_sq_pos : 0 < ‖b2‖ ^ 2 := by
    linarith only [hc22_sq, hE_lt, hc20_sq_lt, hc21_sq_lt, hu2_nn, hd01_nn, hd12_nn, hE_split]
  have hc22_pos : 0 < ‖b2‖ := by
    have hnn := norm_nonneg b2
    nlinarith only [hnn, hc22_sq_pos]
  have hc22_ne : ‖b2‖ ≠ 0 := ne_of_gt hc22_pos
  obtain ⟨e2, he2_def⟩ : ∃ v : E4, v = (1 / ‖b2‖) • b2 := ⟨_, rfl⟩
  have he2_norm : ‖e2‖ ^ 2 = 1 := by
    rw [he2_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hc22_ne]
  have he02_orth : inner ℝ e0 e2 = 0 := by
    rw [he2_def, real_inner_smul_right, hb2_orth0, mul_zero]
  have he12_orth : inner ℝ e1 e2 = 0 := by
    rw [he2_def, real_inner_smul_right, hb2_orth1, mul_zero]
  have ha0_rec : a0 = ‖a0‖ • e0 := by
    rw [he0_def, smul_smul]; field_simp [hc00_ne]; simp
  have ha1_rec : a1 = c10 • e0 + ‖b1‖ • e1 := by
    rw [he1_def, smul_smul]; field_simp [hc11_ne]; simp [hb1_def]
  have ha2_rec : a2 = c20 • e0 + c21 • e1 + ‖b2‖ • e2 := by
    rw [he2_def, smul_smul]; field_simp [hc22_ne]; rw [one_smul, hb2_def]; abel
  obtain ⟨sx, hsx_def⟩ : ∃ x : ℝ, x = inner ℝ e0 asum := ⟨_, rfl⟩
  obtain ⟨sy, hsy_def⟩ : ∃ x : ℝ, x = inner ℝ e1 asum := ⟨_, rfl⟩
  obtain ⟨sz, hsz_def⟩ : ∃ x : ℝ, x = inner ℝ e2 asum := ⟨_, rfl⟩
  have hsx_eq : 4 * ‖a0‖ * sx = -w0 := by
    have hc : inner ℝ a0 asum = inner ℝ asum a0 := real_inner_comm asum a0
    rw [hsx_def, he0_def, real_inner_smul_left, hc]
    field_simp [hc00_ne]; linarith only [has0]
  have hsy_eq : 4 * ‖b1‖ * sy = -w1 - 4 * c10 * sx := by
    have hb1_as : inner ℝ b1 asum = inner ℝ asum a1 - c10 * sx := by
      have hc : inner ℝ a1 asum = inner ℝ asum a1 := real_inner_comm asum a1
      rw [hb1_def, inner_sub_left, real_inner_smul_left, hc, ← hsx_def]
    rw [hsy_def, he1_def, real_inner_smul_left, hb1_as]
    field_simp [hc11_ne]; linarith only [has1]
  have hsz_eq : 4 * ‖b2‖ * sz = -w2 - 4 * c20 * sx - 4 * c21 * sy := by
    have hb2_as : inner ℝ b2 asum = inner ℝ asum a2 - (c20 * sx + c21 * sy) := by
      have hc : inner ℝ a2 asum = inner ℝ asum a2 := real_inner_comm asum a2
      rw [hb2_def, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hc, ← hsx_def, ← hsy_def]
    rw [hsz_def, he2_def, real_inner_smul_left, hb2_as]
    field_simp [hc22_ne]; linarith only [has2]
  exact ⟨e0, e1, e2, ‖a0‖, c10, ‖b1‖, c20, c21, ‖b2‖, sx, sy, sz,
    he0_norm, he1_norm, he2_norm, he01_orth, he02_orth, he12_orth,
    ha0_rec, ha1_rec, ha2_rec, hsx_def, hsy_def, hsz_def,
    hc00_pos, hc11_pos, hc22_pos, ha0_sq, hc10_eq, hc11_sq, hc20_eq, hc21_eq, hc22_sq,
    hsx_eq, hsy_eq, hsz_eq⟩

private lemma hadamard_asum_eq_linear {c0 : E4} {q : Fin 4 → E4} {mu : Fin 4 → ℝ}
    (hsum : ∑ i : Fin 4, mu i = 1)
    (hbary : ∑ i : Fin 4, mu i • q i = c0) :
    hadamardAsum c0 q =
      -((mu 0 + mu 1 - mu 2 - mu 3) • hadamardA0 c0 q +
        (mu 0 - mu 1 + mu 2 - mu 3) • hadamardA1 c0 q +
        (mu 0 - mu 1 - mu 2 + mu 3) • hadamardA2 c0 q) := by
  have hzero := sum_smul_sub_center_eq_zero hsum hbary
  rw [Fin.sum_univ_four] at hzero hsum
  ext k
  have hzk := congrArg (fun x : E4 => x k) hzero
  dsimp [hadamardAsum, hadamardA0, hadamardA1, hadamardA2] at hzk ⊢
  have hid :
      (1 / 2 : ℝ) * ((q 0 k - c0 k) + (q 1 k - c0 k) + (q 2 k - c0 k) + (q 3 k - c0 k)) +
        ((mu 0 + mu 1 - mu 2 - mu 3) *
          ((1 / 2 : ℝ) * ((q 0 k - c0 k) + (q 1 k - c0 k) - (q 2 k - c0 k) - (q 3 k - c0 k))) +
         (mu 0 - mu 1 + mu 2 - mu 3) *
          ((1 / 2 : ℝ) * ((q 0 k - c0 k) - (q 1 k - c0 k) + (q 2 k - c0 k) - (q 3 k - c0 k))) +
         (mu 0 - mu 1 - mu 2 + mu 3) *
          ((1 / 2 : ℝ) * ((q 0 k - c0 k) - (q 1 k - c0 k) - (q 2 k - c0 k) + (q 3 k - c0 k)))) =
      (1 - (mu 0 + mu 1 + mu 2 + mu 3)) *
        ((1 / 2 : ℝ) * ((q 0 k - c0 k) + (q 1 k - c0 k) + (q 2 k - c0 k) + (q 3 k - c0 k))) +
      2 * (mu 0 * (q 0 k - c0 k) + mu 1 * (q 1 k - c0 k) +
           mu 2 * (q 2 k - c0 k) + mu 3 * (q 3 k - c0 k)) := by ring
  rw [hsum, hzk] at hid
  linarith only [hid]

/-- **Ordered Hadamard–Gram–Schmidt Orthonormal Frame Theorem**:
Whenever `IsFourContactConfig S c₀ R p λ` satisfies `11 / 32 < R²` (so `E < 2 / 3 < 1` and the
three Hadamard axes are strictly linearly independent, in particular throughout
`R² ∈ [93 / 250, 3 / 8]`), there exists an `OrderedHadamardFrame S c₀ R`. -/
theorem four_contact_exists_ordered_hadamard_frame {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) (hR : 11 / 32 < R ^ 2) :
    Nonempty (OrderedHadamardFrame S c0 R) := by
  obtain ⟨σ, hu21, hu10, hw0_nn, hw1_nn⟩ := exists_s4_ordered_contacts hcfg
  obtain ⟨q, hq_def⟩ : ∃ q' : Fin 4 → E4, q' = p ∘ σ := ⟨_, rfl⟩
  obtain ⟨mu, hmu_def⟩ : ∃ m' : Fin 4 → ℝ, m' = lam ∘ σ := ⟨_, rfl⟩
  rw [← hq_def] at hu21 hu10 hw0_nn hw1_nn
  have hqcfg : IsFourContactConfig S c0 R q mu := by
    rw [hq_def, hmu_def]; exact perm_fourContactConfig hcfg σ
  obtain ⟨a0, ha0_def⟩ : ∃ v : E4, v = hadamardA0 c0 q := ⟨_, rfl⟩
  obtain ⟨a1, ha1_def⟩ : ∃ v : E4, v = hadamardA1 c0 q := ⟨_, rfl⟩
  obtain ⟨a2, ha2_def⟩ : ∃ v : E4, v = hadamardA2 c0 q := ⟨_, rfl⟩
  obtain ⟨asum, hasum_def⟩ : ∃ v : E4, v = hadamardAsum c0 q := ⟨_, rfl⟩
  obtain ⟨u0, hu0_def⟩ : ∃ x : ℝ, x = edgeDeficit q 2 3 + edgeDeficit q 0 1 := ⟨_, rfl⟩
  obtain ⟨u1, hu1_def⟩ : ∃ x : ℝ, x = edgeDeficit q 1 3 + edgeDeficit q 0 2 := ⟨_, rfl⟩
  obtain ⟨u2, hu2_def⟩ : ∃ x : ℝ, x = edgeDeficit q 1 2 + edgeDeficit q 0 3 := ⟨_, rfl⟩
  obtain ⟨w0, hw0_def⟩ : ∃ x : ℝ, x = edgeDeficit q 2 3 - edgeDeficit q 0 1 := ⟨_, rfl⟩
  obtain ⟨w1, hw1_def⟩ : ∃ x : ℝ, x = edgeDeficit q 1 3 - edgeDeficit q 0 2 := ⟨_, rfl⟩
  obtain ⟨w2, hw2_def⟩ : ∃ x : ℝ, x = edgeDeficit q 1 2 - edgeDeficit q 0 3 := ⟨_, rfl⟩
  obtain ⟨d01, hd01_def⟩ : ∃ x : ℝ, x = u0 - u1 := ⟨_, rfl⟩
  obtain ⟨d12, hd12_def⟩ : ∃ x : ℝ, x = u1 - u2 := ⟨_, rfl⟩
  obtain ⟨Edef, hE_def⟩ : ∃ x : ℝ, x = u0 + u1 + u2 := ⟨_, rfl⟩
  rw [← hu0_def, ← hu1_def] at hu10
  rw [← hu1_def, ← hu2_def] at hu21
  rw [← hw0_def] at hw0_nn
  rw [← hw1_def] at hw1_nn
  have he01 := edgeDeficit_nonneg hqcfg 0 1
  have he02 := edgeDeficit_nonneg hqcfg 0 2
  have he03 := edgeDeficit_nonneg hqcfg 0 3
  have he12 := edgeDeficit_nonneg hqcfg 1 2
  have he13 := edgeDeficit_nonneg hqcfg 1 3
  have he23 := edgeDeficit_nonneg hqcfg 2 3
  have hu2_nn : 0 ≤ u2 := by linarith only [hu2_def, he12, he03]
  have hd01_nn : 0 ≤ d01 := by linarith only [hd01_def, hu10]
  have hd12_nn : 0 ≤ d12 := by linarith only [hd12_def, hu21]
  have hE_eq_tot : Edef = fourContactTotalDeficit q := by
    unfold fourContactTotalDeficit; linarith only [hE_def, hu0_def, hu1_def, hu2_def]
  have hE_cap : (4 * R ^ 2 - 1) * Edef ≤ 3 - 8 * R ^ 2 := by
    rw [hE_eq_tot]; exact four_contact_total_deficit_mul_le hqcfg
  have hE_nn : 0 ≤ Edef := by linarith only [hE_def, hu2_nn, hu21, hu10]
  have hE_lt : Edef < 2 / 3 := by nlinarith only [hR, hE_cap, hE_nn]
  have hE_raw_lb : 6 - 16 * R ^ 2 ≤ Edef := by
    rw [hE_eq_tot]
    have hns := four_contact_sum_norm_sq_eq hqcfg.norm_eq
    have hnn := sq_nonneg ‖∑ i : Fin 4, (q i - c0)‖
    linarith only [hns, hnn]
  have hw0_ub : w0 ≤ u0 := by linarith only [hw0_def, hu0_def, he01]
  have hw1_ub : w1 ≤ u1 := by linarith only [hw1_def, hu1_def, he02]
  have hw2_lb : -u2 ≤ w2 := by linarith only [hw2_def, hu2_def, he12]
  have hw2_ub : w2 ≤ u2 := by linarith only [hw2_def, hu2_def, he03]
  have hu1_eq : u1 = u2 + d12 := by linarith only [hd12_def]
  have hu0_eq : u0 = u1 + d01 := by linarith only [hd01_def]
  have hE_split : Edef = 3 * u2 + d01 + 2 * d12 := by linarith only [hE_def, hu0_eq, hu1_eq]
  have hgram := hadamard_gram_identities hqcfg.norm_eq
  dsimp only at hgram
  rw [← ha0_def, ← ha1_def, ← ha2_def, ← hasum_def,
      ← hu0_def, ← hu1_def, ← hu2_def, ← hw0_def, ← hw1_def, ← hw2_def,
      ← hd01_def, ← hd12_def, ← hE_def] at hgram
  rcases hgram with ⟨ha0_sq, ha1_sq, ha2_sq, hasum_sq, ha01, ha02, ha12, has0, has1, has2⟩
  obtain ⟨e0, e1, e2, c00, c10, c11, c20, c21, c22, sx, sy, sz,
    he0_norm, he1_norm, he2_norm, he01_orth, he02_orth, he12_orth,
    ha0_rec, ha1_rec, ha2_rec, hsx_def, hsy_def, hsz_def,
    hc00_pos, hc11_pos, hc22_pos, hc00_sq, hc10_eq, hc11_sq, hc20_eq, hc21_eq, hc22_sq,
    hsx_eq, hsy_eq, hsz_eq⟩ :=
    cholesky_hadamard_basis hu2_nn hd01_nn hd12_nn hE_split hE_lt
      hw0_nn (by linarith only [hw0_ub, hu0_eq, hu1_eq])
      hw1_nn (by linarith only [hw1_ub, hu1_eq]) hw2_lb hw2_ub
      ha0_sq ha1_sq ha2_sq ha01 ha02 ha12 has0 has1 has2
  obtain ⟨n3, hn3_def⟩ : ∃ v : E4, v = cross4 e0 e1 e2 := ⟨_, rfl⟩
  have hn3_norm : ‖n3‖ ^ 2 = 1 := by
    rw [hn3_def]
    exact cross4_norm_sq_of_orthonormal he0_norm he1_norm he2_norm he01_orth he02_orth he12_orth
  have hn3_0 : inner ℝ e0 n3 = 0 := by rw [hn3_def]; exact cross4_orth_0 e0 e1 e2
  have hn3_1 : inner ℝ e1 n3 = 0 := by rw [hn3_def]; exact cross4_orth_1 e0 e1 e2
  have hn3_2 : inner ℝ e2 n3 = 0 := by rw [hn3_def]; exact cross4_orth_2 e0 e1 e2
  have hasum_lin : asum =
      -((mu 0 + mu 1 - mu 2 - mu 3) • a0 +
        (mu 0 - mu 1 + mu 2 - mu 3) • a1 +
        (mu 0 - mu 1 - mu 2 + mu 3) • a2) := by
    rw [hasum_def, ha0_def, ha1_def, ha2_def]
    exact hadamard_asum_eq_linear hqcfg.lam_sum hqcfg.barycenter_eq
  have hn3_0' : inner ℝ n3 e0 = 0 := by rw [real_inner_comm]; exact hn3_0
  have hn3_1' : inner ℝ n3 e1 = 0 := by rw [real_inner_comm]; exact hn3_1
  have hn3_2' : inner ℝ n3 e2 = 0 := by rw [real_inner_comm]; exact hn3_2
  have hn3_a0 : inner ℝ n3 a0 = 0 := by
    rw [ha0_rec, real_inner_smul_right, hn3_0', mul_zero]
  have hn3_a1 : inner ℝ n3 a1 = 0 := by
    rw [ha1_rec, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hn3_0', hn3_1']; ring
  have hn3_a2 : inner ℝ n3 a2 = 0 := by
    rw [ha2_rec, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right,
      hn3_0', hn3_1', hn3_2']; ring
  have hn3_asum : inner ℝ n3 asum = 0 := by
    rw [hasum_lin, inner_neg_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hn3_a0, hn3_a1, hn3_a2]; ring
  have hdich : (∀ x ∈ S, -(1 / 2 : ℝ) ≤ inner ℝ n3 (x - c0)) ∨
      (∀ x ∈ S, -(1 / 2 : ℝ) ≤ inner ℝ (-n3) (x - c0)) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨x, hxS, hxl⟩, ⟨y, hyS, hyl⟩⟩ := hboth
    have hdiff : 1 < inner ℝ n3 (y - x) := by
      have hsub : y - x = (y - c0) - (x - c0) := by abel
      rw [hsub, inner_sub_right]
      rw [inner_neg_left] at hyl
      linarith only [hxl, hyl]
    have hcs : inner ℝ n3 (y - x) ≤ ‖n3‖ * ‖y - x‖ := real_inner_le_norm _ _
    have hn3_eq1 : ‖n3‖ = 1 := by
      have hnn := norm_nonneg n3
      nlinarith only [hnn, hn3_norm]
    have hyx : ‖y - x‖ ≤ 1 := hqcfg.diam_le y hyS x hxS
    have hub : ‖n3‖ * ‖y - x‖ ≤ 1 := by rw [hn3_eq1, one_mul]; exact hyx
    linarith only [hdiff, hcs, hub]
  obtain ⟨e3, he3_norm, he03_orth, he13_orth, he23_orth, he3_a0, he3_a1, he3_a2, he3_asum, he3_lb⟩ :
      ∃ e3 : E4, ‖e3‖ ^ 2 = 1 ∧ inner ℝ e0 e3 = 0 ∧ inner ℝ e1 e3 = 0 ∧ inner ℝ e2 e3 = 0 ∧
        inner ℝ e3 a0 = 0 ∧ inner ℝ e3 a1 = 0 ∧ inner ℝ e3 a2 = 0 ∧ inner ℝ e3 asum = 0 ∧
        (∀ x ∈ S, -(1 / 2 : ℝ) ≤ inner ℝ e3 (x - c0)) := by
    rcases hdich with hpos | hneg
    · exact ⟨n3, hn3_norm, hn3_0, hn3_1, hn3_2, hn3_a0, hn3_a1, hn3_a2, hn3_asum, hpos⟩
    · refine ⟨-n3, by rw [norm_neg]; exact hn3_norm,
        by rw [inner_neg_right, hn3_0, neg_zero],
        by rw [inner_neg_right, hn3_1, neg_zero],
        by rw [inner_neg_right, hn3_2, neg_zero],
        by rw [inner_neg_left, hn3_a0, neg_zero],
        by rw [inner_neg_left, hn3_a1, neg_zero],
        by rw [inner_neg_left, hn3_a2, neg_zero],
        by rw [inner_neg_left, hn3_asum, neg_zero], hneg⟩
  let e_vec : Fin 4 → E4 := ![e0, e1, e2, e3]
  have horth : ∀ i j : Fin 4, inner ℝ (e_vec i) (e_vec j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [e_vec]
    · rw [inner_self_eq_norm_sq, he0_norm]
    · exact he01_orth
    · exact he02_orth
    · exact he03_orth
    · rw [real_inner_comm]; exact he01_orth
    · rw [inner_self_eq_norm_sq, he1_norm]
    · exact he12_orth
    · exact he13_orth
    · rw [real_inner_comm]; exact he02_orth
    · rw [real_inner_comm]; exact he12_orth
    · rw [inner_self_eq_norm_sq, he2_norm]
    · exact he23_orth
    · rw [real_inner_comm]; exact he03_orth
    · rw [real_inner_comm]; exact he13_orth
    · rw [real_inner_comm]; exact he23_orth
    · rw [inner_self_eq_norm_sq, he3_norm]
  have hasum_norm_xyz : sx ^ 2 + sy ^ 2 + sz ^ 2 = ‖asum‖ ^ 2 := by
    have hp := orthonormal_parseval_four horth asum
    dsimp [e_vec] at hp
    rw [he3_asum, ← hsx_def, ← hsy_def, ← hsz_def] at hp
    linarith only [hp]
  have hparseval : 16 * R ^ 2 = (6 - Edef) + 4 * (sx ^ 2 + sy ^ 2 + sz ^ 2) := by
    rw [hasum_norm_xyz]; linarith only [hasum_sq]
  let coords : E4 → R4 := fun x =>
    ![inner ℝ e0 (x - c0), inner ℝ e1 (x - c0), inner ℝ e2 (x - c0), inner ℝ e3 (x - c0)]
  have hdist_sq : ∀ x y : E4, distSqG (fun _ => 1) (coords x) (coords y) = ‖x - y‖ ^ 2 := by
    intro x y
    have hp := orthonormal_parseval_four horth (x - y)
    have hsub : ∀ u : E4, inner ℝ u (x - c0) - inner ℝ u (y - c0) = inner ℝ u (x - y) := by
      intro u; rw [← inner_sub_right]; congr 1; abel
    dsimp [distSqG, coords]
    simp only [one_mul, hsub]
    simpa [e_vec] using hp
  have hnorm_sq : ∀ x : E4,
      (coords x 0) ^ 2 + (coords x 1) ^ 2 + (coords x 2) ^ 2 + (coords x 3) ^ 2 =
        ‖x - c0‖ ^ 2 := by
    intro x
    simpa [coords, e_vec] using orthonormal_parseval_four horth (x - c0)
  have hv0_eq : q 0 - c0 = (1 / 2 : ℝ) • (asum + a0 + a1 + a2) := by
    rw [hasum_def, ha0_def, ha1_def, ha2_def]; dsimp [hadamardAsum, hadamardA0, hadamardA1, hadamardA2]; module
  have hv1_eq : q 1 - c0 = (1 / 2 : ℝ) • (asum + a0 - a1 - a2) := by
    rw [hasum_def, ha0_def, ha1_def, ha2_def]; dsimp [hadamardAsum, hadamardA0, hadamardA1, hadamardA2]; module
  have hv2_eq : q 2 - c0 = (1 / 2 : ℝ) • (asum - a0 + a1 - a2) := by
    rw [hasum_def, ha0_def, ha1_def, ha2_def]; dsimp [hadamardAsum, hadamardA0, hadamardA1, hadamardA2]; module
  have hv3_eq : q 3 - c0 = (1 / 2 : ℝ) • (asum - a0 - a1 + a2) := by
    rw [hasum_def, ha0_def, ha1_def, ha2_def]; dsimp [hadamardAsum, hadamardA0, hadamardA1, hadamardA2]; module
  have he10_orth : inner ℝ e1 e0 = 0 := by rw [real_inner_comm]; exact he01_orth
  have he20_orth : inner ℝ e2 e0 = 0 := by rw [real_inner_comm]; exact he02_orth
  have he21_orth : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact he12_orth
  have ie0_a0 : inner ℝ e0 a0 = c00 := by
    rw [ha0_rec, real_inner_smul_right, inner_self_eq_norm_sq, he0_norm, mul_one]
  have ie1_a0 : inner ℝ e1 a0 = 0 := by
    rw [ha0_rec, real_inner_smul_right, he10_orth, mul_zero]
  have ie2_a0 : inner ℝ e2 a0 = 0 := by
    rw [ha0_rec, real_inner_smul_right, he20_orth, mul_zero]
  have ie0_a1 : inner ℝ e0 a1 = c10 := by
    rw [ha1_rec, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_self_eq_norm_sq, he0_norm, he01_orth]; ring
  have ie1_a1 : inner ℝ e1 a1 = c11 := by
    rw [ha1_rec, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      he10_orth, inner_self_eq_norm_sq, he1_norm]; ring
  have ie2_a1 : inner ℝ e2 a1 = 0 := by
    rw [ha1_rec, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      he20_orth, he21_orth]; ring
  have ie0_a2 : inner ℝ e0 a2 = c20 := by
    rw [ha2_rec, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right,
      inner_self_eq_norm_sq, he0_norm, he01_orth, he02_orth]; ring
  have ie1_a2 : inner ℝ e1 a2 = c21 := by
    rw [ha2_rec, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right,
      he10_orth, inner_self_eq_norm_sq, he1_norm, he12_orth]; ring
  have ie2_a2 : inner ℝ e2 a2 = c22 := by
    rw [ha2_rec, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right,
      he20_orth, he21_orth, inner_self_eq_norm_sq, he2_norm]; ring
  have hcz3 : ∀ i : Fin 4, coords (q i) 3 = 0 := by
    intro i
    change inner ℝ e3 (q i - c0) = 0
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hv0_eq, real_inner_smul_right, inner_add_right, inner_add_right, inner_add_right,
        he3_asum, he3_a0, he3_a1, he3_a2]; ring
    · rw [hv1_eq, real_inner_smul_right, inner_sub_right, inner_sub_right, inner_add_right,
        he3_asum, he3_a0, he3_a1, he3_a2]; ring
    · rw [hv2_eq, real_inner_smul_right, inner_sub_right, inner_add_right, inner_sub_right,
        he3_asum, he3_a0, he3_a1, he3_a2]; ring
    · rw [hv3_eq, real_inner_smul_right, inner_add_right, inner_sub_right, inner_sub_right,
        he3_asum, he3_a0, he3_a1, he3_a2]; ring
  have hcc0 : coords (q 0) 0 = (sx + c00 + c10 + c20) / 2 ∧
      coords (q 0) 1 = (sy + c11 + c21) / 2 ∧ coords (q 0) 2 = (sz + c22) / 2 := by
    change inner ℝ e0 (q 0 - c0) = _ ∧ inner ℝ e1 (q 0 - c0) = _ ∧ inner ℝ e2 (q 0 - c0) = _
    rw [hv0_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [real_inner_smul_right, inner_add_right, inner_add_right, inner_add_right,
        ← hsx_def, ie0_a0, ie0_a1, ie0_a2]; ring
    · rw [real_inner_smul_right, inner_add_right, inner_add_right, inner_add_right,
        ← hsy_def, ie1_a0, ie1_a1, ie1_a2]; ring
    · rw [real_inner_smul_right, inner_add_right, inner_add_right, inner_add_right,
        ← hsz_def, ie2_a0, ie2_a1, ie2_a2]; ring
  have hcc1 : coords (q 1) 0 = (sx + c00 - c10 - c20) / 2 ∧
      coords (q 1) 1 = (sy - c11 - c21) / 2 ∧ coords (q 1) 2 = (sz - c22) / 2 := by
    change inner ℝ e0 (q 1 - c0) = _ ∧ inner ℝ e1 (q 1 - c0) = _ ∧ inner ℝ e2 (q 1 - c0) = _
    rw [hv1_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [real_inner_smul_right, inner_sub_right, inner_sub_right, inner_add_right,
        ← hsx_def, ie0_a0, ie0_a1, ie0_a2]; ring
    · rw [real_inner_smul_right, inner_sub_right, inner_sub_right, inner_add_right,
        ← hsy_def, ie1_a0, ie1_a1, ie1_a2]; ring
    · rw [real_inner_smul_right, inner_sub_right, inner_sub_right, inner_add_right,
        ← hsz_def, ie2_a0, ie2_a1, ie2_a2]; ring
  have hcc2 : coords (q 2) 0 = (sx - c00 + c10 - c20) / 2 ∧
      coords (q 2) 1 = (sy + c11 - c21) / 2 ∧ coords (q 2) 2 = (sz - c22) / 2 := by
    change inner ℝ e0 (q 2 - c0) = _ ∧ inner ℝ e1 (q 2 - c0) = _ ∧ inner ℝ e2 (q 2 - c0) = _
    rw [hv2_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [real_inner_smul_right, inner_sub_right, inner_add_right, inner_sub_right,
        ← hsx_def, ie0_a0, ie0_a1, ie0_a2]; ring
    · rw [real_inner_smul_right, inner_sub_right, inner_add_right, inner_sub_right,
        ← hsy_def, ie1_a0, ie1_a1, ie1_a2]; ring
    · rw [real_inner_smul_right, inner_sub_right, inner_add_right, inner_sub_right,
        ← hsz_def, ie2_a0, ie2_a1, ie2_a2]; ring
  have hcc3 : coords (q 3) 0 = (sx - c00 - c10 + c20) / 2 ∧
      coords (q 3) 1 = (sy - c11 + c21) / 2 ∧ coords (q 3) 2 = (sz + c22) / 2 := by
    change inner ℝ e0 (q 3 - c0) = _ ∧ inner ℝ e1 (q 3 - c0) = _ ∧ inner ℝ e2 (q 3 - c0) = _
    rw [hv3_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [real_inner_smul_right, inner_add_right, inner_sub_right, inner_sub_right,
        ← hsx_def, ie0_a0, ie0_a1, ie0_a2]; ring
    · rw [real_inner_smul_right, inner_add_right, inner_sub_right, inner_sub_right,
        ← hsy_def, ie1_a0, ie1_a1, ie1_a2]; ring
    · rw [real_inner_smul_right, inner_add_right, inner_sub_right, inner_sub_right,
        ← hsz_def, ie2_a0, ie2_a1, ie2_a2]; ring
  exact ⟨{
    q := q, mu := mu, coords := coords,
    u0 := u0, u1 := u1, u2 := u2, w0 := w0, w1 := w1, w2 := w2,
    d01 := d01, d12 := d12, Edef := Edef,
    c00 := c00, c10 := c10, c11 := c11, c20 := c20, c21 := c21, c22 := c22,
    sx := sx, sy := sy, sz := sz,
    config := hqcfg,
    dist_sq_eq := hdist_sq,
    norm_sq_eq := hnorm_sq,
    lower_halfspace := he3_lb,
    contact_z3_zero := hcz3,
    contact_coords_0 := hcc0,
    contact_coords_1 := hcc1,
    contact_coords_2 := hcc2,
    contact_coords_3 := hcc3,
    u2_nonneg := hu2_nn,
    d01_nonneg := hd01_nn,
    d12_nonneg := hd12_nn,
    u1_eq := hu1_eq,
    u0_eq := hu0_eq,
    E_eq := hE_def,
    E_cap := hE_cap,
    E_raw_lb := hE_raw_lb,
    w0_bounds := ⟨hw0_nn, hw0_ub⟩,
    w1_bounds := ⟨hw1_nn, hw1_ub⟩,
    w2_bounds := ⟨hw2_lb, hw2_ub⟩,
    c00_pos := hc00_pos,
    c11_pos := hc11_pos,
    c22_pos := hc22_pos,
    c00_sq := hc00_sq,
    c10_eq := hc10_eq,
    c11_sq := hc11_sq,
    c20_eq := hc20_eq,
    c21_eq := hc21_eq,
    c22_sq := hc22_sq,
    sx_eq := hsx_eq,
    sy_eq := hsy_eq,
    sz_eq := hsz_eq,
    parseval_eq := hparseval
  }⟩

end

end TruthMines.BorsukLowDimension.FourContactJungDeficit
