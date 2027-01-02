module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.BoundaryGraph
public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.CompactEscape
public import TruthMines.Core.Analysis.ODE.Flowbox
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oriented Simply Connected Orbit Surface `BReg S`, Area Form, and Winding-Flow Obstruction

Provides the global differential-topological and dynamical machinery on the simply connected
2D regular orbit manifold `BReg S` needed to derive `SmoothVacuumBlackHoleExterior.regular_orbit_gram`
(Theorem B):

1. **Global Čech 1-cocycle trivialization and positively oriented atlas `C.posChart`**:
   trivializes the `ZMod 2` transition-Jacobian sign cocycle on simply connected `BReg S` so every
   `RegularSliceChart` carries a positively oriented chart `C.posChart` with `0 < detPlane J` on all
   overlaps.
2. **Canonical quotient Riemannian metric `riemBReg` and smooth area 2-form `areaBReg`**:
   projects `(gSlice S)` horizontally off `span {ΦSlice₁, ΦSlice₂}` to obtain a global smooth
   positive-definite Riemannian metric `riemBReg S` and its global smooth Riemannian area 2-form
   `areaBReg S` (together with `areaDualVec S` solving `i_Y ε = ν`), without partitions of unity.
3. **Positively oriented monopoles, integer loop winding `windBReg`, and compact winding support**:
   uses `exists_global_monopole_BAll`, `exists_angle_lift_BReg`, `EndStripData`,
   `local_BReg_connected_BAll`, and connectedness of `BAllBdySet S` (`BoundaryGraph`) to prove that
   for any closed loop `Γ` in `BReg S`, `{b | b ∈ range Γ ∨ windBReg Γ b ≠ 0}` is compact in `BReg S`.
4. **Flowbox winding-jump calculus and dynamical obstruction (`no_invariant_zero_set_crossed_from_end`)**:
   proves that no nonempty closed subset `Z_B ⊆ BReg S` disjoint from the regular asymptotic end
   quadrant can be invariant under a smooth vector field `Y'` when every point of `Z_B` is traversed
   by a smooth curve from and back to the asymptotic end crossing `Y'` with strictly negative
   `areaBReg (Y', c') < 0` at every intersection with `Z_B`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Set Topology
open scoped Classical ContDiff Manifold Topology

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
open TruthMines.Core.Analysis.ODE
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction
open TruthMines.Results.WeylBlackLens

noncomputable section

/-! ## Section 1: Global Čech 1-Cocycle Trivialization & Positively Oriented Charts `C.posChart` -/

section CechOrientation

/-- An open-cover grid path witness from `(x₀, i₀)` to `(x, i)` for a `CechCocycle X ι G`. -/
private structure CechPathWitness {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    (C : CechCocycle X ι G) (i₀ : ι) (x₀ : X) (i : ι) (x : X) where
  γ : Path x₀ x
  N : ℕ
  hN : 0 < N
  c : Fin N → ι
  hcov : ∀ k : Fin N, ∀ t : unitInterval,
    (k.1 : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((k.1 : ℝ) + 1) / N → γ t ∈ C.W (c k)

private theorem CechPathWitness.mem_left {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    {C : CechCocycle X ι G} {i₀ : ι} {x₀ : X} {i : ι} {x : X}
    (P : CechPathWitness C i₀ x₀ i x) (k : Fin P.N) :
    P.γ (gridPt P.N P.hN k.1 k.2.le) ∈ C.W (P.c k) :=
  P.hcov k (gridPt P.N P.hN k.1 k.2.le) le_rfl (by
    dsimp only [gridPt]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg P.N))

private theorem CechPathWitness.mem_right {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    {C : CechCocycle X ι G} {i₀ : ι} {x₀ : X} {i : ι} {x : X}
    (P : CechPathWitness C i₀ x₀ i x) (k : Fin P.N) :
    P.γ (gridPt P.N P.hN (k.1 + 1) k.2) ∈ C.W (P.c k) :=
  P.hcov k (gridPt P.N P.hN (k.1 + 1) k.2) (by
    dsimp only [gridPt]; push_cast
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg P.N)) (by
    dsimp only [gridPt]; push_cast; exact le_rfl)

/-- Accumulated cocycle value along a `CechPathWitness` from `(x₀, i₀)` to `(x, i)`. -/
private def CechPathWitness.val {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    {C : CechCocycle X ι G} {i₀ : ι} {x₀ : X} {i : ι} {x : X}
    (P : CechPathWitness C i₀ x₀ i x) : G :=
  C.g i₀ (P.c ⟨0, P.hN⟩) x₀ +
    ∑ k : Fin P.N,
      if hk : k.1 + 1 < P.N then
        C.g (P.c k) (P.c ⟨k.1 + 1, hk⟩) (P.γ (gridPt P.N P.hN (k.1 + 1) k.2))
      else
        C.g (P.c k) i x

/-- Existence of a `CechPathWitness` along any continuous path `γ : Path x₀ x`. -/
private theorem exists_cechPathWitness {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    (C : CechCocycle X ι G) (i₀ : ι) {x₀ : X} (i : ι) {x : X} (γ : Path x₀ x) :
    Nonempty (CechPathWitness C i₀ x₀ i x) := by
  have hcov_u : (Set.univ : Set unitInterval) ⊆ ⋃ j : ι, γ ⁻¹' C.W j := by
    intro t _; obtain ⟨j, hj⟩ := C.W_cover (γ t); exact Set.mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun j => (C.W_open j).preimage γ.continuous) hcov_u
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
  let N : ℕ := N₀ + 1
  have hN : 0 < N := Nat.succ_pos N₀
  have hstep : (1 : ℝ) / N < δ := by
    have h1 : 2 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ N₀)
    have h2 : 1 / δ < (N : ℝ) := lt_trans (div_lt_div_of_pos_right one_lt_two hδ_pos) h1
    rwa [div_lt_iff₀ (Nat.cast_pos.mpr hN), mul_comm, ← div_lt_iff₀ hδ_pos]
  have hcell : ∀ k : Fin N, ∃ j : ι, ∀ t : unitInterval,
      (k.1 : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((k.1 : ℝ) + 1) / N → γ t ∈ C.W j := by
    intro k
    obtain ⟨j, hj⟩ := hleb (gridPt N hN k.1 k.2.le) (Set.mem_univ _)
    refine ⟨j, fun t hlo hhi => hj ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hadd : ((k.1 : ℝ) + 1) / N = (k.1 : ℝ) / N + 1 / N := add_div _ _ _
    change |(t : ℝ) - (k.1 : ℝ) / N| < δ
    rw [abs_lt]; constructor <;> linarith
  exact ⟨{
    γ := γ
    N := N
    hN := hN
    c := fun k => (hcell k).choose
    hcov := fun k => (hcell k).choose_spec }⟩

/-- Subdividing a `CechPathWitness` by `K > 0` preserves its `.val`. -/
private theorem CechPathWitness.subdivide_val {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    {C : CechCocycle X ι G} {i₀ : ι} {x₀ : X} {i : ι} {x : X}
    (P : CechPathWitness C i₀ x₀ i x) {K : ℕ} (hK : 0 < K) :
    ∃ Q : CechPathWitness C i₀ x₀ i x,
      Q.γ = P.γ ∧ Q.N = P.N * K ∧ Q.val = P.val := by
  let M : ℕ := P.N * K
  have hM : 0 < M := Nat.mul_pos P.hN hK
  let q : Fin M → Fin P.N := fun j =>
    ⟨j.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact j.2)⟩
  let Q : CechPathWitness C i₀ x₀ i x :=
    { γ := P.γ
      N := M
      hN := hM
      c := fun j => P.c (q j)
      hcov := fun j t hlo hhi => by
        refine P.hcov (q j) t ?_ ?_
        · have hmul : (q j).1 * K ≤ j.1 := by
            dsimp only [q]; rw [mul_comm]; exact Nat.mul_div_le j.1 K
          have h1 : ((q j).1 : ℝ) / P.N ≤ (j.1 : ℝ) / M := by
            have hN_pos : (0 : ℝ) < P.N := Nat.cast_pos.mpr P.hN
            have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
            have hM_eq : (M : ℝ) = (K : ℝ) * (P.N : ℝ) := by dsimp [M]; push_cast; ring
            rw [hM_eq, ← div_div, div_le_div_iff_of_pos_right hN_pos, le_div_iff₀ hK_pos]
            exact_mod_cast hmul
          exact h1.trans hlo
        · have hmul : j.1 + 1 ≤ ((q j).1 + 1) * K := by
            dsimp only [q]; have := Nat.lt_mul_div_succ j.1 hK; rw [mul_comm]; omega
          have h2 : ((j.1 : ℝ) + 1) / M ≤ (((q j).1 : ℝ) + 1) / P.N := by
            have hN_pos : (0 : ℝ) < P.N := Nat.cast_pos.mpr P.hN
            have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
            have hM_eq : (M : ℝ) = (K : ℝ) * (P.N : ℝ) := by dsimp [M]; push_cast; ring
            rw [hM_eq, ← div_div, div_le_div_iff_of_pos_right hN_pos, div_le_iff₀ hK_pos]
            exact_mod_cast hmul
          exact hhi.trans h2 }
  refine ⟨Q, rfl, rfl, ?_⟩
  unfold CechPathWitness.val
  have hq0 : q ⟨0, hM⟩ = ⟨0, P.hN⟩ := by ext; simp [q]
  dsimp only [Q]
  rw [hq0]
  congr 1
  let jump : Fin P.N → Fin M := fun k => ⟨k.1 * K + (K - 1), by
    have hk1 : k.1 + 1 ≤ P.N := k.2
    have h1 : k.1 * K + (K - 1) < (k.1 + 1) * K := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right K hk1)⟩
  have hjump_inj : Function.Injective jump := by
    intro a b hab
    have h1 : a.1 * K + (K - 1) = b.1 * K + (K - 1) := congrArg Fin.val hab
    have h2 : a.1 * K = b.1 * K := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hK h2)
  have hzero_other : ∀ j : Fin M, j ∉ Finset.univ.image jump →
      (if hk : j.1 + 1 < M then
        C.g (P.c (q j)) (P.c (q ⟨j.1 + 1, hk⟩)) (P.γ (gridPt M hM (j.1 + 1) j.2))
       else C.g (P.c (q j)) i x) = 0 := by
    intro j hj
    have hrem : j.1 % K < K - 1 := by
      have hlt := Nat.mod_lt j.1 hK
      by_contra hge
      have heq : j.1 % K = K - 1 := by omega
      apply hj; rw [Finset.mem_image]
      refine ⟨q j, Finset.mem_univ _, ?_⟩
      ext; dsimp only [jump, q]
      have hdiv := Nat.div_add_mod j.1 K
      rw [mul_comm, heq] at hdiv; omega
    have hj1_lt : j.1 + 1 < M := by
      have hdiv := Nat.div_add_mod j.1 K
      rw [mul_comm] at hdiv
      have hqk : j.1 / K + 1 ≤ P.N := (q j).2
      have : j.1 + 1 < (j.1 / K + 1) * K := by rw [add_mul, one_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right K hqk)
    simp only [hj1_lt, ↓reduceDIte]
    have hq_same : q ⟨j.1 + 1, hj1_lt⟩ = q j := by
      ext; dsimp only [q]
      have hdiv := Nat.div_add_mod j.1 K
      have h1 : j.1 + 1 = K * (j.1 / K) + (j.1 % K + 1) := by omega
      rw [h1, Nat.mul_add_div hK, Nat.div_eq_of_lt (by omega : j.1 % K + 1 < K), add_zero]
    rw [hq_same]
    exact C.g_self _ _ (Q.mem_right j)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image jump))
    (fun j _ hj => hzero_other j hj)]
  rw [Finset.sum_image (fun a _ b _ hab => hjump_inj hab)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hq_k : q (jump k) = k := by
    ext; dsimp only [q, jump]
    rw [mul_comm k.1 K, Nat.mul_add_div hK, Nat.div_eq_of_lt (by omega : K - 1 < K), add_zero]
  have hval_k : (jump k).1 + 1 = (k.1 + 1) * K := by
    dsimp only [jump]; rw [add_mul, one_mul]; omega
  by_cases hk : k.1 + 1 < P.N
  · have hjk : (jump k).1 + 1 < M := by
      rw [hval_k]; exact Nat.mul_lt_mul_of_pos_right hk hK
    simp only [hjk, hk, ↓reduceDIte, hq_k]
    have hq_next : q ⟨(jump k).1 + 1, hjk⟩ = ⟨k.1 + 1, hk⟩ := by
      ext; dsimp only [q]; rw [hval_k, Nat.mul_div_cancel _ hK]
    have hpt : gridPt M hM ((jump k).1 + 1) (jump k).2 = gridPt P.N P.hN (k.1 + 1) k.2 := by
      ext; dsimp only [gridPt]; rw [hval_k]
      have hM_eq : (M : ℝ) = (P.N : ℝ) * (K : ℝ) := by dsimp [M]; push_cast; ring
      rw [hM_eq]; push_cast
      exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hK.ne')
    rw [hq_next, hpt]
  · have hkN : k.1 + 1 = P.N := by omega
    have hnot_jk : ¬ ((jump k).1 + 1 < M) := by
      rw [hval_k, hkN]; exact lt_irrefl M
    simp only [hnot_jk, hk, ↓reduceDIte, hq_k]

/-- On a simply connected space `X`, any two `CechPathWitness`es from `(x₀, i₀)` to `(x, i)` and
`(x, j)` satisfy `C.g i j x = P₂.val - P₁.val`. -/
private theorem cechPathWitness_diff_eq {X ι G : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [AddCommGroup G]
    (C : CechCocycle X ι G) {i₀ i j : ι} {x₀ x : X}
    (hx₀ : x₀ ∈ C.W i₀) (hxi : x ∈ C.W i) (hxj : x ∈ C.W j)
    (P₁ : CechPathWitness C i₀ x₀ i x) (P₂ : CechPathWitness C i₀ x₀ j x) :
    C.g i j x = P₂.val - P₁.val := by
  obtain ⟨Q₁, _, hQ₁_N, hQ₁_val⟩ := P₁.subdivide_val P₂.hN
  obtain ⟨Q₂_raw, _, hQ₂_N, hQ₂_val⟩ := P₂.subdivide_val P₁.hN
  have hM_pos_raw : 0 < P₁.N * P₂.N := Nat.mul_pos P₁.hN P₂.hN
  have hQ₂_N' : Q₂_raw.N = P₁.N * P₂.N := hQ₂_N.trans (Nat.mul_comm P₂.N P₁.N)
  generalize hM_def : P₁.N * P₂.N = M at hM_pos_raw hQ₁_N hQ₂_N'
  rename' hM_pos_raw => hM
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rcases Q₁ with ⟨γ₁, N₁, hN₁, c₁, hcov₁⟩
  dsimp only at hQ₁_N
  cases hQ₁_N.symm
  rcases Q₂_raw with ⟨γ₂, N₂, hN₂, c₂, hcov₂⟩
  dsimp only at hQ₂_N'
  cases hQ₂_N'.symm
  let R₁ : CechPathWitness C i₀ x₀ i x := ⟨γ₁, M, hM, c₁, hcov₁⟩
  let R₂ : CechPathWitness C i₀ x₀ j x := ⟨γ₂, M, hM, c₂, hcov₂⟩
  have hR₁_val : R₁.val = P₁.val := hQ₁_val
  have hR₂_val : R₂.val = P₂.val := hQ₂_val
  -- Concatenate `Γ := γ₁.trans γ₂.symm` on `M + M` grid intervals
  let Γ : Path x₀ x₀ := γ₁.trans γ₂.symm
  have hN2 : 0 < M + M := Nat.add_pos_left hM M
  have hN2_r : ((M + M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  let c_tot : Fin (M + M) → ι := fun m =>
    if hm : m.1 < M then c₁ ⟨m.1, hm⟩ else c₂ ⟨M + M - 1 - m.1, by omega⟩
  have hc_cov : IsGridCover C Γ (M + M) c_tot := by
    intro m t hlo hhi
    dsimp only [c_tot]
    split_ifs with hm
    · have ht_half : (t : ℝ) ≤ 1 / 2 := by
        have h1 : ((m.1 : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hm
        have h2 : ((m.1 : ℝ) + 1) / ((M + M : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [hN2_r, div_le_iff₀ (by positivity)]; linarith
        exact hhi.trans h2
      have hΓt : Γ t = γ₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ := by
        change (γ₁.trans γ₂.symm) t = _
        rw [Path.trans_apply]; simp only [ht_half, ↓reduceDIte]
      rw [hΓt]
      refine hcov₁ ⟨m.1, hm⟩ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ ?_ ?_
      · change (m.1 : ℝ) / M ≤ 2 * (t : ℝ)
        have h1 := hlo; rw [hN2_r, div_le_iff₀ (by positivity)] at h1
        rw [div_le_iff₀ hM_r]; linarith
      · change 2 * (t : ℝ) ≤ ((m.1 : ℝ) + 1) / M
        have h1 := hhi; rw [hN2_r, le_div_iff₀ (by positivity)] at h1
        rw [le_div_iff₀ hM_r]; linarith
    · have hm_ge : M ≤ m.1 := Nat.le_of_not_lt hm
      have ht_ge_half : 1 / 2 ≤ (t : ℝ) := by
        have h1 : (M : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast hm_ge
        have h2 : (1 : ℝ) / 2 ≤ (m.1 : ℝ) / ((M + M : ℕ) : ℝ) := by
          rw [hN2_r, le_div_iff₀ (by positivity)]; linarith
        exact h2.trans hlo
      by_cases ht_eq : (t : ℝ) ≤ 1 / 2
      · have ht_half_eq : (t : ℝ) = 1 / 2 := le_antisymm ht_eq ht_ge_half
        have hm_eq : m.1 = M := by
          have h1 := hlo; rw [ht_half_eq, hN2_r, div_le_iff₀ (by positivity)] at h1
          have h2 : (m.1 : ℝ) ≤ (M : ℝ) := by linarith
          exact le_antisymm (by exact_mod_cast h2) hm_ge
        have hΓt : Γ t = x := by
          change (γ₁.trans γ₂.symm) t = x
          rw [Path.trans_apply]; simp only [ht_eq, ↓reduceDIte]
          have h1 : (⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ : unitInterval) = 1 := by
            ext; change 2 * (t : ℝ) = 1; linarith
          rw [h1, γ₁.target]
        rw [hΓt]
        have hidx : (⟨M + M - 1 - m.1, by omega⟩ : Fin M) = ⟨M - 1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx]
        have hm_r := R₂.mem_right (⟨M - 1, by omega⟩ : Fin M)
        dsimp only [R₂] at hm_r
        have hpt1 : gridPt M hM (M - 1 + 1) (by omega) = 1 := by
          ext; dsimp [gridPt]; rw [show M - 1 + 1 = M by omega, div_self hM_r.ne']
        rwa [hpt1, γ₂.target] at hm_r
      · have ht_gt : 1 / 2 < (t : ℝ) := lt_of_not_ge ht_eq
        have hΓt : Γ t = γ₂ ⟨2 - 2 * (t : ℝ), ⟨by linarith [t.2.2], by linarith⟩⟩ := by
          change (γ₁.trans γ₂.symm) t = _
          rw [Path.trans_apply]; simp only [ht_eq, ↓reduceDIte, Path.symm_apply]
          apply congrArg γ₂; ext
          change 1 - (2 * (t : ℝ) - 1) = 2 - 2 * (t : ℝ); ring
        rw [hΓt]
        refine hcov₂ ⟨M + M - 1 - m.1, by omega⟩
          ⟨2 - 2 * (t : ℝ), ⟨by linarith [t.2.2], by linarith⟩⟩ ?_ ?_
        · change ((M + M - 1 - m.1 : ℕ) : ℝ) / M ≤ 2 - 2 * (t : ℝ)
          have hcast : ((M + M - 1 - m.1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 - (m.1 : ℝ) := by
            have : M + M - 1 - m.1 + m.1 + 1 = 2 * M := by omega
            have hR : ((M + M - 1 - m.1 + m.1 + 1 : ℕ) : ℝ) = ((2 * M : ℕ) : ℝ) :=
              congrArg Nat.cast this
            push_cast at hR; linarith
          rw [hcast, div_le_iff₀ hM_r]
          have h1 := hhi; rw [hN2_r, le_div_iff₀ (by positivity)] at h1; linarith
        · change 2 - 2 * (t : ℝ) ≤ (((M + M - 1 - m.1 : ℕ) : ℝ) + 1) / M
          have hcast : ((M + M - 1 - m.1 : ℕ) : ℝ) + 1 = 2 * (M : ℝ) - (m.1 : ℝ) := by
            have : M + M - 1 - m.1 + m.1 + 1 = 2 * M := by omega
            have hR : ((M + M - 1 - m.1 + m.1 + 1 : ℕ) : ℝ) = ((2 * M : ℕ) : ℝ) :=
              congrArg Nat.cast this
            push_cast at hR; linarith
          rw [hcast, le_div_iff₀ hM_r]
          have h1 := hlo; rw [hN2_r, div_le_iff₀ (by positivity)] at h1; linarith
  have hloop0 : cechLoopSum C Γ (M + M) hN2 c_tot = 0 :=
    cech_cocycle_loop_zero_of_simplyConnected C Γ (M + M) hN2 c_tot hc_cov
  unfold cechLoopSum at hloop0
  rw [Fin.sum_univ_add] at hloop0
  have hΓ_left : ∀ k : Fin M,
      Γ (gridPt (M + M) hN2 (k.1 + 1) (by omega)) =
        γ₁ (gridPt M hM (k.1 + 1) k.2) := fun k => by
    have hle : ((k.1 + 1 : ℕ) : ℝ) / ((M + M : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [hN2_r, div_le_iff₀ (by positivity)]
      have : ((k.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast k.2
      linarith
    change (γ₁.trans γ₂.symm) (gridPt (M + M) hN2 (k.1 + 1) _) = _
    rw [Path.trans_apply]; simp only [gridPt, hle, ↓reduceDIte]
    apply congrArg γ₁; ext
    change 2 * (((k.1 + 1 : ℕ) : ℝ) / ((M + M : ℕ) : ℝ)) = ((k.1 + 1 : ℕ) : ℝ) / (M : ℝ)
    rw [hN2_r]; field_simp [hM_r.ne']
  have hΓ_right : ∀ k : Fin M,
      Γ (gridPt (M + M) hN2 (M + k.1 + 1) (by omega)) =
        γ₂ (gridPt M hM (M - 1 - k.1) (by omega)) := fun k => by
    by_cases hk_last : k.1 + 1 = M
    · have hpt1 : gridPt (M + M) hN2 (M + k.1 + 1) (by omega) = 1 := by
        ext; dsimp [gridPt]
        have h1 : M + k.1 + 1 = M + M := by omega
        rw [h1, div_self (Nat.cast_ne_zero.mpr hN2.ne')]
      have hpt0 : gridPt M hM (M - 1 - k.1) (by omega) = 0 := by
        ext; dsimp [gridPt]
        have h0 : M - 1 - k.1 = 0 := by omega
        rw [h0]; simp
      rw [hpt1, hpt0, Γ.target, γ₂.source]
    · have hk_lt : k.1 + 1 < M := by omega
      have hnot_le : ¬ (((M + k.1 + 1 : ℕ) : ℝ) / ((M + M : ℕ) : ℝ) ≤ 1 / 2) := by
        rw [hN2_r, div_le_iff₀ (by positivity)]
        have : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
        push_cast; linarith
      change (γ₁.trans γ₂.symm) (gridPt (M + M) hN2 (M + k.1 + 1) _) = _
      rw [Path.trans_apply]; simp only [gridPt, hnot_le, ↓reduceDIte, Path.symm_apply]
      apply congrArg γ₂; ext
      change 1 - (2 * (((M + k.1 + 1 : ℕ) : ℝ) / ((M + M : ℕ) : ℝ)) - 1) =
        ((M - 1 - k.1 : ℕ) : ℝ) / (M : ℝ)
      have hcast : ((M - 1 - k.1 : ℕ) : ℝ) = (M : ℝ) - 1 - (k.1 : ℝ) := by
        have : M - 1 - k.1 + k.1 + 1 = M := by omega
        have hR : ((M - 1 - k.1 + k.1 + 1 : ℕ) : ℝ) = (M : ℝ) := congrArg Nat.cast this
        push_cast at hR; linarith
      rw [hcast, hN2_r]; push_cast; field_simp [hM_r.ne']; ring
  have hsum1 :
      (∑ k : Fin M, C.g (c_tot (Fin.castAdd M k))
        (c_tot (finSuccMod hN2 (Fin.castAdd M k)))
        (Γ (gridPt (M + M) hN2 ((Fin.castAdd M k).1 + 1) (Fin.castAdd M k).2))) =
      (∑ k : Fin M,
        if hk : k.1 + 1 < M then
          C.g (c₁ k) (c₁ ⟨k.1 + 1, hk⟩) (γ₁ (gridPt M hM (k.1 + 1) k.2))
        else
          C.g (c₁ k) (c₂ ⟨M - 1, by omega⟩) x) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc1 : c_tot (Fin.castAdd M k) = c₁ k := by
      dsimp only [c_tot, Fin.val_castAdd]; simp only [k.2, ↓reduceDIte]
    rw [hc1]
    have hpt_eq : gridPt (M + M) hN2 ((Fin.castAdd M k).1 + 1) (Fin.castAdd M k).2 =
        gridPt (M + M) hN2 (k.1 + 1) (by omega) := rfl
    rw [hpt_eq, hΓ_left k]
    by_cases hk : k.1 + 1 < M
    · simp only [hk, ↓reduceDIte]
      have hsucc : finSuccMod hN2 (Fin.castAdd M k) = ⟨k.1 + 1, by omega⟩ := by
        ext; dsimp [finSuccMod, Fin.val_castAdd]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsucc]
      have hc2 : c_tot ⟨k.1 + 1, by omega⟩ = c₁ ⟨k.1 + 1, hk⟩ := by
        dsimp only [c_tot]; simp only [hk, ↓reduceDIte]
      rw [hc2]
    · simp only [hk, ↓reduceDIte]
      have hkM : k.1 + 1 = M := by omega
      have hsucc : finSuccMod hN2 (Fin.castAdd M k) = ⟨M, by omega⟩ := by
        ext; dsimp [finSuccMod, Fin.val_castAdd]
        rw [hkM]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsucc]
      have hnotM : ¬ (M < M) := lt_irrefl M
      have hc2 : c_tot ⟨M, by omega⟩ = c₂ ⟨M - 1, by omega⟩ := by
        dsimp only [c_tot]; simp only [hnotM, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      have hpt1 : gridPt M hM (k.1 + 1) k.2 = 1 := by
        ext; dsimp [gridPt]; rw [hkM, div_self hM_r.ne']
      rw [hc2, hpt1, γ₁.target]
  let revM : Fin M ≃ Fin M :=
    { toFun := fun k => ⟨M - 1 - k.1, by omega⟩
      invFun := fun k => ⟨M - 1 - k.1, by omega⟩
      left_inv := fun k => by ext; dsimp; omega
      right_inv := fun k => by ext; dsimp; omega }
  have hsum2 :
      (∑ k : Fin M, C.g (c_tot (Fin.natAdd M k))
        (c_tot (finSuccMod hN2 (Fin.natAdd M k)))
        (Γ (gridPt (M + M) hN2 ((Fin.natAdd M k).1 + 1) (Fin.natAdd M k).2))) =
      C.g (c₂ ⟨0, hM⟩) (c₁ ⟨0, hM⟩) x₀ -
      (∑ r : Fin M,
        if hr : r.1 + 1 < M then
          C.g (c₂ r) (c₂ ⟨r.1 + 1, hr⟩) (γ₂ (gridPt M hM (r.1 + 1) r.2))
        else 0) := by
    have hterm2 : ∀ k : Fin M,
        C.g (c_tot (Fin.natAdd M k))
          (c_tot (finSuccMod hN2 (Fin.natAdd M k)))
          (Γ (gridPt (M + M) hN2 ((Fin.natAdd M k).1 + 1) (Fin.natAdd M k).2)) =
        if hk : k.1 + 1 < M then
          - C.g (c₂ ⟨M - 2 - k.1, by omega⟩) (c₂ ⟨M - 1 - k.1, by omega⟩)
              (γ₂ (gridPt M hM (M - 1 - k.1) (by omega)))
        else
          C.g (c₂ ⟨0, hM⟩) (c₁ ⟨0, hM⟩) x₀ := by
      intro k
      have hnot_lt : ¬ (M + k.1 < M) := by omega
      have hc1 : c_tot (Fin.natAdd M k) = c₂ ⟨M - 1 - k.1, by omega⟩ := by
        dsimp only [c_tot, Fin.val_natAdd]; simp only [hnot_lt, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      have hpt_eq : gridPt (M + M) hN2 ((Fin.natAdd M k).1 + 1) (Fin.natAdd M k).2 =
          gridPt (M + M) hN2 (M + k.1 + 1) (by omega) := rfl
      rw [hc1, hpt_eq, hΓ_right k]
      by_cases hk : k.1 + 1 < M
      · simp only [hk, ↓reduceDIte]
        have hsucc : finSuccMod hN2 (Fin.natAdd M k) = ⟨M + k.1 + 1, by omega⟩ := by
          ext; dsimp [finSuccMod, Fin.val_natAdd]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hsucc]
        have hnot2 : ¬ (M + k.1 + 1 < M) := by omega
        have hc2 : c_tot ⟨M + k.1 + 1, by omega⟩ = c₂ ⟨M - 2 - k.1, by omega⟩ := by
          dsimp only [c_tot]; simp only [hnot2, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        rw [hc2]
        have hm1 : γ₂ (gridPt M hM (M - 1 - k.1) (by omega)) ∈ C.W (c₂ ⟨M - 2 - k.1, by omega⟩) := by
          have hr := R₂.mem_right (⟨M - 2 - k.1, by omega⟩ : Fin M)
          dsimp only [R₂] at hr
          have heq : M - 2 - k.1 + 1 = M - 1 - k.1 := by omega
          have hpt : gridPt M hM (M - 2 - k.1 + 1) (by omega) = gridPt M hM (M - 1 - k.1) (by omega) := by
            ext; simp [gridPt, heq]
          rwa [hpt] at hr
        have hm2 : γ₂ (gridPt M hM (M - 1 - k.1) (by omega)) ∈ C.W (c₂ ⟨M - 1 - k.1, by omega⟩) :=
          R₂.mem_left (⟨M - 1 - k.1, by omega⟩ : Fin M)
        exact C.g_neg hm1 hm2
      · simp only [hk, ↓reduceDIte]
        have hkM : k.1 + 1 = M := by omega
        have hsucc : finSuccMod hN2 (Fin.natAdd M k) = ⟨0, hN2⟩ := by
          ext; dsimp [finSuccMod, Fin.val_natAdd]
          have : M + k.1 + 1 = M + M := by omega
          rw [this, Nat.mod_self]
        rw [hsucc]
        have hc2 : c_tot ⟨0, hN2⟩ = c₁ ⟨0, hM⟩ := by
          dsimp only [c_tot]; simp only [hM, ↓reduceDIte]
        have hidx0 : (⟨M - 1 - k.1, by omega⟩ : Fin M) = ⟨0, hM⟩ := by ext; dsimp; omega
        have hpt0 : gridPt M hM (M - 1 - k.1) (by omega) = 0 := by
          ext; dsimp [gridPt]; rw [show M - 1 - k.1 = 0 by omega]; simp
        rw [hc2, hidx0, hpt0, γ₂.source]
    simp_rw [hterm2]
    rw [← Equiv.sum_comp revM]
    have hrev_split :
        (∑ s : Fin M,
          if hk : (revM s).1 + 1 < M then
            - C.g (c₂ ⟨M - 2 - (revM s).1, by omega⟩) (c₂ ⟨M - 1 - (revM s).1, by omega⟩)
                (γ₂ (gridPt M hM (M - 1 - (revM s).1) (by omega)))
          else
            C.g (c₂ ⟨0, hM⟩) (c₁ ⟨0, hM⟩) x₀) =
        C.g (c₂ ⟨0, hM⟩) (c₁ ⟨0, hM⟩) x₀ +
        ∑ s : Fin M,
          if hs : 0 < s.1 then
            - C.g (c₂ ⟨s.1 - 1, by omega⟩) (c₂ s) (γ₂ (gridPt M hM s.1 s.2.le))
          else 0 := by
      have h0_split : ∀ s : Fin M,
          (if hk : (revM s).1 + 1 < M then
            - C.g (c₂ ⟨M - 2 - (revM s).1, by omega⟩) (c₂ ⟨M - 1 - (revM s).1, by omega⟩)
                (γ₂ (gridPt M hM (M - 1 - (revM s).1) (by omega)))
           else C.g (c₂ ⟨0, hM⟩) (c₁ ⟨0, hM⟩) x₀) =
          (if s = (⟨0, hM⟩ : Fin M) then C.g (c₂ ⟨0, hM⟩) (c₁ ⟨0, hM⟩) x₀ else 0) +
          (if hs : 0 < s.1 then
            - C.g (c₂ ⟨s.1 - 1, by omega⟩) (c₂ s) (γ₂ (gridPt M hM s.1 s.2.le))
           else 0) := fun s => by
        by_cases hs0 : s.1 = 0
        · have hs_eq : s = (⟨0, hM⟩ : Fin M) := Fin.ext hs0
          have hnot : ¬ ((revM s).1 + 1 < M) := by dsimp [revM]; omega
          have hnot_pos : ¬ (0 < s.1) := by omega
          simp only [hnot, hnot_pos, ↓reduceDIte]
          rw [hs_eq]; simp
        · have hs_pos : 0 < s.1 := Nat.pos_of_ne_zero hs0
          have hs_ne : s ≠ (⟨0, hM⟩ : Fin M) := fun h => hs0 (congrArg Fin.val h)
          have hlt : (revM s).1 + 1 < M := by dsimp [revM]; omega
          simp only [hlt, hs_ne, ↓reduceIte, hs_pos, ↓reduceDIte, zero_add]
          have h1 : (⟨M - 2 - (revM s).1, by omega⟩ : Fin M) = ⟨s.1 - 1, by omega⟩ := by
            ext; dsimp [revM]; omega
          have h2 : (⟨M - 1 - (revM s).1, by omega⟩ : Fin M) = s := by
            ext; dsimp [revM]; omega
          have h3 : gridPt M hM (M - 1 - (revM s).1) (by omega) = gridPt M hM s.1 s.2.le := by
            ext; dsimp [gridPt, revM]
            have : M - 1 - (M - 1 - s.1) = s.1 := by omega
            rw [this]
          rw [h1, h2, h3]
      simp_rw [h0_split]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨0, hM⟩ : Fin M)]
      simp
    rw [hrev_split, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    rw [← Equiv.sum_comp (finSuccModEquiv M hM)]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r.1 + 1 < M
    · have hmod : (finSuccModEquiv M hM r).1 = r.1 + 1 := Nat.mod_eq_of_lt hr
      have hpos : 0 < (finSuccModEquiv M hM r).1 := by rw [hmod]; omega
      simp only [hpos, hr, ↓reduceDIte]
      have h1 : (⟨(finSuccModEquiv M hM r).1 - 1, by omega⟩ : Fin M) = r := by
        ext; dsimp; rw [hmod]; omega
      have h2 : finSuccModEquiv M hM r = ⟨r.1 + 1, hr⟩ := by ext; exact hmod
      have h3 : gridPt M hM (finSuccModEquiv M hM r).1 (finSuccModEquiv M hM r).2.le =
          gridPt M hM (r.1 + 1) r.2 := by ext; dsimp [gridPt]; rw [hmod]
      rw [h1, h3, h2]
    · have hrM : r.1 + 1 = M := by omega
      have hmod : (finSuccModEquiv M hM r).1 = 0 := by
        change (r.1 + 1) % M = 0; rw [hrM, Nat.mod_self]
      have hnot_pos : ¬ (0 < (finSuccModEquiv M hM r).1) := by rw [hmod]; exact lt_irrefl 0
      simp only [hnot_pos, hr, ↓reduceDIte, neg_zero]
  rw [hsum1, hsum2] at hloop0
  have hsum1_split :
      (∑ k : Fin M,
        if hk : k.1 + 1 < M then
          C.g (c₁ k) (c₁ ⟨k.1 + 1, hk⟩) (γ₁ (gridPt M hM (k.1 + 1) k.2))
        else
          C.g (c₁ k) (c₂ ⟨M - 1, by omega⟩) x) =
      (∑ k : Fin M,
        if hk : k.1 + 1 < M then
          C.g (c₁ k) (c₁ ⟨k.1 + 1, hk⟩) (γ₁ (gridPt M hM (k.1 + 1) k.2))
        else
          C.g (c₁ k) i x) +
      (C.g i j x - C.g (c₂ ⟨M - 1, by omega⟩) j x) := by
    have hpt_x1 : x ∈ C.W (c₁ ⟨M - 1, by omega⟩) := by
      have hm := R₁.mem_right (⟨M - 1, by omega⟩ : Fin M)
      dsimp only [R₁] at hm
      have h1 : gridPt M hM (M - 1 + 1) (by omega) = 1 := by
        ext; dsimp [gridPt]; rw [show M - 1 + 1 = M by omega, div_self hM_r.ne']
      rwa [h1, γ₁.target] at hm
    have hpt_x2 : x ∈ C.W (c₂ ⟨M - 1, by omega⟩) := by
      have hm := R₂.mem_right (⟨M - 1, by omega⟩ : Fin M)
      dsimp only [R₂] at hm
      have h1 : gridPt M hM (M - 1 + 1) (by omega) = 1 := by
        ext; dsimp [gridPt]; rw [show M - 1 + 1 = M by omega, div_self hM_r.ne']
      rwa [h1, γ₂.target] at hm
    have hcoc1 := C.g_cocycle (c₁ ⟨M - 1, by omega⟩) i (c₂ ⟨M - 1, by omega⟩) x
      ⟨⟨hpt_x1, hxi⟩, hpt_x2⟩
    have hcoc2 := C.g_cocycle i j (c₂ ⟨M - 1, by omega⟩) x ⟨⟨hxi, hxj⟩, hpt_x2⟩
    have hneg2 := C.g_neg hpt_x2 hxj
    have hterm : ∀ k : Fin M,
        (if hk : k.1 + 1 < M then
          C.g (c₁ k) (c₁ ⟨k.1 + 1, hk⟩) (γ₁ (gridPt M hM (k.1 + 1) k.2))
         else C.g (c₁ k) (c₂ ⟨M - 1, by omega⟩) x) =
        (if hk : k.1 + 1 < M then
          C.g (c₁ k) (c₁ ⟨k.1 + 1, hk⟩) (γ₁ (gridPt M hM (k.1 + 1) k.2))
         else C.g (c₁ k) i x) +
        (if k = (⟨M - 1, by omega⟩ : Fin M) then
          C.g i j x - C.g (c₂ ⟨M - 1, by omega⟩) j x else 0) := by
      intro k
      by_cases hk : k.1 + 1 < M
      · have hne : k ≠ (⟨M - 1, by omega⟩ : Fin M) := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [hk, ↓reduceDIte, hne, ↓reduceIte, add_zero]
      · have hkeq : k = (⟨M - 1, by omega⟩ : Fin M) := by ext; dsimp; omega
        simp only [hk, ↓reduceDIte]
        simp only [hkeq, ↓reduceIte]
        rw [← hcoc1, ← hcoc2, hneg2]; abel
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨M - 1, by omega⟩ : Fin M)]
    simp
  have hx0_1 : x₀ ∈ C.W (c₁ ⟨0, hM⟩) := by
    have hm := R₁.mem_left (⟨0, hM⟩ : Fin M)
    dsimp only [R₁] at hm
    have h0 : gridPt M hM 0 hM.le = 0 := by ext; simp [gridPt]
    rwa [h0, γ₁.source] at hm
  have hx0_2 : x₀ ∈ C.W (c₂ ⟨0, hM⟩) := by
    have hm := R₂.mem_left (⟨0, hM⟩ : Fin M)
    dsimp only [R₂] at hm
    have h0 : gridPt M hM 0 hM.le = 0 := by ext; simp [gridPt]
    rwa [h0, γ₂.source] at hm
  have hcoc0 : C.g (c₂ ⟨0, hM⟩) (c₁ ⟨0, hM⟩) x₀ =
      C.g i₀ (c₁ ⟨0, hM⟩) x₀ - C.g i₀ (c₂ ⟨0, hM⟩) x₀ := by
    have hc := C.g_cocycle (c₂ ⟨0, hM⟩) i₀ (c₁ ⟨0, hM⟩) x₀ ⟨⟨hx0_2, hx₀⟩, hx0_1⟩
    have hn := C.g_neg hx0_2 hx₀
    rw [← hc, hn]; abel
  have hsum2_split :
      (∑ r : Fin M,
        if hr : r.1 + 1 < M then
          C.g (c₂ r) (c₂ ⟨r.1 + 1, hr⟩) (γ₂ (gridPt M hM (r.1 + 1) r.2))
        else C.g (c₂ r) j x) =
      (∑ r : Fin M,
        if hr : r.1 + 1 < M then
          C.g (c₂ r) (c₂ ⟨r.1 + 1, hr⟩) (γ₂ (gridPt M hM (r.1 + 1) r.2))
        else 0) +
      C.g (c₂ ⟨M - 1, by omega⟩) j x := by
    have hterm : ∀ r : Fin M,
        (if hr : r.1 + 1 < M then
          C.g (c₂ r) (c₂ ⟨r.1 + 1, hr⟩) (γ₂ (gridPt M hM (r.1 + 1) r.2))
         else C.g (c₂ r) j x) =
        (if hr : r.1 + 1 < M then
          C.g (c₂ r) (c₂ ⟨r.1 + 1, hr⟩) (γ₂ (gridPt M hM (r.1 + 1) r.2))
         else 0) +
        (if r = (⟨M - 1, by omega⟩ : Fin M) then C.g (c₂ ⟨M - 1, by omega⟩) j x else 0) := by
      intro r
      by_cases hr : r.1 + 1 < M
      · have hne : r ≠ (⟨M - 1, by omega⟩ : Fin M) := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [hr, ↓reduceDIte, hne, ↓reduceIte, add_zero]
      · have hreq : r = (⟨M - 1, by omega⟩ : Fin M) := by ext; dsimp; omega
        simp only [hr, ↓reduceDIte]
        simp only [hreq, ↓reduceIte, zero_add]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨M - 1, by omega⟩ : Fin M)]
    simp
  rw [hsum1_split, hcoc0] at hloop0
  have hrel : R₁.val - R₂.val + C.g i j x = 0 := by
    have h3 : R₁.val - R₂.val + C.g i j x =
        (∑ k : Fin M, if hk : k.1 + 1 < M then
          C.g (c₁ k) (c₁ ⟨k.1 + 1, hk⟩) (γ₁ (gridPt M hM (k.1 + 1) k.2))
         else C.g (c₁ k) i x) +
        (C.g i j x - C.g (c₂ ⟨M - 1, by omega⟩) j x) +
        ((C.g i₀ (c₁ ⟨0, hM⟩) x₀ - C.g i₀ (c₂ ⟨0, hM⟩) x₀) -
          (∑ r : Fin M, if hr : r.1 + 1 < M then
            C.g (c₂ r) (c₂ ⟨r.1 + 1, hr⟩) (γ₂ (gridPt M hM (r.1 + 1) r.2))
           else 0)) := by
      unfold CechPathWitness.val
      dsimp only [R₁, R₂]
      rw [hsum2_split]; abel
    rw [h3]; exact hloop0
  rw [hR₁_val, hR₂_val] at hrel
  calc C.g i j x = (P₁.val - P₂.val + C.g i j x) - (P₁.val - P₂.val) := by abel
    _ = 0 - (P₁.val - P₂.val) := by rw [hrel]
    _ = P₂.val - P₁.val := by abel

/-- **Global Čech 1-cocycle trivialization on a simply connected space:**
if `X` is simply connected (hence nonempty and path-connected) and every open set `C.W i` in the
cover is path-connected (`IsPathConnected (C.W i)`), then there exists `σ : ι → G` such that
`C.g i j x = σ j - σ i` for all `i, j : ι` and `x ∈ C.W i ∩ C.W j`. -/
theorem CechCocycle.exists_trivialization_of_simplyConnected
    {X ι G : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [AddCommGroup G]
    (C : CechCocycle X ι G) (hW_pc : ∀ i, IsPathConnected (C.W i)) :
    ∃ σ : ι → G, ∀ i j, ∀ x ∈ C.W i ∩ C.W j, C.g i j x = σ j - σ i := by
  have hne : Nonempty X := (inferInstance : PathConnectedSpace X).nonempty
  let x₀ : X := Classical.arbitrary X
  obtain ⟨i₀, hx₀⟩ := C.W_cover x₀
  -- For each `i : ι`, pick a representative point `p_i ∈ C.W i` and a witness `W_i`
  let p_rep : ι → X := fun i => (hW_pc i).nonempty.some
  have hp_mem : ∀ i, p_rep i ∈ C.W i := fun i => (hW_pc i).nonempty.some_mem
  let W_rep : ∀ i : ι, CechPathWitness C i₀ x₀ i (p_rep i) := fun i =>
    (exists_cechPathWitness C i₀ i (PathConnectedSpace.joined x₀ (p_rep i)).somePath).some
  let σ : ι → G := fun i => (W_rep i).val
  -- Key helper: for ANY `x ∈ C.W i` and ANY `P : CechPathWitness C i₀ x₀ i x`, `P.val = σ i`!
  have hval_eq : ∀ (i : ι) (x : X) (hx : x ∈ C.W i)
      (P : CechPathWitness C i₀ x₀ i x), P.val = σ i := by
    intro i x hx P
    -- Join `p_rep i` to `x` inside `C.W i`!
    obtain ⟨δ, hδ_in⟩ := (hW_pc i).joinedIn (p_rep i) (hp_mem i) x hx
    -- Extend `W_rep i` by one segment? Even simpler: subdivide `W_rep i` isn't needed — build a
    -- 2-piece path `(W_rep i).γ.trans δ` covered on `[0, 1/2]` by `(W_rep i).c` and on `[1/2, 1]` by `i`!
    let M : ℕ := (W_rep i).N
    have hM : 0 < M := (W_rep i).hN
    have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    let N2 : ℕ := M + M
    have hN2 : 0 < N2 := Nat.add_pos_left hM M
    have hN2_r : (N2 : ℝ) = 2 * (M : ℝ) := by dsimp [N2]; push_cast; ring
    let P_ext : CechPathWitness C i₀ x₀ i x :=
      { γ := (W_rep i).γ.trans δ
        N := N2
        hN := hN2
        c := fun m => if hm : m.1 < M then (W_rep i).c ⟨m.1, hm⟩ else i
        hcov := fun m t hlo hhi => by
          split_ifs with hm
          · have ht_half : (t : ℝ) ≤ 1 / 2 := by
              have h1 : ((m.1 : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hm
              have h2 : ((m.1 : ℝ) + 1) / (N2 : ℝ) ≤ 1 / 2 := by
                rw [hN2_r, div_le_iff₀ (by positivity)]; linarith
              exact hhi.trans h2
            change ((W_rep i).γ.trans δ) t ∈ _
            rw [Path.trans_apply]; simp only [ht_half, ↓reduceDIte]
            refine (W_rep i).hcov ⟨m.1, hm⟩ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ ?_ ?_
            · change (m.1 : ℝ) / M ≤ 2 * (t : ℝ)
              have h1 := hlo; rw [hN2_r, div_le_iff₀ (by positivity)] at h1
              rw [div_le_iff₀ hM_r]; linarith
            · change 2 * (t : ℝ) ≤ ((m.1 : ℝ) + 1) / M
              have h1 := hhi; rw [hN2_r, le_div_iff₀ (by positivity)] at h1
              rw [le_div_iff₀ hM_r]; linarith
          · by_cases ht_half : (t : ℝ) ≤ 1 / 2
            · have hm_ge : M ≤ m.1 := Nat.le_of_not_lt hm
              have ht_ge : 1 / 2 ≤ (t : ℝ) := by
                have h1 : (M : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast hm_ge
                have h2 : (1 : ℝ) / 2 ≤ (m.1 : ℝ) / (N2 : ℝ) := by
                  rw [hN2_r, le_div_iff₀ (by positivity)]; linarith
                exact h2.trans hlo
              have hteq : (t : ℝ) = 1 / 2 := le_antisymm ht_half ht_ge
              change ((W_rep i).γ.trans δ) t ∈ C.W i
              rw [Path.trans_apply]; simp only [ht_half, ↓reduceDIte]
              have h1 : (⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ : unitInterval) = 1 := by
                ext; change 2 * (t : ℝ) = 1; linarith
              rw [h1, (W_rep i).γ.target]; exact hp_mem i
            · rw [Path.trans_apply]; simp only [ht_half, ↓reduceDIte]
              exact hδ_in _ }
    have hPext_val : P_ext.val = σ i := by
      unfold CechPathWitness.val
      dsimp only [P_ext, σ]
      unfold CechPathWitness.val
      have hc0 : (if hm : (0 : ℕ) < M then (W_rep i).c ⟨0, hm⟩ else i) = (W_rep i).c ⟨0, hM⟩ := by
        simp [hM]
      rw [hc0]
      congr 1
      rw [Fin.sum_univ_add]
      have hsecond :
          (∑ k : Fin M,
            if hk : (Fin.natAdd M k).1 + 1 < N2 then
              C.g (if hm : (Fin.natAdd M k).1 < M then (W_rep i).c ⟨_, hm⟩ else i)
                  (if hm : (Fin.natAdd M k).1 + 1 < M then (W_rep i).c ⟨_, hm⟩ else i)
                  (((W_rep i).γ.trans δ) (gridPt N2 hN2 ((Fin.natAdd M k).1 + 1) (Fin.natAdd M k).2))
            else
              C.g (if hm : (Fin.natAdd M k).1 < M then (W_rep i).c ⟨_, hm⟩ else i) i x) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hn1 : ¬ ((Fin.natAdd M k).1 < M) := by dsimp; omega
        have hn2 : ¬ ((Fin.natAdd M k).1 + 1 < M) := by dsimp; omega
        simp only [hn1, hn2, ↓reduceDIte]
        by_cases hk : (Fin.natAdd M k).1 + 1 < N2
        · simp only [hk, ↓reduceDIte]
          have hmem := P_ext.mem_right (Fin.natAdd M k)
          dsimp only [P_ext] at hmem
          simp only [hn1, ↓reduceDIte] at hmem
          exact C.g_self i _ hmem
        · simp only [hk, ↓reduceDIte]
          exact C.g_self i x hx
      rw [hsecond, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkM : (Fin.castAdd M k).1 < M := k.2
      have hlt_N2 : (Fin.castAdd M k).1 + 1 < N2 := by dsimp [N2]; omega
      simp only [hlt_N2, hkM, ↓reduceDIte]
      have hk_cast : (⟨(Fin.castAdd M k).1, hkM⟩ : Fin M) = k := by ext; rfl
      have hle_half : (((Fin.castAdd M k).1 + 1 : ℕ) : ℝ) / (N2 : ℝ) ≤ 1 / 2 := by
        rw [hN2_r, div_le_iff₀ (by positivity)]
        have : (((Fin.castAdd M k).1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast k.2
        linarith
      have hpt_val : ((W_rep i).γ.trans δ) (gridPt N2 hN2 ((Fin.castAdd M k).1 + 1) (Fin.castAdd M k).2) =
          (W_rep i).γ (gridPt M hM (k.1 + 1) k.2) := by
        rw [Path.trans_apply]; simp only [gridPt, hle_half, ↓reduceDIte]
        apply congrArg (W_rep i).γ; ext
        change 2 * (((k.1 + 1 : ℕ) : ℝ) / (N2 : ℝ)) = ((k.1 + 1 : ℕ) : ℝ) / (M : ℝ)
        rw [hN2_r]; field_simp [hM_r.ne']
      rw [hk_cast, hpt_val]
      by_cases hk : k.1 + 1 < M
      · have hk' : (Fin.castAdd M k).1 + 1 < M := hk
        have hkW : k.1 + 1 < (W_rep i).N := hk
        simp only [hk', hkW, ↓reduceDIte]
        have hk_cast2 : (⟨(Fin.castAdd M k).1 + 1, hk'⟩ : Fin M) = ⟨k.1 + 1, hkW⟩ := by ext; rfl
        rw [hk_cast2]
      · have hk' : ¬ ((Fin.castAdd M k).1 + 1 < M) := hk
        have hkW : ¬ (k.1 + 1 < (W_rep i).N) := hk
        simp only [hk', hkW, ↓reduceDIte]
        have hk_eq : k.1 + 1 = M := by omega
        have hpt1 : gridPt M hM (k.1 + 1) k.2 = 1 := by
          ext; dsimp [gridPt]; rw [hk_eq, div_self hM_r.ne']
        rw [hpt1, (W_rep i).γ.target]
    have hdiff := cechPathWitness_diff_eq C hx₀ hx hx P P_ext
    rw [C.g_self i x hx, hPext_val] at hdiff
    exact (sub_eq_zero.mp hdiff.symm).symm
  refine ⟨σ, fun i j x hx => ?_⟩
  let γx : Path x₀ x := (PathConnectedSpace.joined x₀ x).somePath
  let Pi : CechPathWitness C i₀ x₀ i x := (exists_cechPathWitness C i₀ i γx).some
  let Pj : CechPathWitness C i₀ x₀ j x := (exists_cechPathWitness C i₀ j γx).some
  rw [cechPathWitness_diff_eq C hx₀ hx.1 hx.2 Pi Pj,
      hval_eq i x hx.1 Pi, hval_eq j x hx.2 Pj]

/-- Multiplicativity of `detPlane` under composition of continuous linear maps on `Plane`. -/
theorem detPlane_comp (A B : Plane →L[ℝ] Plane) :
    detPlane (A.comp B) = detPlane A * detPlane B := by
  have hAB : ∀ v : Plane, A (B v) = (B v).1 • A (1, 0) + (B v).2 • A (0, 1) := fun v => by
    have hv : B v = (B v).1 • ((1 : ℝ), (0 : ℝ)) + (B v).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  simp only [detPlane, ContinuousLinearMap.comp_apply, hAB,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem detPlane_id : detPlane (ContinuousLinearMap.id ℝ Plane) = 1 := by
  simp [detPlane]

theorem detPlane_conjPlane : detPlane conjPlane = -1 := by
  simp [detPlane, conjPlane]

theorem continuous_detPlane : Continuous (detPlane : (Plane →L[ℝ] Plane) → ℝ) := by
  unfold detPlane
  have he1 : Continuous (fun L : Plane →L[ℝ] Plane => L (1, 0)) :=
    (ContinuousLinearMap.apply ℝ Plane ((1 : ℝ), (0 : ℝ))).continuous
  have he2 : Continuous (fun L : Plane →L[ℝ] Plane => L (0, 1)) :=
    (ContinuousLinearMap.apply ℝ Plane ((0 : ℝ), (1 : ℝ))).continuous
  exact ((continuous_fst.comp he1).mul (continuous_snd.comp he2)).sub
    ((continuous_snd.comp he1).mul (continuous_fst.comp he2))

/-- Sign homomorphism `(ℝ \ {0}, *) → (ZMod 2, +)` mapping `x > 0` to `0` and `x < 0` to `1`. -/
def signZMod2 (x : ℝ) : ZMod 2 :=
  if 0 < x then 0 else 1

private theorem signZMod2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    signZMod2 (x * y) = signZMod2 x + signZMod2 y := by
  unfold signZMod2
  rcases lt_or_gt_of_ne hx with hxn | hxp <;> rcases lt_or_gt_of_ne hy with hyn | hyp
  · have hxy : 0 < x * y := mul_pos_of_neg_of_neg hxn hyn
    have hnx : ¬ (0 < x) := not_lt.mpr hxn.le
    have hny : ¬ (0 < y) := not_lt.mpr hyn.le
    simp only [hxy, hnx, hny, ↓reduceIte]; decide
  · have hxy : ¬ (0 < x * y) := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hxn.le hyp.le)
    have hnx : ¬ (0 < x) := not_lt.mpr hxn.le
    simp only [hxy, hnx, hyp, ↓reduceIte]; decide
  · have hxy : ¬ (0 < x * y) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hxp.le hyn.le)
    have hny : ¬ (0 < y) := not_lt.mpr hyn.le
    simp only [hxy, hxp, hny, ↓reduceIte]; decide
  · have hxy : 0 < x * y := mul_pos hxp hyp
    simp only [hxy, hxp, hyp, ↓reduceIte]; decide

/-- Index type of all `RegularSliceChart`s on `S.SliceInt`. -/
abbrev RegChartIdx (S : SmoothVacuumBlackHoleExterior) : Type _ :=
  Σ q₀ : S.SliceInt, RegularSliceChart S q₀

private theorem regChart_transition_contDiffAt {S : SmoothVacuumBlackHoleExterior}
    (i j : RegChartIdx S) {b : BReg S} (hb : b ∈ i.2.regChart.source ∩ j.2.regChart.source) :
    ContDiffAt ℝ ∞ (j.2.regChart ∘ i.2.regChart.symm) (i.2.regChart b) := by
  have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ i.2.regChart.symm (i.2.regChart b) :=
    contMDiffAt_symm_of_mem_maximalAtlas i.2.regChart_mem_maximalAtlas
      (i.2.regChart.map_source hb.1)
  have h2 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ j.2.regChart (i.2.regChart.symm (i.2.regChart b)) := by
    rw [i.2.regChart.left_inv hb.1]
    exact contMDiffAt_of_mem_maximalAtlas j.2.regChart_mem_maximalAtlas hb.2
  exact contMDiffAt_iff_contDiffAt.mp (h2.comp (i.2.regChart b) h1)

private theorem regChart_transition_comp_id {S : SmoothVacuumBlackHoleExterior}
    (i j k : RegChartIdx S) {b : BReg S}
    (hbi : b ∈ i.2.regChart.source) (hbj : b ∈ j.2.regChart.source) (hbk : b ∈ k.2.regChart.source) :
    (fderiv ℝ (k.2.regChart ∘ j.2.regChart.symm) (j.2.regChart b)).comp
      (fderiv ℝ (j.2.regChart ∘ i.2.regChart.symm) (i.2.regChart b)) =
    fderiv ℝ (k.2.regChart ∘ i.2.regChart.symm) (i.2.regChart b) := by
  have hcd1 := regChart_transition_contDiffAt i j ⟨hbi, hbj⟩
  have hcd2 := regChart_transition_contDiffAt j k ⟨hbj, hbk⟩
  have hd1 := hcd1.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (k.2.regChart ∘ j.2.regChart.symm)
      ((j.2.regChart ∘ i.2.regChart.symm) (i.2.regChart b)) := by
    simp only [Function.comp_apply, i.2.regChart.left_inv hbi]
    exact hcd2.differentiableAt (by simp)
  have hcomp := (hd2.hasFDerivAt.comp (i.2.regChart b) hd1.hasFDerivAt)
  have ho : IsOpen (i.2.regChart.target ∩ i.2.regChart.symm ⁻¹' j.2.regChart.source) :=
    i.2.regChart.continuousOn_invFun.isOpen_inter_preimage
      i.2.regChart.open_target j.2.regChart.open_source
  have hev : ((k.2.regChart ∘ j.2.regChart.symm) ∘ (j.2.regChart ∘ i.2.regChart.symm)) =ᶠ[𝓝 (i.2.regChart b)]
      (k.2.regChart ∘ i.2.regChart.symm) := by
    filter_upwards [ho.mem_nhds ⟨i.2.regChart.map_source hbi,
      by simp [i.2.regChart.left_inv hbi, hbj]⟩] with w ⟨_, hwj⟩
    simp only [Function.comp_apply]
    rw [j.2.regChart.left_inv hwj]
  have hfd_ik := hcomp.congr_of_eventuallyEq hev.symm
  simpa [i.2.regChart.left_inv hbi] using hfd_ik.fderiv.symm

private theorem regChart_transition_self_fderiv {S : SmoothVacuumBlackHoleExterior}
    (i : RegChartIdx S) {b : BReg S} (hbi : b ∈ i.2.regChart.source) :
    fderiv ℝ (i.2.regChart ∘ i.2.regChart.symm) (i.2.regChart b) =
      ContinuousLinearMap.id ℝ Plane := by
  have hev : (i.2.regChart ∘ i.2.regChart.symm) =ᶠ[𝓝 (i.2.regChart b)] id := by
    filter_upwards [i.2.regChart.open_target.mem_nhds (i.2.regChart.map_source hbi)] with w hw
    exact i.2.regChart.right_inv hw
  exact ((hasFDerivAt_id (i.2.regChart b)).congr_of_eventuallyEq hev).fderiv

private theorem regChart_transition_det_ne_zero {S : SmoothVacuumBlackHoleExterior}
    (i j : RegChartIdx S) {b : BReg S} (hb : b ∈ i.2.regChart.source ∩ j.2.regChart.source) :
    detPlane (fderiv ℝ (j.2.regChart ∘ i.2.regChart.symm) (i.2.regChart b)) ≠ 0 := by
  have hcomp := regChart_transition_comp_id i j i hb.1 hb.2 hb.1
  rw [regChart_transition_self_fderiv i hb.1] at hcomp
  have hdet := congrArg detPlane hcomp
  rw [detPlane_comp, detPlane_id] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

/-- The `ZMod 2` orientation Čech 1-cocycle on `BReg S`. -/
def orientCocycleBReg (S : SmoothVacuumBlackHoleExterior) :
    CechCocycle (BReg S) (RegChartIdx S) (ZMod 2) where
  W i := i.2.regChart.source
  W_open i := i.2.regChart.open_source
  W_cover b := by
    have hmem := mem_chart_source Plane b
    obtain ⟨q₀, C, heq⟩ := chart_mem_atlas Plane b
    exact ⟨⟨q₀, C⟩, heq ▸ hmem⟩
  g i j b := signZMod2 (detPlane (fderiv ℝ (j.2.regChart ∘ i.2.regChart.symm) (i.2.regChart b)))
  g_locConst i j b hb := by
    let φ : BReg S → ℝ := fun x =>
      detPlane (fderiv ℝ (j.2.regChart ∘ i.2.regChart.symm) (i.2.regChart x))
    have hcd := regChart_transition_contDiffAt i j hb
    have hfd_cont : ContinuousAt (fderiv ℝ (j.2.regChart ∘ i.2.regChart.symm)) (i.2.regChart b) :=
      (hcd.continuousAt_fderiv (by simp))
    have hchart_cont : ContinuousAt i.2.regChart b :=
      i.2.regChart.continuousOn_toFun.continuousAt (i.2.regChart.open_source.mem_nhds hb.1)
    have hφ_cont : ContinuousAt φ b :=
      continuous_detPlane.continuousAt.comp (hfd_cont.comp hchart_cont)
    have hne : φ b ≠ 0 := regChart_transition_det_ne_zero i j hb
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev : ∀ᶠ x in 𝓝 b, x ∈ i.2.regChart.source ∩ j.2.regChart.source ∧ φ x < 0 :=
        Filter.inter_mem ((i.2.regChart.open_source.inter j.2.regChart.open_source).mem_nhds hb)
          (hφ_cont.eventually (Iio_mem_nhds hneg))
      obtain ⟨U, hU_sub, hUo, hbU⟩ := mem_nhds_iff.mp hev
      refine ⟨U, hUo, hbU, fun x hx => (hU_sub hx).1, fun x hx => ?_⟩
      have hx_neg : ¬ (0 < φ x) := not_lt.mpr (hU_sub hx).2.le
      have hb_neg : ¬ (0 < φ b) := not_lt.mpr hneg.le
      simp [signZMod2, φ, hx_neg, hb_neg]
    · have hev : ∀ᶠ x in 𝓝 b, x ∈ i.2.regChart.source ∩ j.2.regChart.source ∧ 0 < φ x :=
        Filter.inter_mem ((i.2.regChart.open_source.inter j.2.regChart.open_source).mem_nhds hb)
          (hφ_cont.eventually (Ioi_mem_nhds hpos))
      obtain ⟨U, hU_sub, hUo, hbU⟩ := mem_nhds_iff.mp hev
      refine ⟨U, hUo, hbU, fun x hx => (hU_sub hx).1, fun x hx => ?_⟩
      have hx_pos : 0 < φ x := (hU_sub hx).2
      simp [signZMod2, φ, hx_pos, hpos]
  g_self i b hbi := by
    rw [regChart_transition_self_fderiv i hbi, detPlane_id]
    simp [signZMod2]
  g_cocycle i j k b hb := by
    rw [← regChart_transition_comp_id i j k hb.1.1 hb.1.2 hb.2, detPlane_comp,
        signZMod2_mul (regChart_transition_det_ne_zero j k ⟨hb.1.2, hb.2⟩)
          (regChart_transition_det_ne_zero i j hb.1)]
    abel

theorem isPathConnected_regChart_source {S : SmoothVacuumBlackHoleExterior}
    (i : RegChartIdx S) : IsPathConnected i.2.regChart.source := by
  have hconv : Convex ℝ {w : Plane | w.1 ^ 2 + w.2 ^ 2 < i.2.δ ^ 2} := by
    intro x hx y hy a b ha hb hab
    change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 < i.2.δ ^ 2
    have hid : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) -
        ((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2) =
        a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    have hnn : 0 ≤ a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
    have hstrict : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) < i.2.δ ^ 2 := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simpa using hy
      · rcases hb.eq_or_lt with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          rw [ha1]; simpa using hx
        · have h1 : a * (x.1 ^ 2 + x.2 ^ 2) < a * i.2.δ ^ 2 := mul_lt_mul_of_pos_left hx ha_pos
          have h2 : b * (y.1 ^ 2 + y.2 ^ 2) < b * i.2.δ ^ 2 := mul_lt_mul_of_pos_left hy hb_pos
          nlinarith
    linarith
  have hne : ({w : Plane | w.1 ^ 2 + w.2 ^ 2 < i.2.δ ^ 2}).Nonempty :=
    ⟨(0, 0), by simp [sq_pos_of_pos i.2.δ_pos]⟩
  have hpc_tgt : IsPathConnected i.2.regChart.target := by
    rw [i.2.regChart_target]
    exact hconv.isPathConnected hne
  have himg : i.2.regChart.symm '' i.2.regChart.target = i.2.regChart.source :=
    i.2.regChart.symm_image_target_eq_source
  rw [← himg]
  exact hpc_tgt.image' i.2.regChart.continuousOn_invFun

/-- Global `ZMod 2` orientation assignment on all `RegularSliceChart`s of `S`. -/
def orientTrivBReg (S : SmoothVacuumBlackHoleExterior) : RegChartIdx S → ZMod 2 :=
  ((orientCocycleBReg S).exists_trivialization_of_simplyConnected
    (fun i => isPathConnected_regChart_source i)).choose

private theorem orientTrivBReg_spec (S : SmoothVacuumBlackHoleExterior)
    (i j : RegChartIdx S) {b : BReg S} (hb : b ∈ i.2.regChart.source ∩ j.2.regChart.source) :
    signZMod2 (detPlane (fderiv ℝ (j.2.regChart ∘ i.2.regChart.symm) (i.2.regChart b))) =
      orientTrivBReg S j - orientTrivBReg S i :=
  ((orientCocycleBReg S).exists_trivialization_of_simplyConnected
    (fun k => isPathConnected_regChart_source k)).choose_spec i j b hb

/-- Whether `C.regChart` must be reflected via `conjPlane` to lie in the global positive
orientation class of `BReg S`. -/
def RegularSliceChart.orientFlip {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) : Bool :=
  decide (orientTrivBReg S ⟨q₀, C⟩ ≠ 0)

/-- Conditional reflection `(u, v) ↦ (u, -v)` on `Plane`. -/
def RegularSliceChart.posFlip {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) : Plane →L[ℝ] Plane :=
  if C.orientFlip then conjPlane else ContinuousLinearMap.id ℝ Plane

theorem RegularSliceChart.posFlip_invol {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (w : Plane) : C.posFlip (C.posFlip w) = w := by
  unfold RegularSliceChart.posFlip
  split_ifs
  · ext <;> simp [conjPlane]
  · rfl

theorem RegularSliceChart.posFlip_norm_sq {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (w : Plane) :
    (C.posFlip w).1 ^ 2 + (C.posFlip w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
  unfold RegularSliceChart.posFlip
  split_ifs <;> simp [conjPlane]

theorem RegularSliceChart.detPlane_posFlip {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) :
    detPlane C.posFlip = if C.orientFlip then -1 else 1 := by
  unfold RegularSliceChart.posFlip
  split_ifs with h
  · exact detPlane_conjPlane
  · exact detPlane_id

/-- Global `OpenPartialHomeomorph Plane Plane` implementing `conjPlane` on the disk of radius `δ`. -/
def conjDiskHomeo (δ : ℝ) : OpenPartialHomeomorph Plane Plane where
  toFun := conjPlane
  invFun := conjPlane
  source := {w : Plane | w.1 ^ 2 + w.2 ^ 2 < δ ^ 2}
  target := {w : Plane | w.1 ^ 2 + w.2 ^ 2 < δ ^ 2}
  map_source' w hw := by simpa [conjPlane] using hw
  map_target' w hw := by simpa [conjPlane] using hw
  left_inv' w _ := by ext <;> simp [conjPlane]
  right_inv' w _ := by ext <;> simp [conjPlane]
  open_source := isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  open_target := isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  continuousOn_toFun := conjPlane.continuous.continuousOn
  continuousOn_invFun := conjPlane.continuous.continuousOn

/-- Positively oriented coordinate chart `C.posChart : OpenPartialHomeomorph (BReg S) Plane`. -/
def RegularSliceChart.posChart {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) : OpenPartialHomeomorph (BReg S) Plane :=
  if C.orientFlip then C.regChart.trans (conjDiskHomeo C.δ) else C.regChart

theorem RegularSliceChart.posChart_apply {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (b : BReg S) :
    C.posChart b = C.posFlip (C.regChart b) := by
  unfold RegularSliceChart.posChart RegularSliceChart.posFlip
  split_ifs <;> rfl

theorem RegularSliceChart.posChart_symm_apply {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (w : Plane) :
    C.posChart.symm w = C.regChart.symm (C.posFlip w) := by
  unfold RegularSliceChart.posChart RegularSliceChart.posFlip
  split_ifs <;> rfl

theorem RegularSliceChart.posChart_source {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) :
    C.posChart.source = C.regChart.source := by
  unfold RegularSliceChart.posChart
  split_ifs with h
  · ext b
    simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun hb => hb.1, fun hb => ⟨hb, C.regChart.map_source hb⟩⟩
  · rfl

theorem RegularSliceChart.posChart_target {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) :
    C.posChart.target = {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2} := by
  unfold RegularSliceChart.posChart
  split_ifs with h
  · ext w
    simp only [OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage]
    have ht : (conjDiskHomeo C.δ).target = {z : Plane | z.1 ^ 2 + z.2 ^ 2 < C.δ ^ 2} := rfl
    have hs : ∀ z : Plane, (conjDiskHomeo C.δ).symm z = conjPlane z := fun _ => rfl
    rw [ht, C.regChart_target, hs]
    change (w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 ∧ w.1 ^ 2 + (-w.2) ^ 2 < C.δ ^ 2) ↔ w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2
    simp
  · exact C.regChart_target

theorem RegularSliceChart.posChart_center_mem {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (hb : qInt S q₀ ∈ BRegSet S) :
    (⟨qInt S q₀, hb⟩ : BReg S) ∈ C.posChart.source := by
  rw [C.posChart_source]; exact C.regChart_center_mem hb

theorem RegularSliceChart.posChart_center {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (hb : qInt S q₀ ∈ BRegSet S) :
    C.posChart ⟨qInt S q₀, hb⟩ = (0, 0) := by
  rw [C.posChart_apply]
  have hm1 : C.m = 1 := regularSliceChart_m_eq_one C
  have h0 : C.regChart ⟨qInt S q₀, hb⟩ = (0, 0) := C.freeChart_center hm1
  rw [h0]; exact map_zero C.posFlip

theorem RegularSliceChart.posChart_mem_maximalAtlas {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} (C : RegularSliceChart S q₀) :
    C.posChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ (BReg S) := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro b hb
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ C.regChart b :=
      contMDiffAt_of_mem_maximalAtlas C.regChart_mem_maximalAtlas (by rwa [C.posChart_source] at hb)
    exact ((C.posFlip.contDiff.contMDiff.contMDiffAt.comp b h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => C.posChart_apply x)).contMDiffWithinAt
  · intro w hw
    have hfw : C.posFlip w ∈ C.regChart.target := by
      rw [C.regChart_target]
      change (C.posFlip w).1 ^ 2 + (C.posFlip w).2 ^ 2 < C.δ ^ 2
      rw [C.posFlip_norm_sq]
      rwa [C.posChart_target] at hw
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ C.regChart.symm (C.posFlip w) :=
      contMDiffAt_symm_of_mem_maximalAtlas C.regChart_mem_maximalAtlas hfw
    exact ((h1.comp w C.posFlip.contDiff.contMDiff.contMDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => C.posChart_symm_apply z)).contMDiffWithinAt

/-- **Global positive transition Jacobian theorem on `BReg S`:**
all transition maps between `posChart`s have strictly positive Jacobian determinant. -/
theorem posChart_transition_det_pos {S : SmoothVacuumBlackHoleExterior}
    {q₁ q₂ : S.SliceInt} (C₁ : RegularSliceChart S q₁) (C₂ : RegularSliceChart S q₂)
    {b : BReg S} (hb : b ∈ C₁.posChart.source ∩ C₂.posChart.source) :
    0 < detPlane (fderiv ℝ (C₂.posChart ∘ C₁.posChart.symm) (C₁.posChart b)) := by
  have hb' : b ∈ C₁.regChart.source ∩ C₂.regChart.source := by
    rwa [C₁.posChart_source, C₂.posChart_source] at hb
  have heq : (C₂.posChart ∘ C₁.posChart.symm : Plane → Plane) =
      C₂.posFlip ∘ (C₂.regChart ∘ C₁.regChart.symm) ∘ C₁.posFlip := by
    funext w; simp [C₂.posChart_apply, C₁.posChart_symm_apply]
  have hcd12 := regChart_transition_contDiffAt ⟨q₁, C₁⟩ ⟨q₂, C₂⟩ hb'
  have hw_flip : C₁.posFlip (C₁.posChart b) = C₁.regChart b := by
    rw [C₁.posChart_apply, C₁.posFlip_invol]
  have hd12 : HasFDerivAt (C₂.regChart ∘ C₁.regChart.symm)
      (fderiv ℝ (C₂.regChart ∘ C₁.regChart.symm) (C₁.regChart b))
      (C₁.posFlip (C₁.posChart b)) := by
    rw [hw_flip]; exact (hcd12.differentiableAt (by simp)).hasFDerivAt
  have hfd_tot : HasFDerivAt (C₂.posChart ∘ C₁.posChart.symm)
      (C₂.posFlip.comp ((fderiv ℝ (C₂.regChart ∘ C₁.regChart.symm) (C₁.regChart b)).comp C₁.posFlip))
      (C₁.posChart b) := by
    rw [heq]
    exact C₂.posFlip.hasFDerivAt.comp (C₁.posChart b)
      (hd12.comp (C₁.posChart b) C₁.posFlip.hasFDerivAt)
  rw [hfd_tot.fderiv, detPlane_comp, detPlane_comp, C₁.detPlane_posFlip, C₂.detPlane_posFlip]
  have hspec := orientTrivBReg_spec S ⟨q₁, C₁⟩ ⟨q₂, C₂⟩ hb'
  have hne := regChart_transition_det_ne_zero ⟨q₁, C₁⟩ ⟨q₂, C₂⟩ hb'
  set Jdet := detPlane (fderiv ℝ (C₂.regChart ∘ C₁.regChart.symm) (C₁.regChart b))
  have hC1 : C₁.orientFlip = decide (orientTrivBReg S ⟨q₁, C₁⟩ ≠ 0) := rfl
  have hC2 : C₂.orientFlip = decide (orientTrivBReg S ⟨q₂, C₂⟩ ≠ 0) := rfl
  rw [hC1, hC2]
  change (0 : ℝ) <
    (if decide (orientTrivBReg S ⟨q₂, C₂⟩ ≠ 0) = true then (-1 : ℝ) else 1) *
    (Jdet * (if decide (orientTrivBReg S ⟨q₁, C₁⟩ ≠ 0) = true then (-1 : ℝ) else 1))
  generalize hs1 : orientTrivBReg S ⟨q₁, C₁⟩ = σ₁ at hspec ⊢
  generalize hs2 : orientTrivBReg S ⟨q₂, C₂⟩ = σ₂ at hspec ⊢
  have hzmod2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z
    · left; rfl
    · right; rfl
  rcases hzmod2 σ₁ with rfl | rfl <;> rcases hzmod2 σ₂ with rfl | rfl
  · have h0 : signZMod2 Jdet = 0 := by rw [hspec]; decide
    have hpos : 0 < Jdet := by
      by_contra hle
      have : signZMod2 Jdet = 1 := by simp [signZMod2, hle]
      rw [h0] at this; exact absurd this (by decide)
    have hd0 : decide ((0 : ZMod 2) ≠ 0) = false := by decide
    rw [hd0]; simpa using hpos
  · have h1 : signZMod2 Jdet = 1 := by rw [hspec]; decide
    have hneg : Jdet < 0 := by
      rcases lt_or_gt_of_ne hne with hn | hp
      · exact hn
      · have : signZMod2 Jdet = 0 := by simp [signZMod2, hp]
        rw [h1] at this; exact absurd this (by decide)
    have hd0 : decide ((0 : ZMod 2) ≠ 0) = false := by decide
    have hd1 : decide ((1 : ZMod 2) ≠ 0) = true := by decide
    rw [hd0, hd1]; simp only [↓reduceIte, Bool.false_eq_true]; linarith
  · have h1 : signZMod2 Jdet = 1 := by rw [hspec]; decide
    have hneg : Jdet < 0 := by
      rcases lt_or_gt_of_ne hne with hn | hp
      · exact hn
      · have : signZMod2 Jdet = 0 := by simp [signZMod2, hp]
        rw [h1] at this; exact absurd this (by decide)
    have hd0 : decide ((0 : ZMod 2) ≠ 0) = false := by decide
    have hd1 : decide ((1 : ZMod 2) ≠ 0) = true := by decide
    rw [hd0, hd1]; simp only [↓reduceIte, Bool.false_eq_true]; linarith
  · have h0 : signZMod2 Jdet = 0 := by rw [hspec]; decide
    have hpos : 0 < Jdet := by
      by_contra hle
      have : signZMod2 Jdet = 1 := by simp [signZMod2, hle]
      rw [h0] at this; exact absurd this (by decide)
    have hd1 : decide ((1 : ZMod 2) ≠ 0) = true := by decide
    rw [hd1]; simp only [↓reduceIte]; linarith

end CechOrientation

/-! ## Section 2: Canonical Quotient Riemannian Metric `riemBReg` & Area 2-Form `areaBReg` -/

section QuotientMetricAndArea

/-- Smooth pairing helper along a smooth map `f : Plane → M` into a manifold carrying a
`PseudoRiemannianMetric`. -/
private theorem pair_along_plane_contDiffAt {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : PseudoRiemannianMetric 𝓘(ℝ, E) M) {f : Plane → M} {w₀ : Plane}
    (hf : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, E) ∞ f w₀)
    {U V : (w : Plane) → TangentSpace 𝓘(ℝ, E) (f w)}
    (hU : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, E)).tangent ∞
      (fun w => TotalSpace.mk' E (f w) (U w)) w₀)
    (hV : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, E)).tangent ∞
      (fun w => TotalSpace.mk' E (f w) (V w)) w₀) :
    ContDiffAt ℝ ∞ (fun w : Plane => g.form (f w) (U w) (V w)) w₀ := by
  let p₀ := f w₀
  let c := chartAt E p₀
  have hp₀ : p₀ ∈ c.source := mem_chart_source E p₀
  have hc_max : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas E p₀)
  have hfc_nhds : ∀ᶠ w in 𝓝 w₀, f w ∈ c.source :=
    hf.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp₀)
  have hm_sm := AtlasChart.metricInChart_smooth g c hc_max
  have hcf_cd : ContDiffAt ℝ ∞ (c ∘ f) w₀ := by
    have hc_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c p₀ := contMDiffAt_of_mem_maximalAtlas hc_max hp₀
    exact contMDiffAt_iff_contDiffAt.mp (hc_at.comp w₀ hf)
  have hm_comp : ContDiffAt ℝ ∞ (fun w => AtlasChart.metricInChart g c (c (f w))) w₀ :=
    ContDiffAt.comp (g := AtlasChart.metricInChart g c) (f := fun w => c (f w)) w₀
      (hm_sm.contDiffAt (c.open_target.mem_nhds (c.map_source hp₀))) hcf_cd
  -- Coordinates of `U w` in chart `c`: `mfderiv c (f w) (U w)`!
  have hvec_cd : ∀ {W : (w : Plane) → TangentSpace 𝓘(ℝ, E) (f w)},
      ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, E)).tangent ∞ (fun w => TotalSpace.mk' E (f w) (W w)) w₀ →
      ContDiffAt ℝ ∞ (fun w => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (f w) (W w) : E)) w₀ := by
    intro W hW
    have hc_t : ContMDiffAt (𝓘(ℝ, E)).tangent (𝓘(ℝ, E)).tangent ∞
        (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c) (TotalSpace.mk' E p₀ (W w₀)) :=
      (contMDiffAt_of_mem_maximalAtlas hc_max hp₀).contMDiffAt_tangentMap (by simp)
    have hcomp_t : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, E)).tangent ∞
        (fun w => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c (TotalSpace.mk' E (f w) (W w))) w₀ :=
      hc_t.comp w₀ hW
    have hsnd := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) E 𝓘(ℝ, E)).contMDiffAt
      (x := tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c (TotalSpace.mk' E p₀ (W w₀)))
    exact contMDiffAt_iff_contDiffAt.mp (hsnd.comp w₀ hcomp_t)
  have hU_cd := hvec_cd hU
  have hV_cd := hvec_cd hV
  have hpair_cd : ContDiffAt ℝ ∞
      (fun w => AtlasChart.metricInChart g c (c (f w))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (f w) (U w))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (f w) (V w))) w₀ :=
    (hm_comp.clm_apply hU_cd).clm_apply hV_cd
  refine hpair_cd.congr_of_eventuallyEq ?_
  filter_upwards [hfc_nhds] with w hfw
  dsimp only [AtlasChart.metricInChart, ContinuousLinearMap.bilinearComp_apply]
  have hleft : c.symm (c (f w)) = f w := c.left_inv hfw
  have hinv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (f w)).IsInvertible :=
    AtlasConnection.mvfderiv_chart_isInvertible c hc_max hfw
  -- Transport along `hleft : c.symm (c (f w)) = f w`
  have haux : ∀ (q : M) (hq : q = f w),
      g.form q
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q).inverse (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (f w) (U w)))
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q).inverse (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (f w) (V w))) =
      g.form (f w) (U w) (V w) := by
    rintro _ rfl
    rw [hinv.inverse_apply_self, hinv.inverse_apply_self]
  exact (haux (c.symm (c (f w))) hleft).symm

/-- Smooth orbit projection restricted to `S.SliceInt`. -/
def projSliceReg (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) : BReg S :=
  projReg S (S.sliceMarking.map q)

theorem projSliceReg_smoothOn (S : SmoothVacuumBlackHoleExterior) :
    ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) ∞ (projSliceReg S) (sliceIntReg S) :=
  (projReg_smooth S).comp S.sliceMarking.embedded.contMDiff.contMDiffOn (fun _ hq => hq)

theorem projSliceReg_axialSlice (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ)
    {q : S.SliceInt} (hq : q ∈ sliceIntReg S) :
    projSliceReg S (axialSlice S θ₁ θ₂ q) = projSliceReg S q := by
  unfold projSliceReg
  rw [sliceMarking_axialSlice]
  exact projReg_axial S θ₁ θ₂ hq

theorem projSliceReg_sliceMap {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) {w : Plane} (hw : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2) :
    projSliceReg S (C.sliceMap w) = C.regChart.symm w := by
  apply Subtype.ext
  unfold projSliceReg
  rw [projReg_eq_of_mem (C.sliceMap_regular w hw), sliceProj_sliceMarking,
      C.regChart_symm_val hw]

/-- Axial Gram entries and determinant on `S.SliceInt`. -/
def ax11Slice (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) : ℝ :=
  (gSlice S).form q (ΦSlice₁ S q) (ΦSlice₁ S q)

def ax12Slice (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) : ℝ :=
  (gSlice S).form q (ΦSlice₁ S q) (ΦSlice₂ S q)

def ax22Slice (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) : ℝ :=
  (gSlice S).form q (ΦSlice₂ S q) (ΦSlice₂ S q)

def axDetSlice (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) : ℝ :=
  ax11Slice S q * ax22Slice S q - (ax12Slice S q) ^ 2

private theorem axDetSlice_pos (S : SmoothVacuumBlackHoleExterior) {q : S.SliceInt}
    (hq : q ∈ sliceIntReg S) : 0 < axDetSlice S q := by
  have hlin : ∀ c : Fin 2 → ℝ, c 0 • ΦSlice₁ S q + c 1 • ΦSlice₂ S q = 0 → c = 0 := by
    intro c hc
    apply hq.2 c
    have h := congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q) hc
    simp only [map_add, map_smul, map_zero, mfderiv_sliceMarking_ΦSlice₁,
      mfderiv_sliceMarking_ΦSlice₂] at h
    exact h
  have h11 : 0 < ax11Slice S q := by
    refine gSlice_pos S q (fun h0 => ?_)
    have hc := hlin ![1, 0] (by simp [h0])
    exact one_ne_zero (congrFun hc 0)
  let v : TangentSpace 𝓘(ℝ, Coord4) q := (-ax12Slice S q) • ΦSlice₁ S q + ax11Slice S q • ΦSlice₂ S q
  have hv_ne : v ≠ 0 := fun h0 => by
    have hc := hlin ![-ax12Slice S q, ax11Slice S q] (by simpa [v] using h0)
    exact h11.ne' (congrFun hc 1)
  have hv_pos : 0 < (gSlice S).form q v v := gSlice_pos S q hv_ne
  have hv_eq : (gSlice S).form q v v = ax11Slice S q * axDetSlice S q := by
    dsimp only [v, axDetSlice, ax11Slice, ax12Slice, ax22Slice]
    have hsym := (gSlice S).symmetric q (ΦSlice₂ S q) (ΦSlice₁ S q)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]
    ring
  rw [hv_eq] at hv_pos
  exact pos_of_mul_pos_right hv_pos h11.le

/-- `gSlice`-orthogonal projection of `T_q(S.SliceInt)` onto `span{ΦSlice₁ q, ΦSlice₂ q}⊥`. -/
def horizProjSlice (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    TangentSpace 𝓘(ℝ, Coord4) q →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) q :=
  let p1 : TangentSpace 𝓘(ℝ, Coord4) q →L[ℝ] ℝ := ((gSlice S).form q).flip (ΦSlice₁ S q)
  let p2 : TangentSpace 𝓘(ℝ, Coord4) q →L[ℝ] ℝ := ((gSlice S).form q).flip (ΦSlice₂ S q)
  let c1 : TangentSpace 𝓘(ℝ, Coord4) q →L[ℝ] ℝ :=
    (axDetSlice S q)⁻¹ • (ax22Slice S q • p1 - ax12Slice S q • p2)
  let c2 : TangentSpace 𝓘(ℝ, Coord4) q →L[ℝ] ℝ :=
    (axDetSlice S q)⁻¹ • ((-ax12Slice S q) • p1 + ax11Slice S q • p2)
  ContinuousLinearMap.id ℝ _ - c1.smulRight (ΦSlice₁ S q) - c2.smulRight (ΦSlice₂ S q)

private theorem horizProjSlice_Φ₁ (S : SmoothVacuumBlackHoleExterior) {q : S.SliceInt}
    (hq : q ∈ sliceIntReg S) : horizProjSlice S q (ΦSlice₁ S q) = 0 := by
  have hdet : axDetSlice S q ≠ 0 := (axDetSlice_pos S hq).ne'
  have hsym : (gSlice S).form q (ΦSlice₂ S q) (ΦSlice₁ S q) = ax12Slice S q :=
    (gSlice S).symmetric q _ _
  dsimp only [horizProjSlice]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  change ΦSlice₁ S q -
      ((axDetSlice S q)⁻¹ * (ax22Slice S q * ax11Slice S q - ax12Slice S q * ax12Slice S q)) • ΦSlice₁ S q -
      ((axDetSlice S q)⁻¹ * (-ax12Slice S q * ax11Slice S q + ax11Slice S q * ax12Slice S q)) • ΦSlice₂ S q = 0
  have h1 : (axDetSlice S q)⁻¹ * (ax22Slice S q * ax11Slice S q - ax12Slice S q * ax12Slice S q) = 1 := by
    have heq : ax22Slice S q * ax11Slice S q - ax12Slice S q * ax12Slice S q = axDetSlice S q := by
      unfold axDetSlice; ring
    rw [heq, inv_mul_cancel₀ hdet]
  have h2 : (axDetSlice S q)⁻¹ * (-ax12Slice S q * ax11Slice S q + ax11Slice S q * ax12Slice S q) = 0 := by ring
  rw [h1, h2, one_smul, zero_smul, sub_self, sub_zero]

private theorem horizProjSlice_Φ₂ (S : SmoothVacuumBlackHoleExterior) {q : S.SliceInt}
    (hq : q ∈ sliceIntReg S) : horizProjSlice S q (ΦSlice₂ S q) = 0 := by
  have hdet : axDetSlice S q ≠ 0 := (axDetSlice_pos S hq).ne'
  have hsym : (gSlice S).form q (ΦSlice₂ S q) (ΦSlice₁ S q) = ax12Slice S q :=
    (gSlice S).symmetric q _ _
  dsimp only [horizProjSlice]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  change ΦSlice₂ S q -
      ((axDetSlice S q)⁻¹ * (ax22Slice S q * (gSlice S).form q (ΦSlice₂ S q) (ΦSlice₁ S q) -
        ax12Slice S q * ax22Slice S q)) • ΦSlice₁ S q -
      ((axDetSlice S q)⁻¹ * (-ax12Slice S q * (gSlice S).form q (ΦSlice₂ S q) (ΦSlice₁ S q) +
        ax11Slice S q * ax22Slice S q)) • ΦSlice₂ S q = 0
  rw [hsym]
  have h1 : (axDetSlice S q)⁻¹ * (ax22Slice S q * ax12Slice S q - ax12Slice S q * ax22Slice S q) = 0 := by ring
  have h2 : (axDetSlice S q)⁻¹ * (-ax12Slice S q * ax12Slice S q + ax11Slice S q * ax22Slice S q) = 1 := by
    have heq : -ax12Slice S q * ax12Slice S q + ax11Slice S q * ax22Slice S q = axDetSlice S q := by
      unfold axDetSlice; ring
    rw [heq, inv_mul_cancel₀ hdet]
  rw [h1, h2, zero_smul, one_smul, sub_zero, sub_self]

abbrev toTS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    E →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

abbrev fromTS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] E :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap

theorem fromTS_toTS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (v : E) :
    fromTS x (toTS x v) = v :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply v

theorem toTS_fromTS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    toTS x (fromTS x v) = v :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm_apply_apply v

theorem mvfderiv_eq_fromTS_mfderiv {E F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M]
    (f : M → F) (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) f p v = fromTS (f p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p v) := rfl

theorem breg_witness {S : SmoothVacuumBlackHoleExterior} (b : BReg S) :
    ∃ q ∈ sliceIntReg S, qInt S q = b.1 := b.2

private theorem horizProjSlice_eq_zero_iff (S : SmoothVacuumBlackHoleExterior) {q : S.SliceInt}
    (hq : q ∈ sliceIntReg S) (u : TangentSpace 𝓘(ℝ, Coord4) q) :
    horizProjSlice S q u = 0 ↔ ∃ a₁ a₂ : ℝ, u = a₁ • ΦSlice₁ S q + a₂ • ΦSlice₂ S q := by
  constructor
  · intro h0
    let p1 : TangentSpace 𝓘(ℝ, Coord4) q →L[ℝ] ℝ := ((gSlice S).form q).flip (ΦSlice₁ S q)
    let p2 : TangentSpace 𝓘(ℝ, Coord4) q →L[ℝ] ℝ := ((gSlice S).form q).flip (ΦSlice₂ S q)
    let a₁ : ℝ := ((axDetSlice S q)⁻¹ • (ax22Slice S q • p1 - ax12Slice S q • p2)) u
    let a₂ : ℝ := ((axDetSlice S q)⁻¹ • ((-ax12Slice S q) • p1 + ax11Slice S q • p2)) u
    have h0' : u - a₁ • ΦSlice₁ S q - a₂ • ΦSlice₂ S q = 0 := by
      simpa only [horizProjSlice, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply] using h0
    refine ⟨a₁, a₂, ?_⟩
    calc u = (u - a₁ • ΦSlice₁ S q - a₂ • ΦSlice₂ S q) + (a₁ • ΦSlice₁ S q + a₂ • ΦSlice₂ S q) := by abel
      _ = 0 + (a₁ • ΦSlice₁ S q + a₂ • ΦSlice₂ S q) := by rw [h0']
      _ = a₁ • ΦSlice₁ S q + a₂ • ΦSlice₂ S q := zero_add _
  · rintro ⟨a₁, a₂, rfl⟩
    rw [map_add, map_smul, map_smul, horizProjSlice_Φ₁ S hq, horizProjSlice_Φ₂ S hq,
        smul_zero, smul_zero, add_zero]

/-- Horizontal symmetric bilinear form on `T_q(S.SliceInt)`. -/
def horizFormSlice (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    TangentSpace 𝓘(ℝ, Coord4) q →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) q →L[ℝ] ℝ :=
  ((gSlice S).form q).bilinearComp (horizProjSlice S q) (horizProjSlice S q)

private theorem horizFormSlice_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ)
    (q : S.SliceInt) (u v : TangentSpace 𝓘(ℝ, Coord4) q) :
    horizFormSlice S (axialSlice S θ₁ θ₂ q)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q u)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q v) =
    horizFormSlice S q u v := by
  let q' := axialSlice S θ₁ θ₂ q
  let L := mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q
  have h11 : ax11Slice S q' = ax11Slice S q := by
    dsimp [ax11Slice, q']
    rw [← mfderiv_axialSlice_ΦSlice₁ S θ₁ θ₂ q, axialSlice_isom]
  have h12 : ax12Slice S q' = ax12Slice S q := by
    dsimp [ax12Slice, q']
    rw [← mfderiv_axialSlice_ΦSlice₁ S θ₁ θ₂ q, ← mfderiv_axialSlice_ΦSlice₂ S θ₁ θ₂ q, axialSlice_isom]
  have h22 : ax22Slice S q' = ax22Slice S q := by
    dsimp [ax22Slice, q']
    rw [← mfderiv_axialSlice_ΦSlice₂ S θ₁ θ₂ q, axialSlice_isom]
  have hdet : axDetSlice S q' = axDetSlice S q := by
    dsimp [axDetSlice]; rw [h11, h12, h22]
  have hproj : ∀ w : TangentSpace 𝓘(ℝ, Coord4) q,
      horizProjSlice S q' (L w) = L (horizProjSlice S q w) := fun w => by
    have hp1 : (gSlice S).form q' (L w) (ΦSlice₁ S q') = (gSlice S).form q w (ΦSlice₁ S q) := by
      dsimp [q', L]; rw [← mfderiv_axialSlice_ΦSlice₁ S θ₁ θ₂ q, axialSlice_isom]
    have hp2 : (gSlice S).form q' (L w) (ΦSlice₂ S q') = (gSlice S).form q w (ΦSlice₂ S q) := by
      dsimp [q', L]; rw [← mfderiv_axialSlice_ΦSlice₂ S θ₁ θ₂ q, axialSlice_isom]
    dsimp only [horizProjSlice]
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
      map_sub, map_smul, h11, h12, h22, hdet, hp1, hp2]
    dsimp only [L, q']
    rw [mfderiv_axialSlice_ΦSlice₁, mfderiv_axialSlice_ΦSlice₂]
  dsimp only [horizFormSlice, ContinuousLinearMap.bilinearComp_apply, q', L]
  rw [hproj u, hproj v]
  exact axialSlice_isom S θ₁ θ₂ q _ _

/-- Kernel characterization of `mfderiv (projSliceReg S) q` at `q ∈ sliceIntReg S`. -/
private theorem mfderiv_projSliceReg_eq_zero_iff (S : SmoothVacuumBlackHoleExterior)
    {q : S.SliceInt} (hq : q ∈ sliceIntReg S) (u : TangentSpace 𝓘(ℝ, Coord4) q) :
    mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q u = 0 ↔
      ∃ a₁ a₂ : ℝ, u = a₁ • ΦSlice₁ S q + a₂ • ΦSlice₂ S q := by
  obtain ⟨C⟩ := regularSliceChart_exists S hq
  let F4 : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (C.sliceMap (x 2, x 3))
  let Ω4 : Set Coord4 := {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C.δ ^ 2}
  have hΩ4_o : IsOpen Ω4 :=
    isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
      continuous_const
  have h0_Ω : (0 : Coord4) ∈ Ω4 := by simp [Ω4, sq_pos_of_pos C.δ_pos]
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 Ω4 := by
    have hp23 : ContDiff ℝ ∞ (fun x : Coord4 => (x 2, x 3)) :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4))
    have hp01 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : Coord4 => (x 0, x 1)) Ω4 :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4)).contMDiff.contMDiffOn.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contMDiff.contMDiffOn
    have hsm_slice : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        (fun x : Coord4 => C.sliceMap (x 2, x 3)) Ω4 :=
      C.sliceMap_smooth.comp hp23.contMDiff.contMDiffOn (fun _ hx => hx)
    exact (axialSlice_smooth S).comp_contMDiffOn (hp01.prodMk hsm_slice)
  have h04_eq : (![0, 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
  have hF4_0 : F4 0 = q := by
    change axialSlice S 0 0 (C.sliceMap (0, 0)) = q
    rw [C.sliceMap_zero, axialSlice_zero]
  have hF4_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0) := by
    rw [← h04_eq]; exact C.F4_diffeo (0, 0) (by simp [sq_pos_of_pos C.δ_pos])
  have hF4_md0 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 :=
    (hF4_sm.contMDiffAt (hΩ4_o.mem_nhds h0_Ω)).mdifferentiableAt (by simp)
  let e0 : Coord4 := Pi.single (0 : Fin 4) (1 : ℝ)
  let e1 : Coord4 := Pi.single (1 : Fin 4) (1 : ℝ)
  let oneTS : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
  have h1_ts : oneTS = toTS 0 (1 : ℝ) := rfl
  have hF4_e0 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (toTS 0 e0) =
      (tangentSpaceCast 𝓘(ℝ, Coord4) q (F4 0)) (ΦSlice₁ S q) := by
    let γ₀ : ℝ → Coord4 := fun s => s • e0
    have hγ₀_fd : HasFDerivAt γ₀ ((ContinuousLinearMap.id ℝ ℝ).smulRight e0) 0 := by
      simpa [γ₀] using (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const e0
    have hγ0_pt : γ₀ 0 = 0 := by simp [γ₀]
    have hcomp := mfderiv_comp_apply (g := F4) (f := γ₀) (0 : ℝ)
      (by rw [hγ0_pt]; exact hF4_md0) hγ₀_fd.differentiableAt.mdifferentiableAt oneTS
    have hdγ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) γ₀ 0 oneTS = toTS (γ₀ 0) e0 := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ₀ 0)).injective
      rw [h1_ts]
      change mvfderiv 𝓘(ℝ, ℝ) γ₀ 0 (toTS 0 (1 : ℝ)) = e0
      rw [mvfderiv_eq_fderiv, hγ₀_fd.fderiv]; simp
    rw [hdγ] at hcomp
    have hcurve_ev : F4 ∘ γ₀ =ᶠ[𝓝 (0 : ℝ)] fun s => axialSlice S s 0 q :=
      Filter.Eventually.of_forall fun s => by simp [F4, γ₀, e0, C.sliceMap_zero]
    have hev_d := congrArg (fun L => L oneTS)
      (hcurve_ev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)))
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, oneTS] at hev_d hcomp
    have h1 := hcomp.symm.trans hev_d
    have hpt_ax : axialSlice S 0 0 q = q := axialSlice_zero S q
    have htr : ∀ (x₀ : Coord4) (hx₀ : x₀ = 0) (q₁ : S.SliceInt) (hq₁ : q₁ = q),
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x₀ (toTS x₀ e0) =
          (tangentSpaceCast 𝓘(ℝ, Coord4) q₁ (F4 x₀)) (ΦSlice₁ S q) →
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (toTS 0 e0) =
          (tangentSpaceCast 𝓘(ℝ, Coord4) q (F4 0)) (ΦSlice₁ S q) := by
      rintro _ rfl _ rfl h; exact h
    exact htr (γ₀ 0) hγ0_pt (axialSlice S 0 0 q) hpt_ax h1
  have hF4_e1 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (toTS 0 e1) =
      (tangentSpaceCast 𝓘(ℝ, Coord4) q (F4 0)) (ΦSlice₂ S q) := by
    let γ₁ : ℝ → Coord4 := fun s => s • e1
    have hγ₁_fd : HasFDerivAt γ₁ ((ContinuousLinearMap.id ℝ ℝ).smulRight e1) 0 := by
      simpa [γ₁] using (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const e1
    have hγ1_pt : γ₁ 0 = 0 := by simp [γ₁]
    have hcomp := mfderiv_comp_apply (g := F4) (f := γ₁) (0 : ℝ)
      (by rw [hγ1_pt]; exact hF4_md0) hγ₁_fd.differentiableAt.mdifferentiableAt oneTS
    have hdγ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord4) γ₁ 0 oneTS = toTS (γ₁ 0) e1 := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ₁ 0)).injective
      rw [h1_ts]
      change mvfderiv 𝓘(ℝ, ℝ) γ₁ 0 (toTS 0 (1 : ℝ)) = e1
      rw [mvfderiv_eq_fderiv, hγ₁_fd.fderiv]; simp
    rw [hdγ] at hcomp
    have hcurve_ev : F4 ∘ γ₁ =ᶠ[𝓝 (0 : ℝ)] fun s => axialSlice S 0 s q :=
      Filter.Eventually.of_forall fun s => by simp [F4, γ₁, e1, C.sliceMap_zero]
    have hev_d := congrArg (fun L => L oneTS)
      (hcurve_ev.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord4)))
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, oneTS] at hev_d hcomp
    have h1 := hcomp.symm.trans hev_d
    have hpt_ax : axialSlice S 0 0 q = q := axialSlice_zero S q
    have htr : ∀ (x₀ : Coord4) (hx₀ : x₀ = 0) (q₁ : S.SliceInt) (hq₁ : q₁ = q),
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x₀ (toTS x₀ e1) =
          (tangentSpaceCast 𝓘(ℝ, Coord4) q₁ (F4 x₀)) (ΦSlice₂ S q) →
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 (toTS 0 e1) =
          (tangentSpaceCast 𝓘(ℝ, Coord4) q (F4 0)) (ΦSlice₂ S q) := by
      rintro _ rfl _ rfl h; exact h
    exact htr (γ₁ 0) hγ1_pt (axialSlice S 0 0 q) hpt_ax h1
  have hcomp_ev : ((C.regChart ∘ projSliceReg S) ∘ F4) =ᶠ[𝓝 (0 : Coord4)]
      (fun x : Coord4 => (x 2, x 3)) := by
    filter_upwards [hΩ4_o.mem_nhds h0_Ω] with x hx
    have hw : (x 2) ^ 2 + (x 3) ^ 2 < C.δ ^ 2 := hx
    simp only [Function.comp_apply, F4]
    rw [projSliceReg_axialSlice S (x 0) (x 1) (C.sliceMap_regular (x 2, x 3) hw),
        projSliceReg_sliceMap C hw, C.regChart.right_inv hw]
  have hb_mem : projSliceReg S q ∈ C.regChart.source := by
    have hq_b : (projSliceReg S q).1 = qInt S q := by
      unfold projSliceReg; rw [projReg_eq_of_mem hq, sliceProj_sliceMarking]
    change (projSliceReg S q).1 ∈ C.quotTube
    rw [hq_b]; exact C.center_mem_quotTube
  have hc_inv : (mvfderiv 𝓘(ℝ, Plane) C.regChart (projSliceReg S q)).IsInvertible :=
    AtlasConnection.mvfderiv_chart_isInvertible C.regChart C.regChart_mem_maximalAtlas hb_mem
  have hproj_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q :=
    ((projSliceReg_smoothOn S).contMDiffAt ((isOpen_sliceIntReg S).mem_nhds hq)).mdifferentiableAt (by simp)
  have hc_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.regChart (projSliceReg S q) :=
    (contMDiffAt_of_mem_maximalAtlas C.regChart_mem_maximalAtlas hb_mem).mdifferentiableAt (by simp)
  obtain ⟨zT, hz⟩ := hF4_bij.2 ((tangentSpaceCast 𝓘(ℝ, Coord4) q (F4 0)) u)
  let z : Coord4 := fromTS 0 zT
  have hzT_eq : zT = toTS 0 z := (toTS_fromTS 0 zT).symm
  have hp23_fd : HasFDerivAt (fun x : Coord4 => (x 2, x 3))
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)).prod
        (ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4))) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ => ℝ) 2).hasFDerivAt.prodMk
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ => ℝ) 3).hasFDerivAt
  have hchain : mvfderiv 𝓘(ℝ, Plane) C.regChart (projSliceReg S q)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q u) = (z 2, z 3) := by
    have h1 : mvfderiv 𝓘(ℝ, Coord4) ((C.regChart ∘ projSliceReg S) ∘ F4) 0 zT =
        mvfderiv 𝓘(ℝ, Coord4) (C.regChart ∘ projSliceReg S) (F4 0)
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0 zT) := by
      rw [mvfderiv_comp 0 (by rw [hF4_0]; exact hc_md.comp _ hproj_md) hF4_md0,
          ContinuousLinearMap.comp_apply]
    have h2 : mvfderiv 𝓘(ℝ, Coord4) ((C.regChart ∘ projSliceReg S) ∘ F4) 0 zT = (z 2, z 3) := by
      unfold mvfderiv
      rw [hcomp_ev.mfderiv_eq]
      have hcast : ∀ {a b : Plane} (v : TangentSpace 𝓘(ℝ, Plane) a),
          fromTS b ((tangentSpaceCast 𝓘(ℝ, Plane) a b) v) = fromTS a v := fun _ => rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcast]
      change mvfderiv 𝓘(ℝ, Coord4) (fun x : Coord4 => (x 2, x 3)) 0 zT = (z 2, z 3)
      rw [hzT_eq, mvfderiv_eq_fderiv]; change fderiv ℝ (fun x : Coord4 => (x 2, x 3)) 0 z = (z 2, z 3)
      rw [hp23_fd.fderiv]; rfl
    rw [hz] at h1
    have h3 : mvfderiv 𝓘(ℝ, Coord4) (C.regChart ∘ projSliceReg S) (F4 0)
        ((tangentSpaceCast 𝓘(ℝ, Coord4) q (F4 0)) u) =
        mvfderiv 𝓘(ℝ, Plane) C.regChart (projSliceReg S q)
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q u) := by
      have haux : ∀ (q₁ : S.SliceInt) (hq₁ : q = q₁),
          mvfderiv 𝓘(ℝ, Coord4) (C.regChart ∘ projSliceReg S) q₁
            ((tangentSpaceCast 𝓘(ℝ, Coord4) q q₁) u) =
          mvfderiv 𝓘(ℝ, Plane) C.regChart (projSliceReg S q)
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q u) := by
        rintro _ rfl
        have : (tangentSpaceCast 𝓘(ℝ, Coord4) q q) u = u := rfl
        rw [this, mvfderiv_comp q hc_md hproj_md, ContinuousLinearMap.comp_apply]
      exact haux (F4 0) hF4_0.symm
    exact h3.symm.trans (h1.symm.trans h2)
  constructor
  · intro h0
    have hz23 : (z 2, z 3) = (0, 0) := by
      rw [← hchain, h0, map_zero]; rfl
    have hz2 : z 2 = 0 := congrArg Prod.fst hz23
    have hz3 : z 3 = 0 := congrArg Prod.snd hz23
    have hz_decomp : z = z 0 • e0 + z 1 • e1 := by
      ext i; fin_cases i <;> simp [e0, e1, hz2, hz3]
    have hzT_decomp : zT = z 0 • toTS 0 e0 + z 1 • toTS 0 e1 := by
      rw [hzT_eq]
      conv_lhs => rw [hz_decomp]
      rw [map_add, map_smul, map_smul]
    refine ⟨z 0, z 1, ?_⟩
    have hlin := congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0) hzT_decomp
    rw [hz, map_add, map_smul, map_smul, hF4_e0, hF4_e1, ← map_smul, ← map_smul, ← map_add] at hlin
    exact (tangentSpaceCast 𝓘(ℝ, Coord4) q (F4 0)).injective hlin
  · rintro ⟨a₁, a₂, rfl⟩
    apply hc_inv.injective
    rw [map_zero, hchain]
    have hzT_lin : zT = a₁ • toTS 0 e0 + a₂ • toTS 0 e1 := by
      apply hF4_bij.1
      rw [hz, map_add, map_smul, map_smul, ← hF4_e0, ← hF4_e1,
          ← (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0).map_smul,
          ← (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0).map_smul,
          ← (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0).map_add]
    have hzeq : z = a₁ • e0 + a₂ • e1 := by
      change fromTS 0 zT = _
      rw [hzT_lin, map_add, map_smul, map_smul, fromTS_toTS, fromTS_toTS]
    rw [hzeq]; simp [e0, e1]

/-- Canonical quotient Riemannian metric `riemBReg S` on `BReg S` induced by horizontal
projection of `(gSlice S)` off `span{ΦSlice₁, ΦSlice₂}`. -/
def riemBReg (S : SmoothVacuumBlackHoleExterior) (b : BReg S) :
    TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] ℝ :=
  let q₀ : S.SliceInt := (breg_witness b).choose
  let hq₀ : q₀ ∈ sliceIntReg S := (breg_witness b).choose_spec.1
  let C₀ : RegularSliceChart S q₀ := (regularSliceChart_exists S hq₀).some
  let L : TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) (C₀.sliceMap (0, 0)) :=
    ((mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C₀.sliceMap (0, 0)).comp (toTS (0, 0))).comp
      (mvfderiv 𝓘(ℝ, Plane) C₀.regChart b)
  (horizFormSlice S (C₀.sliceMap (0, 0))).bilinearComp L L

/-- Pullback of `riemBReg S` along `projSliceReg S` at any `q ∈ sliceIntReg S` equals
`horizFormSlice S q`. -/
theorem riemBReg_projSliceReg (S : SmoothVacuumBlackHoleExterior) {q : S.SliceInt}
    (hq : q ∈ sliceIntReg S) (u v : TangentSpace 𝓘(ℝ, Coord4) q) :
    riemBReg S (projSliceReg S q)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q u)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q v) =
    horizFormSlice S q u v := by
  set b := projSliceReg S q
  let q₀ : S.SliceInt := (breg_witness b).choose
  have hq₀ : q₀ ∈ sliceIntReg S := (breg_witness b).choose_spec.1
  have hqb : qInt S q₀ = b.1 := (breg_witness b).choose_spec.2
  let C₀ : RegularSliceChart S q₀ := (regularSliceChart_exists S hq₀).some
  have hq_q0 : qInt S q = qInt S q₀ := by
    rw [hqb]
    change qInt S q = (projReg S (S.sliceMarking.map q)).1
    rw [projReg_eq_of_mem hq, sliceProj_sliceMarking]
  obtain ⟨θ₁, θ₂, hact⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp hq_q0
  change axialSlice S θ₁ θ₂ q = q₀ at hact
  have hact' : axialSlice S θ₁ θ₂ q = C₀.sliceMap (0, 0) := hact.trans C₀.sliceMap_zero.symm
  let A := mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q
  have hax_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q :=
    ((axialSlice_smooth S).comp
      (((contMDiff_const (c := θ₁)).prodMk (contMDiff_const (c := θ₂))).prodMk contMDiff_id)).mdifferentiable
      (by simp) q
  have hproj_md_q : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q :=
    ((projSliceReg_smoothOn S).contMDiffAt ((isOpen_sliceIntReg S).mem_nhds hq)).mdifferentiableAt (by simp)
  have hq'_reg : axialSlice S θ₁ θ₂ q ∈ sliceIntReg S := by rw [hact]; exact hq₀
  have hproj_md_q' : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (axialSlice S θ₁ θ₂ q) :=
    ((projSliceReg_smoothOn S).contMDiffAt ((isOpen_sliceIntReg S).mem_nhds hq'_reg)).mdifferentiableAt (by simp)
  have hproj_eq_ev : (projSliceReg S ∘ axialSlice S θ₁ θ₂) =ᶠ[𝓝 q] projSliceReg S := by
    filter_upwards [(isOpen_sliceIntReg S).mem_nhds hq] with x hx
    exact projSliceReg_axialSlice S θ₁ θ₂ hx
  have hproj_b : projSliceReg S (C₀.sliceMap (0, 0)) = b := by
    rw [← hact']; exact projSliceReg_axialSlice S θ₁ θ₂ hq
  have hb_src : b ∈ C₀.regChart.source := by
    change b.1 ∈ C₀.quotTube; rw [← hqb]; exact C₀.center_mem_quotTube
  have hc0_md_b : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.regChart b :=
    (contMDiffAt_of_mem_maximalAtlas C₀.regChart_mem_maximalAtlas hb_src).mdifferentiableAt (by simp)
  have hd_proj_A : ∀ w : TangentSpace 𝓘(ℝ, Coord4) q,
      mvfderiv 𝓘(ℝ, Plane) C₀.regChart (projSliceReg S (axialSlice S θ₁ θ₂ q))
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (axialSlice S θ₁ θ₂ q) (A w)) =
      mvfderiv 𝓘(ℝ, Plane) C₀.regChart b
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q w) := fun w => by
    have hev2 : (C₀.regChart ∘ projSliceReg S ∘ axialSlice S θ₁ θ₂) =ᶠ[𝓝 q] (C₀.regChart ∘ projSliceReg S) :=
      hproj_eq_ev.fun_comp C₀.regChart
    have hc_q' : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.regChart (projSliceReg S (axialSlice S θ₁ θ₂ q)) := by
      rw [projSliceReg_axialSlice S θ₁ θ₂ hq]; exact hc0_md_b
    have h1 : mvfderiv 𝓘(ℝ, Coord4) ((C₀.regChart ∘ projSliceReg S) ∘ axialSlice S θ₁ θ₂) q w =
        mvfderiv 𝓘(ℝ, Plane) C₀.regChart (projSliceReg S (axialSlice S θ₁ θ₂ q))
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (axialSlice S θ₁ θ₂ q) (A w)) := by
      rw [mvfderiv_comp q (hc_q'.comp _ hproj_md_q') hax_md, ContinuousLinearMap.comp_apply,
          mvfderiv_comp _ hc_q' hproj_md_q', ContinuousLinearMap.comp_apply]
    have h2 : mvfderiv 𝓘(ℝ, Coord4) ((C₀.regChart ∘ projSliceReg S) ∘ axialSlice S θ₁ θ₂) q w =
        mvfderiv 𝓘(ℝ, Plane) C₀.regChart b
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q w) := by
      unfold mvfderiv
      change fromTS _ (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) ((C₀.regChart ∘ projSliceReg S) ∘ axialSlice S θ₁ θ₂) q w) = _
      rw [show (C₀.regChart ∘ projSliceReg S) ∘ axialSlice S θ₁ θ₂ =
          C₀.regChart ∘ projSliceReg S ∘ axialSlice S θ₁ θ₂ from rfl, hev2.mfderiv_eq]
      have hcast : ∀ {x y : Plane} (v : TangentSpace 𝓘(ℝ, Plane) x),
          fromTS y ((tangentSpaceCast 𝓘(ℝ, Plane) x y) v) = fromTS x v := fun _ => rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcast]
      change mvfderiv 𝓘(ℝ, Coord4) (C₀.regChart ∘ projSliceReg S) q w = _
      rw [mvfderiv_comp q hc0_md_b hproj_md_q, ContinuousLinearMap.comp_apply]; rfl
    exact h1.symm.trans h2
  have h0_disk : ((0 : ℝ), (0 : ℝ)).1 ^ 2 + ((0 : ℝ), (0 : ℝ)).2 ^ 2 < C₀.δ ^ 2 := by
    simp [sq_pos_of_pos C₀.δ_pos]
  have hsm_md0 : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C₀.sliceMap (0, 0) :=
    (C₀.sliceMap_smooth.contMDiffAt
      ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds h0_disk)).mdifferentiableAt
      (by simp)
  have hsec_ev : ((C₀.regChart ∘ projSliceReg S) ∘ C₀.sliceMap) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] id := by
    filter_upwards [(isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds h0_disk]
      with w hw
    simp only [Function.comp_apply, id_eq]
    rw [projSliceReg_sliceMap C₀ hw, C₀.regChart.right_inv hw]
  have hproj_md0 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (C₀.sliceMap (0, 0)) := by
    rw [← hact']; exact hproj_md_q'
  have hc0_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.regChart (projSliceReg S (C₀.sliceMap (0, 0))) := by
    rw [hproj_b]; exact hc0_md_b
  have hc0_inv : (mvfderiv 𝓘(ℝ, Plane) C₀.regChart (projSliceReg S (C₀.sliceMap (0, 0)))).IsInvertible := by
    rw [hproj_b]
    exact AtlasConnection.mvfderiv_chart_isInvertible C₀.regChart C₀.regChart_mem_maximalAtlas hb_src
  have hdiff_ker : ∀ w : TangentSpace 𝓘(ℝ, Coord4) q,
      horizProjSlice S (C₀.sliceMap (0, 0))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C₀.sliceMap (0, 0)
          (toTS (0, 0) (mvfderiv 𝓘(ℝ, Plane) C₀.regChart b
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q w)))) =
      horizProjSlice S (C₀.sliceMap (0, 0))
        ((tangentSpaceCast 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂ q) (C₀.sliceMap (0, 0))) (A w)) := by
    intro w
    set X : Plane := mvfderiv 𝓘(ℝ, Plane) C₀.regChart b
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q w)
    have hd_sec : mvfderiv 𝓘(ℝ, Plane) C₀.regChart (projSliceReg S (C₀.sliceMap (0, 0)))
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (C₀.sliceMap (0, 0))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C₀.sliceMap (0, 0) (toTS (0, 0) X))) = X := by
      have h1 : mvfderiv 𝓘(ℝ, Plane) ((C₀.regChart ∘ projSliceReg S) ∘ C₀.sliceMap) (0, 0) (toTS (0, 0) X) =
          mvfderiv 𝓘(ℝ, Plane) C₀.regChart (projSliceReg S (C₀.sliceMap (0, 0)))
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (C₀.sliceMap (0, 0))
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C₀.sliceMap (0, 0) (toTS (0, 0) X))) := by
        rw [mvfderiv_comp (0, 0) (hc0_md.comp _ hproj_md0) hsm_md0, ContinuousLinearMap.comp_apply,
            mvfderiv_comp _ hc0_md hproj_md0, ContinuousLinearMap.comp_apply]
      have h2 : mvfderiv 𝓘(ℝ, Plane) ((C₀.regChart ∘ projSliceReg S) ∘ C₀.sliceMap) (0, 0) (toTS (0, 0) X) = X := by
        unfold mvfderiv
        rw [hsec_ev.mfderiv_eq]
        have hcast : ∀ {x y : Plane} (v : TangentSpace 𝓘(ℝ, Plane) x),
            fromTS y ((tangentSpaceCast 𝓘(ℝ, Plane) x y) v) = fromTS x v := fun _ => rfl
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcast, mfderiv_id]
        exact fromTS_toTS (0, 0) X
      exact h1.symm.trans h2
    have hq00_reg : C₀.sliceMap (0, 0) ∈ sliceIntReg S := C₀.sliceMap_regular (0, 0) h0_disk
    have hsub_zero : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (C₀.sliceMap (0, 0))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C₀.sliceMap (0, 0) (toTS (0, 0) X) -
          (tangentSpaceCast 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂ q) (C₀.sliceMap (0, 0))) (A w)) = 0 := by
      rw [map_sub, sub_eq_zero]
      apply hc0_inv.injective
      rw [hd_sec]
      have haux : ∀ (q₁ : S.SliceInt) (hq₁ : axialSlice S θ₁ θ₂ q = q₁),
          mvfderiv 𝓘(ℝ, Plane) C₀.regChart (projSliceReg S q₁)
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q₁
              ((tangentSpaceCast 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂ q) q₁) (A w))) =
          mvfderiv 𝓘(ℝ, Plane) C₀.regChart (projSliceReg S (axialSlice S θ₁ θ₂ q))
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (axialSlice S θ₁ θ₂ q) (A w)) := by
        rintro _ rfl; rfl
      rw [haux _ hact', hd_proj_A w]
    obtain ⟨a₁, a₂, hspan⟩ := (mfderiv_projSliceReg_eq_zero_iff S hq00_reg _).mp hsub_zero
    have h0 := (horizProjSlice_eq_zero_iff S hq00_reg _).mpr ⟨a₁, a₂, hspan⟩
    rwa [map_sub, sub_eq_zero] at h0
  dsimp only [riemBReg, horizFormSlice, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]
  change (gSlice S).form (C₀.sliceMap (0, 0))
      (horizProjSlice S (C₀.sliceMap (0, 0))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C₀.sliceMap (0, 0)
          (toTS (0, 0) (mvfderiv 𝓘(ℝ, Plane) C₀.regChart b
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q u)))))
      (horizProjSlice S (C₀.sliceMap (0, 0))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C₀.sliceMap (0, 0)
          (toTS (0, 0) (mvfderiv 𝓘(ℝ, Plane) C₀.regChart b
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) q v))))) = _
  rw [hdiff_ker u, hdiff_ker v]
  have htr : ∀ (q₁ : S.SliceInt) (hq₁ : axialSlice S θ₁ θ₂ q = q₁),
      (gSlice S).form q₁
        (horizProjSlice S q₁ ((tangentSpaceCast 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂ q) q₁) (A u)))
        (horizProjSlice S q₁ ((tangentSpaceCast 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂ q) q₁) (A v))) =
      horizFormSlice S (axialSlice S θ₁ θ₂ q) (A u) (A v) := by
    rintro _ rfl; rfl
  rw [htr (C₀.sliceMap (0, 0)) hact']
  exact horizFormSlice_axial S θ₁ θ₂ q u v

theorem riemBReg_symm (S : SmoothVacuumBlackHoleExterior) (b : BReg S)
    (X Y : TangentSpace 𝓘(ℝ, Plane) b) :
    riemBReg S b X Y = riemBReg S b Y X := by
  dsimp only [riemBReg, horizFormSlice, ContinuousLinearMap.bilinearComp_apply]
  exact (gSlice S).symmetric _ _ _

theorem riemBReg_pos (S : SmoothVacuumBlackHoleExterior) (b : BReg S)
    {X : TangentSpace 𝓘(ℝ, Plane) b} (hX : X ≠ 0) :
    0 < riemBReg S b X X := by
  obtain ⟨q, hq, hqb⟩ := breg_witness b
  have hb_eq : projSliceReg S q = b := by
    apply Subtype.ext; unfold projSliceReg
    rw [projReg_eq_of_mem hq, sliceProj_sliceMarking, hqb]
  obtain ⟨C⟩ := regularSliceChart_exists S hq
  have h0_disk : ((0 : ℝ), (0 : ℝ)).1 ^ 2 + ((0 : ℝ), (0 : ℝ)).2 ^ 2 < C.δ ^ 2 := by
    simp [sq_pos_of_pos C.δ_pos]
  have hb_src : b ∈ C.regChart.source := by
    change b.1 ∈ C.quotTube; rw [← hqb]; exact C.center_mem_quotTube
  let u : TangentSpace 𝓘(ℝ, Coord4) (C.sliceMap (0, 0)) :=
    mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C.sliceMap (0, 0)
      (toTS (0, 0) (mvfderiv 𝓘(ℝ, Plane) C.regChart b X))
  have hproj_0 : projSliceReg S (C.sliceMap (0, 0)) = b := by
    rw [C.sliceMap_zero]; exact hb_eq
  have hsm_md0 : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) C.sliceMap (0, 0) :=
    (C.sliceMap_smooth.contMDiffAt
      ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds h0_disk)).mdifferentiableAt
      (by simp)
  have hq0_reg : C.sliceMap (0, 0) ∈ sliceIntReg S := C.sliceMap_regular (0, 0) h0_disk
  have hproj_md0 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (C.sliceMap (0, 0)) :=
    ((projSliceReg_smoothOn S).contMDiffAt ((isOpen_sliceIntReg S).mem_nhds hq0_reg)).mdifferentiableAt
      (by simp)
  have hc_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.regChart (projSliceReg S (C.sliceMap (0, 0))) := by
    rw [hproj_0]
    exact (contMDiffAt_of_mem_maximalAtlas C.regChart_mem_maximalAtlas hb_src).mdifferentiableAt (by simp)
  have hsec_ev : ((C.regChart ∘ projSliceReg S) ∘ C.sliceMap) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] id := by
    filter_upwards [(isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds h0_disk]
      with w hw
    simp only [Function.comp_apply, id_eq]
    rw [projSliceReg_sliceMap C hw, C.regChart.right_inv hw]
  have hc_inv : (mvfderiv 𝓘(ℝ, Plane) C.regChart b).IsInvertible :=
    AtlasConnection.mvfderiv_chart_isInvertible C.regChart C.regChart_mem_maximalAtlas hb_src
  have hdu_mv : mvfderiv 𝓘(ℝ, Plane) C.regChart (projSliceReg S (C.sliceMap (0, 0)))
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (C.sliceMap (0, 0)) u) =
      mvfderiv 𝓘(ℝ, Plane) C.regChart b X := by
    have h1 : mvfderiv 𝓘(ℝ, Plane) ((C.regChart ∘ projSliceReg S) ∘ C.sliceMap) (0, 0)
        (toTS (0, 0) (mvfderiv 𝓘(ℝ, Plane) C.regChart b X)) =
        mvfderiv 𝓘(ℝ, Plane) C.regChart (projSliceReg S (C.sliceMap (0, 0)))
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (C.sliceMap (0, 0)) u) := by
      rw [mvfderiv_comp (0, 0) (hc_md.comp _ hproj_md0) hsm_md0, ContinuousLinearMap.comp_apply,
          mvfderiv_comp _ hc_md hproj_md0, ContinuousLinearMap.comp_apply]
    have h2 : mvfderiv 𝓘(ℝ, Plane) ((C.regChart ∘ projSliceReg S) ∘ C.sliceMap) (0, 0)
        (toTS (0, 0) (mvfderiv 𝓘(ℝ, Plane) C.regChart b X)) =
        mvfderiv 𝓘(ℝ, Plane) C.regChart b X := by
      unfold mvfderiv
      rw [hsec_ev.mfderiv_eq]
      have hcast : ∀ {x y : Plane} (v : TangentSpace 𝓘(ℝ, Plane) x),
          fromTS y ((tangentSpaceCast 𝓘(ℝ, Plane) x y) v) = fromTS x v := fun _ => rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcast, mfderiv_id]
      exact fromTS_toTS (0, 0) (mvfderiv 𝓘(ℝ, Plane) C.regChart b X)
    exact h1.symm.trans h2
  have hdu : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (C.sliceMap (0, 0)) u =
      (tangentSpaceCast 𝓘(ℝ, Plane) b (projSliceReg S (C.sliceMap (0, 0)))) X := by
    have haux : ∀ (b₁ : BReg S) (hb₁ : b₁ = b) (Y : TangentSpace 𝓘(ℝ, Plane) b₁),
        mvfderiv 𝓘(ℝ, Plane) C.regChart b₁ Y = mvfderiv 𝓘(ℝ, Plane) C.regChart b X →
        Y = (tangentSpaceCast 𝓘(ℝ, Plane) b b₁) X := by
      rintro _ rfl Y h
      exact hc_inv.injective h
    exact haux _ hproj_0 _ hdu_mv
  have hu_proj_ne : horizProjSlice S (C.sliceMap (0, 0)) u ≠ 0 := by
    intro h0
    have hdu0 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (C.sliceMap (0, 0)) u = 0 :=
      (mfderiv_projSliceReg_eq_zero_iff S hq0_reg u).mpr
        ((horizProjSlice_eq_zero_iff S hq0_reg u).mp h0)
    rw [hdu] at hdu0
    exact hX ((tangentSpaceCast 𝓘(ℝ, Plane) b _).injective (hdu0.trans (map_zero _).symm))
  have hpos : 0 < horizFormSlice S (C.sliceMap (0, 0)) u u :=
    gSlice_pos S (C.sliceMap (0, 0)) hu_proj_ne
  have heq := riemBReg_projSliceReg S hq0_reg u u
  rw [hdu] at heq
  have htr : ∀ (b₁ : BReg S) (hb₁ : b₁ = b),
      riemBReg S b₁ ((tangentSpaceCast 𝓘(ℝ, Plane) b b₁) X) ((tangentSpaceCast 𝓘(ℝ, Plane) b b₁) X) =
      riemBReg S b X X := by
    rintro _ rfl; rfl
  rw [htr _ hproj_0] at heq
  rwa [heq]

/-- Coordinate representation of `riemBReg S` in any `C.posChart`. -/
def riemInPosChart {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (w : Plane) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  let b := C.posChart.symm w
  let A := (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart.symm w).comp (toTS w)
  (riemBReg S b).bilinearComp A A

theorem riemInPosChart_eq_horizForm {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) {w : Plane} (hw : w ∈ C.posChart.target) (u v : Plane) :
    riemInPosChart C w u v =
      horizFormSlice S (C.sliceMap (C.posFlip w))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) (C.sliceMap ∘ C.posFlip) w (toTS w u))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) (C.sliceMap ∘ C.posFlip) w (toTS w v)) := by
  have hw_lt : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := by rwa [C.posChart_target] at hw
  have hfw_lt : (C.posFlip w).1 ^ 2 + (C.posFlip w).2 ^ 2 < C.δ ^ 2 := by
    rw [C.posFlip_norm_sq]; exact hw_lt
  have hsec_ev : (projSliceReg S ∘ (C.sliceMap ∘ C.posFlip)) =ᶠ[𝓝 w] C.posChart.symm := by
    filter_upwards [(isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hw_lt]
      with z hz
    have hfz : (C.posFlip z).1 ^ 2 + (C.posFlip z).2 ^ 2 < C.δ ^ 2 := by
      rw [C.posFlip_norm_sq]; exact hz
    simp only [Function.comp_apply, projSliceReg_sliceMap C hfz, C.posChart_symm_apply]
  have hmap_sm : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ (C.sliceMap ∘ C.posFlip) w := by
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ C.sliceMap (C.posFlip w) :=
      C.sliceMap_smooth.contMDiffAt
        ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hfw_lt)
    exact h1.comp w C.posFlip.contDiff.contMDiff.contMDiffAt
  have hq_reg : C.sliceMap (C.posFlip w) ∈ sliceIntReg S := C.sliceMap_regular (C.posFlip w) hfw_lt
  have hproj_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (C.sliceMap (C.posFlip w)) :=
    ((projSliceReg_smoothOn S).contMDiffAt ((isOpen_sliceIntReg S).mem_nhds hq_reg)).mdifferentiableAt (by simp)
  have hpt : C.posChart.symm w = projSliceReg S (C.sliceMap (C.posFlip w)) :=
    hsec_ev.self_of_nhds.symm
  have hd : ∀ z : Plane,
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart.symm w (toTS w z) =
        (tangentSpaceCast 𝓘(ℝ, Plane) (projSliceReg S (C.sliceMap (C.posFlip w))) (C.posChart.symm w))
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) (projSliceReg S) (C.sliceMap (C.posFlip w))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) (C.sliceMap ∘ C.posFlip) w (toTS w z))) := fun z => by
    have h1 := mfderiv_comp_apply (g := projSliceReg S) (f := C.sliceMap ∘ C.posFlip) w
      hproj_md (hmap_sm.mdifferentiableAt (by simp)) (toTS w z)
    rw [hsec_ev.mfderiv_eq] at h1
    have hcast_symm := (tangentSpaceCast 𝓘(ℝ, Plane) (C.posChart.symm w)
      ((projSliceReg S ∘ (C.sliceMap ∘ C.posFlip)) w)).symm_apply_apply
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart.symm w (toTS w z))
    exact hcast_symm.symm.trans (congrArg (tangentSpaceCast 𝓘(ℝ, Plane) _ (C.posChart.symm w)) h1)
  dsimp only [riemInPosChart, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]
  rw [hd u, hd v]
  have htr : ∀ (b₁ : BReg S) (hb₁ : b₁ = projSliceReg S (C.sliceMap (C.posFlip w)))
      (x₁ y₁ : TangentSpace 𝓘(ℝ, Plane) (projSliceReg S (C.sliceMap (C.posFlip w)))),
      riemBReg S b₁
        ((tangentSpaceCast 𝓘(ℝ, Plane) (projSliceReg S (C.sliceMap (C.posFlip w))) b₁) x₁)
        ((tangentSpaceCast 𝓘(ℝ, Plane) (projSliceReg S (C.sliceMap (C.posFlip w))) b₁) y₁) =
      riemBReg S (projSliceReg S (C.sliceMap (C.posFlip w))) x₁ y₁ := by
    rintro _ rfl _ _; rfl
  rw [htr (C.posChart.symm w) hpt]
  exact riemBReg_projSliceReg S hq_reg _ _

/-- Smoothness (`C^∞`) of `riemInPosChart C` on `C.posChart.target`. -/
theorem riemInPosChart_contDiffOn {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) :
    ContDiffOn ℝ ∞ (riemInPosChart C) C.posChart.target := by
  apply contDiffOn_clm_apply.mpr; intro u
  apply contDiffOn_clm_apply.mpr; intro v w₀ hw₀
  refine ContDiffAt.contDiffWithinAt ?_
  have hw₀_lt : w₀.1 ^ 2 + w₀.2 ^ 2 < C.δ ^ 2 := by rwa [C.posChart_target] at hw₀
  let σ : Plane → S.SliceInt := C.sliceMap ∘ C.posFlip
  have hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ σ C.posChart.target := by
    intro w hw
    have hw_lt : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := by rwa [C.posChart_target] at hw
    have hfw_lt : (C.posFlip w).1 ^ 2 + (C.posFlip w).2 ^ 2 < C.δ ^ 2 := by
      rw [C.posFlip_norm_sq]; exact hw_lt
    exact ((C.sliceMap_smooth.contMDiffAt
      ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hfw_lt)).comp
      w C.posFlip.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
  have hσ_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ σ w₀ :=
    hσ_sm.contMDiffAt (C.posChart.open_target.mem_nhds hw₀)
  let σM : Plane → S.M := S.sliceMarking.map ∘ σ
  have hσM_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σM w₀ :=
    (S.sliceMarking.embedded.contMDiff.contMDiffAt).comp w₀ hσ_at
  have hdσM_sm : ∀ z : Plane,
      ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Coord5)).tangent ∞
        (fun w => TotalSpace.mk' Coord5 (σM w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w z))) w₀ := fun z => by
    have ht : ContMDiffAt (𝓘(ℝ, Plane)).tangent (𝓘(ℝ, Coord5)).tangent ∞
        (tangentMap 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM) (TotalSpace.mk' Plane w₀ (toTS w₀ z)) :=
      hσM_at.contMDiffAt_tangentMap (by simp)
    have hsec : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
        (fun w => TotalSpace.mk' Plane (E := TangentSpace 𝓘(ℝ, Plane)) w (toTS w z)) w₀ :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
    exact ht.comp w₀ hsec
  have hΦ1M_sm : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Coord5)).tangent ∞
      (fun w => TotalSpace.mk' Coord5 (σM w) (S.Φ₁ (σM w))) w₀ :=
    (killingFieldM_smooth S 1 (σM w₀)).comp w₀ hσM_at
  have hΦ2M_sm : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Coord5)).tangent ∞
      (fun w => TotalSpace.mk' Coord5 (σM w) (S.Φ₂ (σM w))) w₀ :=
    (killingFieldM_smooth S 2 (σM w₀)).comp w₀ hσM_at
  have h_uv := pair_along_plane_contDiffAt S.g.toPseudoRiemannianMetric hσM_at (hdσM_sm u) (hdσM_sm v)
  have h_u1 := pair_along_plane_contDiffAt S.g.toPseudoRiemannianMetric hσM_at (hdσM_sm u) hΦ1M_sm
  have h_u2 := pair_along_plane_contDiffAt S.g.toPseudoRiemannianMetric hσM_at (hdσM_sm u) hΦ2M_sm
  have h_v1 := pair_along_plane_contDiffAt S.g.toPseudoRiemannianMetric hσM_at (hdσM_sm v) hΦ1M_sm
  have h_v2 := pair_along_plane_contDiffAt S.g.toPseudoRiemannianMetric hσM_at (hdσM_sm v) hΦ2M_sm
  have h_11 := pair_along_plane_contDiffAt S.g.toPseudoRiemannianMetric hσM_at hΦ1M_sm hΦ1M_sm
  have h_12 := pair_along_plane_contDiffAt S.g.toPseudoRiemannianMetric hσM_at hΦ1M_sm hΦ2M_sm
  have h_22 := pair_along_plane_contDiffAt S.g.toPseudoRiemannianMetric hσM_at hΦ2M_sm hΦ2M_sm
  have hfw₀_lt : (C.posFlip w₀).1 ^ 2 + (C.posFlip w₀).2 ^ 2 < C.δ ^ 2 := by
    rw [C.posFlip_norm_sq]; exact hw₀_lt
  have hdet_pos : 0 < axDetSlice S (σ w₀) :=
    axDetSlice_pos S (C.sliceMap_regular (C.posFlip w₀) hfw₀_lt)
  have hdet_eq : ∀ w, axDetSlice S (σ w) =
      S.g.form (σM w) (S.Φ₁ (σM w)) (S.Φ₁ (σM w)) *
      S.g.form (σM w) (S.Φ₂ (σM w)) (S.Φ₂ (σM w)) -
      (S.g.form (σM w) (S.Φ₁ (σM w)) (S.Φ₂ (σM w))) ^ 2 := fun w => by
    dsimp only [axDetSlice, ax11Slice, ax12Slice, ax22Slice, gSlice, pullbackRiemannianMetric,
      LorentzianMetric.sliceFlat, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.comp_apply, σM, Function.comp_apply]
    rw [mfderiv_sliceMarking_ΦSlice₁, mfderiv_sliceMarking_ΦSlice₂]
  have hdet_cd : ContDiffAt ℝ ∞ (fun w => axDetSlice S (σ w)) w₀ :=
    ((h_11.mul h_22).sub (h_12.pow 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall hdet_eq)
  have hrat_cd : ContDiffAt ℝ ∞
      (fun w =>
        S.g.form (σM w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w u))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w v)) -
        (S.g.form (σM w) (S.Φ₂ (σM w)) (S.Φ₂ (σM w)) *
          S.g.form (σM w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w u)) (S.Φ₁ (σM w)) *
          S.g.form (σM w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w v)) (S.Φ₁ (σM w)) -
         S.g.form (σM w) (S.Φ₁ (σM w)) (S.Φ₂ (σM w)) *
          (S.g.form (σM w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w u)) (S.Φ₁ (σM w)) *
            S.g.form (σM w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w v)) (S.Φ₂ (σM w)) +
           S.g.form (σM w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w v)) (S.Φ₁ (σM w)) *
            S.g.form (σM w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w u)) (S.Φ₂ (σM w))) +
         S.g.form (σM w) (S.Φ₁ (σM w)) (S.Φ₁ (σM w)) *
          S.g.form (σM w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w u)) (S.Φ₂ (σM w)) *
          S.g.form (σM w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w v)) (S.Φ₂ (σM w))) /
        axDetSlice S (σ w)) w₀ := by
    have hnum := ((h_22.mul h_u1).mul h_v1).sub
      (h_12.mul ((h_u1.mul h_v2).add (h_v1.mul h_u2))) |>.add
      ((h_11.mul h_u2).mul h_v2)
    exact h_uv.sub (hnum.div hdet_cd hdet_pos.ne')
  refine hrat_cd.congr_of_eventuallyEq ?_
  filter_upwards [C.posChart.open_target.mem_nhds hw₀] with w hw
  have hw_lt : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := by rwa [C.posChart_target] at hw
  have hfw_lt : (C.posFlip w).1 ^ 2 + (C.posFlip w).2 ^ 2 < C.δ ^ 2 := by
    rw [C.posFlip_norm_sq]; exact hw_lt
  have hq_reg : σ w ∈ sliceIntReg S := C.sliceMap_regular (C.posFlip w) hfw_lt
  have hdet_ne : axDetSlice S (σ w) ≠ 0 := (axDetSlice_pos S hq_reg).ne'
  rw [riemInPosChart_eq_horizForm C hw u v]
  have hσ_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) σ w :=
    (hσ_sm.contMDiffAt (C.posChart.open_target.mem_nhds hw)).mdifferentiableAt (by simp)
  have hd_chain : ∀ z : Plane,
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σM w (toTS w z) =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (σ w)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) σ w (toTS w z)) := fun z =>
    mfderiv_comp_apply w (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _) hσ_md (toTS w z)
  let q1 := σ w
  let U : TangentSpace 𝓘(ℝ, Coord4) q1 := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) σ w (toTS w u)
  let V : TangentSpace 𝓘(ℝ, Coord4) q1 := mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) σ w (toTS w v)
  have horth1 : ∀ Z : TangentSpace 𝓘(ℝ, Coord4) q1,
      (gSlice S).form q1 (horizProjSlice S q1 Z) (ΦSlice₁ S q1) = 0 := by
    intro Z
    have hsym := (gSlice S).symmetric q1 (ΦSlice₂ S q1) (ΦSlice₁ S q1)
    dsimp only [horizProjSlice]
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, map_sub, map_smul]
    change (gSlice S).form q1 Z (ΦSlice₁ S q1) -
      ((axDetSlice S q1)⁻¹ * (ax22Slice S q1 * (gSlice S).form q1 Z (ΦSlice₁ S q1) -
        ax12Slice S q1 * (gSlice S).form q1 Z (ΦSlice₂ S q1))) * ax11Slice S q1 -
      ((axDetSlice S q1)⁻¹ * (-ax12Slice S q1 * (gSlice S).form q1 Z (ΦSlice₁ S q1) +
        ax11Slice S q1 * (gSlice S).form q1 Z (ΦSlice₂ S q1))) *
        (gSlice S).form q1 (ΦSlice₂ S q1) (ΦSlice₁ S q1) = 0
    rw [hsym]
    change (gSlice S).form q1 Z (ΦSlice₁ S q1) -
      ((axDetSlice S q1)⁻¹ * (ax22Slice S q1 * (gSlice S).form q1 Z (ΦSlice₁ S q1) -
        ax12Slice S q1 * (gSlice S).form q1 Z (ΦSlice₂ S q1))) * ax11Slice S q1 -
      ((axDetSlice S q1)⁻¹ * (-ax12Slice S q1 * (gSlice S).form q1 Z (ΦSlice₁ S q1) +
        ax11Slice S q1 * (gSlice S).form q1 Z (ΦSlice₂ S q1))) * ax12Slice S q1 = 0
    have hdet_def : ax11Slice S q1 * ax22Slice S q1 - (ax12Slice S q1) ^ 2 = axDetSlice S q1 := rfl
    calc _ = (gSlice S).form q1 Z (ΦSlice₁ S q1) *
          (1 - (axDetSlice S q1)⁻¹ * (ax11Slice S q1 * ax22Slice S q1 - (ax12Slice S q1) ^ 2)) := by ring
      _ = (gSlice S).form q1 Z (ΦSlice₁ S q1) * (1 - (axDetSlice S q1)⁻¹ * axDetSlice S q1) := by
          rw [hdet_def]
      _ = 0 := by rw [inv_mul_cancel₀ hdet_ne, sub_self, mul_zero]
  have horth2 : ∀ Z : TangentSpace 𝓘(ℝ, Coord4) q1,
      (gSlice S).form q1 (horizProjSlice S q1 Z) (ΦSlice₂ S q1) = 0 := by
    intro Z
    dsimp only [horizProjSlice]
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, map_sub, map_smul]
    change (gSlice S).form q1 Z (ΦSlice₂ S q1) -
      ((axDetSlice S q1)⁻¹ * (ax22Slice S q1 * (gSlice S).form q1 Z (ΦSlice₁ S q1) -
        ax12Slice S q1 * (gSlice S).form q1 Z (ΦSlice₂ S q1))) * ax12Slice S q1 -
      ((axDetSlice S q1)⁻¹ * (-ax12Slice S q1 * (gSlice S).form q1 Z (ΦSlice₁ S q1) +
        ax11Slice S q1 * (gSlice S).form q1 Z (ΦSlice₂ S q1))) * ax22Slice S q1 = 0
    have hdet_def : ax11Slice S q1 * ax22Slice S q1 - (ax12Slice S q1) ^ 2 = axDetSlice S q1 := rfl
    calc _ = (gSlice S).form q1 Z (ΦSlice₂ S q1) *
          (1 - (axDetSlice S q1)⁻¹ * (ax11Slice S q1 * ax22Slice S q1 - (ax12Slice S q1) ^ 2)) := by ring
      _ = (gSlice S).form q1 Z (ΦSlice₂ S q1) * (1 - (axDetSlice S q1)⁻¹ * axDetSlice S q1) := by
          rw [hdet_def]
      _ = 0 := by rw [inv_mul_cancel₀ hdet_ne, sub_self, mul_zero]
  have hform : horizFormSlice S q1 U V =
      (gSlice S).form q1 U V -
      (ax22Slice S q1 * (gSlice S).form q1 U (ΦSlice₁ S q1) * (gSlice S).form q1 V (ΦSlice₁ S q1) -
       ax12Slice S q1 * ((gSlice S).form q1 U (ΦSlice₁ S q1) * (gSlice S).form q1 V (ΦSlice₂ S q1) +
        (gSlice S).form q1 V (ΦSlice₁ S q1) * (gSlice S).form q1 U (ΦSlice₂ S q1)) +
       ax11Slice S q1 * (gSlice S).form q1 U (ΦSlice₂ S q1) * (gSlice S).form q1 V (ΦSlice₂ S q1)) /
      axDetSlice S q1 := by
    dsimp only [horizFormSlice, ContinuousLinearMap.bilinearComp_apply]
    conv_lhs => arg 2; unfold horizProjSlice
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
      ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul, horth1 U, horth2 U,
      mul_zero, sub_zero]
    conv_lhs => arg 1; unfold horizProjSlice
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
      map_sub, map_smul]
    have hs1 : (gSlice S).form q1 (ΦSlice₁ S q1) V = (gSlice S).form q1 V (ΦSlice₁ S q1) :=
      (gSlice S).symmetric q1 _ _
    have hs2 : (gSlice S).form q1 (ΦSlice₂ S q1) V = (gSlice S).form q1 V (ΦSlice₂ S q1) :=
      (gSlice S).symmetric q1 _ _
    change (gSlice S).form q1 U V - _ * (gSlice S).form q1 (ΦSlice₁ S q1) V -
      _ * (gSlice S).form q1 (ΦSlice₂ S q1) V = _
    rw [hs1, hs2, div_eq_mul_inv]; ring
  change horizFormSlice S q1 U V = _
  rw [hform]
  dsimp only [q1, U, V, ax11Slice, ax12Slice, ax22Slice, gSlice, pullbackRiemannianMetric,
    LorentzianMetric.sliceFlat, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  have hσM_pt : σM w = S.sliceMarking.map (σ w) := rfl
  rw [← hd_chain u, ← hd_chain v, mfderiv_sliceMarking_ΦSlice₁, mfderiv_sliceMarking_ΦSlice₂, ← hσM_pt]

/-- Standard symplectic / determinant 2-form on `Plane = ℝ × ℝ`. -/
def stdAreaPlane : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem stdAreaPlane_apply (u v : Plane) :
    stdAreaPlane u v = u.1 * v.2 - u.2 * v.1 := by
  simp [stdAreaPlane, mul_comm]

theorem stdAreaPlane_comp (L : Plane →L[ℝ] Plane) (u v : Plane) :
    stdAreaPlane (L u) (L v) = detPlane L * stdAreaPlane u v := by
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => arg 1; rw [hu, map_add, map_smul, map_smul]
  conv_lhs => arg 2; rw [hv, map_add, map_smul, map_smul]
  simp only [stdAreaPlane_apply, detPlane, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

/-- `2×2` metric determinant of `riemInPosChart C w`. -/
def riemDetInPosChart {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (w : Plane) : ℝ :=
  riemInPosChart C w (1, 0) (1, 0) * riemInPosChart C w (0, 1) (0, 1) -
    (riemInPosChart C w (1, 0) (0, 1)) ^ 2

theorem riemDetInPosChart_pos {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) {w : Plane} (hw : w ∈ C.posChart.target) :
    0 < riemDetInPosChart C w := by
  have hb_src : C.posChart.symm w ∈ C.posChart.source := C.posChart.map_target hw
  let A : Plane →L[ℝ] TangentSpace 𝓘(ℝ, Plane) (C.posChart.symm w) :=
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart.symm w).comp (toTS w)
  have hsymm_inj : Function.Injective A := by
    intro u₁ u₂ hu
    have hc_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart (C.posChart.symm w) :=
      (contMDiffAt_of_mem_maximalAtlas C.posChart_mem_maximalAtlas hb_src).mdifferentiableAt (by simp)
    have hs_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart.symm w :=
      (contMDiffAt_symm_of_mem_maximalAtlas C.posChart_mem_maximalAtlas hw).mdifferentiableAt (by simp)
    have hev : (C.posChart ∘ C.posChart.symm) =ᶠ[𝓝 w] id := by
      filter_upwards [C.posChart.open_target.mem_nhds hw] with z hz
      exact C.posChart.right_inv hz
    have hmv : ∀ u : Plane, mvfderiv 𝓘(ℝ, Plane) C.posChart (C.posChart.symm w)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart.symm w (toTS w u)) = u := fun u => by
      have h1 : mvfderiv 𝓘(ℝ, Plane) (C.posChart ∘ C.posChart.symm) w (toTS w u) =
          mvfderiv 𝓘(ℝ, Plane) C.posChart (C.posChart.symm w)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart.symm w (toTS w u)) := by
        rw [mvfderiv_comp w hc_md hs_md, ContinuousLinearMap.comp_apply]
      have h2 : mvfderiv 𝓘(ℝ, Plane) (C.posChart ∘ C.posChart.symm) w (toTS w u) = u := by
        unfold mvfderiv
        rw [hev.mfderiv_eq]
        have hcast : ∀ {x y : Plane} (v : TangentSpace 𝓘(ℝ, Plane) x),
            fromTS y ((tangentSpaceCast 𝓘(ℝ, Plane) x y) v) = fromTS x v := fun _ => rfl
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcast, mfderiv_id]
        exact fromTS_toTS w u
      exact h1.symm.trans h2
    have := congrArg (mvfderiv 𝓘(ℝ, Plane) C.posChart (C.posChart.symm w)) hu
    simpa only [A, ContinuousLinearMap.comp_apply, hmv] using this
  have hquad_pos : ∀ {b : BReg S} (L : Plane →L[ℝ] TangentSpace 𝓘(ℝ, Plane) b),
      Function.Injective L →
      0 < riemBReg S b (L (1, 0)) (L (1, 0)) * riemBReg S b (L (0, 1)) (L (0, 1)) -
        (riemBReg S b (L (1, 0)) (L (0, 1))) ^ 2 := by
    intro b L hL
    let g11 := riemBReg S b (L (1, 0)) (L (1, 0))
    let g12 := riemBReg S b (L (1, 0)) (L (0, 1))
    let g22 := riemBReg S b (L (0, 1)) (L (0, 1))
    have hg11 : 0 < g11 :=
      riemBReg_pos S b (fun h0 => one_ne_zero (congrArg Prod.fst (hL (h0.trans (map_zero L).symm))))
    let v : Plane := (-g12, g11)
    have hv_ne : v ≠ 0 := fun h0 => hg11.ne' (congrArg Prod.snd h0)
    have hv_pos : 0 < riemBReg S b (L v) (L v) :=
      riemBReg_pos S b (fun h0 => hv_ne (hL (h0.trans (map_zero L).symm)))
    have hv_decomp : v = (-g12) • ((1 : ℝ), (0 : ℝ)) + g11 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [v]
    have hsym : riemBReg S b (L (0, 1)) (L (1, 0)) = g12 := riemBReg_symm S b _ _
    have hv_eq : riemBReg S b (L v) (L v) = g11 * (g11 * g22 - g12 ^ 2) := by
      conv_lhs => rw [hv_decomp]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]
      dsimp only [g11, g12, g22]; ring
    rw [hv_eq] at hv_pos
    exact pos_of_mul_pos_right hv_pos hg11.le
  exact hquad_pos A hsymm_inj

theorem riemDetInPosChart_contDiffOn {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) :
    ContDiffOn ℝ ∞ (riemDetInPosChart C) C.posChart.target := by
  have h := riemInPosChart_contDiffOn C
  have h11 : ContDiffOn ℝ ∞ (fun w => riemInPosChart C w (1, 0) (1, 0)) C.posChart.target :=
    (h.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have h12 : ContDiffOn ℝ ∞ (fun w => riemInPosChart C w (1, 0) (0, 1)) C.posChart.target :=
    (h.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have h22 : ContDiffOn ℝ ∞ (fun w => riemInPosChart C w (0, 1) (0, 1)) C.posChart.target :=
    (h.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact (h11.mul h22).sub (h12.pow 2)

/--Chosen regular slice chart witness around `b : BReg S`. -/
def bregChart {S : SmoothVacuumBlackHoleExterior} (b : BReg S) :
    Σ q₀ : S.SliceInt, RegularSliceChart S q₀ :=
  ⟨(breg_witness b).choose, (regularSliceChart_exists S (breg_witness b).choose_spec.1).some⟩

theorem bregChart_mem_posChart_source {S : SmoothVacuumBlackHoleExterior} (b : BReg S) :
    b ∈ (bregChart b).2.posChart.source := by
  rw [(bregChart b).2.posChart_source]
  change b.1 ∈ (bregChart b).2.quotTube
  rw [← (breg_witness b).choose_spec.2]
  exact (bregChart b).2.center_mem_quotTube

/-- Canonical global Riemannian area 2-form `areaBReg S` on `BReg S`. -/
def areaBReg (S : SmoothVacuumBlackHoleExterior) (b : BReg S) :
    TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] ℝ :=
  let C₀ := (bregChart b).2
  let A : TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] Plane := mvfderiv 𝓘(ℝ, Plane) C₀.posChart b
  Real.sqrt (riemDetInPosChart C₀ (C₀.posChart b)) • stdAreaPlane.bilinearComp A A

/-- Chart representation of `areaBReg S` in **every** positively oriented chart `C.posChart`:
`areaBReg S b X Y = √(det E_C(C.posChart b)) * stdAreaPlane (mvfderiv C.posChart b X) (mvfderiv C.posChart b Y)`. -/
theorem areaBReg_posChart_eq {S : SmoothVacuumBlackHoleExterior} {q₁ : S.SliceInt}
    (C₁ : RegularSliceChart S q₁) {b : BReg S} (hb : b ∈ C₁.posChart.source)
    (X Y : TangentSpace 𝓘(ℝ, Plane) b) :
    areaBReg S b X Y =
      Real.sqrt (riemDetInPosChart C₁ (C₁.posChart b)) *
        stdAreaPlane (mvfderiv 𝓘(ℝ, Plane) C₁.posChart b X)
          (mvfderiv 𝓘(ℝ, Plane) C₁.posChart b Y) := by
  let C₀ := (bregChart b).2
  have hb₀ : b ∈ C₀.posChart.source := bregChart_mem_posChart_source b
  let w₁ := C₁.posChart b
  let w₀ := C₀.posChart b
  have hw₁ : w₁ ∈ C₁.posChart.target := C₁.posChart.map_source hb
  have hw₀ : w₀ ∈ C₀.posChart.target := C₀.posChart.map_source hb₀
  let J : Plane →L[ℝ] Plane := fderiv ℝ (C₀.posChart ∘ C₁.posChart.symm) w₁
  have hJ_pos : 0 < detPlane J := posChart_transition_det_pos C₁ C₀ ⟨hb, hb₀⟩
  have hc₁_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₁.posChart b :=
    (contMDiffAt_of_mem_maximalAtlas C₁.posChart_mem_maximalAtlas hb).mdifferentiableAt (by simp)
  have hc₀_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.posChart b :=
    (contMDiffAt_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hb₀).mdifferentiableAt (by simp)
  have hs₁_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₁.posChart.symm w₁ :=
    (contMDiffAt_symm_of_mem_maximalAtlas C₁.posChart_mem_maximalAtlas hw₁).mdifferentiableAt (by simp)
  have hs₀_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.posChart.symm w₀ :=
    (contMDiffAt_symm_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hw₀).mdifferentiableAt (by simp)
  have hT_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (C₀.posChart ∘ C₁.posChart.symm) w₁ := by
    have hpt : C₁.posChart.symm w₁ = b := C₁.posChart.left_inv hb
    have hc₀_md' : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.posChart
        (C₁.posChart.symm w₁) := by rw [hpt]; exact hc₀_md
    exact hc₀_md'.comp w₁ hs₁_md
  have hJ_chain : ∀ Z : TangentSpace 𝓘(ℝ, Plane) b,
      mvfderiv 𝓘(ℝ, Plane) C₀.posChart b Z =
        J (mvfderiv 𝓘(ℝ, Plane) C₁.posChart b Z) := fun Z => by
    have hev : ((C₀.posChart ∘ C₁.posChart.symm) ∘ C₁.posChart) =ᶠ[𝓝 b] C₀.posChart := by
      filter_upwards [C₁.posChart.open_source.mem_nhds hb] with x hx
      simp [C₁.posChart.left_inv hx]
    have h1 : mvfderiv 𝓘(ℝ, Plane) ((C₀.posChart ∘ C₁.posChart.symm) ∘ C₁.posChart) b Z =
        mvfderiv 𝓘(ℝ, Plane) (C₀.posChart ∘ C₁.posChart.symm) w₁
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₁.posChart b Z) := by
      unfold mvfderiv
      exact congrArg (fromTS _)
        (mfderiv_comp_apply (g := C₀.posChart ∘ C₁.posChart.symm)
          (f := (C₁.posChart : BReg S → Plane)) b hT_md hc₁_md Z)
    have h2 : mvfderiv 𝓘(ℝ, Plane) ((C₀.posChart ∘ C₁.posChart.symm) ∘ C₁.posChart) b Z =
        mvfderiv 𝓘(ℝ, Plane) C₀.posChart b Z := by
      unfold mvfderiv
      rw [hev.mfderiv_eq]
      have hcast : ∀ {x y : Plane} (v : TangentSpace 𝓘(ℝ, Plane) x),
          fromTS y ((tangentSpaceCast 𝓘(ℝ, Plane) x y) v) = fromTS x v := fun _ => rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcast]
    have h3 : mvfderiv 𝓘(ℝ, Plane) (C₀.posChart ∘ C₁.posChart.symm) w₁
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₁.posChart b Z) =
        J (mvfderiv 𝓘(ℝ, Plane) C₁.posChart b Z) := by
      rw [← toTS_fromTS w₁ (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₁.posChart b Z), mvfderiv_eq_fderiv]
      rfl
    exact h2.symm.trans (h1.trans h3)
  have hsymm_chain : ∀ u : Plane,
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₁.posChart.symm w₁ (toTS w₁ u) =
        (tangentSpaceCast 𝓘(ℝ, Plane) (C₀.posChart.symm w₀) (C₁.posChart.symm w₁))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.posChart.symm w₀ (toTS w₀ (J u))) := fun u => by
    have ho : IsOpen (C₁.posChart.target ∩ C₁.posChart.symm ⁻¹' C₀.posChart.source) :=
      C₁.posChart.continuousOn_invFun.isOpen_inter_preimage
        C₁.posChart.open_target C₀.posChart.open_source
    have hev : (C₀.posChart.symm ∘ (C₀.posChart ∘ C₁.posChart.symm)) =ᶠ[𝓝 w₁] C₁.posChart.symm := by
      filter_upwards [ho.mem_nhds ⟨hw₁, by simp [w₁, C₁.posChart.left_inv hb, hb₀]⟩] with z ⟨_, hz₀⟩
      simp [C₀.posChart.left_inv hz₀]
    have hpt0 : (C₀.posChart ∘ C₁.posChart.symm) w₁ = w₀ := by
      simp [w₁, w₀, C₁.posChart.left_inv hb]
    have hcomp := mfderiv_comp_apply (g := C₀.posChart.symm) (f := C₀.posChart ∘ C₁.posChart.symm)
      w₁ (by rw [hpt0]; exact hs₀_md) hT_md (toTS w₁ u)
    rw [hev.mfderiv_eq] at hcomp
    have hdJ : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (C₀.posChart ∘ C₁.posChart.symm) w₁ (toTS w₁ u) =
        toTS ((C₀.posChart ∘ C₁.posChart.symm) w₁) (J u) := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective
      change mvfderiv 𝓘(ℝ, Plane) (C₀.posChart ∘ C₁.posChart.symm) w₁ (toTS w₁ u) = J u
      rw [mvfderiv_eq_fderiv]; rfl
    rw [hdJ] at hcomp
    have hcast_symm := (tangentSpaceCast 𝓘(ℝ, Plane) (C₁.posChart.symm w₁)
      ((C₀.posChart.symm ∘ (C₀.posChart ∘ C₁.posChart.symm)) w₁)).symm_apply_apply
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₁.posChart.symm w₁ (toTS w₁ u))
    have htr : ∀ (z₀ : Plane) (hz₀ : z₀ = w₀),
        (tangentSpaceCast 𝓘(ℝ, Plane) (C₀.posChart.symm z₀) (C₁.posChart.symm w₁))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.posChart.symm z₀ (toTS z₀ (J u))) =
        (tangentSpaceCast 𝓘(ℝ, Plane) (C₀.posChart.symm w₀) (C₁.posChart.symm w₁))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.posChart.symm w₀ (toTS w₀ (J u))) := by
      rintro _ rfl; rfl
    exact hcast_symm.symm.trans ((congrArg (tangentSpaceCast 𝓘(ℝ, Plane) _ (C₁.posChart.symm w₁)) hcomp).trans
      (htr _ hpt0))
  have hriem_J : ∀ u v : Plane,
      riemInPosChart C₁ w₁ u v = riemInPosChart C₀ w₀ (J u) (J v) := fun u v => by
    dsimp only [riemInPosChart, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]
    rw [hsymm_chain u, hsymm_chain v]
    have hp1 : C₁.posChart.symm w₁ = b := C₁.posChart.left_inv hb
    have hp0 : C₀.posChart.symm w₀ = b := C₀.posChart.left_inv hb₀
    have htr : ∀ (b₁ b₀ : BReg S) (h₁ : b₁ = b) (h₀ : b₀ = b)
        (x₀ y₀ : TangentSpace 𝓘(ℝ, Plane) b₀),
        riemBReg S b₁
          ((tangentSpaceCast 𝓘(ℝ, Plane) b₀ b₁) x₀)
          ((tangentSpaceCast 𝓘(ℝ, Plane) b₀ b₁) y₀) =
        riemBReg S b₀ x₀ y₀ := by
      rintro _ _ rfl rfl _ _; rfl
    exact htr _ _ hp1 hp0 _ _
  have hdet_J : riemDetInPosChart C₁ w₁ = (detPlane J) ^ 2 * riemDetInPosChart C₀ w₀ := by
    dsimp only [riemDetInPosChart]
    rw [hriem_J (1, 0) (1, 0), hriem_J (0, 1) (0, 1), hriem_J (1, 0) (0, 1)]
    have h1 : J (1, 0) = (J (1, 0)).1 • ((1 : ℝ), (0 : ℝ)) + (J (1, 0)).2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have h2 : J (0, 1) = (J (0, 1)).1 • ((1 : ℝ), (0 : ℝ)) + (J (0, 1)).2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hsym : riemInPosChart C₀ w₀ (0, 1) (1, 0) = riemInPosChart C₀ w₀ (1, 0) (0, 1) := by
      dsimp [riemInPosChart]; exact riemBReg_symm S _ _ _
    conv_lhs =>
      arg 1; arg 1; rw [h1]
    conv_lhs =>
      arg 1; arg 2; rw [h2]
    conv_lhs =>
      arg 2; arg 1; rw [h1]; rw [h2]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym, detPlane]
    ring
  have hsqrt_J : Real.sqrt (riemDetInPosChart C₁ w₁) =
      detPlane J * Real.sqrt (riemDetInPosChart C₀ w₀) := by
    rw [hdet_J, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ_pos.le]
  dsimp only [areaBReg, smul_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
  change Real.sqrt (riemDetInPosChart C₀ w₀) *
      stdAreaPlane (mvfderiv 𝓘(ℝ, Plane) C₀.posChart b X)
        (mvfderiv 𝓘(ℝ, Plane) C₀.posChart b Y) = _
  rw [hJ_chain X, hJ_chain Y, stdAreaPlane_comp, hsqrt_J]
  ring

theorem areaBReg_self (S : SmoothVacuumBlackHoleExterior) (b : BReg S)
    (X : TangentSpace 𝓘(ℝ, Plane) b) : areaBReg S b X X = 0 := by
  simp only [areaBReg, smul_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul,
    stdAreaPlane_apply]
  ring

theorem areaBReg_skew (S : SmoothVacuumBlackHoleExterior) (b : BReg S)
    (X Y : TangentSpace 𝓘(ℝ, Plane) b) :
    areaBReg S b X Y = - areaBReg S b Y X := by
  simp only [areaBReg, smul_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul,
    stdAreaPlane_apply]
  ring

/-- Dual vector field `Y = areaDualVec S νB` solving `areaBReg S b (Y b) X = νB b X`. -/
def areaDualVec (S : SmoothVacuumBlackHoleExterior)
    (νB : (b : BReg S) → TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] ℝ)
    (b : BReg S) : TangentSpace 𝓘(ℝ, Plane) b :=
  let C₀ := (bregChart b).2
  let α := Real.sqrt (riemDetInPosChart C₀ (C₀.posChart b))
  let u1 : TangentSpace 𝓘(ℝ, Plane) b := AtlasChart.field C₀.posChart ((1 : ℝ), (0 : ℝ)) b
  let u2 : TangentSpace 𝓘(ℝ, Plane) b := AtlasChart.field C₀.posChart ((0 : ℝ), (1 : ℝ)) b
  (α⁻¹ * νB b u2) • u1 - (α⁻¹ * νB b u1) • u2

theorem mvfderiv_atlasField {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} (hp : p ∈ e.source) (u : E) :
    mvfderiv 𝓘(ℝ, E) e p (AtlasChart.field e u p) = u :=
  AtlasChart.push_field e he u hp

theorem areaBReg_areaDualVec (S : SmoothVacuumBlackHoleExterior)
    (νB : (b : BReg S) → TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] ℝ)
    (b : BReg S) (X : TangentSpace 𝓘(ℝ, Plane) b) :
    areaBReg S b (areaDualVec S νB b) X = νB b X := by
  let C₀ := (bregChart b).2
  have hb_src : b ∈ C₀.posChart.source := bregChart_mem_posChart_source b
  have hw₀ : C₀.posChart b ∈ C₀.posChart.target := C₀.posChart.map_source hb_src
  have hα_pos : 0 < Real.sqrt (riemDetInPosChart C₀ (C₀.posChart b)) :=
    Real.sqrt_pos.mpr (riemDetInPosChart_pos C₀ hw₀)
  let u1 : TangentSpace 𝓘(ℝ, Plane) b := AtlasChart.field C₀.posChart ((1 : ℝ), (0 : ℝ)) b
  let u2 : TangentSpace 𝓘(ℝ, Plane) b := AtlasChart.field C₀.posChart ((0 : ℝ), (1 : ℝ)) b
  have hdu1 : mvfderiv 𝓘(ℝ, Plane) C₀.posChart b u1 = (1, 0) :=
    mvfderiv_atlasField C₀.posChart C₀.posChart_mem_maximalAtlas hb_src (1, 0)
  have hdu2 : mvfderiv 𝓘(ℝ, Plane) C₀.posChart b u2 = (0, 1) :=
    mvfderiv_atlasField C₀.posChart C₀.posChart_mem_maximalAtlas hb_src (0, 1)
  have hX_decomp : X = (mvfderiv 𝓘(ℝ, Plane) C₀.posChart b X).1 • u1 +
      (mvfderiv 𝓘(ℝ, Plane) C₀.posChart b X).2 • u2 := by
    have hinv := AtlasConnection.mvfderiv_chart_isInvertible C₀.posChart C₀.posChart_mem_maximalAtlas hb_src
    apply hinv.injective
    rw [map_add, map_smul, map_smul, hdu1, hdu2]
    ext <;> simp
  rw [areaBReg_posChart_eq C₀ hb_src]
  dsimp only [areaDualVec]
  change Real.sqrt (riemDetInPosChart C₀ (C₀.posChart b)) *
      stdAreaPlane (mvfderiv 𝓘(ℝ, Plane) C₀.posChart b
        (((Real.sqrt (riemDetInPosChart C₀ (C₀.posChart b)))⁻¹ * νB b u2) • u1 -
         ((Real.sqrt (riemDetInPosChart C₀ (C₀.posChart b)))⁻¹ * νB b u1) • u2))
        (mvfderiv 𝓘(ℝ, Plane) C₀.posChart b X) = νB b X
  rw [map_sub, map_smul, map_smul, hdu1, hdu2, stdAreaPlane_apply]
  conv_rhs => rw [hX_decomp, map_add, map_smul, map_smul]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_one, mul_zero, sub_zero, zero_sub]
  field_simp [hα_pos.ne']; ring

/-- Uniqueness of `Y` satisfying `∀ X, areaBReg S b Y X = νB b X`. -/
theorem eq_areaDualVec_of_forall_areaBReg (S : SmoothVacuumBlackHoleExterior)
    (νB : (b : BReg S) → TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] ℝ)
    (b : BReg S) (Y : TangentSpace 𝓘(ℝ, Plane) b)
    (hY : ∀ X, areaBReg S b Y X = νB b X) :
    Y = areaDualVec S νB b := by
  let C₀ := (bregChart b).2
  have hb_src : b ∈ C₀.posChart.source := bregChart_mem_posChart_source b
  have hw₀ : C₀.posChart b ∈ C₀.posChart.target := C₀.posChart.map_source hb_src
  have hα_pos : 0 < Real.sqrt (riemDetInPosChart C₀ (C₀.posChart b)) :=
    Real.sqrt_pos.mpr (riemDetInPosChart_pos C₀ hw₀)
  have hinv := AtlasConnection.mvfderiv_chart_isInvertible C₀.posChart C₀.posChart_mem_maximalAtlas hb_src
  have hdiff : ∀ X, areaBReg S b (Y - areaDualVec S νB b) X = 0 := fun X => by
    rw [map_sub, sub_apply, hY X, areaBReg_areaDualVec, sub_self]
  apply sub_eq_zero.mp
  apply hinv.injective
  rw [map_zero]
  set Z := mvfderiv 𝓘(ℝ, Plane) C₀.posChart b (Y - areaDualVec S νB b)
  have hZ : ∀ u : Plane, stdAreaPlane Z u = 0 := fun u => by
    have h1 := hdiff ((mvfderiv 𝓘(ℝ, Plane) C₀.posChart b).inverse u)
    rw [areaBReg_posChart_eq C₀ hb_src, hinv.self_apply_inverse] at h1
    exact (mul_eq_zero.mp h1).resolve_left hα_pos.ne'
  have hZ1 : Z.1 = 0 := by simpa [stdAreaPlane_apply] using hZ (0, 1)
  have hZ2 : Z.2 = 0 := by
    have := hZ (1, 0)
    simp only [stdAreaPlane_apply, mul_zero, mul_one, zero_sub, neg_eq_zero] at this
    exact this
  ext; exact hZ1; exact hZ2

/-- Representation of `areaDualVec S νB b` in **every** positively oriented chart `C₁.posChart`. -/
theorem areaDualVec_posChart_eq {S : SmoothVacuumBlackHoleExterior} {q₁ : S.SliceInt}
    (C₁ : RegularSliceChart S q₁)
    (νB : (b : BReg S) → TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] ℝ)
    {b : BReg S} (hb : b ∈ C₁.posChart.source) :
    areaDualVec S νB b =
      ((Real.sqrt (riemDetInPosChart C₁ (C₁.posChart b)))⁻¹ *
        νB b (AtlasChart.field C₁.posChart ((0 : ℝ), (1 : ℝ)) b)) •
        AtlasChart.field C₁.posChart ((1 : ℝ), (0 : ℝ)) b -
      ((Real.sqrt (riemDetInPosChart C₁ (C₁.posChart b)))⁻¹ *
        νB b (AtlasChart.field C₁.posChart ((1 : ℝ), (0 : ℝ)) b)) •
        AtlasChart.field C₁.posChart ((0 : ℝ), (1 : ℝ)) b := by
  symm
  apply eq_areaDualVec_of_forall_areaBReg S νB b
  intro X
  have hw₁ : C₁.posChart b ∈ C₁.posChart.target := C₁.posChart.map_source hb
  have hα_pos : 0 < Real.sqrt (riemDetInPosChart C₁ (C₁.posChart b)) :=
    Real.sqrt_pos.mpr (riemDetInPosChart_pos C₁ hw₁)
  let u1 : TangentSpace 𝓘(ℝ, Plane) b := AtlasChart.field C₁.posChart ((1 : ℝ), (0 : ℝ)) b
  let u2 : TangentSpace 𝓘(ℝ, Plane) b := AtlasChart.field C₁.posChart ((0 : ℝ), (1 : ℝ)) b
  have hdu1 : mvfderiv 𝓘(ℝ, Plane) C₁.posChart b u1 = (1, 0) :=
    mvfderiv_atlasField C₁.posChart C₁.posChart_mem_maximalAtlas hb (1, 0)
  have hdu2 : mvfderiv 𝓘(ℝ, Plane) C₁.posChart b u2 = (0, 1) :=
    mvfderiv_atlasField C₁.posChart C₁.posChart_mem_maximalAtlas hb (0, 1)
  have hX_decomp : X = (mvfderiv 𝓘(ℝ, Plane) C₁.posChart b X).1 • u1 +
      (mvfderiv 𝓘(ℝ, Plane) C₁.posChart b X).2 • u2 := by
    have hinv := AtlasConnection.mvfderiv_chart_isInvertible C₁.posChart C₁.posChart_mem_maximalAtlas hb
    apply hinv.injective
    rw [map_add, map_smul, map_smul, hdu1, hdu2]
    ext <;> simp
  change areaBReg S b
      (((Real.sqrt (riemDetInPosChart C₁ (C₁.posChart b)))⁻¹ * νB b u2) • u1 -
       ((Real.sqrt (riemDetInPosChart C₁ (C₁.posChart b)))⁻¹ * νB b u1) • u2) X = νB b X
  rw [areaBReg_posChart_eq C₁ hb, map_sub, map_smul, map_smul, hdu1, hdu2, stdAreaPlane_apply]
  conv_rhs => rw [hX_decomp, map_add, map_smul, map_smul]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_one, mul_zero, sub_zero, zero_sub]
  field_simp [hα_pos.ne']; ring

/-- Smoothness (`C^∞`) of `areaDualVec S νB` whenever pairing `νB` against locally smooth vector
fields is `C^∞`. -/
theorem areaDualVec_contMDiff (S : SmoothVacuumBlackHoleExterior)
    (νB : (b : BReg S) → TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] ℝ)
    (hν_sm : ∀ (b₀ : BReg S) (V : (b : BReg S) → TangentSpace 𝓘(ℝ, Plane) b),
      ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
        (fun b => TotalSpace.mk' Plane b (V b)) b₀ →
      ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun b => νB b (V b)) b₀) :
    ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
      (fun b => TotalSpace.mk' Plane b (areaDualVec S νB b)) := by
  intro b₀
  obtain ⟨q₁, hq₁, hqb₁⟩ := breg_witness b₀
  obtain ⟨C₁⟩ := regularSliceChart_exists S hq₁
  have hb₀ : b₀ ∈ C₁.posChart.source := by
    rw [C₁.posChart_source]; change b₀.1 ∈ C₁.quotTube; rw [← hqb₁]; exact C₁.center_mem_quotTube
  let w₀ := C₁.posChart b₀
  have hw₀ : w₀ ∈ C₁.posChart.target := C₁.posChart.map_source hb₀
  have hsymm_w₀ : C₁.posChart.symm w₀ = b₀ := C₁.posChart.left_inv hb₀
  have hdet_pos : 0 < riemDetInPosChart C₁ w₀ := riemDetInPosChart_pos C₁ hw₀
  have hα_inv_cd : ContDiffAt ℝ ∞ (fun w => (Real.sqrt (riemDetInPosChart C₁ w))⁻¹) w₀ :=
    (((riemDetInPosChart_contDiffOn C₁).contDiffAt
      (C₁.posChart.open_target.mem_nhds hw₀)).sqrt hdet_pos.ne').inv
      (Real.sqrt_pos.mpr hdet_pos).ne'
  let U1 : (b : BReg S) → TangentSpace 𝓘(ℝ, Plane) b := AtlasChart.field C₁.posChart ((1 : ℝ), (0 : ℝ))
  let U2 : (b : BReg S) → TangentSpace 𝓘(ℝ, Plane) b := AtlasChart.field C₁.posChart ((0 : ℝ), (1 : ℝ))
  have hU1_sm : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
      (fun b => TotalSpace.mk' Plane b (U1 b)) b₀ :=
    AtlasChart.field_smooth C₁.posChart C₁.posChart_mem_maximalAtlas (1, 0) hb₀
  have hU2_sm : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
      (fun b => TotalSpace.mk' Plane b (U2 b)) b₀ :=
    AtlasChart.field_smooth C₁.posChart C₁.posChart_mem_maximalAtlas (0, 1) hb₀
  have hsymm_sm : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ C₁.posChart.symm w₀ :=
    contMDiffAt_symm_of_mem_maximalAtlas C₁.posChart_mem_maximalAtlas hw₀
  have hν1_cd : ContDiffAt ℝ ∞ (fun w => νB (C₁.posChart.symm w) (U1 (C₁.posChart.symm w))) w₀ :=
    contMDiffAt_iff_contDiffAt.mp ((hsymm_w₀.symm ▸ hν_sm b₀ U1 hU1_sm).comp w₀ hsymm_sm)
  have hν2_cd : ContDiffAt ℝ ∞ (fun w => νB (C₁.posChart.symm w) (U2 (C₁.posChart.symm w))) w₀ :=
    contMDiffAt_iff_contDiffAt.mp ((hsymm_w₀.symm ▸ hν_sm b₀ U2 hU2_sm).comp w₀ hsymm_sm)
  let F : Plane → Plane := fun w =>
    ((Real.sqrt (riemDetInPosChart C₁ w))⁻¹ * νB (C₁.posChart.symm w) (U2 (C₁.posChart.symm w))) •
      ((1 : ℝ), (0 : ℝ)) -
    ((Real.sqrt (riemDetInPosChart C₁ w))⁻¹ * νB (C₁.posChart.symm w) (U1 (C₁.posChart.symm w))) •
      ((0 : ℝ), (1 : ℝ))
  have hF_cd : ContDiffAt ℝ ∞ F w₀ :=
    ((hα_inv_cd.mul hν2_cd).smul contDiffAt_const).sub
      ((hα_inv_cd.mul hν1_cd).smul contDiffAt_const)
  have hpull_sm : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
      (fun b => TotalSpace.mk' Plane b (VectorField.mpullback 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₁.posChart F b)) b₀ :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr hF_cd).mpullback_vectorField_preimage
      (contMDiffAt_of_mem_maximalAtlas C₁.posChart_mem_maximalAtlas hb₀)
      (AtlasChart.deriv_invertible C₁.posChart C₁.posChart_mem_maximalAtlas hb₀) (by simp)
  refine hpull_sm.congr_of_eventuallyEq ?_
  filter_upwards [C₁.posChart.open_source.mem_nhds hb₀] with b hb
  congr 1
  symm
  change (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₁.posChart b).inverse (F (C₁.posChart b)) = areaDualVec S νB b
  dsimp only [F]
  rw [C₁.posChart.left_inv hb, map_sub, map_smul, map_smul, areaDualVec_posChart_eq C₁ νB hb]
  rfl

end QuotientMetricAndArea


/-! ## Section 3: Positively Oriented Monopoles & Integer Loop Winding `windBReg` -/

section MonopoleAndWinding

@[simp]
theorem planeToC_zero_pair : planeToC (0, 0) = 0 :=
  map_zero planeToC

@[simp]
theorem conjPlane_zero_pair : conjPlane (0, 0) = (0, 0) :=
  map_zero conjPlane

/-- Canonical open embedding of `BReg S` into the full orbit space `BAll S`. -/
def inclRegToAll (S : SmoothVacuumBlackHoleExterior) (b : BReg S) : BAll S :=
  inclIntToAll S b.1

theorem inclRegToAll_isOpenEmbedding (S : SmoothVacuumBlackHoleExterior) :
    Topology.IsOpenEmbedding (inclRegToAll S) :=
  (inclIntToAll_isOpenEmbedding S).comp (isOpen_BRegSet S).isOpenEmbedding_subtypeVal

theorem inclRegToAll_injective (S : SmoothVacuumBlackHoleExterior) :
    Function.Injective (inclRegToAll S) :=
  (inclRegToAll_isOpenEmbedding S).injective

theorem range_inclRegToAll (S : SmoothVacuumBlackHoleExterior) :
    Set.range (inclRegToAll S) = BAllRegSet S := by
  ext y
  simp only [Set.mem_range, inclRegToAll, BAllRegSet, Set.mem_image, Subtype.exists]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩

theorem bregChart_posChart_center {S : SmoothVacuumBlackHoleExterior} (b : BReg S) :
    (bregChart b).2.posChart b = (0, 0) := by
  have hqb : qInt S (bregChart b).1 = b.1 := (breg_witness b).choose_spec.2
  have hb_eq : b = ⟨qInt S (bregChart b).1, hqb ▸ b.2⟩ := Subtype.ext hqb.symm
  conv_lhs => arg 2; rw [hb_eq]
  exact (bregChart b).2.posChart_center (hqb ▸ b.2)

/-- Norm of `planeToC (C.posFlip w)` equals `‖planeToC w‖`. -/
theorem norm_planeToC_posFlip {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (w : Plane) :
    ‖planeToC (C.posFlip w)‖ = ‖planeToC w‖ := by
  have hsq : ‖planeToC (C.posFlip w)‖ ^ 2 = ‖planeToC w‖ ^ 2 := by
    rw [planeToC_norm_sq, C.posFlip_norm_sq, planeToC_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Positively oriented global monopole on `BAll S` centered at `C₀`:
equals `planeToC w / ‖planeToC w‖` in `C₀.posChart` for `0 < ‖planeToC w‖ ≤ r_k`, and equals `1`
on the entire boundary `BAllBdySet S`. -/
theorem exists_posMonopole_BAll {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} (C₀ : RegularSliceChart S q₀) :
    let b₀ : BReg S := ⟨qInt S q₀, C₀.quotTube_subset_BRegSet C₀.center_mem_quotTube⟩
    ∃ (Φ : BAll S → ℂ) (r_k : ℝ),
      0 < r_k ∧ r_k < C₀.δ / 2 ∧
      ContinuousOn Φ ({inclRegToAll S b₀}ᶜ) ∧
      (∀ y : BAll S, y ≠ inclRegToAll S b₀ → ‖Φ y‖ = 1) ∧
      (∀ w : Plane, w ≠ (0, 0) → ‖planeToC w‖ ≤ r_k →
        Φ (inclRegToAll S (C₀.posChart.symm w)) = planeToC w / (‖planeToC w‖ : ℂ)) ∧
      (∀ y : BAll S, y ∉ BAllRegSet S → Φ y = 1) := by
  intro b₀
  obtain ⟨Φ_raw, r_k, hrk_pos, hrk_lt, hΦ_cont, hΦ_norm, hΦ_near, hΦ_out⟩ :=
    exists_global_monopole_BAll C₀
  let Φ : BAll S → ℂ := if C₀.orientFlip then fun y => star (Φ_raw y) else Φ_raw
  refine ⟨Φ, r_k, hrk_pos, hrk_lt, ?_, ?_, ?_, ?_⟩
  · dsimp only [Φ]
    split_ifs
    · exact continuous_star.comp_continuousOn hΦ_cont
    · exact hΦ_cont
  · intro y hy
    dsimp only [Φ]
    split_ifs
    · rw [norm_star]; exact hΦ_norm y hy
    · exact hΦ_norm y hy
  · intro w hw_ne hw_le
    have hw_lt : w.1 ^ 2 + w.2 ^ 2 < C₀.δ ^ 2 := by
      rw [← planeToC_norm_sq]
      have h1 : ‖planeToC w‖ < C₀.δ := by linarith [C₀.δ_pos]
      nlinarith [norm_nonneg (planeToC w)]
    have hfw_lt : (C₀.posFlip w).1 ^ 2 + (C₀.posFlip w).2 ^ 2 < C₀.δ ^ 2 := by
      rw [C₀.posFlip_norm_sq]; exact hw_lt
    have hfw_ne : C₀.posFlip w ≠ (0, 0) := fun h0 =>
      hw_ne (by
        have h1 := C₀.posFlip_invol w
        rw [h0] at h1
        exact h1.symm.trans (map_zero C₀.posFlip))
    have hfw_le : ‖planeToC (C₀.posFlip w)‖ ≤ r_k := by
      rw [norm_planeToC_posFlip]; exact hw_le
    have hpt : inclRegToAll S (C₀.posChart.symm w) =
        inclIntToAll S (qInt S (C₀.sliceMap (C₀.posFlip w))) := by
      dsimp only [inclRegToAll]
      rw [C₀.posChart_symm_apply, C₀.regChart_symm_val hfw_lt]
    rw [hpt]
    dsimp only [Φ]
    by_cases hfl : C₀.orientFlip
    · simp only [hfl, ↓reduceIte, hΦ_near (C₀.posFlip w) hfw_ne hfw_le]
      have hfp : C₀.posFlip w = conjPlane w := by simp [RegularSliceChart.posFlip, hfl]
      rw [hfp, planeToC_conjPlane, norm_star, star_div₀, star_star, Complex.star_def,
        Complex.conj_ofReal]
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte, hΦ_near (C₀.posFlip w) hfw_ne hfw_le]
      have hfp : C₀.posFlip w = w := by simp [RegularSliceChart.posFlip, hfl]
      rw [hfp]
  · intro y hy
    dsimp only [Φ]
    split_ifs
    · change star (Φ_raw y) = 1; rw [hΦ_out y hy, star_one]
    · exact hΦ_out y hy

theorem exists_int_mul_two_pi_of_exp_eq {a b : ℝ}
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    ∃ n : ℤ, a - b = (n : ℝ) * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.add_im] at him
  exact ⟨n, by linarith⟩

/-- Integer winding number of a continuous closed `S¹`-valued loop `f : [0, 1] → ℂ`. -/
def s1LoopWind (f : unitInterval → ℂ) : ℤ :=
  if hf : Continuous f ∧ (∀ t, ‖f t‖ = 1) ∧ f 1 = f 0 then
    let θ := (exists_unitInterval_angle_lift hf.1 hf.2.1).choose
    have hθ := (exists_unitInterval_angle_lift hf.1 hf.2.1).choose_spec
    have hexp : Complex.exp ((θ 1 : ℂ) * Complex.I) = Complex.exp ((θ 0 : ℂ) * Complex.I) := by
      rw [← hθ.2 1, ← hθ.2 0, hf.2.2]
    (exists_int_mul_two_pi_of_exp_eq hexp).choose
  else 0

theorem s1LoopWind_mul_two_pi {f : unitInterval → ℂ}
    (hf_cont : Continuous f) (hf_norm : ∀ t, ‖f t‖ = 1) (hf_loop : f 1 = f 0)
    {θ : unitInterval → ℝ} (hθ_cont : Continuous θ)
    (hθ_lift : ∀ t, f t = Complex.exp ((θ t : ℂ) * Complex.I)) :
    (s1LoopWind f : ℝ) * (2 * Real.pi) = θ 1 - θ 0 := by
  have hf : Continuous f ∧ (∀ t, ‖f t‖ = 1) ∧ f 1 = f 0 := ⟨hf_cont, hf_norm, hf_loop⟩
  unfold s1LoopWind
  rw [dite_eq_left_of_eq_true (eq_true hf)]
  set θ₀ := (exists_unitInterval_angle_lift hf.1 hf.2.1).choose
  have hθ₀ := (exists_unitInterval_angle_lift hf.1 hf.2.1).choose_spec
  have hexp : Complex.exp ((θ₀ 1 : ℂ) * Complex.I) = Complex.exp ((θ₀ 0 : ℂ) * Complex.I) := by
    rw [← hθ₀.2 1, ← hθ₀.2 0, hf.2.2]
  have hspec := (exists_int_mul_two_pi_of_exp_eq hexp).choose_spec
  have hchg := angle_lift_change_eq hθ₀.1 hθ_cont (fun t => (hθ₀.2 t).symm.trans (hθ_lift t))
  linarith

private theorem int_eq_of_mul_two_pi_eq {m n : ℤ}
    (h : (m : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi)) : m = n := by
  have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hne h

theorem s1LoopWind_const_one : s1LoopWind (fun _ => (1 : ℂ)) = 0 := by
  have h := s1LoopWind_mul_two_pi continuous_const (fun _ => norm_one) rfl
    (θ := fun _ => 0) continuous_const (fun _ => by simp)
  apply int_eq_of_mul_two_pi_eq
  simpa using h

theorem s1LoopWind_mul {f g : unitInterval → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_norm : ∀ t, ‖f t‖ = 1) (hg_norm : ∀ t, ‖g t‖ = 1)
    (hf_loop : f 1 = f 0) (hg_loop : g 1 = g 0) :
    s1LoopWind (fun t => f t * g t) = s1LoopWind f + s1LoopWind g := by
  obtain ⟨θf, hθf_c, hθf_l⟩ := exists_unitInterval_angle_lift hf_cont hf_norm
  obtain ⟨θg, hθg_c, hθg_l⟩ := exists_unitInterval_angle_lift hg_cont hg_norm
  have h1 := s1LoopWind_mul_two_pi hf_cont hf_norm hf_loop hθf_c hθf_l
  have h2 := s1LoopWind_mul_two_pi hg_cont hg_norm hg_loop hθg_c hθg_l
  have h3 := s1LoopWind_mul_two_pi (f := fun t => f t * g t) (θ := fun t => θf t + θg t)
    (hf_cont.mul hg_cont)
    (fun t => by rw [norm_mul, hf_norm t, hg_norm t, mul_one])
    (by rw [hf_loop, hg_loop])
    (hθf_c.add hθg_c)
    (fun t => by
      rw [hθf_l t, hθg_l t, ← Complex.exp_add]
      congr 1; push_cast; ring)
  apply int_eq_of_mul_two_pi_eq
  push_cast
  linarith

theorem s1LoopWind_star {f : unitInterval → ℂ}
    (hf_cont : Continuous f) (hf_norm : ∀ t, ‖f t‖ = 1) (hf_loop : f 1 = f 0) :
    s1LoopWind (fun t => star (f t)) = - s1LoopWind f := by
  obtain ⟨θf, hθf_c, hθf_l⟩ := exists_unitInterval_angle_lift hf_cont hf_norm
  have h1 := s1LoopWind_mul_two_pi hf_cont hf_norm hf_loop hθf_c hθf_l
  have h2 := s1LoopWind_mul_two_pi (f := fun t => star (f t)) (θ := fun t => -θf t)
    (continuous_star.comp hf_cont)
    (fun t => by rw [norm_star, hf_norm t])
    (by rw [hf_loop])
    hθf_c.neg
    (fun t => by
      rw [hθf_l t, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_neg]
      congr 1; ring)
  apply int_eq_of_mul_two_pi_eq
  push_cast
  linarith

theorem s1LoopWind_of_norm_sub_lt_one {f g : unitInterval → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_norm : ∀ t, ‖f t‖ = 1) (hg_norm : ∀ t, ‖g t‖ = 1)
    (hf_loop : f 1 = f 0) (hg_loop : g 1 = g 0)
    (hclose : ∀ t, ‖f t - g t‖ < 1) :
    s1LoopWind f = s1LoopWind g := by
  obtain ⟨θf, hθf_c, hθf_l⟩ := exists_unitInterval_angle_lift hf_cont hf_norm
  obtain ⟨θg, hθg_c, hθg_l⟩ := exists_unitInterval_angle_lift hg_cont hg_norm
  have h1 := s1LoopWind_mul_two_pi hf_cont hf_norm hf_loop hθf_c hθf_l
  have h2 := s1LoopWind_mul_two_pi hg_cont hg_norm hg_loop hθg_c hθg_l
  have heq := winding_eq_of_norm_sub_lt_one hf_cont hg_cont hf_norm hg_norm
    hf_loop hg_loop hclose hθf_c hθg_c hθf_l hθg_l
  apply int_eq_of_mul_two_pi_eq
  linarith

theorem s1LoopWind_homotopic {F : unitInterval × unitInterval → ℂ}
    (hF_cont : Continuous F) (hF_norm : ∀ p, ‖F p‖ = 1)
    (hF_loop : ∀ r : unitInterval, F (r, 1) = F (r, 0)) :
    s1LoopWind (fun s => F (0, s)) = s1LoopWind (fun s => F (1, s)) := by
  have hB_c : Continuous (fun s => F (0, s)) := hF_cont.comp (continuous_const.prodMk continuous_id)
  have hT_c : Continuous (fun s => F (1, s)) := hF_cont.comp (continuous_const.prodMk continuous_id)
  have hL_c : Continuous (fun r => F (r, 0)) := hF_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨θB, hθB_c, hθB_l⟩ := exists_unitInterval_angle_lift hB_c (fun s => hF_norm (0, s))
  obtain ⟨θT, hθT_c, hθT_l⟩ := exists_unitInterval_angle_lift hT_c (fun s => hF_norm (1, s))
  obtain ⟨θL, hθL_c, hθL_l⟩ := exists_unitInterval_angle_lift hL_c (fun r => hF_norm (r, 0))
  have hR_l : ∀ r : unitInterval, F (r, 1) = Complex.exp ((θL r : ℂ) * Complex.I) := fun r => by
    rw [hF_loop r]; exact hθL_l r
  have hbox := winding_zero_of_box_homotopy hF_cont hF_norm hθB_c hθL_c hθT_c hθL_c
    hθB_l hR_l hθT_l hθL_l
  have h1 := s1LoopWind_mul_two_pi hB_c (fun s => hF_norm (0, s)) (hF_loop 0) hθB_c hθB_l
  have h2 := s1LoopWind_mul_two_pi hT_c (fun s => hF_norm (1, s)) (hF_loop 1) hθT_c hθT_l
  apply int_eq_of_mul_two_pi_eq
  linarith

/-- Every `S¹`-valued map `Ψ : BReg S → ℂ` that is continuous everywhere on simply connected
`BReg S` has zero winding along every closed loop `Γ` in `BReg S`. -/
theorem s1LoopWind_comp_BReg_eq_zero (S : SmoothVacuumBlackHoleExterior)
    {Ψ : BReg S → ℂ} (hΨ_cont : Continuous Ψ) (hΨ_norm : ∀ b, ‖Ψ b‖ = 1)
    {Γ : unitInterval → BReg S} (hΓ_cont : Continuous Γ) (hΓ_loop : Γ 1 = Γ 0) :
    s1LoopWind (Ψ ∘ Γ) = 0 := by
  let p : Path (Γ 0) (Γ 0) :=
    { toFun := Γ
      continuous_toFun := hΓ_cont
      source' := rfl
      target' := hΓ_loop }
  have hnull : Path.Homotopic p (Path.refl (Γ 0)) :=
    SimplyConnectedSpace.paths_homotopic p (Path.refl (Γ 0))
  obtain ⟨θ, hθ_c, hθ_l⟩ := exists_unitInterval_angle_lift (hΨ_cont.comp hΓ_cont)
    (fun t => hΨ_norm (Γ t))
  have h0 := s1_winding_zero_of_nullhomotopic Ψ hΨ_cont hΨ_norm hnull θ hθ_c hθ_l
  have h1 := s1LoopWind_mul_two_pi (hΨ_cont.comp hΓ_cont) (fun t => hΨ_norm (Γ t))
    (by dsimp; rw [hΓ_loop]) hθ_c hθ_l
  apply int_eq_of_mul_two_pi_eq
  simpa [h0] using h1

/-- Cut-off translation on `Plane`: equals `w - w₁` on `‖planeToC w‖ ≤ 2 * r₀`, equals `w` on
`‖planeToC w‖ ≥ 3 * r₀`, and vanishes exclusively at `w = w₁` when `‖planeToC w₁‖ < r₀`. -/
def cutoffShift (r₀ : ℝ) (w₁ w : Plane) : Plane :=
  w - clamp01 ((3 * r₀ - ‖planeToC w‖) / r₀) • w₁

theorem cutoffShift_continuous (r₀ : ℝ) (w₁ : Plane) :
    Continuous (cutoffShift r₀ w₁) :=
  continuous_id.sub
    ((continuous_clamp01.comp
      ((continuous_const.sub planeToC.continuous.norm).div_const r₀)).smul continuous_const)

theorem cutoffShift_near {r₀ : ℝ} (hr₀ : 0 < r₀) (w₁ : Plane) {w : Plane}
    (hw : ‖planeToC w‖ ≤ 2 * r₀) :
    cutoffShift r₀ w₁ w = w - w₁ := by
  unfold cutoffShift
  have h1 : 1 ≤ (3 * r₀ - ‖planeToC w‖) / r₀ := by
    rw [le_div_iff₀ hr₀]; linarith
  rw [clamp01_of_one_le h1, one_smul]

theorem cutoffShift_far {r₀ : ℝ} (hr₀ : 0 < r₀) (w₁ : Plane) {w : Plane}
    (hw : 3 * r₀ ≤ ‖planeToC w‖) :
    cutoffShift r₀ w₁ w = w := by
  unfold cutoffShift
  have h0 : (3 * r₀ - ‖planeToC w‖) / r₀ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hr₀.le
  rw [clamp01_of_le_zero h0, zero_smul, sub_zero]

theorem cutoffShift_eq_zero_iff {r₀ : ℝ} (hr₀ : 0 < r₀) {w₁ : Plane}
    (hw₁ : ‖planeToC w₁‖ < r₀) (w : Plane) :
    cutoffShift r₀ w₁ w = (0, 0) ↔ w = w₁ := by
  constructor
  · intro h0
    have hweq : w = clamp01 ((3 * r₀ - ‖planeToC w‖) / r₀) • w₁ := sub_eq_zero.mp h0
    set χ := clamp01 ((3 * r₀ - ‖planeToC w‖) / r₀)
    have hχ_mem : χ ∈ Set.Icc (0 : ℝ) 1 := clamp01_mem _
    have hnorm : ‖planeToC w‖ ≤ 2 * r₀ := by
      have h1 : ‖planeToC w‖ = χ * ‖planeToC w₁‖ := by
        conv_lhs => rw [hweq]
        rw [map_smul, norm_smul, Real.norm_of_nonneg hχ_mem.1]
      nlinarith [hχ_mem.1, hχ_mem.2, norm_nonneg (planeToC w₁)]
    have h0' := h0
    rw [cutoffShift_near hr₀ w₁ hnorm] at h0'
    exact sub_eq_zero.mp h0'
  · intro hw; subst hw
    rw [cutoffShift_near hr₀ _ (by linarith), sub_self]; rfl

/-- Equivalence between `‖w‖` and `‖planeToC w‖` on `Plane = ℝ × ℝ`. -/
theorem norm_le_planeToC_and_le_two_norm (w : Plane) :
    ‖w‖ ≤ ‖planeToC w‖ ∧ ‖planeToC w‖ ≤ 2 * ‖w‖ := by
  have h1 : |w.1| ≤ ‖planeToC w‖ := by
    simpa [planeToC_re] using Complex.abs_re_le_norm (planeToC w)
  have h2 : |w.2| ≤ ‖planeToC w‖ := by
    simpa [planeToC_im] using Complex.abs_im_le_norm (planeToC w)
  refine ⟨by rw [Prod.norm_def]; exact max_le h1 h2, ?_⟩
  have hsq : ‖planeToC w‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
    rw [planeToC_norm_sq]
    have h1' : |w.1| ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have h2' : |w.2| ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have hs1 : w.1 ^ 2 ≤ ‖w‖ ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg w.1, norm_nonneg w]) h1'; rwa [sq_abs] at this
    have hs2 : w.2 ^ 2 ≤ ‖w‖ ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg w.2, norm_nonneg w]) h2'; rwa [sq_abs] at this
    nlinarith [sq_nonneg ‖w‖]
  nlinarith [norm_nonneg (planeToC w), norm_nonneg w]

/-- Chosen positively oriented monopole on `BReg S` centered at `b₀ : BReg S`. -/
def posMonopoleBReg (S : SmoothVacuumBlackHoleExterior) (b₀ : BReg S) : BReg S → ℂ :=
  fun b => (exists_posMonopole_BAll (bregChart b₀).2).choose (inclRegToAll S b)

theorem posMonopoleBReg_continuousOn (S : SmoothVacuumBlackHoleExterior) (b₀ : BReg S) :
    ContinuousOn (posMonopoleBReg S b₀) ({b₀}ᶜ) := by
  have hspec := (exists_posMonopole_BAll (bregChart b₀).2).choose_spec.choose_spec
  have hqb : qInt S (bregChart b₀).1 = b₀.1 := (breg_witness b₀).choose_spec.2
  have hb_eq : (⟨qInt S (bregChart b₀).1,
      (bregChart b₀).2.quotTube_subset_BRegSet (bregChart b₀).2.center_mem_quotTube⟩ : BReg S) = b₀ :=
    Subtype.ext hqb
  refine hspec.2.2.1.comp (inclRegToAll_isOpenEmbedding S).continuous.continuousOn fun b hb h => ?_
  rw [hb_eq] at h
  exact hb (inclRegToAll_injective S h)

theorem posMonopoleBReg_norm (S : SmoothVacuumBlackHoleExterior) (b₀ : BReg S)
    {b : BReg S} (hb : b ≠ b₀) : ‖posMonopoleBReg S b₀ b‖ = 1 := by
  have hspec := (exists_posMonopole_BAll (bregChart b₀).2).choose_spec.choose_spec
  have hqb : qInt S (bregChart b₀).1 = b₀.1 := (breg_witness b₀).choose_spec.2
  have hb_eq : (⟨qInt S (bregChart b₀).1,
      (bregChart b₀).2.quotTube_subset_BRegSet (bregChart b₀).2.center_mem_quotTube⟩ : BReg S) = b₀ :=
    Subtype.ext hqb
  apply hspec.2.2.2.1
  rw [hb_eq]
  exact fun h => hb (inclRegToAll_injective S h)

theorem posMonopoleBReg_near (S : SmoothVacuumBlackHoleExterior) (b₀ : BReg S) :
    ∃ r_k : ℝ, 0 < r_k ∧ r_k < (bregChart b₀).2.δ / 2 ∧
      ∀ w : Plane, w ≠ (0, 0) → ‖planeToC w‖ ≤ r_k →
        posMonopoleBReg S b₀ ((bregChart b₀).2.posChart.symm w) =
          planeToC w / (‖planeToC w‖ : ℂ) := by
  let r_k := (exists_posMonopole_BAll (bregChart b₀).2).choose_spec.choose
  have hspec := (exists_posMonopole_BAll (bregChart b₀).2).choose_spec.choose_spec
  exact ⟨r_k, hspec.1, hspec.2.1, fun w hw_ne hw_le => hspec.2.2.2.2.1 w hw_ne hw_le⟩

/-- **Integer loop winding number `windBReg S Γ b₀`** of a closed loop `Γ : [0, 1] → BReg S`
around any point `b₀ : BReg S` (`0` if `b₀ ∈ range Γ`). -/
def windBReg (S : SmoothVacuumBlackHoleExterior) (Γ : unitInterval → BReg S) (b₀ : BReg S) : ℤ :=
  if b₀ ∈ Set.range Γ then 0 else s1LoopWind (posMonopoleBReg S b₀ ∘ Γ)

/-- Transition derivative from any positively oriented local chart `ψ` (compared against *some*
`C₁.posChart` around `b₀`) to `(bregChart b₀).2.posChart` is a `Plane ≃L[ℝ] Plane` with
`0 < detPlane`. -/
theorem posChart_transition_equiv_at {S : SmoothVacuumBlackHoleExterior}
    {q₁ : S.SliceInt} (C₁ : RegularSliceChart S q₁) {b₀ : BReg S}
    (hb₁ : b₀ ∈ C₁.posChart.source) :
    let C₀ := (bregChart b₀).2
    ∃ J : Plane ≃L[ℝ] Plane,
      HasFDerivAt (C₀.posChart ∘ C₁.posChart.symm) (J : Plane →L[ℝ] Plane) (C₁.posChart b₀) ∧
      0 < detPlane (J : Plane →L[ℝ] Plane) := by
  intro C₀
  have hb₀ : b₀ ∈ C₀.posChart.source := bregChart_mem_posChart_source b₀
  let w₁ := C₁.posChart b₀
  let w₀ := C₀.posChart b₀
  have hw₁ : w₁ ∈ C₁.posChart.target := C₁.posChart.map_source hb₁
  have hw₀ : w₀ ∈ C₀.posChart.target := C₀.posChart.map_source hb₀
  have h10_cd : ContDiffAt ℝ ∞ (C₀.posChart ∘ C₁.posChart.symm) w₁ := by
    have hc₀ : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ C₀.posChart (C₁.posChart.symm w₁) := by
      rw [C₁.posChart.left_inv hb₁]
      exact contMDiffAt_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hb₀
    exact contMDiffAt_iff_contDiffAt.mp
      (hc₀.comp w₁ (contMDiffAt_symm_of_mem_maximalAtlas C₁.posChart_mem_maximalAtlas hw₁))
  have h01_cd : ContDiffAt ℝ ∞ (C₁.posChart ∘ C₀.posChart.symm) w₀ := by
    have hc₁ : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ C₁.posChart (C₀.posChart.symm w₀) := by
      rw [C₀.posChart.left_inv hb₀]
      exact contMDiffAt_of_mem_maximalAtlas C₁.posChart_mem_maximalAtlas hb₁
    exact contMDiffAt_iff_contDiffAt.mp
      (hc₁.comp w₀ (contMDiffAt_symm_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hw₀))
  let A : Plane →L[ℝ] Plane := fderiv ℝ (C₀.posChart ∘ C₁.posChart.symm) w₁
  let B : Plane →L[ℝ] Plane := fderiv ℝ (C₁.posChart ∘ C₀.posChart.symm) w₀
  have hA_fd : HasFDerivAt (C₀.posChart ∘ C₁.posChart.symm) A w₁ :=
    (h10_cd.differentiableAt (by simp)).hasFDerivAt
  have hB_fd : HasFDerivAt (C₁.posChart ∘ C₀.posChart.symm) B w₀ :=
    (h01_cd.differentiableAt (by simp)).hasFDerivAt
  have hw10 : (C₀.posChart ∘ C₁.posChart.symm) w₁ = w₀ := by
    simp [w₁, w₀, C₁.posChart.left_inv hb₁]
  have hw01 : (C₁.posChart ∘ C₀.posChart.symm) w₀ = w₁ := by
    simp [w₁, w₀, C₀.posChart.left_inv hb₀]
  have hBA : B.comp A = ContinuousLinearMap.id ℝ Plane := by
    have hcomp : HasFDerivAt ((C₁.posChart ∘ C₀.posChart.symm) ∘ (C₀.posChart ∘ C₁.posChart.symm))
        (B.comp A) w₁ := (hw10 ▸ hB_fd).comp w₁ hA_fd
    have ho : IsOpen (C₁.posChart.target ∩ C₁.posChart.symm ⁻¹' C₀.posChart.source) :=
      C₁.posChart.continuousOn_invFun.isOpen_inter_preimage
        C₁.posChart.open_target C₀.posChart.open_source
    have hev : ((C₁.posChart ∘ C₀.posChart.symm) ∘ (C₀.posChart ∘ C₁.posChart.symm)) =ᶠ[𝓝 w₁] id := by
      filter_upwards [ho.mem_nhds ⟨hw₁, by simp [w₁, C₁.posChart.left_inv hb₁, hb₀]⟩] with z ⟨hz₁, hz₀⟩
      simp [C₀.posChart.left_inv hz₀, C₁.posChart.right_inv hz₁]
    exact hcomp.unique ((hasFDerivAt_id w₁).congr_of_eventuallyEq hev)
  have hAB : A.comp B = ContinuousLinearMap.id ℝ Plane := by
    have hcomp : HasFDerivAt ((C₀.posChart ∘ C₁.posChart.symm) ∘ (C₁.posChart ∘ C₀.posChart.symm))
        (A.comp B) w₀ := (hw01 ▸ hA_fd).comp w₀ hB_fd
    have ho : IsOpen (C₀.posChart.target ∩ C₀.posChart.symm ⁻¹' C₁.posChart.source) :=
      C₀.posChart.continuousOn_invFun.isOpen_inter_preimage
        C₀.posChart.open_target C₁.posChart.open_source
    have hev : ((C₀.posChart ∘ C₁.posChart.symm) ∘ (C₁.posChart ∘ C₀.posChart.symm)) =ᶠ[𝓝 w₀] id := by
      filter_upwards [ho.mem_nhds ⟨hw₀, by simp [w₀, C₀.posChart.left_inv hb₀, hb₁]⟩] with z ⟨hz₀, hz₁⟩
      simp [C₁.posChart.left_inv hz₁, C₀.posChart.right_inv hz₀]
    exact hcomp.unique ((hasFDerivAt_id w₀).congr_of_eventuallyEq hev)
  let J : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.equivOfInverse A B
    (fun x => by simpa using congrArg (fun M => M x) hBA)
    (fun x => by simpa using congrArg (fun M => M x) hAB)
  have hcoe : (J : Plane →L[ℝ] Plane) = A := rfl
  exact ⟨J, hcoe ▸ hA_fd, hcoe ▸ posChart_transition_det_pos C₁ C₀ ⟨hb₁, hb₀⟩⟩

/-- **Radial `GL₂⁺` chart-alignment theorem for `windBReg`:**
if `Ψ : BReg S → ℂ` is continuous and unit-norm on `{b₀}ᶜ` and, in *any* local chart
`ψ : OpenPartialHomeomorph (BReg S) Plane` around `b₀` (`b₀ ∈ ψ.source`, `ψ b₀ = (0, 0)`) that is
positively oriented relative to some `C₁.posChart` (`HasFDerivAt (C₁.posChart ∘ ψ.symm) L₁ (0, 0)`,
`0 < detPlane L₁`), satisfies
`Ψ (ψ.symm z) = U_Ψ z * (planeToC z / ‖planeToC z‖)` on `0 < ‖planeToC z‖ ≤ r_Ψ` for a function
`U_Ψ` continuous at `(0, 0)` with `‖U_Ψ (0, 0)‖ = 1`, then for every continuous closed loop `Γ` in
`BReg S` avoiding `b₀`, **`windBReg S Γ b₀ = s1LoopWind (Ψ ∘ Γ)`**. -/
theorem windBReg_eq_of_local_posMonopole {S : SmoothVacuumBlackHoleExterior}
    {b₀ : BReg S} {q₁ : S.SliceInt} (C₁ : RegularSliceChart S q₁) (hb₁ : b₀ ∈ C₁.posChart.source)
    (ψ : OpenPartialHomeomorph (BReg S) Plane) (hb_ψ : b₀ ∈ ψ.source) (hψ0 : ψ b₀ = (0, 0))
    (L₁ : Plane ≃L[ℝ] Plane)
    (hL₁_fd : HasFDerivAt (C₁.posChart ∘ ψ.symm) (L₁ : Plane →L[ℝ] Plane) (0, 0))
    (hL₁_pos : 0 < detPlane (L₁ : Plane →L[ℝ] Plane))
    {Ψ : BReg S → ℂ} (hΨ_cont : ContinuousOn Ψ ({b₀}ᶜ))
    (hΨ_norm : ∀ b ≠ b₀, ‖Ψ b‖ = 1)
    {U_Ψ : Plane → ℂ} {r_Ψ : ℝ} (hr_Ψ : 0 < r_Ψ)
    (hU_Ψ_cont : ContinuousAt U_Ψ (0, 0)) (hU_Ψ_norm : ‖U_Ψ (0, 0)‖ = 1)
    (hΨ_near : ∀ z : Plane, z ≠ (0, 0) → ‖planeToC z‖ ≤ r_Ψ →
      Ψ (ψ.symm z) = U_Ψ z * (planeToC z / (‖planeToC z‖ : ℂ)))
    {Γ : unitInterval → BReg S} (hΓ_cont : Continuous Γ) (hΓ_loop : Γ 1 = Γ 0)
    (hΓ_avoid : b₀ ∉ Set.range Γ) :
    windBReg S Γ b₀ = s1LoopWind (Ψ ∘ Γ) := by
  let C₀ := (bregChart b₀).2
  have hb₀ : b₀ ∈ C₀.posChart.source := bregChart_mem_posChart_source b₀
  have hC₀_0 : C₀.posChart b₀ = (0, 0) := bregChart_posChart_center b₀
  have h0_ψ_tgt : ((0 : ℝ), (0 : ℝ)) ∈ ψ.target := hψ0 ▸ ψ.map_source hb_ψ
  have hψ_symm0 : ψ.symm (0, 0) = b₀ := by rw [← hψ0, ψ.left_inv hb_ψ]
  -- Compose `C₀.posChart ∘ ψ.symm = (C₀.posChart ∘ C₁.posChart.symm) ∘ (C₁.posChart ∘ ψ.symm)` near `(0, 0)`
  obtain ⟨J, hJ_fd, hJ_pos⟩ := posChart_transition_equiv_at C₁ hb₁
  let L : Plane ≃L[ℝ] Plane := L₁.trans J
  let T : Plane → Plane := C₀.posChart ∘ ψ.symm
  have hT0 : T (0, 0) = (0, 0) := by simp [T, hψ_symm0, hC₀_0]
  have hT_fd : HasFDerivAt T (L : Plane →L[ℝ] Plane) (0, 0) := by
    have ho : IsOpen (ψ.target ∩ ψ.symm ⁻¹' C₁.posChart.source) :=
      ψ.continuousOn_invFun.isOpen_inter_preimage ψ.open_target C₁.posChart.open_source
    have hev : ((C₀.posChart ∘ C₁.posChart.symm) ∘ (C₁.posChart ∘ ψ.symm)) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] T := by
      filter_upwards [ho.mem_nhds ⟨h0_ψ_tgt, by simp [hψ_symm0, hb₁]⟩] with z ⟨_, hz₁⟩
      simp [T, C₁.posChart.left_inv hz₁]
    have hpt1 : (C₁.posChart ∘ ψ.symm) (0, 0) = C₁.posChart b₀ := by simp [hψ_symm0]
    have hcomp : HasFDerivAt ((C₀.posChart ∘ C₁.posChart.symm) ∘ (C₁.posChart ∘ ψ.symm))
        ((J : Plane →L[ℝ] Plane).comp (L₁ : Plane →L[ℝ] Plane)) (0, 0) :=
      (hpt1 ▸ hJ_fd).comp (0, 0) hL₁_fd
    exact hcomp.congr_of_eventuallyEq hev.symm
  have hL_pos : 0 < detPlane (L : Plane →L[ℝ] Plane) := by
    have hcoe : (L : Plane →L[ℝ] Plane) = (J : Plane →L[ℝ] Plane).comp (L₁ : Plane →L[ℝ] Plane) := rfl
    rw [hcoe, detPlane_comp]
    exact mul_pos hJ_pos hL₁_pos
  -- Choose a small radius `r > 0` inside `ψ.target`, `ψ.symm ⁻¹' C₀.posChart.source`, `{‖T z‖ ≤ r_k}`, and `{‖z‖ ≤ r_Ψ}`
  obtain ⟨r_k, hrk_pos, _, hΦ0_near⟩ := posMonopoleBReg_near S b₀
  have hT_cont : ContinuousAt T (0, 0) := hT_fd.continuousAt
  have hU_Ψ_cont' : ContinuousAt U_Ψ (0, 0) := hU_Ψ_cont
  have hnhds :
      (ψ.target ∩ ψ.symm ⁻¹' C₀.posChart.source ∩
        {z : Plane | ‖planeToC (T z)‖ < r_k} ∩
        {z : Plane | U_Ψ z ≠ 0}) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    have ho1 : IsOpen (ψ.target ∩ ψ.symm ⁻¹' C₀.posChart.source) :=
      ψ.continuousOn_invFun.isOpen_inter_preimage ψ.open_target C₀.posChart.open_source
    have h1 : ψ.target ∩ ψ.symm ⁻¹' C₀.posChart.source ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      ho1.mem_nhds ⟨h0_ψ_tgt, by simp [hψ_symm0, hb₀]⟩
    have h2 : {z : Plane | ‖planeToC (T z)‖ < r_k} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      (planeToC.continuous.norm.continuousAt.comp hT_cont).preimage_mem_nhds
        (Iio_mem_nhds (by simp [hT0, hrk_pos]))
    have hU0_ne : U_Ψ (0, 0) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hU_Ψ_norm; norm_num at hU_Ψ_norm
    have h3 : {z : Plane | U_Ψ z ≠ 0} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      hU_Ψ_cont'.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hU0_ne)
    exact Filter.inter_mem (Filter.inter_mem h1 h2) h3
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let r : ℝ := min (ρ / 2) r_Ψ
  have hr_pos : 0 < r := lt_min (half_pos hρ_pos) hr_Ψ
  have hr_sub : ∀ z : Plane, ‖planeToC z‖ ≤ r →
      z ∈ ψ.target ∧ ψ.symm z ∈ C₀.posChart.source ∧
      ‖planeToC (T z)‖ ≤ r_k ∧ ‖planeToC z‖ ≤ r_Ψ ∧ U_Ψ z ≠ 0 := by
    intro z hz
    have hnorm_lt : dist z (0, 0) < ρ := by
      rw [dist_eq_norm, show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, sub_zero]
      have h1 : ‖z‖ ≤ ‖planeToC z‖ := (norm_le_planeToC_and_le_two_norm z).1
      have h2 : r ≤ ρ / 2 := min_le_left _ _
      linarith
    have hm := hρ_sub (Metric.mem_ball.mpr hnorm_lt)
    exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2.le, hz.trans (min_le_right _ _), hm.2⟩
  have hT_eq_zero_iff : ∀ z : Plane, ‖planeToC z‖ ≤ r → (T z = (0, 0) ↔ z = (0, 0)) := by
    intro z hz
    obtain ⟨hz_t, hz_c0, _, _, _⟩ := hr_sub z hz
    constructor
    · intro hTz
      have h1 : C₀.posChart.symm (T z) = ψ.symm z := C₀.posChart.left_inv hz_c0
      rw [hTz, ← hC₀_0, C₀.posChart.left_inv hb₀] at h1
      have h2 := congrArg ψ h1.symm
      rwa [ψ.right_inv hz_t, hψ0] at h2
    · rintro rfl; exact hT0
  -- `U₁(z) := if z = 0 then 1 else (T z / ‖T z‖) * star (L z / ‖L z‖)` is continuous at `(0, 0)` by `dipole_cancel`!
  let Φ₀ := posMonopoleBReg S b₀
  let U₁ : Plane → ℂ := fun z =>
    if z = (0, 0) then 1
    else (planeToC (T z) / (‖planeToC (T z)‖ : ℂ)) *
      star (planeToC (L z) / (‖planeToC (L z)‖ : ℂ))
  have hU₁_norm : ∀ z : Plane, ‖planeToC z‖ ≤ r → ‖U₁ z‖ = 1 := by
    intro z hz
    dsimp only [U₁]
    split_ifs with hz0
    · exact norm_one
    · have hTz_ne : T z ≠ (0, 0) := fun h => hz0 ((hT_eq_zero_iff z hz).mp h)
      have hLz_ne : L z ≠ (0, 0) := fun h => hz0 (L.injective (h.trans (map_zero L).symm))
      rw [norm_mul, norm_star, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
        div_self (planeToC_norm_pos hTz_ne).ne', div_self (planeToC_norm_pos hLz_ne).ne', mul_one]
  have hU₁_cont0 : ContinuousAt U₁ (0, 0) := by
    rw [ContinuousAt]
    have hd := dipole_cancel hT0 hT_fd
    have hU0 : U₁ (0, 0) = 1 := by simp [U₁]
    rw [hU0, Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_nhds] at hd
    have hev := hd ε hε
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with z hz
    by_cases hz0 : z = (0, 0)
    · subst hz0; simpa [U₁] using hε
    · simpa only [U₁, hz0, ↓reduceIte] using hz hz0
  have hU₁_contOn : ContinuousOn U₁ {z : Plane | ‖planeToC z‖ ≤ r} := by
    intro z hz
    by_cases hz0 : z = (0, 0)
    · subst hz0; exact hU₁_cont0.continuousWithinAt
    · have ho_ball : IsOpen {w : Plane | ‖planeToC w‖ < r ∧ w ≠ (0, 0)} :=
        (isOpen_lt planeToC.continuous.norm continuous_const).inter isClosed_singleton.isOpen_compl
      -- Wait: `z` could have `‖planeToC z‖ = r`; use `{w ∈ ψ.target | ψ.symm w ∈ C₀.posChart.source ∧ w ≠ (0, 0)}`!
      obtain ⟨hz_t, hz_c0, _, _, _⟩ := hr_sub z hz
      let V : Set Plane := (ψ.target ∩ ψ.symm ⁻¹' C₀.posChart.source) ∩ {(0, 0)}ᶜ
      have hVo : IsOpen V :=
        (ψ.continuousOn_invFun.isOpen_inter_preimage ψ.open_target C₀.posChart.open_source).inter
          isClosed_singleton.isOpen_compl
      have hzV : z ∈ V := ⟨⟨hz_t, hz_c0⟩, hz0⟩
      have hTc_at : ContinuousAt T z := by
        have hs : ContinuousAt ψ.symm z := ψ.continuousOn_invFun.continuousAt (ψ.open_target.mem_nhds hz_t)
        have hc : ContinuousAt C₀.posChart (ψ.symm z) :=
          C₀.posChart.continuousOn.continuousAt (C₀.posChart.open_source.mem_nhds hz_c0)
        exact hc.comp hs
      have hTz_ne : T z ≠ (0, 0) := fun h => hz0 ((hT_eq_zero_iff z hz).mp h)
      have hLz_ne : L z ≠ (0, 0) := fun h => hz0 (L.injective (h.trans (map_zero L).symm))
      have hraw_ca : ContinuousAt
          (fun w : Plane => (planeToC (T w) / (‖planeToC (T w)‖ : ℂ)) *
            star (planeToC (L w) / (‖planeToC (L w)‖ : ℂ))) z := by
        have hc1 : ContinuousAt (fun w => planeToC (T w)) z := planeToC.continuous.continuousAt.comp hTc_at
        have hc2 : ContinuousAt (fun w => planeToC (L w)) z :=
          (planeToC.continuous.comp L.continuous).continuousAt
        have hd1 : ContinuousAt (fun w => planeToC (T w) / (‖planeToC (T w)‖ : ℂ)) z :=
          hc1.div (Complex.continuous_ofReal.continuousAt.comp hc1.norm)
            (Complex.ofReal_ne_zero.mpr (planeToC_norm_pos hTz_ne).ne')
        have hd2 : ContinuousAt (fun w => planeToC (L w) / (‖planeToC (L w)‖ : ℂ)) z :=
          hc2.div (Complex.continuous_ofReal.continuousAt.comp hc2.norm)
            (Complex.ofReal_ne_zero.mpr (planeToC_norm_pos hLz_ne).ne')
        exact hd1.mul (continuous_star.continuousAt.comp hd2)
      refine (hraw_ca.congr ?_).continuousWithinAt
      filter_upwards [hVo.mem_nhds hzV] with w hw
      have hw0 : w ≠ (0, 0) := hw.2
      simp only [U₁, hw0, ↓reduceIte]
  -- Radial `GL₂⁺(ℝ)` homotopy `Φ_hom : [0, 1] × (BReg S \ {b₀}) → S¹`
  obtain ⟨P, hP_cont, hP0, hP1, hP_ne⟩ := gl2_pos_path_to_id (L : Plane →L[ℝ] Plane) hL_pos
  let radS : Plane → ℝ := fun z => clamp01 (2 - 4 * ‖planeToC z‖ / r)
  have hradS_cont : Continuous radS :=
    continuous_clamp01.comp (continuous_const.sub ((continuous_const.mul planeToC.continuous.norm).div_const r))
  let locH : ℝ → Plane → ℂ := fun t z =>
    U₁ z * (P (t * radS z) z / (‖P (t * radS z) z‖ : ℂ))
  have hlocH_agree : ∀ (t : ℝ) (z : Plane), r / 2 ≤ ‖planeToC z‖ → ‖planeToC z‖ ≤ r →
      locH t z = Φ₀ (ψ.symm z) := by
    intro t z hlo hhi
    have hz_ne : z ≠ (0, 0) := fun h0 => by rw [h0] at hlo; simp at hlo; linarith
    have hs0 : radS z = 0 := by
      apply clamp01_of_le_zero
      have : 2 ≤ 4 * ‖planeToC z‖ / r := by rw [le_div_iff₀ hr_pos]; linarith
      linarith
    dsimp only [locH]
    rw [hs0, mul_zero, hP0]
    dsimp only [U₁]
    simp only [hz_ne, ↓reduceIte, ContinuousLinearEquiv.coe_coe]
    have hLz_ne : L z ≠ (0, 0) := fun h => hz_ne (L.injective (h.trans (map_zero L).symm))
    have hunitL : ‖planeToC (L z) / (‖planeToC (L z)‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (planeToC_norm_pos hLz_ne).ne']
    have hcancel : star (planeToC (L z) / (‖planeToC (L z)‖ : ℂ)) *
        (planeToC (L z) / (‖planeToC (L z)‖ : ℂ)) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hunitL]; simp
    rw [mul_assoc, hcancel, mul_one]
    obtain ⟨_, hz_c0, hTz_le, _, _⟩ := hr_sub z hhi
    have hTz_ne : T z ≠ (0, 0) := fun h => hz_ne ((hT_eq_zero_iff z hhi).mp h)
    have hsymm_T : C₀.posChart.symm (T z) = ψ.symm z := C₀.posChart.left_inv hz_c0
    rw [← hsymm_T]
    exact (hΦ0_near (T z) hTz_ne hTz_le).symm
  let B_open : Set (BReg S) := ψ.source ∩ ψ ⁻¹' {z : Plane | ‖planeToC z‖ < r}
  have hB_open : IsOpen B_open :=
    ψ.continuousOn_toFun.isOpen_inter_preimage ψ.open_source
      (isOpen_lt planeToC.continuous.norm continuous_const)
  have hb₀_B : b₀ ∈ B_open := ⟨hb_ψ, by change ‖planeToC (ψ b₀)‖ < r; rw [hψ0]; simpa using hr_pos⟩
  let B_closed : Set (BReg S) := ψ.symm '' {z : Plane | ‖planeToC z‖ ≤ 3 * r / 4}
  have hB_closed : IsClosed B_closed := by
    have hcomp : IsCompact {z : Plane | ‖planeToC z‖ ≤ 3 * r / 4} := by
      refine (isCompact_closedBall ((0 : ℝ), (0 : ℝ)) (3 * r / 4)).of_isClosed_subset
        (isClosed_le planeToC.continuous.norm continuous_const) fun z hz => ?_
      rw [Metric.mem_closedBall, dist_eq_norm, show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, sub_zero]
      exact (norm_le_planeToC_and_le_two_norm z).1.trans hz
    exact (hcomp.image_of_continuousOn
      (ψ.continuousOn_invFun.mono fun z hz => (hr_sub z (by linarith [show ‖planeToC z‖ ≤ 3 * r / 4 from hz])).1)).isClosed
  let Φ_hom : ℝ → BReg S → ℂ := fun t b =>
    if b ∈ B_open then locH t (ψ b) else Φ₀ b
  have hΦ_hom_cont : ContinuousOn (fun p : unitInterval × BReg S => Φ_hom (p.1 : ℝ) p.2)
      (Set.univ ×ˢ ({b₀}ᶜ)) := by
    intro ⟨t₀, b⟩ ⟨_, hb_ne⟩
    have hb_ne' : b ≠ b₀ := hb_ne
    by_cases hbB : b ∈ B_open
    · have hz_ne : ψ b ≠ (0, 0) := fun h0 => hb_ne' (by
        have := congrArg ψ.symm h0
        rwa [ψ.left_inv hbB.1, hψ_symm0] at this)
      have hz_lt : ‖planeToC (ψ b)‖ < r := hbB.2
      have hU_o : IsOpen ((Set.univ : Set unitInterval) ×ˢ (B_open \ {b₀})) :=
        isOpen_univ.prod (hB_open.sdiff isClosed_singleton)
      have hpU : (t₀, b) ∈ (Set.univ : Set unitInterval) ×ˢ (B_open \ {b₀}) := ⟨trivial, hbB, hb_ne'⟩
      have hloc_c : ContinuousOn (fun p : unitInterval × BReg S => locH (p.1 : ℝ) (ψ p.2))
          (Set.univ ×ˢ (B_open \ {b₀})) := by
        have hψ_c : ContinuousOn (fun p : unitInterval × BReg S => ψ p.2)
            (Set.univ ×ˢ (B_open \ {b₀})) :=
          ψ.continuousOn.comp continuous_snd.continuousOn (fun p hp => hp.2.1.1)
        have hU1_c : ContinuousOn (fun p : unitInterval × BReg S => U₁ (ψ p.2))
            (Set.univ ×ˢ (B_open \ {b₀})) :=
          hU₁_contOn.comp hψ_c (fun p hp => le_of_lt (show ‖planeToC (ψ p.2)‖ < r from hp.2.1.2))
        have hP_arg : ContinuousOn (fun p : unitInterval × BReg S => ((p.1 : ℝ) * radS (ψ p.2), ψ p.2))
            (Set.univ ×ˢ (B_open \ {b₀})) :=
          (((show Continuous fun p : unitInterval × BReg S => (p.1 : ℝ) from
              continuous_subtype_val.comp continuous_fst).continuousOn.mul
            (hradS_cont.comp_continuousOn hψ_c))).prodMk hψ_c
        have hP_c : ContinuousOn (fun p : unitInterval × BReg S => P ((p.1 : ℝ) * radS (ψ p.2)) (ψ p.2))
            (Set.univ ×ˢ (B_open \ {b₀})) :=
          (show Continuous (fun q : ℝ × Plane => P q.1 q.2) from hP_cont).comp_continuousOn hP_arg
        have hP_nz : ∀ p : unitInterval × BReg S,
            p ∈ (Set.univ : Set unitInterval) ×ˢ (B_open \ {b₀}) →
            P ((p.1 : ℝ) * radS (ψ p.2)) (ψ p.2) ≠ 0 := by
          intro p hp
          have hzw : ψ p.2 ≠ (0, 0) := fun h0 => hp.2.2 (by
            have := congrArg ψ.symm h0
            rwa [ψ.left_inv hp.2.1.1, hψ_symm0] at this)
          have hsm : (p.1 : ℝ) * radS (ψ p.2) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg p.1.2.1 (clamp01_mem _).1,
             by nlinarith [p.1.2.2, (clamp01_mem (2 - 4 * ‖planeToC (ψ p.2)‖ / r)).1,
               (clamp01_mem (2 - 4 * ‖planeToC (ψ p.2)‖ / r)).2]⟩
          exact hP_ne _ hsm (ψ p.2) hzw
        exact hU1_c.mul (hP_c.div (Complex.continuous_ofReal.comp_continuousOn hP_c.norm)
          fun p hp => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hP_nz p hp)))
      have hca : ContinuousAt (fun p : unitInterval × BReg S => Φ_hom (p.1 : ℝ) p.2) (t₀, b) := by
        refine (hloc_c.continuousAt (hU_o.mem_nhds hpU)).congr ?_
        filter_upwards [hU_o.mem_nhds hpU] with p hp
        simp only [Φ_hom, hp.2.1, ↓reduceIte]
      exact hca.continuousWithinAt
    · -- `b ∉ B_open`; either `b ∉ B_closed` (open neighborhood outside `3r/4` where `Φ_hom = Φ₀`!)
      have hb_not_cl : b ∉ B_closed := by
        rintro ⟨z, hz, rfl⟩
        have hz_t : z ∈ ψ.target := (hr_sub z (by linarith [show ‖planeToC z‖ ≤ 3 * r / 4 from hz])).1
        exact hbB ⟨ψ.map_target hz_t, by
          change ‖planeToC (ψ (ψ.symm z))‖ < r
          rw [ψ.right_inv hz_t]; linarith [show ‖planeToC z‖ ≤ 3 * r / 4 from hz]⟩
      let W_out : Set (BReg S) := B_closedᶜ \ {b₀}
      have hWo : IsOpen W_out := hB_closed.isOpen_compl.sdiff isClosed_singleton
      have hbW : b ∈ W_out := ⟨hb_not_cl, hb_ne'⟩
      have hΦ0_at : ContinuousAt Φ₀ b :=
        (posMonopoleBReg_continuousOn S b₀).continuousAt
          (isClosed_singleton.isOpen_compl.mem_nhds hb_ne')
      have hΦ0_ca : ContinuousAt (fun p : unitInterval × BReg S => Φ₀ p.2) (t₀, b) :=
        ContinuousAt.comp (g := Φ₀) (f := Prod.snd) hΦ0_at continuous_snd.continuousAt
      refine (hΦ0_ca.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_univ.prod hWo).mem_nhds ⟨trivial, hbW⟩] with p hp
      dsimp only [Φ_hom]
      split_ifs with hpB
      · have hz_gt : 3 * r / 4 < ‖planeToC (ψ p.2)‖ := by
          by_contra hle
          push Not at hle
          exact hp.2.1 ⟨ψ p.2, hle, ψ.left_inv hpB.1⟩
        have heq := hlocH_agree (p.1 : ℝ) (ψ p.2) (by linarith) hpB.2.le
        rw [ψ.left_inv hpB.1] at heq
        exact heq.symm
      · rfl
  have hΦ_hom_norm : ∀ (t : unitInterval) {b : BReg S}, b ≠ b₀ → ‖Φ_hom (t : ℝ) b‖ = 1 := by
    intro t b hb_ne
    dsimp only [Φ_hom]
    split_ifs with hbB
    · dsimp only [locH]
      have hz_ne : ψ b ≠ (0, 0) := fun h0 => hb_ne (by
        have := congrArg ψ.symm h0
        rwa [ψ.left_inv hbB.1, hψ_symm0] at this)
      have hsm : (t : ℝ) * radS (ψ b) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg t.2.1 (clamp01_mem _).1,
         by nlinarith [t.2.2, (clamp01_mem (2 - 4 * ‖planeToC (ψ b)‖ / r)).1,
           (clamp01_mem (2 - 4 * ‖planeToC (ψ b)‖ / r)).2]⟩
      have hP_nz := hP_ne _ hsm (ψ b) hz_ne
      rw [norm_mul, hU₁_norm (ψ b) hbB.2.le, one_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hP_nz)]
    · exact posMonopoleBReg_norm S b₀ hb_ne
  have hΦ_hom_zero : ∀ {b : BReg S}, b ≠ b₀ → Φ_hom 0 b = Φ₀ b := by
    intro b hb_ne
    dsimp only [Φ_hom]
    split_ifs with hbB
    · have hz_ne : ψ b ≠ (0, 0) := fun h0 => hb_ne (by
        have := congrArg ψ.symm h0
        rwa [ψ.left_inv hbB.1, hψ_symm0] at this)
      dsimp only [locH]
      rw [zero_mul, hP0]
      dsimp only [U₁]
      simp only [hz_ne, ↓reduceIte, ContinuousLinearEquiv.coe_coe]
      have hLz_ne : L (ψ b) ≠ (0, 0) := fun h => hz_ne (L.injective (h.trans (map_zero L).symm))
      have hunitL : ‖planeToC (L (ψ b)) / (‖planeToC (L (ψ b))‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (planeToC_norm_pos hLz_ne).ne']
      have hcancel : star (planeToC (L (ψ b)) / (‖planeToC (L (ψ b))‖ : ℂ)) *
          (planeToC (L (ψ b)) / (‖planeToC (L (ψ b))‖ : ℂ)) = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hunitL]; simp
      rw [mul_assoc, hcancel, mul_one]
      obtain ⟨_, hz_c0, hTz_le, _, _⟩ := hr_sub (ψ b) hbB.2.le
      have hTz_ne : T (ψ b) ≠ (0, 0) := fun h => hz_ne ((hT_eq_zero_iff (ψ b) hbB.2.le).mp h)
      have hsymm_T : C₀.posChart.symm (T (ψ b)) = b := by
        dsimp only [T, Function.comp_apply]
        rw [C₀.posChart.left_inv hz_c0, ψ.left_inv hbB.1]
      have hnear := (hΦ0_near (T (ψ b)) hTz_ne hTz_le).symm
      change _ = posMonopoleBReg S b₀ b
      rwa [hsymm_T] at hnear
    · rfl
  -- Homotopy invariance along `Γ`: `s1LoopWind (Φ₀ ∘ Γ) = s1LoopWind (Φ_hom 1 ∘ Γ)`!
  let F_Γ : unitInterval × unitInterval → ℂ := fun p => Φ_hom (p.1 : ℝ) (Γ p.2)
  have hΓ_ne : ∀ s : unitInterval, Γ s ≠ b₀ := fun s h => hΓ_avoid ⟨s, h⟩
  have hF_Γ_cont : Continuous F_Γ :=
    hΦ_hom_cont.comp_continuous
      (continuous_fst.prodMk (hΓ_cont.comp continuous_snd))
      (fun p => ⟨trivial, hΓ_ne p.2⟩)
  have hhom_eq : s1LoopWind (Φ₀ ∘ Γ) = s1LoopWind (fun s => Φ_hom 1 (Γ s)) := by
    have h0_eq : (fun s => F_Γ (0, s)) = Φ₀ ∘ Γ := by
      funext s; exact hΦ_hom_zero (hΓ_ne s)
    have h1_eq : (fun s => F_Γ (1, s)) = (fun s => Φ_hom 1 (Γ s)) := rfl
    rw [← h0_eq, ← h1_eq]
    exact s1LoopWind_homotopic hF_Γ_cont (fun p => hΦ_hom_norm p.1 (hΓ_ne p.2))
      (fun t => by dsimp [F_Γ]; rw [hΓ_loop])
  -- Now `Q(b) := if b = b₀ then U₁(0, 0) * star (U_Ψ(0, 0)) else Φ_hom 1 b * star (Ψ b)` extends continuously across `b₀`!
  let Q : BReg S → ℂ := fun b =>
    if b = b₀ then star (U_Ψ (0, 0)) else Φ_hom 1 b * star (Ψ b)
  have hQ_near : ∀ z : Plane, ‖planeToC z‖ ≤ r / 4 →
      Q (ψ.symm z) = U₁ z * star (U_Ψ z) := by
    intro z hz
    by_cases hz0 : z = (0, 0)
    · subst hz0
      rw [hψ_symm0]
      simp [Q, U₁]
    · have hz_r : ‖planeToC z‖ ≤ r := by linarith
      obtain ⟨hz_t, _, _, hz_Ψ, _⟩ := hr_sub z hz_r
      have hb_ne : ψ.symm z ≠ b₀ := fun h => hz0 (by
        have := congrArg ψ h; rwa [ψ.right_inv hz_t, hψ0] at this)
      have hbB : ψ.symm z ∈ B_open := ⟨ψ.map_target hz_t, by
        change ‖planeToC (ψ (ψ.symm z))‖ < r
        rw [ψ.right_inv hz_t]; linarith⟩
      dsimp only [Q]
      simp only [hb_ne, ↓reduceIte]
      dsimp only [Φ_hom]
      simp only [hbB, ↓reduceIte, ψ.right_inv hz_t]
      dsimp only [locH]
      have hs1 : radS z = 1 := by
        apply clamp01_of_one_le
        have : 4 * ‖planeToC z‖ / r ≤ 1 := by rw [div_le_iff₀ hr_pos]; linarith
        linarith
      rw [one_mul, hs1, hP1, hΨ_near z hz0 hz_Ψ, star_mul']
      have hunit : ‖planeToC z / (‖planeToC z‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (planeToC_norm_pos hz0).ne']
      have hcancel : (planeToC z / (‖planeToC z‖ : ℂ)) * star (planeToC z / (‖planeToC z‖ : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', hunit]; simp
      calc _ = U₁ z * ((planeToC z / (‖planeToC z‖ : ℂ)) *
              star (planeToC z / (‖planeToC z‖ : ℂ))) * star (U_Ψ z) := by ring
        _ = U₁ z * star (U_Ψ z) := by rw [hcancel, mul_one]
  have hQ_cont : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro b
    by_cases hb0_eq : b = b₀
    · subst hb0_eq
      let W0 : Set (BReg S) := ψ.source ∩ ψ ⁻¹' {z : Plane | ‖planeToC z‖ < r / 4}
      have hW0_o : IsOpen W0 :=
        ψ.continuousOn_toFun.isOpen_inter_preimage ψ.open_source
          (isOpen_lt planeToC.continuous.norm continuous_const)
      have hbW0 : b ∈ W0 := ⟨hb_ψ, by change ‖planeToC (ψ b)‖ < r / 4; rw [hψ0]; simp [hr_pos]⟩
      have hψ_ca : ContinuousAt ψ b := ψ.continuousOn.continuousAt (ψ.open_source.mem_nhds hb_ψ)
      have hloc_ca : ContinuousAt (fun x : BReg S => U₁ (ψ x) * star (U_Ψ (ψ x))) b := by
        have h1 : ContinuousAt (fun x => U₁ (ψ x)) b := (hψ0 ▸ hU₁_cont0).comp hψ_ca
        have h2 : ContinuousAt (fun x => star (U_Ψ (ψ x))) b :=
          continuous_star.continuousAt.comp ((hψ0 ▸ hU_Ψ_cont).comp hψ_ca)
        exact h1.mul h2
      refine hloc_ca.congr ?_
      filter_upwards [hW0_o.mem_nhds hbW0] with x hx
      have hxs : ψ.symm (ψ x) = x := ψ.left_inv hx.1
      have := hQ_near (ψ x) hx.2.le
      rw [hxs] at this
      exact this.symm
    · have h1 : ContinuousAt (Φ_hom 1) b := by
        have hc : ContinuousOn (fun x : BReg S => Φ_hom ((1 : unitInterval) : ℝ) x) ({b₀}ᶜ) :=
          hΦ_hom_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun x hx => ⟨trivial, hx⟩)
        exact hc.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hb0_eq)
      have h2 : ContinuousAt (fun x => star (Ψ x)) b :=
        continuous_star.continuousAt.comp
          (hΨ_cont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hb0_eq))
      refine (h1.mul h2).congr ?_
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hb0_eq] with x hx
      have hx' : x ≠ b₀ := hx
      change Φ_hom 1 x * star (Ψ x) = Q x
      simp only [Q, hx', ↓reduceIte]
  have hQ_norm : ∀ b : BReg S, ‖Q b‖ = 1 := by
    intro b
    dsimp only [Q]
    split_ifs with hb0_eq
    · rw [norm_star]; exact hU_Ψ_norm
    · have h1_norm : ‖Φ_hom 1 b‖ = 1 := by simpa using hΦ_hom_norm 1 hb0_eq
      rw [norm_mul, norm_star, h1_norm, hΨ_norm b hb0_eq, mul_one]
  have hQ_wind : s1LoopWind (Q ∘ Γ) = 0 :=
    s1LoopWind_comp_BReg_eq_zero S hQ_cont hQ_norm hΓ_cont hΓ_loop
  have hQ_on_Γ : Q ∘ Γ = fun s => Φ_hom 1 (Γ s) * star (Ψ (Γ s)) := by
    funext s
    have hne : Γ s ≠ b₀ := hΓ_ne s
    simp only [Function.comp_apply, Q, hne, ↓reduceIte]
  rw [hQ_on_Γ] at hQ_wind
  have hΦ1_c : Continuous (fun s => Φ_hom 1 (Γ s)) := by
    have : (fun s => Φ_hom 1 (Γ s)) = fun s => F_Γ (1, s) := rfl
    rw [this]; exact hF_Γ_cont.comp (continuous_const.prodMk continuous_id)
  have hΨΓ_c : Continuous (Ψ ∘ Γ) := hΨ_cont.comp_continuous hΓ_cont hΓ_ne
  have hΦ1_n : ∀ s : unitInterval, ‖Φ_hom 1 (Γ s)‖ = 1 := fun s => by
    simpa using hΦ_hom_norm 1 (hΓ_ne s)
  rw [s1LoopWind_mul (f := fun s => Φ_hom 1 (Γ s)) (g := fun s => star (Ψ (Γ s)))
      hΦ1_c (continuous_star.comp hΨΓ_c)
      hΦ1_n
      (fun s => by rw [norm_star]; exact hΨ_norm _ (hΓ_ne s))
      (by rw [hΓ_loop]) (by rw [hΓ_loop]),
      s1LoopWind_star (f := fun s => Ψ (Γ s)) hΨΓ_c
        (fun s => hΨ_norm _ (hΓ_ne s)) (by rw [hΓ_loop])] at hQ_wind
  unfold windBReg
  simp only [hΓ_avoid, ↓reduceIte]
  change s1LoopWind (Φ₀ ∘ Γ) = s1LoopWind (Ψ ∘ Γ)
  rw [hhom_eq]
  change (s1LoopWind fun s => Φ_hom 1 (Γ s)) = s1LoopWind (fun s => Ψ (Γ s))
  omega

/-- Shift of an `OpenPartialHomeomorph M Plane` by subtracting `w₁ : Plane`. -/
def shiftPlaneHomeo {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) (w₁ : Plane) : OpenPartialHomeomorph M Plane where
  toFun := fun x => e x - w₁
  invFun := fun z => e.symm (z + w₁)
  source := e.source
  target := (fun z => z + w₁) ⁻¹' e.target
  map_source' := fun x hx => by simpa using e.map_source hx
  map_target' := fun z hz => e.map_target hz
  left_inv' := fun x hx => by simp [e.left_inv hx]
  right_inv' := fun z hz => by simp [e.right_inv hz]
  open_source := e.open_source
  open_target := e.open_target.preimage (continuous_id.add continuous_const)
  continuousOn_toFun := e.continuousOn.sub continuousOn_const
  continuousOn_invFun := e.continuousOn_invFun.comp
    (continuous_id.add continuous_const).continuousOn (fun _ h => h)

/-- **`windBReg S Γ` is locally constant on `(Set.range Γ)ᶜ`:**
every `b₀ ∉ Set.range Γ` admits an open neighborhood `U ⊆ (Set.range Γ)ᶜ` on which
`windBReg S Γ b = windBReg S Γ b₀`. -/
theorem windBReg_locallyConstant (S : SmoothVacuumBlackHoleExterior)
    {Γ : unitInterval → BReg S} (hΓ_cont : Continuous Γ) (hΓ_loop : Γ 1 = Γ 0)
    {b₀ : BReg S} (hb₀_avoid : b₀ ∉ Set.range Γ) :
    ∃ U : Set (BReg S), IsOpen U ∧ b₀ ∈ U ∧ U ⊆ (Set.range Γ)ᶜ ∧
      ∀ b ∈ U, windBReg S Γ b = windBReg S Γ b₀ := by
  let C₀ := (bregChart b₀).2
  have hb₀_src : b₀ ∈ C₀.posChart.source := bregChart_mem_posChart_source b₀
  have hC₀_0 : C₀.posChart b₀ = (0, 0) := bregChart_posChart_center b₀
  have h0_tgt : ((0 : ℝ), (0 : ℝ)) ∈ C₀.posChart.target := hC₀_0 ▸ C₀.posChart.map_source hb₀_src
  have hΓ_closed : IsClosed (Set.range Γ) := (isCompact_range hΓ_cont).isClosed
  obtain ⟨r_k, hrk_pos, hrk_lt, hΦ0_near⟩ := posMonopoleBReg_near S b₀
  have ho_avoid : IsOpen (C₀.posChart.target ∩ C₀.posChart.symm ⁻¹' (Set.range Γ)ᶜ) :=
    C₀.posChart.continuousOn_invFun.isOpen_inter_preimage
      C₀.posChart.open_target hΓ_closed.isOpen_compl
  have h0_avoid : ((0 : ℝ), (0 : ℝ)) ∈ C₀.posChart.target ∩ C₀.posChart.symm ⁻¹' (Set.range Γ)ᶜ := by
    refine ⟨h0_tgt, ?_⟩
    change C₀.posChart.symm (0, 0) ∉ Set.range Γ
    rw [← hC₀_0, C₀.posChart.left_inv hb₀_src]
    exact hb₀_avoid
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp ho_avoid _ h0_avoid
  let r₀ : ℝ := min (ρ / 5) (r_k / 4)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hdisk_avoid : ∀ w : Plane, ‖planeToC w‖ ≤ 4 * r₀ →
      w ∈ C₀.posChart.target ∧ C₀.posChart.symm w ∉ Set.range Γ ∧ ‖planeToC w‖ ≤ r_k := by
    intro w hw
    have hd : dist w (0, 0) < ρ := by
      rw [dist_eq_norm, show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, sub_zero]
      have h1 := (norm_le_planeToC_and_le_two_norm w).1
      have h2 : r₀ ≤ ρ / 5 := min_le_left _ _
      linarith
    have hm := hρ_sub (Metric.mem_ball.mpr hd)
    have hrk_le : ‖planeToC w‖ ≤ r_k := by
      have : r₀ ≤ r_k / 4 := min_le_right _ _
      linarith
    exact ⟨hm.1, hm.2, hrk_le⟩
  let U : Set (BReg S) := C₀.posChart.source ∩ C₀.posChart ⁻¹' {w : Plane | ‖planeToC w‖ < r₀}
  have hU_open : IsOpen U :=
    C₀.posChart.continuousOn.isOpen_inter_preimage C₀.posChart.open_source
      (isOpen_lt planeToC.continuous.norm continuous_const)
  have hb₀_U : b₀ ∈ U := ⟨hb₀_src, by change ‖planeToC (C₀.posChart b₀)‖ < r₀; rw [hC₀_0]; simpa using hr₀_pos⟩
  have hU_sub : U ⊆ (Set.range Γ)ᶜ := by
    intro b hb
    have hsymm : C₀.posChart.symm (C₀.posChart b) = b := C₀.posChart.left_inv hb.1
    rw [← hsymm]
    exact (hdisk_avoid (C₀.posChart b) (by linarith [show ‖planeToC (C₀.posChart b)‖ < r₀ from hb.2])).2.1
  refine ⟨U, hU_open, hb₀_U, hU_sub, fun b₁ hb₁ => ?_⟩
  by_cases hbeq : b₁ = b₀
  · rw [hbeq]
  let w₁ : Plane := C₀.posChart b₁
  have hw₁_lt : ‖planeToC w₁‖ < r₀ := hb₁.2
  have hw₁_ne : w₁ ≠ (0, 0) := fun h0 => hbeq (by
    have := congrArg C₀.posChart.symm h0
    rwa [C₀.posChart.left_inv hb₁.1, ← hC₀_0, C₀.posChart.left_inv hb₀_src] at this)
  have hb₁_symm : C₀.posChart.symm w₁ = b₁ := C₀.posChart.left_inv hb₁.1
  -- Build `Ψ₁ : BReg S → ℂ` moving the `+1` puncture from `b₀` (`(0, 0)`) to `b₁` (`w₁`) inside `{‖w‖ < 3 r₀}`,
  -- while staying equal to `posMonopoleBReg S b₀` outside `{‖w‖ < 3 r₀}` (which contains all of `range Γ`!)!
  let Φ₀ := posMonopoleBReg S b₀
  let Ψ₁ : BReg S → ℂ := fun b =>
    if hb_s : b ∈ C₀.posChart.source ∧ ‖planeToC (C₀.posChart b)‖ < 4 * r₀ then
      let w := C₀.posChart b
      let Fw := cutoffShift r₀ w₁ w
      planeToC Fw / (‖planeToC Fw‖ : ℂ)
    else Φ₀ b
  have hΨ₁_agree : ∀ b : BReg S, b ∈ C₀.posChart.source →
      3 * r₀ ≤ ‖planeToC (C₀.posChart b)‖ → ‖planeToC (C₀.posChart b)‖ ≤ 4 * r₀ →
      (let Fw := cutoffShift r₀ w₁ (C₀.posChart b); planeToC Fw / (‖planeToC Fw‖ : ℂ)) = Φ₀ b := by
    intro b hbs hlo hhi
    dsimp only
    rw [cutoffShift_far hr₀_pos w₁ hlo]
    have hw_ne : C₀.posChart b ≠ (0, 0) := fun h0 => by
      rw [h0] at hlo; simp at hlo; linarith
    have hrk_le := (hdisk_avoid (C₀.posChart b) hhi).2.2
    have h1 := hΦ0_near (C₀.posChart b) hw_ne hrk_le
    rw [C₀.posChart.left_inv hbs] at h1
    exact h1.symm
  have hΨ₁_cont : ContinuousOn Ψ₁ ({b₁}ᶜ) := by
    let D_open : Set (BReg S) :=
      C₀.posChart.source ∩ C₀.posChart ⁻¹' {w : Plane | ‖planeToC w‖ < 4 * r₀}
    have hDo : IsOpen D_open :=
      C₀.posChart.continuousOn.isOpen_inter_preimage C₀.posChart.open_source
        (isOpen_lt planeToC.continuous.norm continuous_const)
    let D_cl : Set (BReg S) := C₀.posChart.symm '' {w : Plane | ‖planeToC w‖ ≤ 7 * r₀ / 2}
    have hD_cl : IsClosed D_cl := by
      have hcomp : IsCompact {w : Plane | ‖planeToC w‖ ≤ 7 * r₀ / 2} :=
        (isCompact_closedBall ((0 : ℝ), (0 : ℝ)) (7 * r₀ / 2)).of_isClosed_subset
          (isClosed_le planeToC.continuous.norm continuous_const) fun w hw => by
            rw [Metric.mem_closedBall, dist_eq_norm, show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, sub_zero]
            exact (norm_le_planeToC_and_le_two_norm w).1.trans hw
      exact (hcomp.image_of_continuousOn
        (C₀.posChart.continuousOn_invFun.mono fun w hw =>
          (hdisk_avoid w (by linarith [show ‖planeToC w‖ ≤ 7 * r₀ / 2 from hw])).1)).isClosed
    intro b hb_ne
    have hb_ne' : b ≠ b₁ := hb_ne
    by_cases hbD : b ∈ D_open
    · have hFw_ne : cutoffShift r₀ w₁ (C₀.posChart b) ≠ (0, 0) := fun h0 => by
        have hweq := (cutoffShift_eq_zero_iff hr₀_pos hw₁_lt (C₀.posChart b)).mp h0
        have := congrArg C₀.posChart.symm hweq
        rw [C₀.posChart.left_inv hbD.1, hb₁_symm] at this
        exact hb_ne' this
      have hc_at : ContinuousAt C₀.posChart b :=
        C₀.posChart.continuousOn.continuousAt (C₀.posChart.open_source.mem_nhds hbD.1)
      have hFc : ContinuousAt (fun x => planeToC (cutoffShift r₀ w₁ (C₀.posChart x))) b :=
        (planeToC.continuous.comp (cutoffShift_continuous r₀ w₁)).continuousAt.comp hc_at
      have hdiv_c : ContinuousAt
          (fun x => planeToC (cutoffShift r₀ w₁ (C₀.posChart x)) /
            (‖planeToC (cutoffShift r₀ w₁ (C₀.posChart x))‖ : ℂ)) b :=
        hFc.div (Complex.continuous_ofReal.continuousAt.comp hFc.norm)
          (Complex.ofReal_ne_zero.mpr (planeToC_norm_pos hFw_ne).ne')
      refine (hdiv_c.congr ?_).continuousWithinAt
      filter_upwards [(hDo.sdiff isClosed_singleton).mem_nhds ⟨hbD, hb_ne'⟩] with x hx
      have hxD : x ∈ C₀.posChart.source ∧ ‖planeToC (C₀.posChart x)‖ < 4 * r₀ := hx.1
      dsimp only [Ψ₁]
      rw [dite_eq_left_of_eq_true (eq_true hxD)]
    · have hb_not_cl : b ∉ D_cl := by
        rintro ⟨w, hw, rfl⟩
        have hw_t := (hdisk_avoid w (by linarith [show ‖planeToC w‖ ≤ 7 * r₀ / 2 from hw])).1
        exact hbD ⟨C₀.posChart.map_target hw_t, by
          change ‖planeToC (C₀.posChart (C₀.posChart.symm w))‖ < 4 * r₀
          rw [C₀.posChart.right_inv hw_t]; linarith [show ‖planeToC w‖ ≤ 7 * r₀ / 2 from hw]⟩
      have hb_ne0 : b ≠ b₀ := fun h0 => hbD ⟨h0 ▸ hb₀_src, by
        change ‖planeToC (C₀.posChart b)‖ < 4 * r₀
        rw [h0, hC₀_0]; simp [hr₀_pos]⟩
      let W_out : Set (BReg S) := D_clᶜ \ {b₀}
      have hWo : IsOpen W_out := hD_cl.isOpen_compl.sdiff isClosed_singleton
      have hΦ0_ca : ContinuousAt Φ₀ b :=
        (posMonopoleBReg_continuousOn S b₀).continuousAt
          (isClosed_singleton.isOpen_compl.mem_nhds hb_ne0)
      refine (hΦ0_ca.congr ?_).continuousWithinAt
      filter_upwards [hWo.mem_nhds ⟨hb_not_cl, hb_ne0⟩] with x hx
      dsimp only [Ψ₁]
      split_ifs with hxD
      · have hlo : 7 * r₀ / 2 < ‖planeToC (C₀.posChart x)‖ := by
          by_contra hle; push Not at hle
          exact hx.1 ⟨C₀.posChart x, hle, C₀.posChart.left_inv hxD.1⟩
        exact (hΨ₁_agree x hxD.1 (by linarith) hxD.2.le).symm
      · rfl
  have hΨ₁_norm : ∀ b ≠ b₁, ‖Ψ₁ b‖ = 1 := by
    intro b hb_ne
    dsimp only [Ψ₁]
    split_ifs with hbD
    · have hFw_ne : cutoffShift r₀ w₁ (C₀.posChart b) ≠ (0, 0) := fun h0 => by
        have hweq := (cutoffShift_eq_zero_iff hr₀_pos hw₁_lt (C₀.posChart b)).mp h0
        have := congrArg C₀.posChart.symm hweq
        rw [C₀.posChart.left_inv hbD.1, hb₁_symm] at this
        exact hb_ne this
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (planeToC_norm_pos hFw_ne).ne']
    · have hb_ne0 : b ≠ b₀ := fun h0 => hbD ⟨h0 ▸ hb₀_src, by
        rw [h0, hC₀_0]; simp [hr₀_pos]⟩
      exact posMonopoleBReg_norm S b₀ hb_ne0
  -- Apply `windBReg_eq_of_local_posMonopole` at `b₁` with shifted chart `ψ₁ := shiftPlaneHomeo C₀.posChart w₁`!
  let ψ₁ := shiftPlaneHomeo C₀.posChart w₁
  have hb₁_ψ₁ : b₁ ∈ ψ₁.source := hb₁.1
  have hψ₁_0 : ψ₁ b₁ = (0, 0) := by
    change C₀.posChart b₁ - w₁ = (0, 0)
    dsimp only [w₁]; rw [sub_self]; rfl
  have hL₁_fd : HasFDerivAt (C₀.posChart ∘ ψ₁.symm)
      ((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) (0, 0) := by
    have hw1_t : w₁ ∈ C₀.posChart.target := C₀.posChart.map_source hb₁.1
    have ho : IsOpen ((fun z : Plane => z + w₁) ⁻¹' C₀.posChart.target) :=
      C₀.posChart.open_target.preimage (continuous_id.add continuous_const)
    have h0_in : ((0 : ℝ), (0 : ℝ)) ∈ (fun z : Plane => z + w₁) ⁻¹' C₀.posChart.target := by
      change (0 : Plane) + w₁ ∈ C₀.posChart.target
      rwa [zero_add]
    have hev : (C₀.posChart ∘ ψ₁.symm) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] (fun z : Plane => id z + w₁) := by
      filter_upwards [ho.mem_nhds h0_in] with z hz
      exact C₀.posChart.right_inv hz
    exact ((hasFDerivAt_id ((0 : ℝ), (0 : ℝ))).add_const w₁).congr_of_eventuallyEq hev
  have hΨ₁_near : ∀ z : Plane, z ≠ (0, 0) → ‖planeToC z‖ ≤ r₀ →
      Ψ₁ (ψ₁.symm z) = (1 : ℂ) * (planeToC z / (‖planeToC z‖ : ℂ)) := by
    intro z _ hz_le
    have hzw_le : ‖planeToC (z + w₁)‖ ≤ 2 * r₀ := by
      have := norm_add_le (planeToC z) (planeToC w₁)
      rw [← map_add] at this; linarith
    have hzw_lt4 : ‖planeToC (z + w₁)‖ < 4 * r₀ := by linarith
    have hzw_t : z + w₁ ∈ C₀.posChart.target := (hdisk_avoid (z + w₁) hzw_lt4.le).1
    have hbs : ψ₁.symm z ∈ C₀.posChart.source := C₀.posChart.map_target hzw_t
    have hc_eq : C₀.posChart (ψ₁.symm z) = z + w₁ := C₀.posChart.right_inv hzw_t
    have hcond : ψ₁.symm z ∈ C₀.posChart.source ∧ ‖planeToC (C₀.posChart (ψ₁.symm z))‖ < 4 * r₀ :=
      ⟨hbs, hc_eq.symm ▸ hzw_lt4⟩
    dsimp only [Ψ₁]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    rw [hc_eq, cutoffShift_near hr₀_pos w₁ hzw_le, add_sub_cancel_right, one_mul]
  have hwind_eq := windBReg_eq_of_local_posMonopole C₀ hb₁.1 ψ₁ hb₁_ψ₁ hψ₁_0
    (ContinuousLinearEquiv.refl ℝ Plane) hL₁_fd (by simp [detPlane_id])
    hΨ₁_cont hΨ₁_norm hr₀_pos continuousAt_const norm_one hΨ₁_near
    hΓ_cont hΓ_loop (hU_sub hb₁)
  -- Finally, on `Set.range Γ`, `Ψ₁` is identically equal to `Φ₀`!
  have hΨ₁_on_Γ : Ψ₁ ∘ Γ = Φ₀ ∘ Γ := by
    funext s
    dsimp only [Function.comp_apply, Ψ₁]
    split_ifs with hsD
    · exfalso
      have hmem := (hdisk_avoid (C₀.posChart (Γ s)) hsD.2.le).2.1
      rw [C₀.posChart.left_inv hsD.1] at hmem
      exact hmem ⟨s, rfl⟩
    · rfl
  rw [hwind_eq, hΨ₁_on_Γ]
  unfold windBReg
  simp only [hb₀_avoid, ↓reduceIte, Φ₀]

end MonopoleAndWinding

/-! ## Section 4: Connectedness of `BAllBdySet S` & Compactness of Loop Winding Support -/

section BoundaryConnectedAndCompactWinding

/-- Regular asymptotic end quadrant on `BReg S` above coordinate threshold `R₀`:
`{projReg S (S.endChart ![0, r₁, 0, r₂, 0]) | r₁ > R₀ ∧ r₂ > R₀}`. -/
def endQuadBRegR (S : SmoothVacuumBlackHoleExterior) (R₀ : ℝ) : Set (BReg S) :=
  {b : BReg S | ∃ r₁ r₂ : ℝ, R₀ < r₁ ∧ R₀ < r₂ ∧
    projReg S (S.endChart ![0, r₁, 0, r₂, 0]) = b}

theorem endQuadBRegR_anti (S : SmoothVacuumBlackHoleExterior) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    endQuadBRegR S R₂ ⊆ endQuadBRegR S R₁ := by
  rintro b ⟨r₁, r₂, hr₁, hr₂, rfl⟩
  exact ⟨r₁, r₂, lt_of_le_of_lt h hr₁, lt_of_le_of_lt h hr₂, rfl⟩

theorem isPathConnected_endQuadBRegR (S : SmoothVacuumBlackHoleExterior) {R₀ : ℝ}
    (hR₀ : S.R_end < R₀) :
    IsPathConnected (endQuadBRegR S R₀) := by
  let Q : Set Plane := {u : Plane | R₀ < u.1 ∧ R₀ < u.2}
  have hQ_conv : Convex ℝ Q := (convex_Ioi R₀).prod (convex_Ioi R₀)
  have hQ_ne : Q.Nonempty := ⟨(R₀ + 1, R₀ + 1), by dsimp [Q]; constructor <;> linarith⟩
  have hQ_pc : IsPathConnected Q := hQ_conv.isPathConnected hQ_ne
  let embed5 : Plane → Coord5 := fun u => ![0, u.1, 0, u.2, 0]
  have hembed_cont : Continuous embed5 := by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_const
    · exact continuous_snd
    · exact continuous_const
  have hQ_rad : ∀ u ∈ Q, 0 < u.1 ∧ 0 < u.2 ∧ S.R_end < Real.sqrt (u.1 ^ 2 + u.2 ^ 2) ∧
      embed5 u ∈ endDomain S.R_end := by
    intro u ⟨hu1, hu2⟩
    have hp : 0 < u.1 := lt_trans (lt_trans S.R_end_pos hR₀) hu1
    have hq : 0 < u.2 := lt_trans (lt_trans S.R_end_pos hR₀) hu2
    have hsq : S.R_end < Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := by
      rw [Real.lt_sqrt S.R_end_pos.le]
      have : S.R_end < u.1 := lt_trans hR₀ hu1
      nlinarith [S.R_end_pos]
    have hdom : embed5 u ∈ endDomain S.R_end := by
      change S.R_end < Real.sqrt (u.1 ^ 2 + 0 ^ 2 + u.2 ^ 2 + 0 ^ 2)
      simpa [add_zero] using hsq
    exact ⟨hp, hq, hsq, hdom⟩
  let f : Plane → BReg S := fun u => projReg S (S.endChart (embed5 u))
  have hf_cont : ContinuousOn f Q := by
    have h1 : ContinuousOn (fun u => S.endChart (embed5 u)) Q :=
      S.endChart_smooth.continuousOn.comp hembed_cont.continuousOn
        (fun u hu => (hQ_rad u hu).2.2.2)
    exact (projReg_smooth S).continuousOn.comp h1 fun u hu => by
      obtain ⟨hp, hq, hsq, _⟩ := hQ_rad u hu
      exact (endChart_quadrant_regular_and_free S hp hq hsq).2.1
  have himg : endQuadBRegR S R₀ = f '' Q := by
    ext b; constructor
    · rintro ⟨r₁, r₂, hr₁, hr₂, rfl⟩
      exact ⟨(r₁, r₂), ⟨hr₁, hr₂⟩, rfl⟩
    · rintro ⟨⟨r₁, r₂⟩, ⟨hr₁, hr₂⟩, rfl⟩
      exact ⟨r₁, r₂, hr₁, hr₂, rfl⟩
  rw [himg]
  exact hQ_pc.image' hf_cont

/-- **`BAllBdySet S` is connected** in `BAll S`:
unites `OpenAxisB S`, `CornerB S`, and `HorB S` via `StubSystem` and `dihedral_single_chain`. -/
theorem isConnected_BAllBdySet (S : SmoothVacuumBlackHoleExterior) :
    IsConnected (BAllBdySet S) := by
  classical
  obtain ⟨vL_raw, vR_raw, hvL_raw, hvR_raw, ⟨hm_raw⟩⟩ := exists_horizonMeridianRaw S
  let F_cor : Finset S.M := (axisCorners_finite S).toFinset
  have hF_eq : (F_cor : Set S.M) = axisCorners S := (axisCorners_finite S).coe_toFinset
  have hex_qc : ∀ c : {p : S.M // p ∈ F_cor}, ∃ q : S.SliceInt, S.sliceMarking.map q = c.1 := fun c => by
    have hc : c.1 ∈ axisCorners S := hF_eq ▸ c.2
    have hmem : c.1 ∈ Set.range S.sliceMarking.map := by
      rw [S.sliceMarking_range]; exact axisCorners_subset_exterior S hc
    exact hmem
  choose q_c hq_c using hex_qc
  have hex_Cc : ∀ c : {p : S.M // p ∈ F_cor},
      ∃ vL vR : ℤ × ℤ, Nonempty (RawAxisCornerChart S (q_c c) vL vR) := fun c =>
    rawAxisCornerChart_exists S (by rw [hq_c c]; exact hF_eq ▸ c.2)
  choose vL_c vR_c hCc_ne using hex_Cc
  let C_c : ∀ c, RawAxisCornerChart S (q_c c) (vL_c c) (vR_c c) := fun c => Classical.choice (hCc_ne c)
  obtain ⟨st, _, _, _, _, _, _⟩ :=
    exists_stubSystem S F_cor hF_eq hvL_raw hvR_raw hm_raw q_c hq_c vL_c vR_c C_c
  obtain ⟨L, hL1, e, he0, heL, hep, hef⟩ :=
    dihedral_single_chain st.partner stubFlip (.end01 : StubIdx F_cor) (.end10 : StubIdx F_cor)
      (by intro h; cases h) st.partner_invol st.partner_ne stubFlip_invol stubFlip_eq_self_iff
      (fun k hk seq hinj hno hp hf => st.no_alternating_cycle hk seq hinj hno hp hf)
  let b_base : BAll S := st.mid .end01
  have hb_base : b_base ∈ BAllBdySet S :=
    OpenAxisB_subset_BAllBdySet S (st.openInner_subset_OpenAxisB .end01 (st.mid_mem_openInner .end01))
  let C_comp : Set (BAll S) := connectedComponentIn (BAllBdySet S) b_base
  have hC_conn : IsConnected C_comp := isConnected_connectedComponentIn_iff.mpr hb_base
  have hC_sub : C_comp ⊆ BAllBdySet S := connectedComponentIn_subset _ _
  have hbase_C : b_base ∈ C_comp := mem_connectedComponentIn hb_base
  have hjoin_to_C : ∀ {a b : BAll S}, a ∈ C_comp → JoinedIn (BAllBdySet S) a b → b ∈ C_comp := by
    intro a b ha ⟨γ, hγ⟩
    have hsub : Set.range γ ⊆ connectedComponentIn (BAllBdySet S) a :=
      (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
        ⟨0, γ.source⟩ (by rintro _ ⟨t, rfl⟩; exact hγ t)
    have heq : connectedComponentIn (BAllBdySet S) a = C_comp :=
      (connectedComponentIn_eq ha).symm
    rw [← heq]
    exact hsub ⟨1, γ.target⟩
  -- Step 1: Every stub midpoint `st.mid s` lies in `C_comp`!
  have hchain : ∀ k : ℕ, (hk : k < L) →
      st.mid (e ⟨k, by omega⟩) ∈ C_comp ∧
      st.mid (e ⟨2 * L - 1 - k, by omega⟩) ∈ C_comp := by
    intro k
    induction k with
    | zero =>
      intro hk0
      have h1 : st.mid (e ⟨0, by omega⟩) ∈ C_comp := by rw [he0]; exact hbase_C
      refine ⟨h1, ?_⟩
      have hp0 := hep ⟨0, by omega⟩
      dsimp only at hp0
      rw [← hp0]
      exact hjoin_to_C h1 ((st.partner_joined _).mono (OpenAxisB_subset_BAllBdySet S))
    | succ k ih =>
      intro hk_succ
      obtain ⟨_, ihR⟩ := ih (by omega)
      have hk_lt : k < L - 1 := by omega
      have hf_k := hef ⟨k, hk_lt⟩
      dsimp only at hf_k
      have hne1 : e ⟨2 * L - 1 - k, by omega⟩ ≠ .end01 := fun h => by
        have := e.injective (h.trans he0.symm); simp only [Fin.mk.injEq] at this; omega
      have hne2 : e ⟨2 * L - 1 - k, by omega⟩ ≠ .end10 := fun h => by
        have := e.injective (h.trans heL.symm); simp only [Fin.mk.injEq] at this; omega
      have hj_flip : JoinedIn (BAllBdySet S)
          (st.mid (e ⟨2 * L - 1 - k, by omega⟩)) (st.mid (e ⟨k + 1, by omega⟩)) := by
        rw [← hf_k]
        exact (st.flip_join _ hne1 hne2).mono Set.sdiff_subset
      have hL_next : st.mid (e ⟨k + 1, by omega⟩) ∈ C_comp := hjoin_to_C ihR hj_flip
      refine ⟨hL_next, ?_⟩
      have hp_next := hep ⟨k + 1, by omega⟩
      dsimp only at hp_next
      rw [← hp_next]
      exact hjoin_to_C hL_next ((st.partner_joined _).mono (OpenAxisB_subset_BAllBdySet S))
  have hmid_C : ∀ s : StubIdx F_cor, st.mid s ∈ C_comp := by
    intro s
    let m := e.symm s
    have hm_eq : e m = s := e.apply_symm_apply s
    rw [← hm_eq]
    by_cases hlt : m.1 < L
    · have := (hchain m.1 hlt).1
      have hfin : (⟨m.1, by omega⟩ : Fin (2 * L)) = m := by ext; rfl
      rwa [hfin] at this
    · have hk : 2 * L - 1 - m.1 < L := by omega
      have := (hchain (2 * L - 1 - m.1) hk).2
      have hfin : (⟨2 * L - 1 - (2 * L - 1 - m.1), by omega⟩ : Fin (2 * L)) = m := by ext; dsimp; omega
      rwa [hfin] at this
  -- Step 2: Every `y ∈ OpenAxisB S` lies in `C_comp`!
  have hOpen_C : OpenAxisB S ⊆ C_comp := by
    intro y hy
    obtain ⟨SL, SR, hLne, hRne, hLpc, hRpc, hLypc, hRypc, hdisj, hunion, hLo, hRo⟩ :=
      exists_cut_axisComp hy
    obtain ⟨s, x, hxL, hxs⟩ :=
      st.side_hits_stub hy hLne hRne hLpc hRpc hLypc hRypc hdisj hunion hLo hRo
    have hx_y : x ∈ AxisComp S y := (Set.ext_iff.mp hunion x |>.mp (Or.inl hxL)).1
    have hx_tip : x ∈ AxisComp S (st.tip s) := st.openInner_subset_axisComp_tip s hxs
    have hmid_tip : st.mid s ∈ AxisComp S (st.tip s) := st.mid_mem_axisComp_tip s
    have hj : JoinedIn (OpenAxisB S) (st.mid s) y :=
      (hmid_tip.2.symm.trans hx_tip.2).trans hx_y.2.symm
    exact hjoin_to_C (hmid_C s) (hj.mono (OpenAxisB_subset_BAllBdySet S))
  -- Step 3: `C_comp` is closed in `BAll S` (since `BAllBdySet S` is closed in `BAll S`), and `CornerB S ⊆ closure (OpenAxisB S) ⊆ C_comp`!
  have hC_closed : IsClosed C_comp := by
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    have hcl_sub : closure C_comp ⊆ BAllBdySet S :=
      (isClosed_BAllBdySet S).closure_subset_iff.mpr hC_sub
    exact hC_conn.closure.isPreconnected.subset_connectedComponentIn
      (subset_closure hbase_C) hcl_sub
  have hCorner_C : CornerB S ⊆ C_comp := by
    rintro z ⟨p, hp_cor, rfl⟩
    have hpF : p.1 ∈ F_cor := Finset.mem_coe.mp (hF_eq.symm ▸ hp_cor)
    let c : {x : S.M // x ∈ F_cor} := ⟨p.1, hpF⟩
    have hqp : S.sliceMarking.map (q_c c) = p.1 := hq_c c
    have hz_eq : qAll S p = inclIntToAll S (qInt S (q_c c)) := by
      rw [inclIntToAll_qInt]
      exact congrArg (qAll S) (Subtype.ext hqp.symm)
    rw [hz_eq]
    -- Sequence `(C_c c).sliceMap ![(C_c c).δ / (n + 3), 0, 0, 0]` in `OpenAxisB S ⊆ C_comp` converges to `inclIntToAll S (qInt S (q_c c))`!
    let r_n : ℕ → ℝ := fun n => (C_c c).δ / ((n : ℝ) + 3)
    have hrn_tend : Tendsto r_n atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    let w_n : ℕ → Coord4 := fun n => ![r_n n, 0, 0, 0]
    have hwn_tend : Tendsto w_n atTop (𝓝 (0 : Coord4)) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · simpa [w_n] using hrn_tend
      · simp [w_n]
      · simp [w_n]
      · simp [w_n]
    have h0_ball : (0 : Coord4) ∈ {x : Coord4 | ∑ i : Fin 4, x i ^ 2 < (C_c c).r_euc ^ 2} := by
      have hr_pos : 0 < (C_c c).r_euc := by linarith [(C_c c).δ_pos, (C_c c).two_δ_le]
      simp [sq_pos_of_pos hr_pos]
    have hball_o : IsOpen {x : Coord4 | ∑ i : Fin 4, x i ^ 2 < (C_c c).r_euc ^ 2} :=
      isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
    have hsm_ca : ContinuousAt (fun x : Coord4 => inclIntToAll S (qInt S ((C_c c).sliceMap x))) 0 :=
      ((inclIntToAll_isOpenEmbedding S).continuous.comp (sliceIntAction S).continuous_proj).continuousAt.comp
        ((C_c c).sliceMap_smooth.continuousOn.continuousAt (hball_o.mem_nhds h0_ball))
    have hseq_tend : Tendsto (fun n => inclIntToAll S (qInt S ((C_c c).sliceMap (w_n n)))) atTop
        (𝓝 (inclIntToAll S (qInt S (q_c c)))) := by
      have hcomp := hsm_ca.tendsto.comp hwn_tend
      rw [(C_c c).sliceMap_zero] at hcomp
      exact hcomp
    refine hC_closed.mem_of_tendsto hseq_tend (Filter.Eventually.of_forall fun n => ?_)
    apply hOpen_C
    -- Check `inclIntToAll S (qInt S ((C_c c).sliceMap (w_n n))) ∈ OpenAxisB S`!
    have hrn_pos : 0 < r_n n := div_pos (C_c c).δ_pos (by positivity)
    have hrn_lt : r_n n < (C_c c).δ :=
      div_lt_self (C_c c).δ_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hwn_norm : ∑ i : Fin 4, (w_n n) i ^ 2 < (C_c c).r_euc ^ 2 := by
      simp only [Fin.sum_univ_four, w_n, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have : r_n n < (C_c c).r_euc := by linarith [(C_c c).two_δ_le]
      nlinarith
    let q_n := (C_c c).sliceMap (w_n n)
    have hqn_not_reg : S.sliceMarking.map q_n ∉ regularExterior S := by
      rw [(C_c c).sliceMap_regular_iff (w_n n) hwn_norm]
      simp [w_n]
    exact ⟨sliceIntToSlice S q_n, (inclIntToAll_qInt S q_n).symm, ⟨by
      have hm : S.sliceMarking.map q_n ∈ Set.range S.sliceMarking.map := Set.mem_range_self q_n
      rwa [S.sliceMarking_range] at hm, hqn_not_reg, fun hcor => by
        -- `q_n = (C_c c).sliceMap (w_n n)` with `w_n n ≠ 0` cannot be in `axisCorners S`!
        have hrot : rotCoord4 Real.pi Real.pi (w_n n) = w_n n := by
          have hwrot : ∑ i : Fin 4, (rotCoord4 Real.pi Real.pi (w_n n)) i ^ 2 < (C_c c).r_euc ^ 2 := by
            simpa only [rotCoord4_sq_sum] using hwn_norm
          refine (C_c c).sliceMap_inj hwrot hwn_norm ?_
          rw [← (C_c c).sliceMap_equiv Real.pi Real.pi (w_n n) hwn_norm]
          apply S.sliceMarking.embedded.isEmbedding.injective
          rw [sliceMarking_axialSlice]
          exact axialFlow_fix_of_Φ_zero S hcor.2.1 hcor.2.2 _ _
        have h0 := congrFun hrot 0
        simp [rotCoord4, w_n] at h0
        linarith⟩⟩
  -- Step 4: `HorB S` is connected and meets `C_comp`, hence `HorB S ⊆ C_comp`!
  have hHor_conn : IsConnected (HorB S) := by
    let fH : S.H → BAll S := fun q =>
      qAll S ⟨S.horizonEmb q, (S.horizonEmb_range ▸ Set.mem_range_self q).1⟩
    have hfH_cont : Continuous fH :=
      (sliceAllAction S).continuous_proj.comp
        ((horizonEmb_contMDiff S).continuous.subtype_mk
          fun q => (S.horizonEmb_range ▸ Set.mem_range_self q).1)
    have hHor_eq : HorB S = Set.range fH := by
      ext b; simp [HorB, fH]
    rw [hHor_eq]
    exact isConnected_range hfH_cont
  have hHor_sub_bdy : HorB S ⊆ BAllBdySet S := by
    intro b hb hreg
    rw [HorB_eq_compl_range_inclIntToAll] at hb
    rcases hreg with ⟨x, _, rfl⟩
    exact hb ⟨x, rfl⟩
  have hCorner_sub_bdy : CornerB S ⊆ BAllBdySet S :=
    fun _ hz => hC_sub (hCorner_C hz)
  have hBdy_union : BAllBdySet S = OpenAxisB S ∪ CornerB S ∪ HorB S := by
    ext b; constructor
    · intro hb
      by_cases hbH : b ∈ HorB S
      · exact Or.inr hbH
      · by_cases hbC : b ∈ CornerB S
        · exact Or.inl (Or.inr hbC)
        · left; left
          rw [OpenAxisB_eq_sdiff]
          exact ⟨hb, fun h => h.elim hbH hbC⟩
    · rintro ((hbO | hbC) | hbH)
      · exact OpenAxisB_subset_BAllBdySet S hbO
      · exact hCorner_sub_bdy hbC
      · exact hHor_sub_bdy hbH
  -- Collar ray at left horizon pole `q_pole := hm_raw.γ 0` joins `HorB S` to `OpenAxisB S ∪ CornerB S ⊆ C_comp` inside `BAllBdySet S`!
  let q_pole : S.H := hm_raw.γ 0
  have hpole_lin : (vL_raw.1 : ℝ) • S.Φ₁ (S.horizonEmb q_pole) +
      (vL_raw.2 : ℝ) • S.Φ₂ (S.horizonEmb q_pole) = 0 :=
    hm_raw.s_pole_left q_pole (hm_raw.s_γ 0 ⟨le_rfl, hm_raw.L_H_pos.le⟩)
  have hpole_H : (vL_raw.1 : ℝ) • ΦH₁ S q_pole + (vL_raw.2 : ℝ) • ΦH₂ S q_pole = 0 := by
    have h0 : S.sliceCollar.map (horizonMk S 0 q_pole) = S.horizonEmb q_pole :=
      S.sliceCollar_zero q_pole
    exact (sliceCollar_lincomb_eq_zero_iff S 0 q_pole vL_raw.1 vL_raw.2).mp (h0.symm ▸ hpole_lin)
  have hvL_ne : (![(vL_raw.1 : ℝ), (vL_raw.2 : ℝ)] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have h1 : vL_raw.1 = 0 := by
      have := congrFun h0 0; simp at this; exact_mod_cast this
    have h2 : vL_raw.2 = 0 := by
      have := congrFun h0 1; simp at this; exact_mod_cast this
    have hgcd : Nat.gcd vL_raw.1.natAbs vL_raw.2.natAbs = 1 := hvL_raw
    simp [h1, h2] at hgcd
  let colCurve : unitInterval → BAll S := fun u =>
    qAll S ⟨S.sliceCollar.map (horizonMk S (u : ℝ) q_pole),
      (S.sliceCollar_mem_slice_iff (u : ℝ) q_pole).mpr u.2.1⟩
  have hcol_cont : Continuous colCurve :=
    (sliceAllAction S).continuous_proj.comp
      ((S.sliceCollar.embedded.contMDiff.continuous.comp
        (continuous_subtype_val.prodMk continuous_const)).subtype_mk
        fun u => (S.sliceCollar_mem_slice_iff (u : ℝ) q_pole).mpr u.2.1)
  have hcol_bdy : ∀ u : unitInterval, colCurve u ∈ BAllBdySet S := by
    intro u hreg
    have hregM : S.sliceCollar.map (horizonMk S (u : ℝ) q_pole) ∈ regularExterior S :=
      (qAll_mem_BAllRegSet_iff S _).mp hreg
    have hlin0 := (sliceCollar_lincomb_eq_zero_iff S (u : ℝ) q_pole vL_raw.1 vL_raw.2).mpr hpole_H
    have hc0 := hregM.2 ![(vL_raw.1 : ℝ), (vL_raw.2 : ℝ)] (by simpa using hlin0)
    exact hvL_ne hc0
  have hcol1_C : colCurve 1 ∈ C_comp := by
    have h1_bdy : colCurve 1 ∈ BAllBdySet S := hcol_bdy 1
    have h1_not_hor : colCurve 1 ∉ HorB S := by
      rw [HorB_eq_compl_range_inclIntToAll, Set.mem_compl_iff, not_not]
      have hext : S.sliceCollar.map (horizonMk S 1 q_pole) ∈ S.exterior :=
        S.sliceCollar_pos_mem_exterior 1 q_pole zero_lt_one
      have hsl : S.sliceCollar.map (horizonMk S 1 q_pole) ∈ S.slice :=
        (S.sliceCollar_mem_slice_iff 1 q_pole).mpr zero_le_one
      have hmem : S.sliceCollar.map (horizonMk S 1 q_pole) ∈ Set.range S.sliceMarking.map := by
        rw [S.sliceMarking_range]; exact ⟨hsl, hext⟩
      obtain ⟨q1, hq1⟩ := hmem
      refine ⟨qInt S q1, ?_⟩
      rw [inclIntToAll_qInt]
      exact congrArg (qAll S) (Subtype.ext hq1)
    rw [hBdy_union] at h1_bdy
    rcases h1_bdy with (hO | hCor) | hH
    · exact hOpen_C hO
    · exact hCorner_C hCor
    · exact absurd hH h1_not_hor
  have hcol0_C : colCurve 0 ∈ C_comp := by
    refine hjoin_to_C hcol1_C ⟨{
      toFun := fun u => colCurve (unitInterval.symm u)
      continuous_toFun := hcol_cont.comp unitInterval.continuous_symm
      source' := by simp
      target' := by simp }, fun u => hcol_bdy _⟩
  have hcol0_Hor : colCurve 0 ∈ HorB S := by
    refine ⟨q_pole, ?_⟩
    dsimp only [colCurve]
    congr 1
    apply Subtype.ext
    change S.horizonEmb q_pole = S.sliceCollar.map (horizonMk S 0 q_pole)
    exact (S.sliceCollar_zero q_pole).symm
  have hHor_C : HorB S ⊆ C_comp := by
    have heq : connectedComponentIn (BAllBdySet S) (colCurve 0) = C_comp :=
      (connectedComponentIn_eq hcol0_C).symm
    rw [← heq]
    exact hHor_conn.isPreconnected.subset_connectedComponentIn hcol0_Hor hHor_sub_bdy
  have hAll_eq : BAllBdySet S = C_comp := by
    apply Set.Subset.antisymm _ hC_sub
    rw [hBdy_union]
    rintro b ((hbO | hbC) | hbH)
    · exact hOpen_C hbO
    · exact hCorner_C hbC
    · exact hHor_C hbH
  rw [hAll_eq]
  exact hC_conn

/-- Continuity of every entry `(gramOnB S b) i j` on `BReg S`. -/
theorem continuous_gramOnB_entry (S : SmoothVacuumBlackHoleExterior) (i j : Fin 3) :
    Continuous (fun b : BReg S => gramOnB S b i j) := by
  rw [continuous_iff_continuousAt]
  intro b₀
  let C₀ := (bregChart b₀).2
  have hb₀ : b₀ ∈ C₀.posChart.source := bregChart_mem_posChart_source b₀
  let w₀ := C₀.posChart b₀
  have hw₀ : w₀ ∈ C₀.posChart.target := C₀.posChart.map_source hb₀
  have hw₀_lt : w₀.1 ^ 2 + w₀.2 ^ 2 < C₀.δ ^ 2 := by
    rwa [C₀.posChart_target] at hw₀
  have hfw₀_lt : (C₀.posFlip w₀).1 ^ 2 + (C₀.posFlip w₀).2 ^ 2 < C₀.δ ^ 2 := by
    rw [C₀.posFlip_norm_sq]; exact hw₀_lt
  let σM : Plane → S.M := fun w => S.sliceMarking.map (C₀.sliceMap (C₀.posFlip w))
  have hσM_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σM w₀ :=
    S.sliceMarking.embedded.contMDiff.contMDiffAt.comp w₀
      ((C₀.sliceMap_smooth.contMDiffAt
        ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hfw₀_lt)).comp
        w₀ C₀.posFlip.contDiff.contMDiff.contMDiffAt)
  have hK_sm : ∀ r : Fin 3, ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Coord5)).tangent ∞
      (fun w => TotalSpace.mk' Coord5 (σM w) ((![S.T (σM w), S.Φ₁ (σM w), S.Φ₂ (σM w)] : Fin 3 → _) r)) w₀ := by
    intro r; fin_cases r
    · exact (killingFieldM_smooth S 0 (σM w₀)).comp w₀ hσM_at
    · exact (killingFieldM_smooth S 1 (σM w₀)).comp w₀ hσM_at
    · exact (killingFieldM_smooth S 2 (σM w₀)).comp w₀ hσM_at
  have hpair_cd := pair_along_plane_contDiffAt S.g.toPseudoRiemannianMetric hσM_at (hK_sm i) (hK_sm j)
  have hcomp_ca : ContinuousAt (fun b => S.killingGram (σM (C₀.posChart b)) i j) b₀ :=
    hpair_cd.continuousAt.comp
      (C₀.posChart.continuousOn.continuousAt (C₀.posChart.open_source.mem_nhds hb₀))
  refine hcomp_ca.congr ?_
  filter_upwards [C₀.posChart.open_source.mem_nhds hb₀] with b hb
  have hw : C₀.posChart b ∈ C₀.posChart.target := C₀.posChart.map_source hb
  have hw_lt : (C₀.posChart b).1 ^ 2 + (C₀.posChart b).2 ^ 2 < C₀.δ ^ 2 := by
    rwa [C₀.posChart_target] at hw
  have hfw_lt : (C₀.posFlip (C₀.posChart b)).1 ^ 2 + (C₀.posFlip (C₀.posChart b)).2 ^ 2 < C₀.δ ^ 2 := by
    rw [C₀.posFlip_norm_sq]; exact hw_lt
  have hq_reg : C₀.sliceMap (C₀.posFlip (C₀.posChart b)) ∈ sliceIntReg S :=
    C₀.sliceMap_regular _ hfw_lt
  have hproj_eq : projReg S (σM (C₀.posChart b)) = b := by
    have h1 : projSliceReg S (C₀.sliceMap (C₀.posFlip (C₀.posChart b))) =
        C₀.posChart.symm (C₀.posChart b) := by
      rw [projSliceReg_sliceMap C₀ hfw_lt, C₀.posChart_symm_apply]
    rw [C₀.posChart.left_inv hb] at h1
    exact h1
  have hg_eq := gramOnB_eq S (p := σM (C₀.posChart b)) hq_reg
  rw [hproj_eq] at hg_eq
  exact (congrFun (congrFun hg_eq.symm i) j)

/-- Coercivity of `g(Φ₁, Φ₁) + g(Φ₂, Φ₂)` on `{x ∈ endDomain | x 0 = 0}` for large radius. -/
private theorem endChart_gΦ_sum_lower_local (S : SmoothVacuumBlackHoleExterior) :
    ∃ R_g : ℝ, S.R_end < R_g ∧
      ∀ x : Coord5, x 0 = 0 → R_g ≤ spatialRadius x →
        spatialRadius x ^ 2 / 2 ≤
          S.g.form (S.endChart x) (S.Φ₁ (S.endChart x)) (S.Φ₁ (S.endChart x)) +
          S.g.form (S.endChart x) (S.Φ₂ (S.endChart x)) (S.Φ₂ (S.endChart x)) := by
  obtain ⟨C₂, hC₂⟩ := S.endChart_decay 2 2 0
  obtain ⟨C₄, hC₄⟩ := S.endChart_decay 4 4 0
  let C_pos : ℝ := max (|C₂| + |C₄|) 1
  have hCpos : 0 < C_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R_g : ℝ := max (S.R_end + 1) (max (Real.sqrt (2 * C_pos) + 1) 1)
  have hRg_end : S.R_end < R_g := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRg_one : 1 ≤ R_g := le_trans (le_max_right _ _) (le_max_right _ _)
  have hRg_sq : 2 * C_pos ≤ R_g ^ 2 := by
    have h1 : Real.sqrt (2 * C_pos) ≤ R_g := by
      have hle : Real.sqrt (2 * C_pos) + 1 ≤ R_g :=
        le_trans (le_max_left (Real.sqrt (2 * C_pos) + 1) 1) (le_max_right (S.R_end + 1) _)
      linarith
    have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at h2
  refine ⟨R_g, hRg_end, fun x hx0 hxr => ?_⟩
  have hr_gt : S.R_end < spatialRadius x := lt_of_lt_of_le hRg_end hxr
  obtain ⟨θ₁, hθ₁⟩ := exists_rotPlane_eq_pos (x 1, x 2)
  obtain ⟨θ₂, hθ₂⟩ := exists_rotPlane_eq_pos (x 3, x 4)
  set r₁ : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
  set r₂ : ℝ := Real.sqrt (x 3 ^ 2 + x 4 ^ 2)
  let x' : Coord5 := ![0, r₁, 0, r₂, 0]
  have hrot_eq : axialRot5 θ₁ θ₂ x = x' := by
    ext i; fin_cases i
    · simpa [axialRot5, x'] using hx0
    · exact congrArg Prod.fst hθ₁
    · exact congrArg Prod.snd hθ₁
    · exact congrArg Prod.fst hθ₂
    · exact congrArg Prod.snd hθ₂
  have hrad_eq : spatialRadius x' = spatialRadius x := by
    rw [← hrot_eq, spatialRadius_axialRot5]
  have hr12_sq : r₁ ^ 2 + r₂ ^ 2 = spatialRadius x ^ 2 := by
    have h1 : r₁ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : r₂ ^ 2 = x 3 ^ 2 + x 4 ^ 2 := Real.sq_sqrt (by positivity)
    have h3 : spatialRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 :=
      Real.sq_sqrt (by positivity)
    linarith
  have hr12_sqrt : S.R_end < Real.sqrt (r₁ ^ 2 + r₂ ^ 2) := by
    rwa [hr12_sq, Real.sqrt_sq (lt_trans S.R_end_pos hr_gt).le]
  have hx'_dom : x' ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius x'; rwa [hrad_eq]
  have hax_eq : S.endChart x' = S.axialFlow θ₁ θ₂ (S.endChart x) := by
    rw [← hrot_eq, S.endChart_axial θ₁ θ₂ x hr_gt]
  have hisom1 : S.g.form (S.endChart x') (S.Φ₁ (S.endChart x')) (S.Φ₁ (S.endChart x')) =
      S.g.form (S.endChart x) (S.Φ₁ (S.endChart x)) (S.Φ₁ (S.endChart x)) := by
    have h := congrFun (congrFun (killingGram_station_axial S 0 θ₁ θ₂ (S.endChart x)) 1) 1
    rw [S.station_zero, ← hax_eq] at h
    simpa [SmoothVacuumBlackHoleExterior.killingGram] using h
  have hisom2 : S.g.form (S.endChart x') (S.Φ₂ (S.endChart x')) (S.Φ₂ (S.endChart x')) =
      S.g.form (S.endChart x) (S.Φ₂ (S.endChart x)) (S.Φ₂ (S.endChart x)) := by
    have h := congrFun (congrFun (killingGram_station_axial S 0 θ₁ θ₂ (S.endChart x)) 2) 2
    rw [S.station_zero, ← hax_eq] at h
    simpa [SmoothVacuumBlackHoleExterior.killingGram] using h
  rw [← hisom1, ← hisom2, endChart_Φ₁_eq S hr12_sqrt, endChart_Φ₂_eq S hr12_sqrt]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  set g22 := S.g.form (S.endChart x')
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 2 1))
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 2 1))
  set g44 := S.g.form (S.endChart x')
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 4 1))
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x' (Pi.single 4 1))
  have hd2 := hC₂ x' hx'_dom
  have hd4 := hC₄ x' hx'_dom
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, show minkowski5 2 2 = 1 by simp [minkowski5],
    Nat.cast_zero, sub_zero, hrad_eq] at hd2
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, show minkowski5 4 4 = 1 by simp [minkowski5],
    Nat.cast_zero, sub_zero, hrad_eq] at hd4
  have hr_pos : 0 < spatialRadius x := lt_trans S.R_end_pos hr_gt
  have hrpow_ge : spatialRadius x ^ 2 ≤ spatialRadius x ^ S.α_decay := by
    have hr1 : 1 ≤ spatialRadius x := le_trans hRg_one hxr
    have h2 : spatialRadius x ^ (2 : ℝ) = spatialRadius x ^ (2 : ℕ) := Real.rpow_natCast _ 2
    rw [← h2]
    exact Real.rpow_le_rpow_of_exponent_le hr1 S.α_decay_ge
  have h12_half : |g22 - 1| ≤ 1 / 2 := by
    have hd2' : |g22 - 1| ≤ |C₂| / spatialRadius x ^ S.α_decay := by
      refine hd2.trans ?_
      rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    have hc : |C₂| / spatialRadius x ^ S.α_decay ≤ C_pos / R_g ^ 2 := by
      have hnum : |C₂| ≤ C_pos := le_trans (le_add_of_nonneg_right (abs_nonneg C₄)) (le_max_left _ _)
      have hden : R_g ^ 2 ≤ spatialRadius x ^ S.α_decay :=
        le_trans (by nlinarith [hRg_one]) hrpow_ge
      exact div_le_div₀ hCpos.le hnum (by positivity) hden
    have hhalf : C_pos / R_g ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact hd2'.trans (hc.trans hhalf)
  have h34_half : |g44 - 1| ≤ 1 / 2 := by
    have hd4' : |g44 - 1| ≤ |C₄| / spatialRadius x ^ S.α_decay := by
      refine hd4.trans ?_
      rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    have hc : |C₄| / spatialRadius x ^ S.α_decay ≤ C_pos / R_g ^ 2 := by
      have hnum : |C₄| ≤ C_pos := le_trans (le_add_of_nonneg_left (abs_nonneg C₂)) (le_max_left _ _)
      have hden : R_g ^ 2 ≤ spatialRadius x ^ S.α_decay :=
        le_trans (by nlinarith [hRg_one]) hrpow_ge
      exact div_le_div₀ hCpos.le hnum (by positivity) hden
    have hhalf : C_pos / R_g ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact hd4'.trans (hc.trans hhalf)
  have hg22_ge : 1 / 2 ≤ g22 := by linarith [(abs_le.mp h12_half).1]
  have hg44_ge : 1 / 2 ≤ g44 := by linarith [(abs_le.mp h34_half).1]
  have hterm1 : r₁ ^ 2 / 2 ≤ r₁ * (r₁ * g22) := by nlinarith [sq_nonneg r₁]
  have hterm2 : r₂ ^ 2 / 2 ≤ r₂ * (r₂ * g44) := by nlinarith [sq_nonneg r₂]
  linarith

/-- Vanishing of `windBReg S Γ` at the center `b_E = projSliceReg S (E.slicePt (0, 0))` of any
`EndStripData S M_thr` whose threshold `M_thr` strictly exceeds `(gramOnB S b) 1 1` on `range Γ`. -/
private theorem windBReg_eq_zero_at_endStrip {S : SmoothVacuumBlackHoleExterior}
    {Γ : unitInterval → BReg S} (hΓ_cont : Continuous Γ) (hΓ_loop : Γ 1 = Γ 0)
    {M_thr : ℝ} (hM_thr : ∀ s : unitInterval, gramOnB S (Γ s) 1 1 ≤ M_thr)
    (E : EndStripData S M_thr) :
    windBReg S Γ (projSliceReg S (E.slicePt (0, 0))) = 0 := by
  let q_E : S.SliceInt := E.slicePt (0, 0)
  have hqE_reg : q_E ∈ sliceIntReg S := E.slicePt_reg (0, 0) (by norm_num) (by norm_num)
  let b_E : BReg S := projSliceReg S q_E
  have hbE_val : b_E.1 = E.mapInt (0, 0) := by
    dsimp [b_E, projSliceReg, EndStripData.mapInt]
    rw [projReg_eq_of_mem hqE_reg, sliceProj_sliceMarking]
  -- Every point `Γ s` lies outside `E.mapAll '' {u | -1 ≤ u.1 ∧ |u.2| ≤ 1}`!
  have hΓ_out : ∀ s : unitInterval,
      inclRegToAll S (Γ s) ∉ E.mapAll '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1} := by
    rintro s ⟨u, ⟨hu1, hu2⟩, heq⟩
    have hval : (Γ s).1 = qInt S (E.slicePt u) :=
      (inclIntToAll_isOpenEmbedding S).injective heq.symm
    have hqu_reg : E.slicePt u ∈ sliceIntReg S :=
      E.slicePt_reg u (by linarith) (by linarith)
    have hΓs_eq : Γ s = projReg S (S.sliceMarking.map (E.slicePt u)) := by
      apply Subtype.ext
      rw [hval, projReg_eq_of_mem hqu_reg, sliceProj_sliceMarking]
    have hg11_eq : gramOnB S (Γ s) 1 1 =
        S.g.form (S.sliceMarking.map (E.slicePt u))
          (S.Φ₁ (S.sliceMarking.map (E.slicePt u)))
          (S.Φ₁ (S.sliceMarking.map (E.slicePt u))) := by
      rw [hΓs_eq, gramOnB_eq S hqu_reg]; rfl
    have hlow := E.gΦ₁_lower u (by linarith) (by linarith)
    rw [← hg11_eq] at hlow
    have hup := hM_thr s
    have hR2 : 0 < E.R - 2 := by linarith [E.R_gt, S.R_end_pos]
    have hsq_le : (E.R - 2) ^ 2 ≤ (E.R + u.1) ^ 2 := by nlinarith
    linarith [E.R_thr]
  have hbE_avoid : b_E ∉ Set.range Γ := by
    rintro ⟨s, hs⟩
    apply hΓ_out s
    refine ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hs]; dsimp [inclRegToAll, EndStripData.mapAll]; rw [hbE_val]
  -- Construct local chart `ψ_raw : OpenPartialHomeomorph (BReg S) Plane` from `E.openChart` on `(-3/2, 3/2)²`
  obtain ⟨C₁⟩ := regularSliceChart_exists S hqE_reg
  have hm1 : C₁.m = 1 := regularSliceChart_m_eq_one C₁
  have hbE_C1 : b_E ∈ C₁.posChart.source := by
    rw [C₁.posChart_source]; change b_E.1 ∈ C₁.quotTube
    rw [hbE_val]; exact C₁.center_mem_quotTube
  obtain ⟨hE_cd, L_E, hLE_fd⟩ := E.transition_smooth C₁ hm1
  let B_box : Set Plane := {u : Plane | u.1 ^ 2 + u.2 ^ 2 < 1}
  have hBbox_o : IsOpen B_box :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hBbox_sub_t : B_box ⊆ E.openChart.target := by
    rw [E.openChart_target]
    intro u hu
    have h1 : |u.1| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [sq_nonneg u.2, show u.1 ^ 2 + u.2 ^ 2 < 1 from hu]
    have h2 : |u.2| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [sq_nonneg u.1, show u.1 ^ 2 + u.2 ^ 2 < 1 from hu]
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith⟩
  have hBbox_reg : ∀ u ∈ B_box, E.openChart.symm u ∈ BRegSet S := by
    intro u hu
    have ht := hBbox_sub_t hu
    rw [E.openChart_target] at ht
    rw [E.openChart_symm u ht.1 ht.2]
    exact ⟨E.slicePt u, E.slicePt_reg u ht.1.le ht.2.le, rfl⟩
  let S_src : Set (BReg S) := {b : BReg S | b.1 ∈ E.openChart.source ∧ E.openChart b.1 ∈ B_box}
  have hSsrc_o : IsOpen S_src := by
    have h1 : IsOpen (E.openChart.source ∩ E.openChart ⁻¹' B_box) :=
      E.openChart.continuousOn_toFun.isOpen_inter_preimage E.openChart.open_source hBbox_o
    exact h1.preimage continuous_subtype_val
  let ψ_raw : OpenPartialHomeomorph (BReg S) Plane :=
    { toFun := fun b => E.openChart b.1
      invFun := fun u =>
        if hu : u ∈ B_box then ⟨E.openChart.symm u, hBbox_reg u hu⟩ else b_E
      source := S_src
      target := B_box
      map_source' := fun _ hb => hb.2
      map_target' := fun u hu => by
        simp only [hu, ↓reduceDIte, S_src]
        exact ⟨E.openChart.map_target (hBbox_sub_t hu), by
          rw [E.openChart.right_inv (hBbox_sub_t hu)]; exact hu⟩
      left_inv' := fun b hb => by
        simp only [hb.2, ↓reduceDIte]
        exact Subtype.ext (E.openChart.left_inv hb.1)
      right_inv' := fun u hu => by
        simp only [hu, ↓reduceDIte]
        exact E.openChart.right_inv (hBbox_sub_t hu)
      open_source := hSsrc_o
      open_target := hBbox_o
      continuousOn_toFun := E.openChart.continuousOn_toFun.comp continuous_subtype_val.continuousOn
        (fun _ hb => hb.1)
      continuousOn_invFun := by
        intro u hu
        rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
        refine (E.openChart.continuousOn_invFun.continuousAt
          (E.openChart.open_target.mem_nhds (hBbox_sub_t hu))).continuousWithinAt.congr ?_ ?_
        · intro z hz; simp only [Function.comp_apply, hz, ↓reduceDIte]; rfl
        · simp only [Function.comp_apply, hu, ↓reduceDIte]; rfl }
  have h0_Bbox : ((0 : ℝ), (0 : ℝ)) ∈ B_box := by simp [B_box]
  have hbE_ψraw : b_E ∈ ψ_raw.source := by
    have hsymm0 : E.openChart.symm (0, 0) = b_E.1 := by
      rw [hbE_val]; exact E.openChart_symm (0, 0) (by norm_num) (by norm_num)
    have hsrc0 : b_E.1 ∈ E.openChart.source := by
      rw [← hsymm0]; exact E.openChart.map_target (hBbox_sub_t h0_Bbox)
    have hval0 : E.openChart b_E.1 = (0, 0) := by
      rw [← hsymm0]; exact E.openChart.right_inv (hBbox_sub_t h0_Bbox)
    exact ⟨hsrc0, hval0.symm ▸ h0_Bbox⟩
  have hψraw_0 : ψ_raw b_E = (0, 0) := by
    change E.openChart b_E.1 = (0, 0)
    have hsymm0 : E.openChart.symm (0, 0) = b_E.1 := by
      rw [hbE_val]; exact E.openChart_symm (0, 0) (by norm_num) (by norm_num)
    rw [← hsymm0]; exact E.openChart.right_inv (hBbox_sub_t h0_Bbox)
  -- Derivative of `C₁.posChart ∘ ψ_raw.symm` at `(0, 0)`!
  have hinv_fd : HasFDerivAt ((C₁.freeChart hm1) ∘ E.openChart.symm)
      (L_E.symm : Plane →L[ℝ] Plane) (0, 0) := by
    have hcont_inv : ContinuousAt ((C₁.freeChart hm1) ∘ E.openChart.symm) (0, 0) := by
      have hs0 : b_E.1 ∈ (C₁.freeChart hm1).source := by rw [hbE_val]; exact C₁.center_mem_quotTube
      have hsymm0 : E.openChart.symm (0, 0) = b_E.1 := by
        rw [hbE_val]; exact E.openChart_symm (0, 0) (by norm_num) (by norm_num)
      have hc1 : ContinuousAt (C₁.freeChart hm1) (E.openChart.symm (0, 0)) := by
        rw [hsymm0]
        exact (C₁.freeChart hm1).continuousOn.continuousAt
          ((C₁.freeChart hm1).open_source.mem_nhds hs0)
      exact hc1.comp (E.openChart.continuousOn_invFun.continuousAt
        (E.openChart.open_target.mem_nhds (hBbox_sub_t h0_Bbox)))
    have hpt0 : ((C₁.freeChart hm1) ∘ E.openChart.symm) (0, 0) = (0, 0) := by
      change (C₁.freeChart hm1) (E.openChart.symm (0, 0)) = (0, 0)
      rw [E.openChart_symm (0, 0) (by norm_num) (by norm_num)]
      exact C₁.freeChart_center hm1
    have hLE_fd' : HasFDerivAt (E.openChart ∘ (C₁.freeChart hm1).symm)
        (L_E : Plane →L[ℝ] Plane) (((C₁.freeChart hm1) ∘ E.openChart.symm) (0, 0)) := by
      rwa [hpt0]
    refine HasFDerivAt.of_local_left_inverse hcont_inv hLE_fd' ?_
    have ho : IsOpen (E.openChart.target ∩ E.openChart.symm ⁻¹' (C₁.freeChart hm1).source) :=
      E.openChart.continuousOn_invFun.isOpen_inter_preimage
        E.openChart.open_target (C₁.freeChart hm1).open_source
    have h0_in : ((0 : ℝ), (0 : ℝ)) ∈ E.openChart.target ∩ E.openChart.symm ⁻¹' (C₁.freeChart hm1).source := by
      refine ⟨hBbox_sub_t h0_Bbox, ?_⟩
      change E.openChart.symm (0, 0) ∈ (C₁.freeChart hm1).source
      rw [E.openChart_symm (0, 0) (by norm_num) (by norm_num)]
      exact C₁.center_mem_quotTube
    filter_upwards [ho.mem_nhds h0_in] with u ⟨hu_t, hu_s⟩
    change E.openChart ((C₁.freeChart hm1).symm ((C₁.freeChart hm1) (E.openChart.symm u))) = u
    rw [(C₁.freeChart hm1).left_inv hu_s, E.openChart.right_inv hu_t]
  let L_flip : Plane ≃L[ℝ] Plane :=
    if C₁.orientFlip then conjPlaneEquiv else ContinuousLinearEquiv.refl ℝ Plane
  have hLflip_coe : (L_flip : Plane →L[ℝ] Plane) = C₁.posFlip := by
    dsimp [L_flip, RegularSliceChart.posFlip]
    split_ifs <;> rfl
  let L_raw : Plane ≃L[ℝ] Plane := L_E.symm.trans L_flip
  have hraw_fd : HasFDerivAt (C₁.posChart ∘ ψ_raw.symm) (L_raw : Plane →L[ℝ] Plane) (0, 0) := by
    have hev : (C₁.posFlip ∘ ((C₁.freeChart hm1) ∘ E.openChart.symm)) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))]
        (C₁.posChart ∘ ψ_raw.symm) := by
      filter_upwards [hBbox_o.mem_nhds h0_Bbox] with u hu
      change C₁.posFlip ((C₁.freeChart hm1) (E.openChart.symm u)) =
        C₁.posChart (if h : u ∈ B_box then ⟨E.openChart.symm u, hBbox_reg u h⟩ else b_E)
      simp only [hu, ↓reduceDIte, C₁.posChart_apply]
      rfl
    have hcomp : HasFDerivAt (C₁.posFlip ∘ ((C₁.freeChart hm1) ∘ E.openChart.symm))
        (C₁.posFlip.comp (L_E.symm : Plane →L[ℝ] Plane)) (0, 0) :=
      C₁.posFlip.hasFDerivAt.comp (0, 0) hinv_fd
    have hcoe : (L_raw : Plane →L[ℝ] Plane) = C₁.posFlip.comp (L_E.symm : Plane →L[ℝ] Plane) := by
      apply ContinuousLinearMap.ext; intro v
      change L_flip (L_E.symm v) = C₁.posFlip (L_E.symm v)
      rw [← hLflip_coe]; rfl
    rw [hcoe]
    exact hcomp.congr_of_eventuallyEq hev.symm
  let Ψ_raw : BReg S → ℂ := fun b => E.stripMonopoleOnBAll (inclRegToAll S b)
  have hΨraw_cont : ContinuousOn Ψ_raw ({b_E}ᶜ) := by
    refine E.stripMonopoleOnBAll_continuousOn.comp (inclRegToAll_isOpenEmbedding S).continuous.continuousOn
      fun b hb h => hb ?_
    have h1 : inclRegToAll S b_E = E.mapAll (0, 0) := by
      dsimp [inclRegToAll, EndStripData.mapAll]; rw [hbE_val]
    rw [← h1] at h
    exact inclRegToAll_injective S h
  have hΨraw_norm : ∀ b ≠ b_E, ‖Ψ_raw b‖ = 1 := fun b _ =>
    E.stripMonopoleOnBAll_norm (inclRegToAll S b)
  have hΨraw_near : ∀ z : Plane, z ≠ (0, 0) → ‖planeToC z‖ ≤ 1 / 4 →
      Ψ_raw (ψ_raw.symm z) = (-1 : ℂ) * (planeToC z / (‖planeToC z‖ : ℂ)) := by
    intro z hz_ne hz_le
    have hz_B : z ∈ B_box := by
      change z.1 ^ 2 + z.2 ^ 2 < 1
      rw [← planeToC_norm_sq]; nlinarith [norm_nonneg (planeToC z)]
    have ht := hBbox_sub_t hz_B
    rw [E.openChart_target] at ht
    have hsymm_eq : inclRegToAll S (ψ_raw.symm z) = E.mapAll z := by
      change inclIntToAll S (if h : z ∈ B_box then ⟨E.openChart.symm z, hBbox_reg z h⟩ else b_E).1 =
        E.mapAll z
      simp only [hz_B, ↓reduceDIte]
      dsimp only [EndStripData.mapAll, EndStripData.mapInt]
      rw [E.openChart_symm z ht.1 ht.2]
    dsimp only [Ψ_raw]
    rw [hsymm_eq, E.stripMonopoleOnBAll_on_strip ht.1 ht.2,
        stripMonopoleMap_near_zero hz_ne hz_le]
    ring
  have hΨraw_on_Γ : Ψ_raw ∘ Γ = fun _ => (1 : ℂ) := by
    funext s
    exact E.stripMonopoleOnBAll_outside (hΓ_out s)
  -- Split on sign of `detPlane L_raw`!
  have hdet_ne : detPlane (L_raw : Plane →L[ℝ] Plane) ≠ 0 := detPlane_ne_zero_of_equiv L_raw
  rcases lt_or_gt_of_ne hdet_ne with hdet_neg | hdet_pos
  · -- Flip `ψ_raw` by `conjDiskHomeo 1` and conjugate `Ψ_raw`!
    let ψ_pos : OpenPartialHomeomorph (BReg S) Plane := ψ_raw.trans (conjDiskHomeo 1)
    have hconj_t : (conjDiskHomeo 1).source = B_box := by ext u; simp [conjDiskHomeo, B_box]
    have hbE_ψ : b_E ∈ ψ_pos.source := ⟨hbE_ψraw, by
      change ψ_raw b_E ∈ (conjDiskHomeo 1).source
      rw [hconj_t, hψraw_0]; exact h0_Bbox⟩
    have hψ0 : ψ_pos b_E = (0, 0) := by change conjPlane (ψ_raw b_E) = (0, 0); rw [hψraw_0]; simp
    let L_pos : Plane ≃L[ℝ] Plane := conjPlaneEquiv.trans L_raw
    have hLpos_fd : HasFDerivAt (C₁.posChart ∘ ψ_pos.symm) (L_pos : Plane →L[ℝ] Plane) (0, 0) := by
      have h1 : (C₁.posChart ∘ ψ_pos.symm) = (C₁.posChart ∘ ψ_raw.symm) ∘ conjPlane := rfl
      have h2 : (L_pos : Plane →L[ℝ] Plane) = (L_raw : Plane →L[ℝ] Plane).comp conjPlane := rfl
      rw [h1, h2]
      have hraw_fd' : HasFDerivAt (C₁.posChart ∘ ψ_raw.symm) (L_raw : Plane →L[ℝ] Plane)
          (conjPlane (0, 0)) := by
        rwa [conjPlane_zero_pair]
      exact hraw_fd'.comp (0, 0) conjPlane.hasFDerivAt
    have hLpos_det : 0 < detPlane (L_pos : Plane →L[ℝ] Plane) := by
      have h2 : (L_pos : Plane →L[ℝ] Plane) = (L_raw : Plane →L[ℝ] Plane).comp conjPlane := rfl
      rw [h2, detPlane_comp, detPlane_conjPlane]
      linarith
    let Ψ_pos : BReg S → ℂ := fun b => star (Ψ_raw b)
    have hΨpos_near : ∀ z : Plane, z ≠ (0, 0) → ‖planeToC z‖ ≤ 1 / 4 →
        Ψ_pos (ψ_pos.symm z) = (-1 : ℂ) * (planeToC z / (‖planeToC z‖ : ℂ)) := by
      intro z hz_ne hz_le
      have hcz_ne : conjPlane z ≠ (0, 0) := fun h0 => hz_ne (by
        have : conjPlane (conjPlane z) = z := by ext <;> simp [conjPlane]
        rw [← this, h0]; simp)
      have hcz_le : ‖planeToC (conjPlane z)‖ ≤ 1 / 4 := by
        rw [planeToC_conjPlane, norm_star]; exact hz_le
      change star (Ψ_raw (ψ_raw.symm (conjPlane z))) = _
      rw [hΨraw_near (conjPlane z) hcz_ne hcz_le, planeToC_conjPlane, norm_star,
          star_mul, star_neg, star_one, star_div₀, star_star, Complex.star_def,
          Complex.conj_ofReal]
      ring
    rw [windBReg_eq_of_local_posMonopole (Ψ := Ψ_pos) C₁ hbE_C1 ψ_pos hbE_ψ hψ0 L_pos
        hLpos_fd hLpos_det
        (continuous_star.comp_continuousOn hΨraw_cont)
        (fun b hb => by change ‖star (Ψ_raw b)‖ = 1; rw [norm_star]; exact hΨraw_norm b hb)
        (by norm_num) continuousAt_const (by simp) hΨpos_near hΓ_cont hΓ_loop hbE_avoid]
    have h1 : Ψ_pos ∘ Γ = fun _ => (1 : ℂ) := by
      funext s
      have hs1 : (Ψ_raw ∘ Γ) s = 1 := congrFun hΨraw_on_Γ s
      change star ((Ψ_raw ∘ Γ) s) = 1
      rw [hs1, star_one]
    rw [h1, s1LoopWind_const_one]
  · rw [windBReg_eq_of_local_posMonopole C₁ hbE_C1 ψ_raw hbE_ψraw hψraw_0 L_raw hraw_fd hdet_pos
        hΨraw_cont hΨraw_norm (by norm_num) continuousAt_const (by simp) hΨraw_near
        hΓ_cont hΓ_loop hbE_avoid,
        hΨraw_on_Γ, s1LoopWind_const_one]

/-- **Compactness of the Winding Support `K_wind(Γ)` in `BReg S`:**
for every continuous closed loop `Γ : [0, 1] → BReg S`,
`Set.range Γ ∪ {b : BReg S | windBReg S Γ b ≠ 0}` is a **compact** subset of `BReg S` (and in
particular `windBReg S Γ = 0` on `endQuadBRegR S R_*` for sufficiently large `R_*`). -/
theorem isCompact_windingSupport (S : SmoothVacuumBlackHoleExterior)
    {Γ : unitInterval → BReg S} (hΓ_cont : Continuous Γ) (hΓ_loop : Γ 1 = Γ 0) :
    IsCompact (Set.range Γ ∪ {b : BReg S | windBReg S Γ b ≠ 0}) := by
  classical
  -- Step 1: Bound `g11` and `g11 + g22` on compact `Set.range Γ`, and construct `EndStripData` + `R_big`!
  have hΓ_comp : IsCompact (Set.range Γ) := isCompact_range hΓ_cont
  have hΓ_ne : (Set.range Γ).Nonempty := ⟨Γ 0, 0, rfl⟩
  have hg11_cont : Continuous (fun b : BReg S => gramOnB S b 1 1) := continuous_gramOnB_entry S 1 1
  have hgsum_cont : Continuous (fun b : BReg S => gramOnB S b 1 1 + gramOnB S b 2 2) :=
    hg11_cont.add (continuous_gramOnB_entry S 2 2)
  obtain ⟨b_m1, _, hb_m1⟩ := hΓ_comp.exists_isMaxOn hΓ_ne hg11_cont.continuousOn
  obtain ⟨b_ms, _, hb_ms⟩ := hΓ_comp.exists_isMaxOn hΓ_ne hgsum_cont.continuousOn
  let M_thr : ℝ := max (gramOnB S b_m1 1 1) 0 + 1
  let M_sum : ℝ := max (gramOnB S b_ms 1 1 + gramOnB S b_ms 2 2) 0 + 1
  have hM_thr_bound : ∀ s : unitInterval, gramOnB S (Γ s) 1 1 ≤ M_thr := fun s => by
    have : gramOnB S (Γ s) 1 1 ≤ gramOnB S b_m1 1 1 := hb_m1 ⟨s, rfl⟩
    linarith [le_max_left (gramOnB S b_m1 1 1) 0]
  have hM_sum_bound : ∀ s : unitInterval, gramOnB S (Γ s) 1 1 + gramOnB S (Γ s) 2 2 < M_sum := fun s => by
    have : gramOnB S (Γ s) 1 1 + gramOnB S (Γ s) 2 2 ≤
        gramOnB S b_ms 1 1 + gramOnB S b_ms 2 2 := hb_ms ⟨s, rfl⟩
    linarith [le_max_left (gramOnB S b_ms 1 1 + gramOnB S b_ms 2 2) 0]
  obtain ⟨E⟩ := exists_endStripData S M_thr
  obtain ⟨R_g, hRg_end, hRg_low⟩ := endChart_gΦ_sum_lower_local S
  let R_big : ℝ := max (max R_g (E.R + 1)) (Real.sqrt (2 * M_sum) + 1)
  have hRbig_end : S.R_end < R_big :=
    lt_of_lt_of_le hRg_end (le_trans (le_max_left _ _) (le_max_left _ _))
  have hRbig_Rg : R_g ≤ R_big := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRbig_ER : E.R + 1 ≤ R_big := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRbig_sq : 2 * M_sum < R_big ^ 2 := by
    have h1 : Real.sqrt (2 * M_sum) < R_big := by
      have := le_max_right (max R_g (E.R + 1)) (Real.sqrt (2 * M_sum) + 1); linarith
    have h2 := mul_self_lt_mul_self (Real.sqrt_nonneg _) h1
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at h2
  -- Local constancy helper: on any connected subset `X ⊆ (Set.range Γ)ᶜ`, `windBReg S Γ` is constant!
  have hwind_const_on_conn : ∀ {X : Set (BReg S)}, IsConnected X → X ⊆ (Set.range Γ)ᶜ →
      ∀ {a b : BReg S}, a ∈ X → b ∈ X → windBReg S Γ a = windBReg S Γ b := by
    intro X hX_conn hX_sub a b ha hb
    let Z_a : Set (BReg S) := {x ∈ X | windBReg S Γ x = windBReg S Γ a}
    -- Both `Z_a` and `X \ Z_a` are relatively open in `X`!
    obtain ⟨U_open, V_open, hUo, hVo, hZ_eq, hZc_eq⟩ :
        ∃ U V : Set (BReg S), IsOpen U ∧ IsOpen V ∧ X ∩ U = Z_a ∧ X ∩ V = X \ Z_a := by
      choose U_pt hU_pt_o hxU_pt hU_pt_sub hU_pt_eq using
        fun (x : {x : BReg S // x ∉ Set.range Γ}) => windBReg_locallyConstant S hΓ_cont hΓ_loop x.2
      let U : Set (BReg S) := ⋃ (x : {x : BReg S // x ∉ Set.range Γ})
        (_ : windBReg S Γ x.1 = windBReg S Γ a), U_pt x
      let V : Set (BReg S) := ⋃ (x : {x : BReg S // x ∉ Set.range Γ})
        (_ : windBReg S Γ x.1 ≠ windBReg S Γ a), U_pt x
      refine ⟨U, V, isOpen_biUnion fun x _ => hU_pt_o x, isOpen_biUnion fun x _ => hU_pt_o x, ?_, ?_⟩
      · ext y; constructor
        · rintro ⟨hyX, hyU⟩
          rcases Set.mem_iUnion₂.mp hyU with ⟨x, hxa, hyUx⟩
          exact ⟨hyX, (hU_pt_eq x y hyUx).trans hxa⟩
        · rintro ⟨hyX, hya⟩
          exact ⟨hyX, Set.mem_iUnion₂.mpr ⟨⟨y, hX_sub hyX⟩, hya, hxU_pt _⟩⟩
      · ext y; constructor
        · rintro ⟨hyX, hyV⟩
          rcases Set.mem_iUnion₂.mp hyV with ⟨x, hxna, hyUx⟩
          exact ⟨hyX, fun hya => hxna ((hU_pt_eq x y hyUx).symm.trans hya.2)⟩
        · rintro ⟨hyX, hynot⟩
          have hne : windBReg S Γ y ≠ windBReg S Γ a := fun h => hynot ⟨hyX, h⟩
          exact ⟨hyX, Set.mem_iUnion₂.mpr ⟨⟨y, hX_sub hyX⟩, hne, hxU_pt _⟩⟩
    by_contra hne
    have hbV : b ∈ X ∩ V_open := by
      rw [hZc_eq]; exact ⟨hb, fun h => hne h.2.symm⟩
    have haU : a ∈ X ∩ U_open := by
      rw [hZ_eq]; exact ⟨ha, rfl⟩
    have hcov : X ⊆ U_open ∪ V_open := fun y hy => by
      by_cases hyZ : y ∈ Z_a
      · have hyU : y ∈ X ∩ U_open := by rwa [hZ_eq]
        exact Or.inl hyU.2
      · have hyV : y ∈ X ∩ V_open := by rw [hZc_eq]; exact ⟨hy, hyZ⟩
        exact Or.inr hyV.2
    obtain ⟨z, hzX, hzU, hzV⟩ := hX_conn.2 U_open V_open hUo hVo hcov ⟨a, haU⟩ ⟨b, hbV⟩
    have hz1 : z ∈ Z_a := by rw [← hZ_eq]; exact ⟨hzX, hzU⟩
    have hz2 : z ∈ X \ Z_a := by rw [← hZc_eq]; exact ⟨hzX, hzV⟩
    exact hz2.2 hz1
  -- Step 2: `windBReg S Γ = 0` on ALL regular orbits in `S.slice ∩ endRegionOf S.endChart R_big`!
  have hwind_zero_end : ∀ p ∈ S.slice ∩ regularExterior S,
      p ∈ endRegionOf S.endChart R_big → windBReg S Γ (projReg S p) = 0 := by
    -- First connect `b_E = projSliceReg S (E.slicePt (0, 0))` to `b_far := projSliceReg S (E.slicePt (R_big + 1 - E.R, 0))`!
    have h0_wind := windBReg_eq_zero_at_endStrip hΓ_cont hΓ_loop hM_thr_bound E
    let u_top : ℝ := R_big + 1 - E.R
    have hutop_pos : 0 < u_top := by linarith
    let ray : ℝ → BReg S := fun t => projSliceReg S (E.slicePt (t, 0))
    have hray_cont : ContinuousOn ray (Set.Icc 0 u_top) := by
      have h1 : ContinuousOn (fun t : ℝ => E.slicePt (t, 0)) (Set.Icc 0 u_top) :=
        E.slicePt_cont_closed.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨by linarith [ht.1], by norm_num⟩)
      exact (projSliceReg_smoothOn S).continuousOn.comp h1
        (fun t ht => E.slicePt_reg (t, 0) (by linarith [ht.1]) (by norm_num))
    have hray_avoid : ray '' Set.Icc 0 u_top ⊆ (Set.range Γ)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ ⟨s, hs⟩
      have hqt_reg : E.slicePt (t, 0) ∈ sliceIntReg S :=
        E.slicePt_reg (t, 0) (by linarith [ht.1]) (by norm_num)
      dsimp only [ray, projSliceReg] at hs
      have hΓs_eq : Γ s = projReg S (S.sliceMarking.map (E.slicePt (t, 0))) := hs
      have hg11_eq : gramOnB S (Γ s) 1 1 =
          S.g.form (S.sliceMarking.map (E.slicePt (t, 0)))
            (S.Φ₁ (S.sliceMarking.map (E.slicePt (t, 0))))
            (S.Φ₁ (S.sliceMarking.map (E.slicePt (t, 0)))) := by
        rw [hΓs_eq, gramOnB_eq S hqt_reg]; rfl
      have hlow := E.gΦ₁_lower (t, 0) (by linarith [ht.1]) (by norm_num)
      rw [← hg11_eq] at hlow
      have hup := hM_thr_bound s
      have hR2 : 0 < E.R - 2 := by linarith [E.R_gt, S.R_end_pos]
      have hsq_le : (E.R - 2) ^ 2 ≤ (E.R + t) ^ 2 := by nlinarith [ht.1]
      linarith [E.R_thr]
    have hray_conn : IsConnected (ray '' Set.Icc 0 u_top) :=
      (isConnected_Icc hutop_pos.le).image ray hray_cont
    have hwind_utop : windBReg S Γ (ray u_top) = 0 := by
      rw [← h0_wind]
      exact hwind_const_on_conn hray_conn hray_avoid ⟨u_top, ⟨hutop_pos.le, le_rfl⟩, rfl⟩
        ⟨0, ⟨le_rfl, hutop_pos.le⟩, rfl⟩
    -- Parameterize all regular orbits beyond `R_big` by connected Cartesian domain `{u : Plane | 0 < u.1 ∧ 0 < u.2 ∧ R_big ^ 2 < u.1 ^ 2 + u.2 ^ 2}`!
    let Q_dom : Set Plane := {u : Plane | 0 < u.1 ∧ 0 < u.2 ∧ R_big ^ 2 < u.1 ^ 2 + u.2 ^ 2}
    have hRbig_pos : 0 < R_big := lt_trans S.R_end_pos hRbig_end
    have hQ_conn : IsConnected Q_dom := by
      let u₀ : Plane := (R_big + 1, R_big + 1)
      have hu₀ : u₀ ∈ Q_dom := ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith, by dsimp [u₀]; nlinarith⟩
      have hQ_pc : IsPathConnected Q_dom := by
        refine ⟨u₀, hu₀, fun u ⟨hu1, hu2, hur⟩ => ?_⟩
        -- Scale `u` by `M := max 1 ((R_big + 1) / min u.1 u.2)` into `(R_big, ∞) × (R_big, ∞) ⊆ Q_dom`, then straight line to `u₀`!
        let m_u : ℝ := min u.1 u.2
        have hmu_pos : 0 < m_u := lt_min hu1 hu2
        let M : ℝ := max 1 ((R_big + 1) / m_u)
        have hM_ge1 : 1 ≤ M := le_max_left _ _
        have hMu1 : R_big < M * u.1 := by
          have h1 : (R_big + 1) / m_u ≤ M := le_max_right _ _
          have h2 : R_big + 1 ≤ M * m_u := (div_le_iff₀ hmu_pos).mp h1
          have h3 : m_u ≤ u.1 := min_le_left _ _
          nlinarith [lt_of_lt_of_le zero_lt_one hM_ge1]
        have hMu2 : R_big < M * u.2 := by
          have h1 : (R_big + 1) / m_u ≤ M := le_max_right _ _
          have h2 : R_big + 1 ≤ M * m_u := (div_le_iff₀ hmu_pos).mp h1
          have h3 : m_u ≤ u.2 := min_le_right _ _
          nlinarith [lt_of_lt_of_le zero_lt_one hM_ge1]
        have hj1 : JoinedIn Q_dom u (M • u) := by
          refine ⟨{
            toFun := fun t => ((1 - (t : ℝ)) + (t : ℝ) * M) • u
            continuous_toFun := ((continuous_const.sub continuous_subtype_val).add
              (continuous_subtype_val.mul continuous_const)).smul continuous_const
            source' := by simp
            target' := by simp }, fun t => ?_⟩
          set s := (1 - (t : ℝ)) + (t : ℝ) * M
          have hs_ge1 : 1 ≤ s := by dsimp [s]; nlinarith [t.2.1, t.2.2]
          have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
          refine ⟨mul_pos hs_pos hu1, mul_pos hs_pos hu2, ?_⟩
          change R_big ^ 2 < (s * u.1) ^ 2 + (s * u.2) ^ 2
          have : 1 ≤ s ^ 2 := by nlinarith
          calc R_big ^ 2 < u.1 ^ 2 + u.2 ^ 2 := hur
            _ ≤ s ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := le_mul_of_one_le_left (by positivity) this
            _ = (s * u.1) ^ 2 + (s * u.2) ^ 2 := by ring
        have hj2 : JoinedIn Q_dom u₀ (M • u) := by
          let B_hi : Set Plane := Set.Ioi R_big ×ˢ Set.Ioi R_big
          have hB_sub : B_hi ⊆ Q_dom := fun z ⟨hz1, hz2⟩ =>
            ⟨lt_trans hRbig_pos hz1, lt_trans hRbig_pos hz2, by
              have : R_big < z.1 := hz1
              nlinarith⟩
          have hu₀_B : u₀ ∈ B_hi := ⟨by change R_big < R_big + 1; linarith,
            by change R_big < R_big + 1; linarith⟩
          have hB_pc : IsPathConnected B_hi :=
            ((convex_Ioi R_big).prod (convex_Ioi R_big)).isPathConnected ⟨u₀, hu₀_B⟩
          exact (hB_pc.joinedIn u₀ hu₀_B (M • u) ⟨hMu1, hMu2⟩).mono hB_sub
        exact hj2.trans hj1.symm
      exact hQ_pc.isConnected
    let car5 : Plane → Coord5 := fun z => ![0, z.1, 0, z.2, 0]
    have hcar5_cont : Continuous car5 := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact continuous_const
      · exact continuous_fst
      · exact continuous_const
      · exact continuous_snd
      · exact continuous_const
    have hcar5_props : ∀ z ∈ Q_dom,
        0 < z.1 ∧ 0 < z.2 ∧
        R_big < spatialRadius (car5 z) ∧
        S.R_end < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ∧
        car5 z ∈ endDomain S.R_end := by
      intro z ⟨hz1, hz2, hzr⟩
      have hrad_sq : spatialRadius (car5 z) = Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := by
        change Real.sqrt (z.1 ^ 2 + 0 ^ 2 + z.2 ^ 2 + 0 ^ 2) = _
        simp
      have hrad_gt : R_big < spatialRadius (car5 z) := by
        rw [hrad_sq, Real.lt_sqrt hRbig_pos.le]; exact hzr
      have hsqrt_gt : S.R_end < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := by
        rw [← hrad_sq]; exact lt_trans hRbig_end hrad_gt
      exact ⟨hz1, hz2, hrad_gt, hsqrt_gt, lt_trans hRbig_end hrad_gt⟩
    let carB : Plane → BReg S := fun z => projReg S (S.endChart (car5 z))
    have hcarB_cont : ContinuousOn carB Q_dom := by
      have h1 : ContinuousOn (fun z => S.endChart (car5 z)) Q_dom :=
        S.endChart_smooth.continuousOn.comp hcar5_cont.continuousOn
          (fun z hz => (hcar5_props z hz).2.2.2.2)
      exact (projReg_smooth S).continuousOn.comp h1 fun z hz => by
        obtain ⟨h1p, h2p, _, hsq, _⟩ := hcar5_props z hz
        exact (endChart_quadrant_regular_and_free S h1p h2p hsq).2.1
    have hcarB_avoid : carB '' Q_dom ⊆ (Set.range Γ)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ ⟨s, hs⟩
      obtain ⟨h1p, h2p, hrad_gt, hsq, _⟩ := hcar5_props z hz
      have hreg_z := (endChart_quadrant_regular_and_free S h1p h2p hsq).2.1
      have hg_eq : gramOnB S (Γ s) = S.killingGram (S.endChart (car5 z)) := by
        rw [hs, gramOnB_eq S hreg_z]
      have hsum_eq : gramOnB S (Γ s) 1 1 + gramOnB S (Γ s) 2 2 =
          S.g.form (S.endChart (car5 z)) (S.Φ₁ (S.endChart (car5 z))) (S.Φ₁ (S.endChart (car5 z))) +
          S.g.form (S.endChart (car5 z)) (S.Φ₂ (S.endChart (car5 z))) (S.Φ₂ (S.endChart (car5 z))) := by
        rw [hg_eq]; rfl
      have hlow := hRg_low (car5 z) rfl (le_trans hRbig_Rg hrad_gt.le)
      rw [← hsum_eq] at hlow
      have hup := hM_sum_bound s
      nlinarith
    -- Check `ray u_top ∈ carB '' Q_dom`!
    have hutop_mem : ray u_top ∈ carB '' Q_dom := by
      refine ⟨(R_big + 1, E.R), ⟨by linarith, by linarith [E.R_gt, S.R_end_pos], by dsimp; nlinarith⟩, ?_⟩
      dsimp only [carB, car5, ray, projSliceReg]
      have hpt_eq : S.sliceMarking.map (E.slicePt (u_top, 0)) = S.endChart ![0, R_big + 1, 0, E.R, 0] := by
        rw [E.slicePt_eq (u_top, 0) (by linarith) (by norm_num)]
        congr 1; ext i; fin_cases i <;> simp [u_top]
      rw [hpt_eq]
    -- Now for any `p ∈ S.slice ∩ regularExterior S` with `p ∈ endRegionOf S.endChart R_big`, `projReg S p ∈ carB '' Q_dom`!
    intro p ⟨hp_sl, hp_reg⟩ hp_end
    rcases hp_end with ⟨x', hx'_gt, rfl⟩
    have hx'_gt_rad : R_big < spatialRadius x' := hx'_gt
    have hp_end0 : S.endChart x' ∈ S.slice ∩ endRegionOf S.endChart S.R_end :=
      ⟨hp_sl, x', lt_trans hRbig_end hx'_gt_rad, rfl⟩
    rw [S.slice_end_compat] at hp_end0
    rcases hp_end0 with ⟨x, ⟨hx_dom, hx0⟩, hx_eq_p⟩
    have hxx' : x = x' := by
      have h1 := S.endChart_left_inv x hx_dom
      rw [hx_eq_p, S.endChart_left_inv x' (lt_trans hRbig_end hx'_gt_rad)] at h1
      exact h1.symm
    subst hxx'
    obtain ⟨θ₁, hθ₁⟩ := exists_rotPlane_eq_pos (x 1, x 2)
    obtain ⟨θ₂, hθ₂⟩ := exists_rotPlane_eq_pos (x 3, x 4)
    set r₁ : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
    set r₂ : ℝ := Real.sqrt (x 3 ^ 2 + x 4 ^ 2)
    let x_pos : Coord5 := ![0, r₁, 0, r₂, 0]
    have hrot_eq : axialRot5 θ₁ θ₂ x = x_pos := by
      ext i; fin_cases i
      · simpa [axialRot5, x_pos] using hx0
      · exact congrArg Prod.fst hθ₁
      · exact congrArg Prod.snd hθ₁
      · exact congrArg Prod.fst hθ₂
      · exact congrArg Prod.snd hθ₂
    have hax_p : S.axialFlow θ₁ θ₂ (S.endChart x) = S.endChart x_pos := by
      rw [← S.endChart_axial θ₁ θ₂ x hx_dom, hrot_eq]
    have hreg_pos : S.endChart x_pos ∈ regularExterior S := by
      rw [← hax_p]; exact axialFlow_mem_regularExterior S θ₁ θ₂ hp_reg
    have hproj_pos : projReg S (S.endChart x) = projReg S (S.endChart x_pos) := by
      rw [← hax_p, projReg_axial S θ₁ θ₂ hp_reg]
    have hr12_sq : r₁ ^ 2 + r₂ ^ 2 = spatialRadius x ^ 2 := by
      have h1 : r₁ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)
      have h2 : r₂ ^ 2 = x 3 ^ 2 + x 4 ^ 2 := Real.sq_sqrt (by positivity)
      have h3 : spatialRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 :=
        Real.sq_sqrt (by positivity)
      linarith
    have hr12_sqrt : S.R_end < Real.sqrt (r₁ ^ 2 + r₂ ^ 2) := by
      rw [hr12_sq, Real.sqrt_sq (lt_trans S.R_end_pos hx_dom).le]; exact hx_dom
    have hr₁_pos : 0 < r₁ := by
      refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => ?_
      have hΦ1_0 : S.Φ₁ (S.endChart x_pos) = 0 := by
        rw [endChart_Φ₁_eq S hr12_sqrt, ← h0, zero_smul]
      have hc := hreg_pos.2 ![1, 0] (by simp [hΦ1_0])
      have h1 := congrFun hc 0; norm_num at h1
    have hr₂_pos : 0 < r₂ := by
      refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => ?_
      have hΦ2_0 : S.Φ₂ (S.endChart x_pos) = 0 := by
        rw [endChart_Φ₂_eq S hr12_sqrt, ← h0, zero_smul]
      have hc := hreg_pos.2 ![0, 1] (by simp [hΦ2_0])
      have h1 := congrFun hc 1; norm_num at h1
    have hmem_car : projReg S (S.endChart x_pos) ∈ carB '' Q_dom := by
      refine ⟨(r₁, r₂), ⟨hr₁_pos, hr₂_pos, ?_⟩, rfl⟩
      dsimp; rw [hr12_sq]; nlinarith
    rw [hproj_pos, ← hwind_utop]
    exact hwind_const_on_conn (hQ_conn.image carB hcarB_cont) hcarB_avoid hmem_car hutop_mem
  -- Step 3: Also `Set.range Γ` contains NO point coming from `S.slice ∩ endRegionOf S.endChart R_big`!
  have hΓ_not_end : ∀ p ∈ S.slice ∩ regularExterior S,
      p ∈ endRegionOf S.endChart R_big → projReg S p ∉ Set.range Γ := by
    rintro p ⟨hp_sl, hp_reg⟩ ⟨x', hx'_gt, rfl⟩ ⟨s, hs⟩
    have hx'_gt_rad : R_big < spatialRadius x' := hx'_gt
    have hp_end0 : S.endChart x' ∈ S.slice ∩ endRegionOf S.endChart S.R_end :=
      ⟨hp_sl, x', lt_trans hRbig_end hx'_gt_rad, rfl⟩
    rw [S.slice_end_compat] at hp_end0
    rcases hp_end0 with ⟨x, ⟨hx_dom, hx0⟩, hx_eq_p⟩
    have hxx' : x = x' := by
      have h1 := S.endChart_left_inv x hx_dom
      rw [hx_eq_p, S.endChart_left_inv x' (lt_trans hRbig_end hx'_gt_rad)] at h1
      exact h1.symm
    subst hxx'
    have hg_eq : gramOnB S (Γ s) = S.killingGram (S.endChart x) := by
      rw [hs, gramOnB_eq S hp_reg]
    have hsum_eq : gramOnB S (Γ s) 1 1 + gramOnB S (Γ s) 2 2 =
        S.g.form (S.endChart x) (S.Φ₁ (S.endChart x)) (S.Φ₁ (S.endChart x)) +
        S.g.form (S.endChart x) (S.Φ₂ (S.endChart x)) (S.Φ₂ (S.endChart x)) := by
      rw [hg_eq]; rfl
    have hlow := hRg_low x hx0 (le_trans hRbig_Rg hx'_gt_rad.le)
    rw [← hsum_eq] at hlow
    have hup := hM_sum_bound s
    have hR_pos : 0 < R_big := lt_trans S.R_end_pos hRbig_end
    nlinarith
  -- Step 4: Propagate `windBReg S Γ = 0` along connected `BAllBdySet S` via `local_BReg_connected_BAll`!
  let K_Γ_all : Set (BAll S) := inclRegToAll S '' Set.range Γ
  have hKΓ_closed : IsClosed K_Γ_all :=
    (hΓ_comp.image (inclRegToAll_isOpenEmbedding S).continuous).isClosed
  let U_Γ : Set (BAll S) := K_Γ_allᶜ
  have hUΓ_open : IsOpen U_Γ := hKΓ_closed.isOpen_compl
  have hBdy_sub_UΓ : BAllBdySet S ⊆ U_Γ := by
    rintro y hy ⟨b, _, rfl⟩
    exact hy (by rw [← range_inclRegToAll]; exact Set.mem_range_self b)
  choose W_y hWy_o hy_Wy hWy_sub hWy_conn using
    fun (y : BAllBdySet S) => local_BReg_connected_BAll S y.1 hUΓ_open (hBdy_sub_UΓ y.2)
  have hWy_pre_conn : ∀ y : BAllBdySet S,
      IsConnected (inclRegToAll S ⁻¹' (W_y y ∩ BAllRegSet S)) ∧
      inclRegToAll S ⁻¹' (W_y y ∩ BAllRegSet S) ⊆ (Set.range Γ)ᶜ := by
    intro y
    have hsub_range : W_y y ∩ BAllRegSet S ⊆ Set.range (inclRegToAll S) := by
      rw [range_inclRegToAll]; exact Set.inter_subset_right
    have hpre_ne : (inclRegToAll S ⁻¹' (W_y y ∩ BAllRegSet S)).Nonempty := by
      obtain ⟨z, hz⟩ := (hWy_conn y).1
      obtain ⟨b, rfl⟩ := hsub_range hz
      exact ⟨b, hz⟩
    have hpre_pc : IsPreconnected (inclRegToAll S ⁻¹' (W_y y ∩ BAllRegSet S)) := by
      intro U V hUo hVo hcov ⟨a, haP, haU⟩ ⟨b, hbP, hbV⟩
      let U' := inclRegToAll S '' U
      let V' := inclRegToAll S '' V
      have hU'o : IsOpen U' := (inclRegToAll_isOpenEmbedding S).isOpenMap U hUo
      have hV'o : IsOpen V' := (inclRegToAll_isOpenEmbedding S).isOpenMap V hVo
      have hcov' : W_y y ∩ BAllRegSet S ⊆ U' ∪ V' := by
        intro z hz
        obtain ⟨x, rfl⟩ := hsub_range hz
        rcases hcov hz with hxU | hxV
        · exact Or.inl ⟨x, hxU, rfl⟩
        · exact Or.inr ⟨x, hxV, rfl⟩
      obtain ⟨z, hzM, ⟨x1, hx1U, hx1_eq⟩, ⟨x2, hx2V, hx2_eq⟩⟩ :=
        (hWy_conn y).2 U' V' hU'o hV'o hcov'
          ⟨inclRegToAll S a, haP, ⟨a, haU, rfl⟩⟩
          ⟨inclRegToAll S b, hbP, ⟨b, hbV, rfl⟩⟩
      have hx12 : x1 = x2 := inclRegToAll_injective S (hx1_eq.trans hx2_eq.symm)
      subst hx12
      exact ⟨x1, by rwa [Set.mem_preimage, hx1_eq], hx1U, hx2V⟩
    refine ⟨⟨hpre_ne, hpre_pc⟩, ?_⟩
    rintro b hb ⟨s, rfl⟩
    exact hWy_sub y hb.1 ⟨Γ s, ⟨s, rfl⟩, rfl⟩
  let c_bdy : BAllBdySet S → ℤ := fun y =>
    windBReg S Γ (hWy_pre_conn y).1.nonempty.some
  have hc_bdy_spec : ∀ (y : BAllBdySet S) {b : BReg S},
      inclRegToAll S b ∈ W_y y → windBReg S Γ b = c_bdy y := by
    intro y b hbW
    have hb_mem : b ∈ inclRegToAll S ⁻¹' (W_y y ∩ BAllRegSet S) :=
      ⟨hbW, by rw [← range_inclRegToAll]; exact Set.mem_range_self b⟩
    exact hwind_const_on_conn (hWy_pre_conn y).1 (hWy_pre_conn y).2
      hb_mem (hWy_pre_conn y).1.nonempty.some_mem
  -- `c_bdy` is locally constant on connected `BAllBdySet S`!
  have hc_bdy_loc : ∀ y : BAllBdySet S, ∃ V : Set (BAll S), IsOpen V ∧ y.1 ∈ V ∧
      ∀ z : BAllBdySet S, z.1 ∈ V → c_bdy z = c_bdy y := by
    intro y
    refine ⟨W_y y, hWy_o y, hy_Wy y, fun z hz => ?_⟩
    obtain ⟨W_int, _, _, hWint_sub, hWint_conn⟩ :=
      local_BReg_connected_BAll S z.1 ((hWy_o y).inter (hWy_o z)) ⟨hz, hy_Wy z⟩
    obtain ⟨y_reg, hy_int, hy_reg_mem⟩ := hWint_conn.nonempty
    rw [← range_inclRegToAll] at hy_reg_mem
    obtain ⟨b_reg, rfl⟩ := hy_reg_mem
    have h1 := hc_bdy_spec y (hWint_sub hy_int).1
    have h2 := hc_bdy_spec z (hWint_sub hy_int).2
    exact h2.symm.trans h1
  -- Evaluate `c_bdy` at an asymptotic axis point `y_ax` beyond `R_big`!
  let x_ax : Coord5 := ![0, R_big + 1, 0, 0, 0]
  have hxax_rad : spatialRadius x_ax = R_big + 1 := by
    change Real.sqrt ((R_big + 1) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2) = R_big + 1
    have hpos : 0 < R_big + 1 := by linarith [S.R_end_pos, hRbig_end]
    simp [Real.sqrt_sq hpos.le]
  have hxax_dom : x_ax ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius x_ax; rw [hxax_rad]; linarith
  have hpax_sl : S.endChart x_ax ∈ S.slice := by
    have : S.endChart x_ax ∈ S.slice ∩ endRegionOf S.endChart S.R_end := by
      rw [S.slice_end_compat]; exact ⟨x_ax, ⟨hxax_dom, rfl⟩, rfl⟩
    exact this.1
  let y_ax_val : BAll S := qAll S ⟨S.endChart x_ax, hpax_sl⟩
  have hyax_bdy : y_ax_val ∈ BAllBdySet S := by
    intro hreg
    have hregM := (qAll_mem_BAllRegSet_iff S _).mp hreg
    -- `axialRot5 0 θ₂ x_ax = x_ax`, so `Φ₂ (S.endChart x_ax) = 0`!
    have hfix : ∀ θ₂ : ℝ, S.axialFlow 0 θ₂ (S.endChart x_ax) = S.endChart x_ax := fun θ₂ => by
      rw [← S.endChart_axial 0 θ₂ x_ax hxax_dom]
      congr 1; ext i; fin_cases i <;> simp [axialRot5, x_ax]
    have hΦ2_0 : S.Φ₂ (S.endChart x_ax) = 0 := by
      rw [S.Φ₂_gen]
      have hev : (fun θ => S.axialFlow 0 θ (S.endChart x_ax)) =ᶠ[𝓝 (0 : ℝ)]
          fun _ => S.endChart x_ax := Filter.Eventually.of_forall hfix
      rw [hev.mfderiv_eq]; simp
    have hc := hregM.2 ![0, 1] (by simp [hΦ2_0])
    have h1 := congrFun hc 1; norm_num at h1
  let K_core_slice : Set S.slice := {p : S.slice | p.1 ∉ endRegionOf S.endChart R_big}
  have hKcore_comp : IsCompact (qAll S '' K_core_slice) := by
    have h1 : IsCompact (S.slice \ endRegionOf S.endChart R_big) :=
      isCompact_slice_le_radius S hRbig_end
    have h2 : IsCompact K_core_slice := by
      have hsub : Subtype.val '' K_core_slice = S.slice \ endRegionOf S.endChart R_big := by
        ext x; constructor
        · rintro ⟨⟨y, hy_sl⟩, hy_ne, rfl⟩; exact ⟨hy_sl, hy_ne⟩
        · rintro ⟨hx_sl, hx_ne⟩; exact ⟨⟨x, hx_sl⟩, hx_ne, rfl⟩
      rw [← hsub] at h1
      exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr h1
    exact h2.image (sliceAllAction S).continuous_proj
  have hKcore_closed : IsClosed (qAll S '' K_core_slice) := hKcore_comp.isClosed
  have hyax_not_core : y_ax_val ∉ qAll S '' K_core_slice := by
    rintro ⟨p, hp_not_end, hp_eq⟩
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff ⟨S.endChart x_ax, hpax_sl⟩ p).mp hp_eq.symm
    have hval : S.axialFlow θ₁ θ₂ (S.endChart x_ax) = p.1 := congrArg Subtype.val hact
    apply hp_not_end
    rw [← hval, ← S.endChart_axial θ₁ θ₂ x_ax hxax_dom]
    refine ⟨axialRot5 θ₁ θ₂ x_ax, ?_, rfl⟩
    change R_big < spatialRadius (axialRot5 θ₁ θ₂ x_ax)
    rw [spatialRadius_axialRot5, hxax_rad]; linarith
  let y_ax : BAllBdySet S := ⟨y_ax_val, hyax_bdy⟩
  have hcy_ax_zero : c_bdy y_ax = 0 := by
    obtain ⟨W_far, _, _, hWfar_sub, hWfar_conn⟩ :=
      local_BReg_connected_BAll S y_ax_val
        ((hWy_o y_ax).inter hKcore_closed.isOpen_compl) ⟨hy_Wy y_ax, hyax_not_core⟩
    obtain ⟨y_reg, hy_far, hy_reg_mem⟩ := hWfar_conn.nonempty
    rw [← range_inclRegToAll] at hy_reg_mem
    obtain ⟨b_reg, rfl⟩ := hy_reg_mem
    obtain ⟨q_r, hqr_reg, hqr_eq⟩ := b_reg.2
    let p_r : S.slice := sliceIntToSlice S q_r
    have hpr_qAll : qAll S p_r = inclRegToAll S b_reg := by
      dsimp [inclRegToAll]; rw [← hqr_eq, inclIntToAll_qInt]
    have hpr_end : p_r.1 ∈ endRegionOf S.endChart R_big := by
      by_contra hnot
      exact (hWfar_sub hy_far).2 ⟨p_r, hnot, hpr_qAll⟩
    have hproj_pr : projReg S p_r.1 = b_reg := by
      apply Subtype.ext
      change (projReg S (S.sliceMarking.map q_r)).1 = b_reg.1
      rw [projReg_eq_of_mem hqr_reg, sliceProj_sliceMarking, hqr_eq]
    rw [← hc_bdy_spec y_ax (hWfar_sub hy_far).1, ← hproj_pr]
    exact hwind_zero_end p_r.1 ⟨p_r.2, hqr_reg⟩ hpr_end
  have hc_bdy_all_zero : ∀ y : BAllBdySet S, c_bdy y = 0 := by
    intro y
    choose V_pt hV_pt_o hyV_pt hV_pt_eq using hc_bdy_loc
    let U0 : Set (BAll S) := ⋃ (z : BAllBdySet S) (_ : c_bdy z = 0), V_pt z
    let U1 : Set (BAll S) := ⋃ (z : BAllBdySet S) (_ : c_bdy z ≠ 0), V_pt z
    have hU0_o : IsOpen U0 := isOpen_biUnion fun z _ => hV_pt_o z
    have hU1_o : IsOpen U1 := isOpen_biUnion fun z _ => hV_pt_o z
    by_contra hne0
    have hy0 : y_ax.1 ∈ BAllBdySet S ∩ U0 :=
      ⟨y_ax.2, Set.mem_iUnion₂.mpr ⟨y_ax, hcy_ax_zero, hyV_pt y_ax⟩⟩
    have hy1 : y.1 ∈ BAllBdySet S ∩ U1 :=
      ⟨y.2, Set.mem_iUnion₂.mpr ⟨y, hne0, hyV_pt y⟩⟩
    have hcov : BAllBdySet S ⊆ U0 ∪ U1 := fun z hz => by
      by_cases hcz : c_bdy ⟨z, hz⟩ = 0
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨⟨z, hz⟩, hcz, hyV_pt ⟨z, hz⟩⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨⟨z, hz⟩, hcz, hyV_pt ⟨z, hz⟩⟩)
    obtain ⟨w, hw_bdy, hw0, hw1⟩ :=
      (isConnected_BAllBdySet S).2 U0 U1 hU0_o hU1_o hcov ⟨y_ax.1, hy0⟩ ⟨y.1, hy1⟩
    rcases Set.mem_iUnion₂.mp hw0 with ⟨z0, hz0_eq, hw_z0⟩
    rcases Set.mem_iUnion₂.mp hw1 with ⟨z1, hz1_ne, hw_z1⟩
    have h1 := (hV_pt_eq z0 ⟨w, hw_bdy⟩ hw_z0).trans hz0_eq
    have h2 := (hV_pt_eq z1 ⟨w, hw_bdy⟩ hw_z1).symm.trans h1
    exact hz1_ne h2
  -- Step 5: `K_wind(Γ)` is closed in `BReg S` and contained in compact `inclRegToAll S ⁻¹' ((qAll S '' K_core_slice) \ W_bdy)`!
  let W_bdy : Set (BAll S) := ⋃ y : BAllBdySet S, W_y y
  have hWbdy_o : IsOpen W_bdy := isOpen_iUnion fun y => hWy_o y
  let K_all_box : Set (BAll S) := (qAll S '' K_core_slice) \ W_bdy
  have hKbox_comp : IsCompact K_all_box := hKcore_comp.diff hWbdy_o
  have hKbox_sub_reg : K_all_box ⊆ Set.range (inclRegToAll S) := by
    rw [range_inclRegToAll]
    intro z ⟨_, hz_notW⟩
    by_contra hnot_reg
    have hzb : z ∈ BAllBdySet S := hnot_reg
    exact hz_notW (Set.mem_iUnion.mpr ⟨⟨z, hzb⟩, hy_Wy ⟨z, hzb⟩⟩)
  -- Preimage of compact `K_all_box ⊆ range (inclRegToAll S)` under open embedding `inclRegToAll S` is compact in `BReg S`!
  have hKreg_comp : IsCompact (inclRegToAll S ⁻¹' K_all_box) := by
    let eHomeo := (inclRegToAll_isOpenEmbedding S).toIsEmbedding.toHomeomorph
    have hsub_comp : IsCompact {z : Set.range (inclRegToAll S) | z.1 ∈ K_all_box} := by
      have himg : (Subtype.val : Set.range (inclRegToAll S) → BAll S) ''
          {z | z.1 ∈ K_all_box} = K_all_box := by
        ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hKbox_sub_reg h, h⟩⟩
      rw [← himg] at hKbox_comp
      exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr hKbox_comp
    have hpre_eq : inclRegToAll S ⁻¹' K_all_box =
        eHomeo.symm '' {z : Set.range (inclRegToAll S) | z.1 ∈ K_all_box} := by
      ext b; constructor
      · intro hb
        exact ⟨eHomeo b, hb, eHomeo.symm_apply_apply b⟩
      · rintro ⟨⟨z, hz_r⟩, hz_m, rfl⟩
        rw [Set.mem_preimage]
        have : inclRegToAll S (eHomeo.symm ⟨z, hz_r⟩) = (eHomeo (eHomeo.symm ⟨z, hz_r⟩)).1 := rfl
        rw [this, eHomeo.apply_symm_apply]; exact hz_m
    rw [hpre_eq]
    exact hsub_comp.image eHomeo.symm.continuous
  let K_wind : Set (BReg S) := Set.range Γ ∪ {b : BReg S | windBReg S Γ b ≠ 0}
  have hKwind_closed : IsClosed K_wind := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_mem_nhds]
    intro b hb
    have hb_not_Γ : b ∉ Set.range Γ := fun h => hb (Or.inl h)
    have hb_zero : windBReg S Γ b = 0 := by
      by_contra hne; exact hb (Or.inr hne)
    obtain ⟨U, hUo, hbU, hU_sub, hU_eq⟩ := windBReg_locallyConstant S hΓ_cont hΓ_loop hb_not_Γ
    filter_upwards [hUo.mem_nhds hbU] with x hx
    rintro (hxΓ | hx_ne)
    · exact hU_sub hx hxΓ
    · exact hx_ne ((hU_eq x hx).trans hb_zero)
  refine hKreg_comp.of_isClosed_subset hKwind_closed fun b hb => ?_
  -- Show `inclRegToAll S b ∈ K_core_slice` image AND `∉ W_bdy`!
  obtain ⟨q_b, hqb_reg, hqb_eq⟩ := b.2
  let p_b : S.slice := sliceIntToSlice S q_b
  have hpb_qAll : qAll S p_b = inclRegToAll S b := by
    dsimp [inclRegToAll]; rw [← hqb_eq, inclIntToAll_qInt]
  have hproj_pb : projReg S p_b.1 = b := by
    apply Subtype.ext
    change (projReg S (S.sliceMarking.map q_b)).1 = b.1
    rw [projReg_eq_of_mem hqb_reg, sliceProj_sliceMarking, hqb_eq]
  refine ⟨⟨p_b, fun hp_end => ?_, hpb_qAll⟩, fun hb_W => ?_⟩
  · rcases hb with hbΓ | hb_ne
    · exact hΓ_not_end p_b.1 ⟨p_b.2, hqb_reg⟩ hp_end (hproj_pb.symm ▸ hbΓ)
    · exact hb_ne (hproj_pb ▸ hwind_zero_end p_b.1 ⟨p_b.2, hqb_reg⟩ hp_end)
  · rcases Set.mem_iUnion.mp hb_W with ⟨y, hby⟩
    rcases hb with hbΓ | hb_ne
    · exact hWy_sub y hby ⟨b, hbΓ, rfl⟩
    · exact hb_ne ((hc_bdy_spec y hby).trans (hc_bdy_all_zero y))

end BoundaryConnectedAndCompactWinding


/-! ## Section 5: Flowbox Winding-Jump Calculus & Dynamical Obstruction -/

section FlowboxWindingObstruction

/-! ### Subsection 5A: Interval Angle-Variation & `slitPlane` Calculus -/

private theorem angle_lift_sub_eq_on_Icc {A B : ℝ} (hAB : A ≤ B)
    {f : ℝ → ℂ} {θ₁ θ₂ : ℝ → ℝ}
    (hθ₁_c : ContinuousOn θ₁ (Set.Icc A B)) (hθ₂_c : ContinuousOn θ₂ (Set.Icc A B))
    (h₁ : ∀ t ∈ Set.Icc A B, f t = Complex.exp ((θ₁ t : ℂ) * Complex.I))
    (h₂ : ∀ t ∈ Set.Icc A B, f t = Complex.exp ((θ₂ t : ℂ) * Complex.I)) :
    θ₁ B - θ₁ A = θ₂ B - θ₂ A := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · simp
  · let φ : unitInterval → ℝ := fun s => A + (s : ℝ) * (B - A)
    have hφ_c : Continuous φ := continuous_const.add (continuous_subtype_val.mul continuous_const)
    have hφ_mem : ∀ s : unitInterval, φ s ∈ Set.Icc A B := fun s =>
      ⟨by dsimp [φ]; nlinarith [s.2.1], by dsimp [φ]; nlinarith [s.2.2]⟩
    have hφ0 : φ 0 = A := by simp [φ]
    have hφ1 : φ 1 = B := by dsimp [φ]; ring
    have hchg := angle_lift_change_eq
      (hθ₁_c.comp_continuous hφ_c hφ_mem)
      (hθ₂_c.comp_continuous hφ_c hφ_mem)
      (fun s => (h₁ (φ s) (hφ_mem s)).symm.trans (h₂ (φ s) (hφ_mem s)))
    simpa only [Function.comp_apply, hφ0, hφ1] using hchg

private theorem exists_Icc_angle_lift {A B : ℝ} (hAB : A ≤ B)
    {f : ℝ → ℂ} (hf_c : ContinuousOn f (Set.Icc A B))
    (hf_n : ∀ t ∈ Set.Icc A B, ‖f t‖ = 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc A B) ∧
      ∀ t ∈ Set.Icc A B, f t = Complex.exp ((θ t : ℂ) * Complex.I) := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · have hn0 : ‖f A‖ = 1 := hf_n A ⟨le_rfl, le_rfl⟩
    refine ⟨fun _ => Complex.arg (f A), continuousOn_const, fun t ht => ?_⟩
    have hteq : t = A := le_antisymm ht.2 ht.1
    subst hteq
    simpa [hn0] using (Complex.norm_mul_exp_arg_mul_I (f t)).symm
  · let φ : unitInterval → ℝ := fun s => A + (s : ℝ) * (B - A)
    have hφ_c : Continuous φ := continuous_const.add (continuous_subtype_val.mul continuous_const)
    have hφ_mem : ∀ s : unitInterval, φ s ∈ Set.Icc A B := fun s =>
      ⟨by dsimp [φ]; nlinarith [s.2.1], by dsimp [φ]; nlinarith [s.2.2]⟩
    obtain ⟨θ₀, hθ₀_c, hθ₀_l⟩ := exists_unitInterval_angle_lift
      (hf_c.comp_continuous hφ_c hφ_mem) (fun s => hf_n (φ s) (hφ_mem s))
    let ψ : ℝ → unitInterval := fun t => ⟨clamp01 ((t - A) / (B - A)), clamp01_mem _⟩
    have hψ_c : Continuous ψ := Continuous.subtype_mk
      (continuous_clamp01.comp ((continuous_id.sub continuous_const).div_const (B - A))) _
    refine ⟨fun t => θ₀ (ψ t), (hθ₀_c.comp hψ_c).continuousOn, fun t ht => ?_⟩
    have hBA : 0 < B - A := sub_pos.mpr hlt
    have h0_le : 0 ≤ (t - A) / (B - A) := div_nonneg (sub_nonneg.mpr ht.1) hBA.le
    have hle_1 : (t - A) / (B - A) ≤ 1 := (div_le_one hBA).mpr (by linarith [ht.2])
    have hcl : clamp01 ((t - A) / (B - A)) = (t - A) / (B - A) := by
      unfold clamp01
      rw [min_eq_right (le_trans hle_1 (le_max_of_le_right hle_1))]
      exact le_antisymm (max_le h0_le (min_le_right _ _)) (by
        calc (t - A) / (B - A) ≤ max 0 ((t - A) / (B - A)) := le_max_right _ _
          _ = clamp01 ((t - A) / (B - A)) := by
              unfold clamp01; simp [min_eq_right hle_1, max_eq_right h0_le])
    have hφψ : φ (ψ t) = t := by
      dsimp [φ, ψ]; rw [hcl, div_mul_cancel₀ _ hBA.ne']; ring
    have h0 := hθ₀_l (ψ t)
    dsimp only [Function.comp_apply] at h0
    rwa [hφψ] at h0

private theorem arg_eq_of_exp_mul_I_eq {z : ℂ} {α : ℝ}
    (hz : z = Complex.exp ((α : ℂ) * Complex.I))
    (hlo : -Real.pi < α) (hhi : α ≤ Real.pi) :
    Complex.arg z = α := by
  have hnorm : ‖z‖ = 1 := by rw [hz]; exact Complex.norm_exp_ofReal_mul_I α
  have hexp_arg : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I z
  obtain ⟨n, hn⟩ := exists_int_mul_two_pi_of_exp_eq (hexp_arg.trans hz)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have hgt : ((-1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; nlinarith
  have hlt : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith
  have hn1 : (-1 : ℤ) < n := Int.cast_lt.mp hgt
  have hn2 : n < (1 : ℤ) := Int.cast_lt.mp hlt
  have hn0 : n = 0 := by omega
  subst hn0
  simp at hn
  linarith

private theorem arg_pos_and_lt_pi_of_unit_im_pos {u : ℂ}
    (hu_n : ‖u‖ = 1) (hu_im : 0 < u.im) :
    0 < Complex.arg u ∧ Complex.arg u < Real.pi := by
  have hexp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
    simpa [hu_n] using Complex.norm_mul_exp_arg_mul_I u
  have hsin : Real.sin (Complex.arg u) = u.im := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hexp
    have := congrArg Complex.im hexp
    simpa using this
  have hlo := Complex.neg_pi_lt_arg u
  have hhi := Complex.arg_le_pi u
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hnn : 0 ≤ Real.sin (-Complex.arg u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hnn
    linarith
  · refine lt_of_le_of_ne hhi fun heq => ?_
    rw [heq, Real.sin_pi] at hsin
    linarith

private theorem arg_neg_and_gt_neg_pi_of_unit_im_neg {u : ℂ}
    (hu_n : ‖u‖ = 1) (hu_im : u.im < 0) :
    -Real.pi < Complex.arg u ∧ Complex.arg u < 0 := by
  refine ⟨Complex.neg_pi_lt_arg u, ?_⟩
  have hexp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
    simpa [hu_n] using Complex.norm_mul_exp_arg_mul_I u
  have hsin : Real.sin (Complex.arg u) = u.im := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hexp
    have := congrArg Complex.im hexp
    simpa using this
  by_contra hge
  push Not at hge
  have hnn : 0 ≤ Real.sin (Complex.arg u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hge (Complex.arg_le_pi u)
  linarith

private theorem slitPlane_rotated_variation {A B : ℝ} (hAB : A ≤ B)
    {g : ℝ → ℂ} (hg_c : ContinuousOn g (Set.Icc A B))
    (hg_n : ∀ t ∈ Set.Icc A B, ‖g t‖ = 1)
    (α₀ : ℝ)
    (hslit : ∀ t ∈ Set.Icc A B,
      star (Complex.exp ((α₀ : ℂ) * Complex.I)) * g t ∈ Complex.slitPlane)
    {θ : ℝ → ℝ} (hθ_c : ContinuousOn θ (Set.Icc A B))
    (hθ_l : ∀ t ∈ Set.Icc A B, g t = Complex.exp ((θ t : ℂ) * Complex.I)) :
    θ B - θ A =
      Complex.arg (star (Complex.exp ((α₀ : ℂ) * Complex.I)) * g B) -
      Complex.arg (star (Complex.exp ((α₀ : ℂ) * Complex.I)) * g A) := by
  let u₀ : ℂ := Complex.exp ((α₀ : ℂ) * Complex.I)
  have hu₀_n : ‖u₀‖ = 1 := Complex.norm_exp_ofReal_mul_I α₀
  let θ_rot : ℝ → ℝ := fun t => α₀ + Complex.arg (star u₀ * g t)
  have hrot_c : ContinuousOn θ_rot (Set.Icc A B) := by
    refine continuousOn_const.add fun t ht => ?_
    have hmul_c : ContinuousWithinAt
        (fun s => star (Complex.exp ((α₀ : ℂ) * Complex.I)) * g s) (Set.Icc A B) t :=
      continuousWithinAt_const.mul (hg_c t ht)
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun s => star (Complex.exp ((α₀ : ℂ) * Complex.I)) * g s)
      (Complex.continuousAt_arg (hslit t ht)) hmul_c
  have hrot_l : ∀ t ∈ Set.Icc A B, g t = Complex.exp ((θ_rot t : ℂ) * Complex.I) := by
    intro t ht
    have hnorm_prod : ‖star u₀ * g t‖ = 1 := by
      rw [norm_mul, norm_star, hu₀_n, hg_n t ht, mul_one]
    have hexp_prod : Complex.exp ((Complex.arg (star u₀ * g t) : ℂ) * Complex.I) =
        star u₀ * g t := by
      have h0 := Complex.norm_mul_exp_arg_mul_I (star u₀ * g t)
      rwa [hnorm_prod, Complex.ofReal_one, one_mul] at h0
    have hu_cancel : u₀ * star u₀ = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hu₀_n]; simp
    dsimp only [θ_rot]
    push_cast
    rw [add_mul, Complex.exp_add, show Complex.exp ((α₀ : ℂ) * Complex.I) = u₀ from rfl,
      hexp_prod, ← mul_assoc, hu_cancel, one_mul]
  have heq := angle_lift_sub_eq_on_Icc hAB hθ_c hrot_c hθ_l hrot_l
  dsimp only [θ_rot, u₀] at heq
  linarith

private theorem slitPlane_rotated_variation_abs_le {A B : ℝ} (hAB : A ≤ B)
    {g : ℝ → ℂ} (hg_c : ContinuousOn g (Set.Icc A B))
    (hg_n : ∀ t ∈ Set.Icc A B, ‖g t‖ = 1)
    (α₀ : ℝ)
    (hslit : ∀ t ∈ Set.Icc A B,
      star (Complex.exp ((α₀ : ℂ) * Complex.I)) * g t ∈ Complex.slitPlane)
    {θ : ℝ → ℝ} (hθ_c : ContinuousOn θ (Set.Icc A B))
    (hθ_l : ∀ t ∈ Set.Icc A B, g t = Complex.exp ((θ t : ℂ) * Complex.I)) :
    |θ B - θ A| ≤ 2 * Real.pi := by
  rw [slitPlane_rotated_variation hAB hg_c hg_n α₀ hslit hθ_c hθ_l, abs_le]
  set zB := star (Complex.exp ((α₀ : ℂ) * Complex.I)) * g B
  set zA := star (Complex.exp ((α₀ : ℂ) * Complex.I)) * g A
  exact ⟨by linarith [Complex.neg_pi_lt_arg zB, Complex.arg_le_pi zA],
    by linarith [Complex.arg_le_pi zB, Complex.neg_pi_lt_arg zA]⟩

private theorem sum_interval_variation_of_const_one_outside
    {α : Type*} [DecidableEq α] (F : Finset α)
    (a b : α → ℝ) {A B : ℝ} (hAB : A ≤ B)
    {f : ℝ → ℂ} {θ : ℝ → ℝ}
    (hθ_c : ContinuousOn θ (Set.Icc A B))
    (hθ_l : ∀ t ∈ Set.Icc A B, f t = Complex.exp ((θ t : ℂ) * Complex.I))
    (hsub : ∀ x ∈ F, A ≤ a x ∧ a x < b x ∧ b x ≤ B)
    (hdisj : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → b x ≤ a y ∨ b y ≤ a x)
    (hout : ∀ t ∈ Set.Icc A B, (∀ x ∈ F, t ∉ Set.Ioo (a x) (b x)) → f t = 1) :
    θ B - θ A = ∑ x ∈ F, (θ (b x) - θ (a x)) := by
  induction hn : F.card generalizing F A B with
  | zero =>
    have hF : F = ∅ := Finset.card_eq_zero.mp hn
    subst hF
    have h1 : ∀ t ∈ Set.Icc A B, f t = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
      intro t ht; simp [hout t ht (fun _ hx => (Finset.notMem_empty _ hx).elim)]
    have heq := angle_lift_sub_eq_on_Icc hAB hθ_c continuousOn_const hθ_l h1
    simpa using heq
  | succ k ih =>
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀, hmin⟩ := F.exists_min_image a hF_ne
    obtain ⟨hA_ax₀, hax₀_bx₀, hbx₀_B⟩ := hsub x₀ hx₀
    have herase_lo : ∀ y ∈ F.erase x₀, b x₀ ≤ a y := by
      intro y hy
      have hyF : y ∈ F := Finset.mem_of_mem_erase hy
      have hy_ne : x₀ ≠ y := (Finset.ne_of_mem_erase hy).symm
      have hle_a : a x₀ ≤ a y := hmin y hyF
      have hay_lt : a y < b y := (hsub y hyF).2.1
      rcases hdisj x₀ hx₀ y hyF hy_ne with h1 | h2
      · exact h1
      · linarith
    -- Segment 1: `[A, a x₀]` has zero variation since `f = 1` on `[A, a x₀]`
    have hseg1 : θ (a x₀) - θ A = 0 := by
      have hsub1 : Set.Icc A (a x₀) ⊆ Set.Icc A B :=
        fun t ht => ⟨ht.1, le_trans ht.2 (le_trans hax₀_bx₀.le hbx₀_B)⟩
      have hf1 : ∀ t ∈ Set.Icc A (a x₀), f t = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
        intro t ht
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
        refine hout t (hsub1 ht) fun x hx htx => ?_
        have : a x₀ ≤ a x := hmin x hx
        linarith [ht.2, htx.1]
      have heq := angle_lift_sub_eq_on_Icc hA_ax₀ (hθ_c.mono hsub1) continuousOn_const
        (fun t ht => hθ_l t (hsub1 ht)) hf1
      simpa using heq
    -- Segment 3: `[b x₀, B]` is handled by the induction hypothesis on `F.erase x₀`
    have hsub3_Icc : Set.Icc (b x₀) B ⊆ Set.Icc A B :=
      fun t ht => ⟨le_trans (le_trans hA_ax₀ hax₀_bx₀.le) ht.1, ht.2⟩
    have hseg3 : θ B - θ (b x₀) = ∑ y ∈ F.erase x₀, (θ (b y) - θ (a y)) :=
      ih (F.erase x₀) hbx₀_B (hθ_c.mono hsub3_Icc)
        (fun t ht => hθ_l t (hsub3_Icc ht))
        (fun y hy => ⟨herase_lo y hy, (hsub y (Finset.mem_of_mem_erase hy)).2.1,
          (hsub y (Finset.mem_of_mem_erase hy)).2.2⟩)
        (fun y hy z hz hyz =>
          hdisj y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz)
        (fun t ht hnot => hout t (hsub3_Icc ht) fun x hx htx => by
          by_cases hxx₀ : x = x₀
          · subst hxx₀; linarith [ht.1, htx.2]
          · exact hnot x (Finset.mem_erase.mpr ⟨hxx₀, hx⟩) htx)
        (by rw [Finset.card_erase_of_mem hx₀, hn]; rfl)
    rw [← Finset.add_sum_erase F (fun x => θ (b x) - θ (a x)) hx₀]
    linarith

/-- Exact `+2π` angle jump across a single flowbox crossing `[s_L, s_R]` (`s_L < s_star < s_R`) for the
dipole quotient `g_+ * star g_-` formed from `cutoffShift r_star (τ, 0)` and `cutoffShift r_star (-τ, 0)`. -/
private theorem flowbox_dipole_branch_jump_eq_two_pi
    {s_L s_star s_R r_star τ : ℝ} (hL : s_L < s_star) (hR : s_star < s_R)
    (hr_star : 0 < r_star) (hτ_pos : 0 < τ) (hτ_lt : τ < r_star)
    {w : ℝ → Plane} (hw_c : ContinuousOn w (Set.Icc s_L s_R))
    (hw_center : w s_star = (0, 0))
    (hw_L_far : 3 * r_star ≤ ‖planeToC (w s_L)‖)
    (hw_R_far : 3 * r_star ≤ ‖planeToC (w s_R)‖)
    (hv_pos : ∀ s ∈ Set.Icc s_L s_R, s < s_star → 0 < (w s).2)
    (hv_neg : ∀ s ∈ Set.Icc s_L s_R, s_star < s → (w s).2 < 0)
    {θ_Q : ℝ → ℝ} (hθQ_c : ContinuousOn θ_Q (Set.Icc s_L s_R))
    (hθQ_l : ∀ s ∈ Set.Icc s_L s_R,
      let Fp := cutoffShift r_star (τ, 0) (w s)
      let Fm := cutoffShift r_star (-τ, 0) (w s)
      (planeToC Fp / (‖planeToC Fp‖ : ℂ)) * star (planeToC Fm / (‖planeToC Fm‖ : ℂ)) =
        Complex.exp ((θ_Q s : ℂ) * Complex.I)) :
    θ_Q s_R - θ_Q s_L = 2 * Real.pi := by
  have hLR : s_L ≤ s_R := le_of_lt (lt_trans hL hR)
  have hs_star_mem : s_star ∈ Set.Icc s_L s_R := ⟨hL.le, hR.le⟩
  have hwp_lt : ‖planeToC ((τ : ℝ), (0 : ℝ))‖ < r_star := by
    have : ‖planeToC ((τ : ℝ), (0 : ℝ))‖ = τ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hτ_pos.le, planeToC_norm_sq]; ring
    linarith
  have hwm_lt : ‖planeToC ((-τ : ℝ), (0 : ℝ))‖ < r_star := by
    have : ‖planeToC ((-τ : ℝ), (0 : ℝ))‖ = τ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hτ_pos.le, planeToC_norm_sq]; ring
    linarith
  let Fp : ℝ → Plane := fun s => cutoffShift r_star (τ, 0) (w s)
  let Fm : ℝ → Plane := fun s => cutoffShift r_star (-τ, 0) (w s)
  have hFp_snd : ∀ s, (Fp s).2 = (w s).2 := fun s => by simp [Fp, cutoffShift]
  have hFm_snd : ∀ s, (Fm s).2 = (w s).2 := fun s => by simp [Fm, cutoffShift]
  have hFp_ne : ∀ s ∈ Set.Icc s_L s_R, Fp s ≠ (0, 0) := by
    intro s hs h0
    have hweq := (cutoffShift_eq_zero_iff hr_star hwp_lt (w s)).mp h0
    rcases lt_trichotomy s s_star with hlt | rfl | hgt
    · have := hv_pos s hs hlt; rw [hweq] at this; norm_num at this
    · rw [hw_center] at hweq; linarith [congrArg Prod.fst hweq]
    · have := hv_neg s hs hgt; rw [hweq] at this; norm_num at this
  have hFm_ne : ∀ s ∈ Set.Icc s_L s_R, Fm s ≠ (0, 0) := by
    intro s hs h0
    have hweq := (cutoffShift_eq_zero_iff hr_star hwm_lt (w s)).mp h0
    rcases lt_trichotomy s s_star with hlt | rfl | hgt
    · have := hv_pos s hs hlt; rw [hweq] at this; norm_num at this
    · rw [hw_center] at hweq; linarith [congrArg Prod.fst hweq]
    · have := hv_neg s hs hgt; rw [hweq] at this; norm_num at this
  let gp : ℝ → ℂ := fun s => planeToC (Fp s) / (‖planeToC (Fp s)‖ : ℂ)
  let gm : ℝ → ℂ := fun s => planeToC (Fm s) / (‖planeToC (Fm s)‖ : ℂ)
  have hgp_c : ContinuousOn gp (Set.Icc s_L s_R) := by
    have hc : ContinuousOn (fun s => planeToC (Fp s)) (Set.Icc s_L s_R) :=
      (planeToC.continuous.comp (cutoffShift_continuous r_star (τ, 0))).comp_continuousOn hw_c
    exact hc.div (Complex.continuous_ofReal.comp_continuousOn hc.norm) fun s hs =>
      Complex.ofReal_ne_zero.mpr (planeToC_norm_pos (hFp_ne s hs)).ne'
  have hgm_c : ContinuousOn gm (Set.Icc s_L s_R) := by
    have hc : ContinuousOn (fun s => planeToC (Fm s)) (Set.Icc s_L s_R) :=
      (planeToC.continuous.comp (cutoffShift_continuous r_star (-τ, 0))).comp_continuousOn hw_c
    exact hc.div (Complex.continuous_ofReal.comp_continuousOn hc.norm) fun s hs =>
      Complex.ofReal_ne_zero.mpr (planeToC_norm_pos (hFm_ne s hs)).ne'
  have hgp_n : ∀ s ∈ Set.Icc s_L s_R, ‖gp s‖ = 1 := fun s hs => by
    dsimp [gp]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (planeToC_norm_pos (hFp_ne s hs)).ne']
  have hgm_n : ∀ s ∈ Set.Icc s_L s_R, ‖gm s‖ = 1 := fun s hs => by
    dsimp [gm]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (planeToC_norm_pos (hFm_ne s hs)).ne']
  obtain ⟨θp, hθp_c, hθp_l⟩ := exists_Icc_angle_lift hLR hgp_c hgp_n
  obtain ⟨θm, hθm_c, hθm_l⟩ := exists_Icc_angle_lift hLR hgm_c hgm_n
  have hQ_diff : θ_Q s_R - θ_Q s_L = (θp s_R - θp s_L) - (θm s_R - θm s_L) := by
    have hdiff_l : ∀ s ∈ Set.Icc s_L s_R,
        gp s * star (gm s) = Complex.exp (((θp s - θm s : ℝ) : ℂ) * Complex.I) := by
      intro s hs
      rw [hθp_l s hs, hθm_l s hs, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      congr 1; push_cast; ring
    have heq := angle_lift_sub_eq_on_Icc hLR hθQ_c (hθp_c.sub hθm_c) hθQ_l hdiff_l
    linarith
  -- Endpoints: `gp s_L = gm s_L = u_L` with `u_L.im > 0`, `gp s_R = gm s_R = u_R` with `u_R.im < 0`,
  -- and at `s_star`: `gp s_star = -1`, `gm s_star = 1`!
  let u_L : ℂ := planeToC (w s_L) / (‖planeToC (w s_L)‖ : ℂ)
  let u_R : ℂ := planeToC (w s_R) / (‖planeToC (w s_R)‖ : ℂ)
  have hwL_ne : w s_L ≠ (0, 0) := fun h0 => by
    rw [h0, planeToC_zero_pair, norm_zero] at hw_L_far; linarith
  have hwR_ne : w s_R ≠ (0, 0) := fun h0 => by
    rw [h0, planeToC_zero_pair, norm_zero] at hw_R_far; linarith
  have hgp_sL : gp s_L = u_L := by dsimp [gp, Fp, u_L]; rw [cutoffShift_far hr_star _ hw_L_far]
  have hgm_sL : gm s_L = u_L := by dsimp [gm, Fm, u_L]; rw [cutoffShift_far hr_star _ hw_L_far]
  have hgp_sR : gp s_R = u_R := by dsimp [gp, Fp, u_R]; rw [cutoffShift_far hr_star _ hw_R_far]
  have hgm_sR : gm s_R = u_R := by dsimp [gm, Fm, u_R]; rw [cutoffShift_far hr_star _ hw_R_far]
  have huL_n : ‖u_L‖ = 1 := by rw [← hgp_sL]; exact hgp_n s_L ⟨le_rfl, hLR⟩
  have huR_n : ‖u_R‖ = 1 := by rw [← hgp_sR]; exact hgp_n s_R ⟨hLR, le_rfl⟩
  have huL_im : 0 < u_L.im := by
    dsimp [u_L]
    rw [Complex.div_ofReal_im, planeToC_im]
    exact div_pos (hv_pos s_L ⟨le_rfl, hLR⟩ hL) (planeToC_norm_pos hwL_ne)
  have huR_im : u_R.im < 0 := by
    dsimp [u_R]
    rw [Complex.div_ofReal_im, planeToC_im]
    exact div_neg_of_neg_of_pos (hv_neg s_R ⟨hLR, le_rfl⟩ hR) (planeToC_norm_pos hwR_ne)
  have hgp_center : gp s_star = -1 := by
    have hF0 : Fp s_star = (-τ, 0) := by
      dsimp [Fp]
      rw [hw_center, cutoffShift_near hr_star _ (by rw [planeToC_zero_pair, norm_zero]; positivity)]
      ext <;> simp
    have hnorm_τ : ‖planeToC ((-τ : ℝ), (0 : ℝ))‖ = τ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hτ_pos.le, planeToC_norm_sq]; ring
    dsimp [gp]; rw [hF0, hnorm_τ]
    apply Complex.ext
    · simp [planeToC_re, div_self hτ_pos.ne']
    · simp [planeToC_im]
  have hgm_center : gm s_star = 1 := by
    have hF0 : Fm s_star = (τ, 0) := by
      dsimp [Fm]
      rw [hw_center, cutoffShift_near hr_star _ (by rw [planeToC_zero_pair, norm_zero]; positivity)]
      ext <;> simp
    have hnorm_τ : ‖planeToC ((τ : ℝ), (0 : ℝ))‖ = τ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hτ_pos.le, planeToC_norm_sq]; ring
    dsimp [gm]; rw [hF0, hnorm_τ]
    apply Complex.ext
    · simp [planeToC_re, div_self hτ_pos.ne']
    · simp [planeToC_im]
  -- 1. `gm ∈ slitPlane` on all of `[s_L, s_R]` (`α₀ = 0`)
  have hgm_var : θm s_R - θm s_L = Complex.arg u_R - Complex.arg u_L := by
    have hslit_m : ∀ s ∈ Set.Icc s_L s_R,
        star (Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) * gm s ∈ Complex.slitPlane := by
      intro s hs
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, star_one, one_mul,
        Complex.mem_slitPlane_iff]
      rcases lt_trichotomy s s_star with hlt | rfl | hgt
      · right
        dsimp [gm]; rw [Complex.div_ofReal_im, planeToC_im, hFm_snd]
        exact (div_pos (hv_pos s hs hlt) (planeToC_norm_pos (hFm_ne s hs))).ne'
      · left; rw [hgm_center]; norm_num
      · right
        dsimp [gm]; rw [Complex.div_ofReal_im, planeToC_im, hFm_snd]
        exact (div_neg_of_neg_of_pos (hv_neg s hs hgt) (planeToC_norm_pos (hFm_ne s hs))).ne
    have h := slitPlane_rotated_variation hLR hgm_c hgm_n 0 hslit_m hθm_c hθm_l
    simpa [hgm_sR, hgm_sL] using h
  -- 2. `gp` on `[s_L, s_star]` with `α₀ = π / 2` (`star (exp (π/2 * I)) = -I`)
  have hexp_pi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]
    push_cast
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_neg_pi2 : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I]
    push_cast
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hgp_var_L : θp s_star - θp s_L = Real.pi - Complex.arg u_L := by
    have hsubL : Set.Icc s_L s_star ⊆ Set.Icc s_L s_R := fun s hs => ⟨hs.1, le_trans hs.2 hR.le⟩
    have hslit_pL : ∀ s ∈ Set.Icc s_L s_star,
        star (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) * gp s ∈ Complex.slitPlane := by
      intro s hs
      rw [hexp_pi2, Complex.star_def, Complex.conj_I, Complex.mem_slitPlane_iff]
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · right; rw [hgp_center]; simp
      · left
        have him_pos : 0 < (gp s).im := by
          dsimp [gp]; rw [Complex.div_ofReal_im, planeToC_im, hFp_snd]
          exact div_pos (hv_pos s (hsubL hs) hlt) (planeToC_norm_pos (hFp_ne s (hsubL hs)))
        simpa [Complex.mul_re] using him_pos
    have h := slitPlane_rotated_variation hL.le (hgp_c.mono hsubL)
      (fun s hs => hgp_n s (hsubL hs)) (Real.pi / 2) hslit_pL
      (hθp_c.mono hsubL) (fun s hs => hθp_l s (hsubL hs))
    rw [hexp_pi2, Complex.star_def, Complex.conj_I, hgp_center, hgp_sL, neg_mul_neg, one_mul,
      Complex.arg_I] at h
    obtain ⟨hargL_pos, hargL_lt⟩ := arg_pos_and_lt_pi_of_unit_im_pos huL_n huL_im
    have harg_rotL : Complex.arg (-Complex.I * u_L) = Complex.arg u_L - Real.pi / 2 := by
      apply arg_eq_of_exp_mul_I_eq _ (by linarith) (by linarith)
      have hexp_uL : Complex.exp ((Complex.arg u_L : ℂ) * Complex.I) = u_L := by
        simpa [huL_n] using Complex.norm_mul_exp_arg_mul_I u_L
      have : (((Complex.arg u_L - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          ((( -(Real.pi / 2) : ℝ) : ℂ) * Complex.I) + (Complex.arg u_L : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, hexp_neg_pi2, hexp_uL]
    rw [harg_rotL] at h
    linarith
  -- 3. `gp` on `[s_star, s_R]` with `α₀ = -π / 2` (`star (exp (-π/2 * I)) = I`)
  have hgp_var_R : θp s_R - θp s_star = Complex.arg u_R + Real.pi := by
    have hsubR : Set.Icc s_star s_R ⊆ Set.Icc s_L s_R := fun s hs => ⟨le_trans hL.le hs.1, hs.2⟩
    have hslit_pR : ∀ s ∈ Set.Icc s_star s_R,
        star (Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)) * gp s ∈ Complex.slitPlane := by
      intro s hs
      rw [hexp_neg_pi2, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
        Complex.mem_slitPlane_iff]
      rcases eq_or_lt_of_le hs.1 with h_eq | hgt
      · right; rw [← h_eq, hgp_center]; simp
      · left
        have him_neg : (gp s).im < 0 := by
          dsimp [gp]; rw [Complex.div_ofReal_im, planeToC_im, hFp_snd]
          exact div_neg_of_neg_of_pos (hv_neg s (hsubR hs) hgt)
            (planeToC_norm_pos (hFp_ne s (hsubR hs)))
        have : 0 < -(gp s).im := neg_pos.mpr him_neg
        simpa [Complex.mul_re] using this
    have h := slitPlane_rotated_variation hR.le (hgp_c.mono hsubR)
      (fun s hs => hgp_n s (hsubR hs)) (-(Real.pi / 2)) hslit_pR
      (hθp_c.mono hsubR) (fun s hs => hθp_l s (hsubR hs))
    rw [hexp_neg_pi2, star_neg, Complex.star_def, Complex.conj_I, neg_neg, hgp_sR, hgp_center,
      mul_neg, mul_one, Complex.arg_neg_I] at h
    obtain ⟨hargR_gt, hargR_neg⟩ := arg_neg_and_gt_neg_pi_of_unit_im_neg huR_n huR_im
    have harg_rotR : Complex.arg (Complex.I * u_R) = Complex.arg u_R + Real.pi / 2 := by
      apply arg_eq_of_exp_mul_I_eq _ (by linarith) (by linarith)
      have hexp_uR : Complex.exp ((Complex.arg u_R : ℂ) * Complex.I) = u_R := by
        simpa [huR_n] using Complex.norm_mul_exp_arg_mul_I u_R
      have : (((Complex.arg u_R + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) + (Complex.arg u_R : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, hexp_pi2, hexp_uR]
    rw [harg_rotR] at h
    linarith
  linarith

/-- Uniform `4π` angle-variation bound across a single flowbox crossing `[s_L, s_R]` for any
puncture `w_b` inside `‖planeToC w_b‖ < min r_star (v_cut / 2)` avoided by `w` on `[s_L, s_R]`. -/
private theorem flowbox_shifted_branch_variation_bound
    {s_L s_R r_star v_cut : ℝ} (hLR : s_L < s_R) (hr_star : 0 < r_star) (hv_cut : 0 < v_cut)
    {w : ℝ → Plane} (hw_c : ContinuousOn w (Set.Icc s_L s_R))
    (hv_strict : StrictAntiOn (fun s => (w s).2) (Set.Icc s_L s_R))
    (hv_L : v_cut ≤ (w s_L).2) (hv_R : (w s_R).2 ≤ -v_cut)
    (hcut_far : ∀ s ∈ Set.Icc s_L s_R, 2 * r_star ≤ ‖planeToC (w s)‖ → v_cut ≤ |(w s).2|)
    {w_b : Plane} (hwb_norm : ‖planeToC w_b‖ < min r_star (v_cut / 2))
    (hwb_avoid : ∀ s ∈ Set.Icc s_L s_R, w s ≠ w_b)
    {θ_b : ℝ → ℝ} (hθb_c : ContinuousOn θ_b (Set.Icc s_L s_R))
    (hθb_l : ∀ s ∈ Set.Icc s_L s_R,
      let Fb := cutoffShift r_star w_b (w s)
      planeToC Fb / (‖planeToC Fb‖ : ℂ) = Complex.exp ((θ_b s : ℂ) * Complex.I)) :
    |θ_b s_R - θ_b s_L| ≤ 4 * Real.pi := by
  have hwb_r : ‖planeToC w_b‖ < r_star := lt_of_lt_of_le hwb_norm (min_le_left _ _)
  have hwb_v : |w_b.2| < v_cut / 2 := by
    have h1 : |w_b.2| ≤ ‖w_b‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have h2 : ‖w_b‖ ≤ ‖planeToC w_b‖ := (norm_le_planeToC_and_le_two_norm w_b).1
    exact lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le hwb_norm (min_le_right _ _))
  obtain ⟨hvb_lo, hvb_hi⟩ := abs_lt.mp hwb_v
  let Fb : ℝ → Plane := fun s => cutoffShift r_star w_b (w s)
  have hFb_ne : ∀ s ∈ Set.Icc s_L s_R, Fb s ≠ (0, 0) := fun s hs h0 =>
    hwb_avoid s hs ((cutoffShift_eq_zero_iff hr_star hwb_r (w s)).mp h0)
  let gb : ℝ → ℂ := fun s => planeToC (Fb s) / (‖planeToC (Fb s)‖ : ℂ)
  have hgb_c : ContinuousOn gb (Set.Icc s_L s_R) := by
    have hc : ContinuousOn (fun s => planeToC (Fb s)) (Set.Icc s_L s_R) :=
      (planeToC.continuous.comp (cutoffShift_continuous r_star w_b)).comp_continuousOn hw_c
    exact hc.div (Complex.continuous_ofReal.comp_continuousOn hc.norm) fun s hs =>
      Complex.ofReal_ne_zero.mpr (planeToC_norm_pos (hFb_ne s hs)).ne'
  have hgb_n : ∀ s ∈ Set.Icc s_L s_R, ‖gb s‖ = 1 := fun s hs => by
    dsimp [gb]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (planeToC_norm_pos (hFb_ne s hs)).ne']
  -- By IVT on `s ↦ (w s).2`, find `s_b ∈ [s_L, s_R]` with `(w s_b).2 = w_b.2`!
  have hmem_ivt : w_b.2 ∈ Set.Icc ((w s_R).2) ((w s_L).2) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨s_b, hsb_mem, hvsb⟩ :=
    intermediate_value_Icc' hLR.le (continuous_snd.comp_continuousOn hw_c) hmem_ivt
  have hwsb_near : ‖planeToC (w s_b)‖ ≤ 2 * r_star := by
    by_contra hgt
    push Not at hgt
    have := hcut_far s_b hsb_mem hgt.le
    rw [hvsb] at this
    linarith [hwb_v]
  have hFb_sb_snd : (Fb s_b).2 = 0 := by
    dsimp [Fb]; rw [cutoffShift_near hr_star _ hwsb_near]; simp [hvsb]
  have hFb_sb_fst_ne : (Fb s_b).1 ≠ 0 := fun h1 =>
    hFb_ne s_b hsb_mem (Prod.ext h1 hFb_sb_snd)
  have hexp_pi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]; push_cast
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hexp_neg_pi2 : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I]; push_cast
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  -- Left half `[s_L, s_b]`: `(-I) * gb s ∈ slitPlane`
  have hvar_L : |θ_b s_b - θ_b s_L| ≤ 2 * Real.pi := by
    have hsubL : Set.Icc s_L s_b ⊆ Set.Icc s_L s_R := fun s hs => ⟨hs.1, le_trans hs.2 hsb_mem.2⟩
    refine slitPlane_rotated_variation_abs_le hsb_mem.1 (hgb_c.mono hsubL)
      (fun s hs => hgb_n s (hsubL hs)) (Real.pi / 2) (fun s hs => ?_)
      (hθb_c.mono hsubL) (fun s hs => hθb_l s (hsubL hs))
    rw [hexp_pi2, Complex.star_def, Complex.conj_I, Complex.mem_slitPlane_iff]
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · right
      dsimp [gb]
      simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
        Complex.neg_im, Complex.I_im, Complex.div_ofReal_re, planeToC_re, hFb_sb_snd,
        Complex.div_ofReal_im, planeToC_im, zero_div, mul_zero, zero_add, neg_mul, one_mul,
        neg_ne_zero]
      exact div_ne_zero hFb_sb_fst_ne (planeToC_norm_pos (hFb_ne s_b hsb_mem)).ne'
    · left
      have hv_gt : w_b.2 < (w s).2 := by
        rw [← hvsb]; exact hv_strict (hsubL hs) hsb_mem hlt
      have hy_pos : 0 < (Fb s).2 := by
        by_cases hnear : ‖planeToC (w s)‖ ≤ 2 * r_star
        · dsimp [Fb]; rw [cutoffShift_near hr_star _ hnear]; simp; linarith
        · push Not at hnear
          have hfar := hcut_far s (hsubL hs) hnear.le
          have hv_pos_s : v_cut ≤ (w s).2 := by
            rcases le_or_gt 0 ((w s).2) with h0 | h0
            · rwa [abs_of_nonneg h0] at hfar
            · linarith
          dsimp [Fb, cutoffShift]
          set χ := clamp01 ((3 * r_star - ‖planeToC (w s)‖) / r_star)
          have hχ := clamp01_mem ((3 * r_star - ‖planeToC (w s)‖) / r_star)
          have hχw : |χ * w_b.2| ≤ |w_b.2| := by
            rw [abs_mul, abs_of_nonneg hχ.1]
            exact mul_le_of_le_one_left (abs_nonneg _) hχ.2
          have := (abs_le.mp hχw).2
          change 0 < (w s).2 - χ * w_b.2
          linarith
      have him_pos : 0 < (gb s).im := by
        dsimp [gb]; rw [Complex.div_ofReal_im, planeToC_im]
        exact div_pos hy_pos (planeToC_norm_pos (hFb_ne s (hsubL hs)))
      simpa [Complex.mul_re] using him_pos
  -- Right half `[s_b, s_R]`: `I * gb s ∈ slitPlane`
  have hvar_R : |θ_b s_R - θ_b s_b| ≤ 2 * Real.pi := by
    have hsubR : Set.Icc s_b s_R ⊆ Set.Icc s_L s_R := fun s hs => ⟨le_trans hsb_mem.1 hs.1, hs.2⟩
    refine slitPlane_rotated_variation_abs_le hsb_mem.2 (hgb_c.mono hsubR)
      (fun s hs => hgb_n s (hsubR hs)) (-(Real.pi / 2)) (fun s hs => ?_)
      (hθb_c.mono hsubR) (fun s hs => hθb_l s (hsubR hs))
    rw [hexp_neg_pi2, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      Complex.mem_slitPlane_iff]
    rcases eq_or_lt_of_le hs.1 with h_eq | hgt
    · right
      rw [← h_eq]
      dsimp [gb]
      simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add,
        Complex.div_ofReal_re, planeToC_re]
      exact div_ne_zero hFb_sb_fst_ne (planeToC_norm_pos (hFb_ne s_b hsb_mem)).ne'
    · left
      have hv_lt : (w s).2 < w_b.2 := by
        rw [← hvsb]; exact hv_strict hsb_mem (hsubR hs) hgt
      have hy_neg : (Fb s).2 < 0 := by
        by_cases hnear : ‖planeToC (w s)‖ ≤ 2 * r_star
        · dsimp [Fb]; rw [cutoffShift_near hr_star _ hnear]; simp; linarith
        · push Not at hnear
          have hfar := hcut_far s (hsubR hs) hnear.le
          have hv_neg_s : (w s).2 ≤ -v_cut := by
            rcases le_or_gt 0 ((w s).2) with h0 | h0
            · linarith
            · rw [abs_of_neg h0] at hfar; linarith
          dsimp [Fb, cutoffShift]
          set χ := clamp01 ((3 * r_star - ‖planeToC (w s)‖) / r_star)
          have hχ := clamp01_mem ((3 * r_star - ‖planeToC (w s)‖) / r_star)
          have hχw : |χ * w_b.2| ≤ |w_b.2| := by
            rw [abs_mul, abs_of_nonneg hχ.1]
            exact mul_le_of_le_one_left (abs_nonneg _) hχ.2
          have := (abs_le.mp hχw).1
          change (w s).2 - χ * w_b.2 < 0
          linarith
      have him_neg : (gb s).im < 0 := by
        dsimp [gb]; rw [Complex.div_ofReal_im, planeToC_im]
        exact div_neg_of_neg_of_pos hy_neg (planeToC_norm_pos (hFb_ne s (hsubR hs)))
      have : 0 < -(gb s).im := neg_pos.mpr him_neg
      simpa [Complex.mul_re] using this
  calc |θ_b s_R - θ_b s_L|
      = |(θ_b s_b - θ_b s_L) + (θ_b s_R - θ_b s_b)| := by ring_nf
    _ ≤ |θ_b s_b - θ_b s_L| + |θ_b s_R - θ_b s_b| := abs_add_le _ _
    _ ≤ 4 * Real.pi := by linarith


/-! ### Subsection 5B: Positively Oriented Manifold Flowbox on `BReg S` -/

/-- Global involutive partial homeomorphism `(u, v) ↦ (u, -v)` on `Plane`. -/
private def conjGlobalHomeo : OpenPartialHomeomorph Plane Plane where
  toFun := conjPlane
  invFun := conjPlane
  source := Set.univ
  target := Set.univ
  map_source' := fun _ _ => trivial
  map_target' := fun _ _ => trivial
  left_inv' := fun z _ => by ext <;> simp [conjPlane]
  right_inv' := fun z _ => by ext <;> simp [conjPlane]
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := conjPlane.continuous.continuousOn
  continuousOn_invFun := conjPlane.continuous.continuousOn

/-- Positively oriented local flowbox chart around `b₀ : BReg S` rectifying `Y'` to `(1, 0)`. -/
private structure PosFlowbox (S : SmoothVacuumBlackHoleExterior)
    (Y' : (b : BReg S) → TangentSpace 𝓘(ℝ, Plane) b)
    (hY'_sm : ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
      (fun b => TotalSpace.mk' Plane b (Y' b)))
    (b₀ : BReg S) where
  ψ : OpenPartialHomeomorph (BReg S) Plane
  η : ℝ
  δ_v : ℝ
  η_pos : 0 < η
  δ_v_pos : 0 < δ_v
  b₀_mem : b₀ ∈ ψ.source
  source_sub : ψ.source ⊆ (bregChart b₀).2.posChart.source
  center : ψ b₀ = (0, 0)
  target_eq : ψ.target = Set.Ioo (-η) η ×ˢ Set.Ioo (-δ_v) δ_v
  ψ_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ ψ ψ.source
  symm_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ ψ.symm ψ.target
  orient_equiv : ∀ q ∈ ψ.target, ∃ L : Plane ≃L[ℝ] Plane,
    HasFDerivAt ((bregChart b₀).2.posChart ∘ ψ.symm) (L : Plane →L[ℝ] Plane) q ∧
    0 < detPlane (L : Plane →L[ℝ] Plane)
  flow_rect : ∀ {u₀ v₀ : ℝ} {p : BReg S} {t₀ h : ℝ},
    (u₀, v₀) ∈ ψ.target →
    (t₀, p) ∈ (fundamental_theorem_on_flows hY'_sm).domain →
    (fundamental_theorem_on_flows hY'_sm).flow t₀ p = ψ.symm (u₀, v₀) →
    u₀ + h ∈ Set.Ioo (-η) η →
    (t₀ + h, p) ∈ (fundamental_theorem_on_flows hY'_sm).domain ∧
      (fundamental_theorem_on_flows hY'_sm).flow (t₀ + h) p = ψ.symm (u₀ + h, v₀)
  neg_v_deriv : ∀ {c : ℝ → BReg S} {s₀ : ℝ},
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ c s₀ →
    c s₀ = b₀ →
    areaBReg S b₀ (Y' b₀) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) c s₀ (1 : ℝ)) < 0 →
    ∃ d₂ : ℝ, d₂ < 0 ∧ HasDerivAt (fun s => (ψ (c s)).2) d₂ s₀

private theorem exists_posFlowbox (S : SmoothVacuumBlackHoleExterior)
    (Y' : (b : BReg S) → TangentSpace 𝓘(ℝ, Plane) b)
    (hY'_sm : ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
      (fun b => TotalSpace.mk' Plane b (Y' b)))
    (b₀ : BReg S) (hY'₀ : Y' b₀ ≠ 0) :
    Nonempty (PosFlowbox S Y' hY'_sm b₀) := by
  let C₀ := (bregChart b₀).2
  have hb₀_src : b₀ ∈ C₀.posChart.source := bregChart_mem_posChart_source b₀
  have hC₀_0 : C₀.posChart b₀ = (0, 0) := bregChart_posChart_center b₀
  have h0_tgt : ((0 : ℝ), (0 : ℝ)) ∈ C₀.posChart.target := hC₀_0 ▸ C₀.posChart.map_source hb₀_src
  have hsymm0 : C₀.posChart.symm (0, 0) = b₀ := by rw [← hC₀_0, C₀.posChart.left_inv hb₀_src]
  let V : Plane → Plane :=
    fun y => AtlasConnection.coordinateVelocity C₀.posChart Y' (C₀.posChart.symm y)
  have smV : ContDiffOn ℝ ∞ V C₀.posChart.target := by
    intro y hy
    have hv := AtlasConnection.coordinateVelocity_smooth C₀.posChart C₀.posChart_mem_maximalAtlas
      (C₀.posChart.map_target hy) Y' hY'_sm.contMDiffAt
    exact ((hv.comp y (contMDiffAt_symm_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hy)).contDiffAt).contDiffWithinAt
  have hV0_ne : V (0, 0) ≠ 0 := by
    dsimp [V, AtlasConnection.coordinateVelocity]
    rw [hsymm0]
    intro h0
    exact hY'₀ ((AtlasConnection.mvfderiv_chart_isInvertible C₀.posChart
      C₀.posChart_mem_maximalAtlas hb₀_src).injective (h0.trans (map_zero _).symm))
  obtain ⟨φ₀, η₀, W₀, hη₀_pos, hW₀_open, h0_W₀, h0_src₀, hsrc₀_sub, hφ₀_0, htgt₀,
    hφ₀_cd, hφ₀_symm_cd, hrect_symm₀, hrect₀⟩ :=
    exists_flowbox_of_finrank (E := Plane) (F := ℝ) rfl C₀.posChart.open_target smV h0_tgt hV0_ne
  -- Ensure positive orientation `0 < detPlane (fderiv ℝ φ₁.symm (0, 0))` by optionally composing with `conjGlobalHomeo`!
  have hex_oriented :
      ∃ (φ₁ : OpenPartialHomeomorph Plane Plane) (W₁ : Set ℝ),
        IsOpen W₁ ∧ (0 : ℝ) ∈ W₁ ∧
        ((0 : ℝ), (0 : ℝ)) ∈ φ₁.source ∧ φ₁.source ⊆ C₀.posChart.target ∧
        φ₁ (0, 0) = (0, 0) ∧ φ₁.target = Set.Ioo (-η₀) η₀ ×ˢ W₁ ∧
        ContDiffOn ℝ ∞ (φ₁ : Plane → Plane) φ₁.source ∧
        ContDiffOn ℝ ∞ (φ₁.symm : Plane → Plane) φ₁.target ∧
        (∀ q ∈ φ₁.target, fderiv ℝ (φ₁.symm : Plane → Plane) q (1, 0) = V (φ₁.symm q)) ∧
        (∀ x ∈ φ₁.source, fderiv ℝ (φ₁ : Plane → Plane) x (V x) = (1, 0)) ∧
        0 < detPlane (fderiv ℝ (φ₁.symm : Plane → Plane) (0, 0)) := by
    have h0_tgt_φ₀ : ((0 : ℝ), (0 : ℝ)) ∈ φ₀.target := by rw [htgt₀]; exact ⟨⟨by linarith, by linarith⟩, h0_W₀⟩
    have hfd_s : HasFDerivAt (φ₀.symm : Plane → Plane) (fderiv ℝ (φ₀.symm : Plane → Plane) (0, 0)) (0, 0) :=
      ((hφ₀_symm_cd.contDiffAt (φ₀.open_target.mem_nhds h0_tgt_φ₀)).differentiableAt (by simp)).hasFDerivAt
    have hfd_f : HasFDerivAt (φ₀ : Plane → Plane) (fderiv ℝ (φ₀ : Plane → Plane) (0, 0)) (0, 0) :=
      ((hφ₀_cd.contDiffAt (φ₀.open_source.mem_nhds h0_src₀)).differentiableAt (by simp)).hasFDerivAt
    have hsymm_00 : φ₀.symm (0, 0) = (0, 0) := by
      conv_lhs => rw [← hφ₀_0]
      exact φ₀.left_inv h0_src₀
    have hcomp_id : (fderiv ℝ (φ₀ : Plane → Plane) (0, 0)).comp
        (fderiv ℝ (φ₀.symm : Plane → Plane) (0, 0)) = ContinuousLinearMap.id ℝ Plane := by
      have hfd_f' : HasFDerivAt (φ₀ : Plane → Plane)
          (fderiv ℝ (φ₀ : Plane → Plane) (0, 0)) (φ₀.symm (0, 0)) := by rwa [hsymm_00]
      have hc : HasFDerivAt ((φ₀ : Plane → Plane) ∘ (φ₀.symm : Plane → Plane))
          ((fderiv ℝ (φ₀ : Plane → Plane) (0, 0)).comp (fderiv ℝ (φ₀.symm : Plane → Plane) (0, 0))) (0, 0) :=
        hfd_f'.comp (0, 0) hfd_s
      have hev : ((φ₀ : Plane → Plane) ∘ (φ₀.symm : Plane → Plane)) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] id := by
        filter_upwards [φ₀.open_target.mem_nhds h0_tgt_φ₀] with q hq
        exact φ₀.right_inv hq
      exact hc.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hev)
    have hdet_ne : detPlane (fderiv ℝ (φ₀.symm : Plane → Plane) (0, 0)) ≠ 0 := by
      intro h0
      have := congrArg detPlane hcomp_id
      rw [detPlane_comp, h0, mul_zero, detPlane_id] at this
      exact zero_ne_one this
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · let φ₁ := φ₀.trans conjGlobalHomeo
      let W₁ : Set ℝ := (fun v : ℝ => -v) ⁻¹' W₀
      have hsrc₁ : φ₁.source = φ₀.source := by ext x; simp [φ₁, conjGlobalHomeo]
      have htgt₁ : φ₁.target = Set.Ioo (-η₀) η₀ ×ˢ W₁ := by
        ext ⟨u, v⟩
        simp [φ₁, conjGlobalHomeo, htgt₀, W₁, conjPlane]
      have hcoe₁ : (φ₁ : Plane → Plane) = conjPlane ∘ φ₀ := rfl
      have hsymm_coe₁ : (φ₁.symm : Plane → Plane) = φ₀.symm ∘ conjPlane := rfl
      refine ⟨φ₁, W₁, hW₀_open.preimage continuous_neg, by simpa [W₁] using h0_W₀,
        hsrc₁ ▸ h0_src₀, hsrc₁ ▸ hsrc₀_sub,
        by change conjPlane (φ₀ (0, 0)) = (0, 0); rw [hφ₀_0]; simp,
        htgt₁,
        conjPlane.contDiff.comp_contDiffOn (hsrc₁ ▸ hφ₀_cd),
        by
          rw [hsymm_coe₁]
          exact hφ₀_symm_cd.comp conjPlane.contDiff.contDiffOn (fun q hq => by
            rw [htgt₁] at hq; rw [htgt₀]; exact ⟨hq.1, hq.2⟩),
        ?_, ?_, ?_⟩
      · intro q hq
        have hcq : conjPlane q ∈ φ₀.target := by
          rw [htgt₁] at hq; rw [htgt₀]; exact ⟨hq.1, hq.2⟩
        have hd1 : HasFDerivAt (φ₀.symm : Plane → Plane)
            (fderiv ℝ (φ₀.symm : Plane → Plane) (conjPlane q)) (conjPlane q) :=
          ((hφ₀_symm_cd.contDiffAt (φ₀.open_target.mem_nhds hcq)).differentiableAt (by simp)).hasFDerivAt
        have hcomp := hd1.comp q conjPlane.hasFDerivAt
        rw [hsymm_coe₁, hcomp.fderiv, ContinuousLinearMap.comp_apply]
        have h10 : conjPlane (1, 0) = (1, 0) := by ext <;> simp [conjPlane]
        rw [h10, hrect_symm₀ (conjPlane q) hcq]; rfl
      · intro x hx
        have hx₀ : x ∈ φ₀.source := hsrc₁ ▸ hx
        have hd1 : HasFDerivAt (φ₀ : Plane → Plane) (fderiv ℝ (φ₀ : Plane → Plane) x) x :=
          ((hφ₀_cd.contDiffAt (φ₀.open_source.mem_nhds hx₀)).differentiableAt (by simp)).hasFDerivAt
        have hcomp := conjPlane.hasFDerivAt.comp x hd1
        rw [hcoe₁, hcomp.fderiv, ContinuousLinearMap.comp_apply, hrect₀ x hx₀]
        ext <;> simp [conjPlane]
      · have hcomp := (show HasFDerivAt (φ₀.symm : Plane → Plane)
            (fderiv ℝ (φ₀.symm : Plane → Plane) (conjPlane (0, 0))) (conjPlane (0, 0)) by
              rwa [conjPlane_zero_pair]).comp (0, 0) conjPlane.hasFDerivAt
        rw [hsymm_coe₁, hcomp.fderiv, detPlane_comp, detPlane_conjPlane, conjPlane_zero_pair]
        linarith
    · exact ⟨φ₀, W₀, hW₀_open, h0_W₀, h0_src₀, hsrc₀_sub, hφ₀_0, htgt₀,
        hφ₀_cd, hφ₀_symm_cd, hrect_symm₀, hrect₀, hpos⟩
  obtain ⟨φ₁, W₁, hW₁_open, h0_W₁, h0_src₁, hsrc₁_sub, hφ₁_0, htgt₁,
    hφ₁_cd, hφ₁_symm_cd, hrect_symm₁, hrect₁, hdet₁_pos⟩ := hex_oriented
  -- Shrink to a sub-box `B_box = Ioo (-η) η ×ˢ Ioo (-δ_v) δ_v ⊆ φ₁.target` on which `0 < detPlane (fderiv ℝ φ₁.symm q)`!
  have hdet_cont : ContinuousOn (fun q : Plane => detPlane (fderiv ℝ (φ₁.symm : Plane → Plane) q)) φ₁.target := by
    have hfd_c : ContinuousOn (fderiv ℝ (φ₁.symm : Plane → Plane)) φ₁.target :=
      hφ₁_symm_cd.continuousOn_fderiv_of_isOpen φ₁.open_target (by simp)
    have h10 : ContinuousOn (fun q => fderiv ℝ (φ₁.symm : Plane → Plane) q (1, 0)) φ₁.target :=
      hfd_c.clm_apply continuousOn_const
    have h01 : ContinuousOn (fun q => fderiv ℝ (φ₁.symm : Plane → Plane) q (0, 1)) φ₁.target :=
      hfd_c.clm_apply continuousOn_const
    exact ((continuous_fst.comp_continuousOn h10).mul (continuous_snd.comp_continuousOn h01)).sub
      ((continuous_snd.comp_continuousOn h10).mul (continuous_fst.comp_continuousOn h01))
  have h0_tgt₁ : ((0 : ℝ), (0 : ℝ)) ∈ φ₁.target := by
    rw [htgt₁]; exact ⟨⟨by linarith, by linarith⟩, h0_W₁⟩
  have hpos_nhds :
      (φ₁.target ∩ {q : Plane | 0 < detPlane (fderiv ℝ (φ₁.symm : Plane → Plane) q)}) ∈
        𝓝 ((0 : ℝ), (0 : ℝ)) := by
    refine Filter.inter_mem (φ₁.open_target.mem_nhds h0_tgt₁) ?_
    exact (hdet_cont.continuousAt (φ₁.open_target.mem_nhds h0_tgt₁)).preimage_mem_nhds
      (Ioi_mem_nhds hdet₁_pos)
  obtain ⟨ρ_box, hρ_box_pos, hρ_box_sub⟩ := Metric.mem_nhds_iff.mp hpos_nhds
  let η : ℝ := min (η₀ / 2) (ρ_box / 2)
  let δ_v : ℝ := η
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (half_pos hρ_box_pos)
  let B_box : Set Plane := Set.Ioo (-η) η ×ˢ Set.Ioo (-δ_v) δ_v
  have hB_open : IsOpen B_box := isOpen_Ioo.prod isOpen_Ioo
  have h0_B : ((0 : ℝ), (0 : ℝ)) ∈ B_box := ⟨⟨by linarith, by linarith⟩, ⟨by dsimp [δ_v]; linarith, by dsimp [δ_v]; linarith⟩⟩
  have hB_sub : ∀ q ∈ B_box,
      q ∈ φ₁.target ∧ 0 < detPlane (fderiv ℝ (φ₁.symm : Plane → Plane) q) := by
    intro q ⟨hqu, hqv⟩
    have hd : dist q (0, 0) < ρ_box := by
      rw [dist_eq_norm, show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, sub_zero, Prod.norm_def]
      have h1 : |q.1| < η := abs_lt.mpr hqu
      have h2 : |q.2| < η := abs_lt.mpr hqv
      have h3 : η ≤ ρ_box / 2 := min_le_right _ _
      exact max_lt (by rw [Real.norm_eq_abs]; linarith) (by rw [Real.norm_eq_abs]; linarith)
    exact hρ_box_sub (Metric.mem_ball.mpr hd)
  -- Restrict `φ₁` to target `B_box`, then compose `ψ := C₀.posChart.trans φ_box`!
  let φ_box : OpenPartialHomeomorph Plane Plane :=
    { toFun := φ₁
      invFun := φ₁.symm
      source := φ₁.source ∩ φ₁ ⁻¹' B_box
      target := B_box
      map_source' := fun _ hx => hx.2
      map_target' := fun q hq => ⟨φ₁.map_target (hB_sub q hq).1, by
        change φ₁ (φ₁.symm q) ∈ B_box; rwa [φ₁.right_inv (hB_sub q hq).1]⟩
      left_inv' := fun x hx => φ₁.left_inv hx.1
      right_inv' := fun q hq => φ₁.right_inv (hB_sub q hq).1
      open_source := φ₁.continuousOn.isOpen_inter_preimage φ₁.open_source hB_open
      open_target := hB_open
      continuousOn_toFun := φ₁.continuousOn.mono Set.inter_subset_left
      continuousOn_invFun := φ₁.continuousOn_invFun.mono (fun q hq => (hB_sub q hq).1) }
  let ψ : OpenPartialHomeomorph (BReg S) Plane := C₀.posChart.trans φ_box
  have hψ_src_sub : ψ.source ⊆ C₀.posChart.source := Set.inter_subset_left
  have hb₀_ψ : b₀ ∈ ψ.source := ⟨hb₀_src, by
    change C₀.posChart b₀ ∈ φ_box.source
    rw [hC₀_0]
    exact ⟨h0_src₁, by change φ₁ (0, 0) ∈ B_box; rw [hφ₁_0]; exact h0_B⟩⟩
  have hψ_center : ψ b₀ = (0, 0) := by
    change φ₁ (C₀.posChart b₀) = (0, 0)
    rw [hC₀_0, hφ₁_0]
  have hψ_tgt : ψ.target = B_box := by
    ext q
    change q ∈ B_box ∧ φ₁.symm q ∈ C₀.posChart.target ↔ q ∈ B_box
    exact ⟨fun h => h.1, fun h => ⟨h, hsrc₁_sub (φ₁.map_target (hB_sub q h).1)⟩⟩
  have hψ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ ψ ψ.source := by
    intro b hb
    have hc1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ C₀.posChart b :=
      contMDiffAt_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hb.1
    have hc2 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (φ₁ : Plane → Plane) (C₀.posChart b) :=
      (hφ₁_cd.contDiffAt (φ₁.open_source.mem_nhds hb.2.1)).contMDiffAt
    exact (hc2.comp b hc1).contMDiffWithinAt
  have hψ_symm_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ ψ.symm ψ.target := by
    intro q hq
    have hqB : q ∈ B_box := hψ_tgt ▸ hq
    have hqt₁ : q ∈ φ₁.target := (hB_sub q hqB).1
    have hc1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (φ₁.symm : Plane → Plane) q :=
      (hφ₁_symm_cd.contDiffAt (φ₁.open_target.mem_nhds hqt₁)).contMDiffAt
    have hc2 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ C₀.posChart.symm (φ₁.symm q) :=
      contMDiffAt_symm_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas
        (hsrc₁_sub (φ₁.map_target hqt₁))
    exact (hc2.comp q hc1).contMDiffWithinAt
  have hchart_symm_eq : ∀ q ∈ B_box, C₀.posChart (ψ.symm q) = φ₁.symm q := fun q hq =>
    C₀.posChart.right_inv (hsrc₁_sub (φ₁.map_target (hB_sub q hq).1))
  have horient : ∀ q ∈ ψ.target, ∃ L : Plane ≃L[ℝ] Plane,
      HasFDerivAt (C₀.posChart ∘ ψ.symm) (L : Plane →L[ℝ] Plane) q ∧
      0 < detPlane (L : Plane →L[ℝ] Plane) := by
    intro q hq
    have hqB : q ∈ B_box := hψ_tgt ▸ hq
    obtain ⟨hqt₁, hdet_q⟩ := hB_sub q hqB
    have hxs₁ : φ₁.symm q ∈ φ₁.source := φ₁.map_target hqt₁
    let A : Plane →L[ℝ] Plane := fderiv ℝ (φ₁.symm : Plane → Plane) q
    let B : Plane →L[ℝ] Plane := fderiv ℝ (φ₁ : Plane → Plane) (φ₁.symm q)
    have hA_fd : HasFDerivAt (φ₁.symm : Plane → Plane) A q :=
      ((hφ₁_symm_cd.contDiffAt (φ₁.open_target.mem_nhds hqt₁)).differentiableAt (by simp)).hasFDerivAt
    have hB_fd : HasFDerivAt (φ₁ : Plane → Plane) B (φ₁.symm q) :=
      ((hφ₁_cd.contDiffAt (φ₁.open_source.mem_nhds hxs₁)).differentiableAt (by simp)).hasFDerivAt
    have hBA : B.comp A = ContinuousLinearMap.id ℝ Plane := by
      have hc := hB_fd.comp q hA_fd
      have hev : ((φ₁ : Plane → Plane) ∘ (φ₁.symm : Plane → Plane)) =ᶠ[𝓝 q] id := by
        filter_upwards [φ₁.open_target.mem_nhds hqt₁] with z hz
        exact φ₁.right_inv hz
      exact hc.unique ((hasFDerivAt_id q).congr_of_eventuallyEq hev)
    have hAB : A.comp B = ContinuousLinearMap.id ℝ Plane := by
      have hpt : φ₁ (φ₁.symm q) = q := φ₁.right_inv hqt₁
      have hc := (hpt ▸ hA_fd).comp (φ₁.symm q) hB_fd
      have hev : ((φ₁.symm : Plane → Plane) ∘ (φ₁ : Plane → Plane)) =ᶠ[𝓝 (φ₁.symm q)] id := by
        filter_upwards [φ₁.open_source.mem_nhds hxs₁] with z hz
        exact φ₁.left_inv hz
      exact hc.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hev)
    let L : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.equivOfInverse A B
      (fun x => by simpa using congrArg (fun M => M x) hBA)
      (fun x => by simpa using congrArg (fun M => M x) hAB)
    have hcoe : (L : Plane →L[ℝ] Plane) = A := rfl
    have hev_cs : (C₀.posChart ∘ ψ.symm) =ᶠ[𝓝 q] (φ₁.symm : Plane → Plane) := by
      filter_upwards [hB_open.mem_nhds hqB] with z hz
      exact hchart_symm_eq z hz
    exact ⟨L, (hcoe ▸ hA_fd).congr_of_eventuallyEq hev_cs, hcoe ▸ hdet_q⟩
  -- Flow rectification on `B_box`!
  have hflow_rect : ∀ {u₀ v₀ : ℝ} {p : BReg S} {t₀ h : ℝ},
      (u₀, v₀) ∈ ψ.target →
      (t₀, p) ∈ (fundamental_theorem_on_flows hY'_sm).domain →
      (fundamental_theorem_on_flows hY'_sm).flow t₀ p = ψ.symm (u₀, v₀) →
      u₀ + h ∈ Set.Ioo (-η) η →
      (t₀ + h, p) ∈ (fundamental_theorem_on_flows hY'_sm).domain ∧
        (fundamental_theorem_on_flows hY'_sm).flow (t₀ + h) p = ψ.symm (u₀ + h, v₀) := by
    intro u₀ v₀ p t₀ h hq₀ ht₀ hfp₀ huh
    set F := fundamental_theorem_on_flows hY'_sm
    have hq₀_B : (u₀, v₀) ∈ B_box := hψ_tgt ▸ hq₀
    let J_u : Set ℝ := {s : ℝ | u₀ + s ∈ Set.Ioo (-η) η}
    have hJu_open : IsOpen J_u := isOpen_Ioo.preimage (continuous_const.add continuous_id)
    have hJu_ord : J_u.OrdConnected := by
      have hconv : Convex ℝ J_u :=
        (convex_Ioo (-η) η).translate_preimage_right u₀
      exact hconv.ordConnected
    have h0_Ju : (0 : ℝ) ∈ J_u := by simpa [J_u] using hq₀_B.1
    let γ_loc : ℝ → BReg S := fun s => ψ.symm (u₀ + s, v₀)
    have hγ0 : γ_loc 0 = F.flow t₀ p := by
      dsimp [γ_loc]; rw [add_zero, hfp₀]
    have hγ_int : IsMIntegralCurveOn γ_loc Y' J_u := by
      intro s hs
      have hqs_B : (u₀ + s, v₀) ∈ B_box := ⟨hs, hq₀_B.2⟩
      have hqs_tgt : (u₀ + s, v₀) ∈ ψ.target := hψ_tgt.symm ▸ hqs_B
      have hqs_t1 : (u₀ + s, v₀) ∈ φ₁.target := (hB_sub _ hqs_B).1
      have hγs_src : γ_loc s ∈ C₀.posChart.source := hψ_src_sub (ψ.map_target hqs_tgt)
      have hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ γ_loc s := by
        have hlin : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (fun r : ℝ => (u₀ + r, v₀)) s :=
          ((contDiff_const.add contDiff_id).prodMk contDiff_const).contDiffAt.contMDiffAt
        exact (hψ_symm_sm.contMDiffAt (ψ.open_target.mem_nhds hqs_tgt)).comp s hlin
      have hcd := chart_curve_hasDerivAt
        (contMDiffAt_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hγs_src) hγ_sm
      have hev : (C₀.posChart ∘ γ_loc) =ᶠ[𝓝 s] fun r => φ₁.symm (u₀ + r, v₀) := by
        filter_upwards [hJu_open.mem_nhds hs] with r hr
        exact hchart_symm_eq (u₀ + r, v₀) ⟨hr, hq₀_B.2⟩
      have hrate : HasDerivAt (fun r => φ₁.symm (u₀ + r, v₀)) (V (φ₁.symm (u₀ + s, v₀))) s := by
        have hfd : HasFDerivAt (φ₁.symm : Plane → Plane)
            (fderiv ℝ (φ₁.symm : Plane → Plane) (u₀ + s, v₀)) (u₀ + s, v₀) :=
          ((hφ₁_symm_cd.contDiffAt (φ₁.open_target.mem_nhds hqs_t1)).differentiableAt (by simp)).hasFDerivAt
        have hlin_d : HasDerivAt (fun r : ℝ => (u₀ + r, v₀)) ((1 : ℝ), (0 : ℝ)) s :=
          ((hasDerivAt_id s).const_add u₀).prodMk (hasDerivAt_const s v₀)
        have hcomp := hfd.comp_hasDerivAt s hlin_d
        rwa [hrect_symm₁ (u₀ + s, v₀) hqs_t1] at hcomp
      have hvd := hcd.unique (hrate.congr_of_eventuallyEq hev)
      have hvc : V (φ₁.symm (u₀ + s, v₀)) =
          mvfderiv 𝓘(ℝ, Plane) C₀.posChart (γ_loc s) (Y' (γ_loc s)) := by
        dsimp [V, AtlasConnection.coordinateVelocity, γ_loc]
        rw [← hchart_symm_eq (u₀ + s, v₀) hqs_B, C₀.posChart.left_inv hγs_src]
      have hv : curveVelocity (I := 𝓘(ℝ, Plane)) γ_loc s = Y' (γ_loc s) := by
        apply (AtlasConnection.mvfderiv_chart_isInvertible C₀.posChart
          C₀.posChart_mem_maximalAtlas hγs_src).injective
        exact hvd.trans hvc
      have hdm := (hγ_sm.mdifferentiableAt (by simp)).hasMFDerivAt
      apply HasMFDerivAt.hasMFDerivWithinAt
      convert hdm using 1
      apply ContinuousLinearMap.ext
      intro a
      have heq_a : (a : ℝ) = a • (1 : ℝ) := by simp
      conv_rhs => rw [heq_a, map_smul]
      change a • Y' (γ_loc s) = a • curveVelocity (I := 𝓘(ℝ, Plane)) γ_loc s
      rw [hv]
    obtain ⟨hJ_sub, hJ_eq⟩ := F.maximal hJu_open hJu_ord h0_Ju hγ0 hγ_int
    have hh_dom : (h, F.flow t₀ p) ∈ F.domain := hJ_sub huh
    exact ⟨(F.add_domain ht₀).mp hh_dom, (F.add_value ht₀ hh_dom).trans (hJ_eq huh)⟩
  -- Negative `v`-velocity for negatively crossing curves at `b₀`!
  have hneg_v : ∀ {c : ℝ → BReg S} {s₀ : ℝ},
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ c s₀ →
      c s₀ = b₀ →
      areaBReg S b₀ (Y' b₀) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) c s₀ (1 : ℝ)) < 0 →
      ∃ d₂ : ℝ, d₂ < 0 ∧ HasDerivAt (fun s => (ψ (c s)).2) d₂ s₀ := by
    intro c s₀ hc_sm hcs₀ harea_neg
    have hcs₀_src : c s₀ ∈ C₀.posChart.source := hcs₀.symm ▸ hb₀_src
    have hcd_C₀ : HasDerivAt (C₀.posChart ∘ c)
        (mvfderiv 𝓘(ℝ, Plane) C₀.posChart (c s₀)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) c s₀ (1 : ℝ))) s₀ :=
      chart_curve_hasDerivAt
        (contMDiffAt_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hcs₀_src) hc_sm
    let w_vel : Plane :=
      mvfderiv 𝓘(ℝ, Plane) C₀.posChart b₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) c s₀ (1 : ℝ))
    have hcd_C₀' : HasDerivAt (C₀.posChart ∘ c) w_vel s₀ := by
      convert hcd_C₀ using 1
      subst hcs₀; rfl
    have hfd_φ₁ : HasFDerivAt (φ₁ : Plane → Plane) (fderiv ℝ (φ₁ : Plane → Plane) (0, 0)) (0, 0) :=
      ((hφ₁_cd.contDiffAt (φ₁.open_source.mem_nhds h0_src₁)).differentiableAt (by simp)).hasFDerivAt
    have hpt_c0 : (C₀.posChart ∘ c) s₀ = (0, 0) := by
      change C₀.posChart (c s₀) = (0, 0); rw [hcs₀, hC₀_0]
    have hfd_φ₁' : HasFDerivAt (φ₁ : Plane → Plane)
        (fderiv ℝ (φ₁ : Plane → Plane) (0, 0)) ((C₀.posChart ∘ c) s₀) := by rwa [hpt_c0]
    have hcomp_d : HasDerivAt ((φ₁ : Plane → Plane) ∘ (C₀.posChart ∘ c))
        (fderiv ℝ (φ₁ : Plane → Plane) (0, 0) w_vel) s₀ :=
      hfd_φ₁'.comp_hasDerivAt s₀ hcd_C₀'
    have hev_ψc : (fun s => ψ (c s)) =ᶠ[𝓝 s₀] ((φ₁ : Plane → Plane) ∘ (C₀.posChart ∘ c)) := by
      have hmem : c ⁻¹' ψ.source ∈ 𝓝 s₀ :=
        hc_sm.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds (hcs₀.symm ▸ hb₀_ψ))
      filter_upwards [hmem] with s _
      rfl
    have hd_ψ : HasDerivAt (fun s => ψ (c s)) (fderiv ℝ (φ₁ : Plane → Plane) (0, 0) w_vel) s₀ :=
      hcomp_d.congr_of_eventuallyEq hev_ψc
    have hd_snd : HasDerivAt (fun s => (ψ (c s)).2)
        ((fderiv ℝ (φ₁ : Plane → Plane) (0, 0) w_vel).2) s₀ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s₀ hd_ψ
    -- Compute sign of `(fderiv ℝ φ₁ (0, 0) w_vel).2` using `areaBReg_posChart_eq` and `stdAreaPlane_comp`!
    have harea_eq := areaBReg_posChart_eq C₀ hb₀_src (Y' b₀)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) c s₀ (1 : ℝ))
    rw [harea_eq] at harea_neg
    have hα_pos : 0 < Real.sqrt (riemDetInPosChart C₀ (C₀.posChart b₀)) :=
      Real.sqrt_pos.mpr (riemDetInPosChart_pos C₀ (C₀.posChart.map_source hb₀_src))
    have hV0_eq : V (0, 0) = mvfderiv 𝓘(ℝ, Plane) C₀.posChart b₀ (Y' b₀) := by
      dsimp [V, AtlasConnection.coordinateVelocity]; rw [hsymm0]
    have hstd_neg : stdAreaPlane (V (0, 0)) w_vel < 0 := by
      rw [hV0_eq]
      exact neg_of_mul_neg_right harea_neg hα_pos.le
    -- `detPlane (fderiv ℝ φ₁ (0, 0)) > 0` because `fderiv ℝ φ₁ (0, 0) ∘ fderiv ℝ φ₁.symm (0, 0) = id`!
    have hfd_s₁ : HasFDerivAt (φ₁.symm : Plane → Plane)
        (fderiv ℝ (φ₁.symm : Plane → Plane) (0, 0)) (0, 0) :=
      ((hφ₁_symm_cd.contDiffAt (φ₁.open_target.mem_nhds h0_tgt₁)).differentiableAt (by simp)).hasFDerivAt
    have hsymm1_0 : φ₁.symm (0, 0) = (0, 0) := by
      conv_lhs => rw [← hφ₁_0]
      exact φ₁.left_inv h0_src₁
    have hcomp_id₁ : (fderiv ℝ (φ₁ : Plane → Plane) (0, 0)).comp
        (fderiv ℝ (φ₁.symm : Plane → Plane) (0, 0)) = ContinuousLinearMap.id ℝ Plane := by
      have hfd_φ₁_0 : HasFDerivAt (φ₁ : Plane → Plane)
          (fderiv ℝ (φ₁ : Plane → Plane) (0, 0)) (φ₁.symm (0, 0)) := by rwa [hsymm1_0]
      have hc := hfd_φ₁_0.comp (0, 0) hfd_s₁
      have hev : ((φ₁ : Plane → Plane) ∘ (φ₁.symm : Plane → Plane)) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] id := by
        filter_upwards [φ₁.open_target.mem_nhds h0_tgt₁] with q hq
        exact φ₁.right_inv hq
      exact hc.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hev)
    have hdet_f₁_pos : 0 < detPlane (fderiv ℝ (φ₁ : Plane → Plane) (0, 0)) := by
      have hmul := congrArg detPlane hcomp_id₁
      rw [detPlane_comp, detPlane_id] at hmul
      nlinarith [hdet₁_pos]
    have hpush := stdAreaPlane_comp (fderiv ℝ (φ₁ : Plane → Plane) (0, 0)) (V (0, 0)) w_vel
    rw [hrect₁ (0, 0) h0_src₁, stdAreaPlane_apply] at hpush
    simp only [one_mul, zero_mul, sub_zero] at hpush
    exact ⟨(fderiv ℝ (φ₁ : Plane → Plane) (0, 0) w_vel).2,
      by rw [hpush]; exact mul_neg_of_pos_of_neg hdet_f₁_pos hstd_neg,
      hd_snd⟩
  exact ⟨{
    ψ := ψ
    η := η
    δ_v := δ_v
    η_pos := hη_pos
    δ_v_pos := hη_pos
    b₀_mem := hb₀_ψ
    source_sub := hψ_src_sub
    center := hψ_center
    target_eq := hψ_tgt
    ψ_smooth := hψ_sm
    symm_smooth := hψ_symm_sm
    orient_equiv := horient
    flow_rect := hflow_rect
    neg_v_deriv := hneg_v }⟩

end FlowboxWindingObstruction

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
