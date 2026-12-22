module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.Basic

/-!
# Finite interpolation of a continuous kernel

A compact Hausdorff space admits a finite continuous partition of
unity whose barycentric interpolation of any continuous kernel
approximates it uniformly. In the compact-group positivity argument
the finite kernel values form the genuine positive Gram matrix.
-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

omit [T2Space X] in
/-- Control a continuous kernel uniformly on the product of two of the
chosen neighborhoods, using the same neighborhoods for both arguments. -/
theorem exists_openKernelNeighborhoods (K : C(X × X, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : X → Set X, (∀ x, IsOpen (U x)) ∧ (∀ x, x ∈ U x) ∧
      ∀ ⦃x y a b : X⦄, x ∈ U a → y ∈ U b → ‖K (x,y) - K (a,b)‖ ≤ ε := by
  let P : C(X, C(X, ℂ)) := ContinuousMap.curry K
  let Q : C(X, C(X, ℂ)) := ContinuousMap.curry (K.comp ⟨Prod.swap, continuous_swap⟩)
  let U (x : X) : Set X := {y | dist (P y) (P x) < ε / 2 ∧ dist (Q y) (Q x) < ε / 2}
  have hU (x : X) : IsOpen (U x) :=
    (isOpen_lt (P.continuous.dist continuous_const) continuous_const).inter
      (isOpen_lt (Q.continuous.dist continuous_const) continuous_const)
  have hxU (x : X) : x ∈ U x := by
    change dist (P x) (P x) < ε / 2 ∧ dist (Q x) (Q x) < ε / 2
    rw [dist_self, dist_self]
    exact ⟨by positivity, by positivity⟩
  refine ⟨U, hU, hxU, fun {x y a b} hx hy => ?_⟩
  have h₁ : dist (K (x,y)) (K (a,y)) < ε / 2 := by
    rw [dist_eq_norm]
    change ‖(P x - P a) y‖ < ε / 2
    exact ((P x - P a).norm_coe_le_norm y).trans_lt
      (by simpa only [dist_eq_norm] using hx.1)
  have h₂ : dist (K (a,y)) (K (a,b)) < ε / 2 := by
    rw [dist_eq_norm]
    change ‖(Q y - Q b) a‖ < ε / 2
    exact ((Q y - Q b).norm_coe_le_norm a).trans_lt
      (by simpa only [dist_eq_norm] using hy.2)
  rw [← dist_eq_norm]
  exact (dist_triangle _ (K (a,y)) _).trans (by linarith)

theorem exists_finiteKernelQuadrature (K : C(X × X, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (φ : s → C(X, ℝ)),
      (∀ i x, 0 ≤ φ i x) ∧ (∀ x, ∑ i, φ i x = 1) ∧
      ∀ x y, ‖K (x,y) - ∑ i, ∑ j, ((φ i x * φ j y : ℝ) : ℂ) * K (i.val,j.val)‖ ≤ ε := by
  classical
  obtain ⟨U, hU, hxU, hcontrol⟩ := exists_openKernelNeighborhoods K hε
  have hcover : (Set.univ : Set X) ⊆ ⋃ x, U x :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let V (i : s) := U i.val
  have hV : (Set.univ : Set X) ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨his, hix⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i,his⟩, hix⟩
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V
    (fun i => hU i.val) hV
  let φ : s → C(X, ℝ) := p.toFun
  have hnon (i : s) (x : X) : 0 ≤ φ i x := p.nonneg i x
  have hsum (x : X) : ∑ i, φ i x = 1 := by
    change (∑ i, p i x) = 1
    simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one (Set.mem_univ x)
  refine ⟨s, φ, hnon, hsum, ?_⟩
  intro x y
  let c (i j : s) : ℝ := φ i x * φ j y
  have hcn (i j : s) : 0 ≤ c i j := mul_nonneg (hnon i x) (hnon j y)
  have hcs : ∑ i, ∑ j, c i j = 1 := by
    simp only [c, ← Finset.mul_sum, hsum, mul_one]
  have hcsC : ∑ i, ∑ j, (c i j : ℂ) = 1 := by exact_mod_cast hcs
  have hdiff : K (x,y) - ∑ i, ∑ j, (c i j : ℂ) * K (i.val,j.val) =
      ∑ i, ∑ j, (c i j : ℂ) * (K (x,y) - K (i.val,j.val)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_mul]
    rw [hcsC, one_mul]
  rw [hdiff]
  calc
    ‖∑ i, ∑ j, (c i j : ℂ) * (K (x,y) - K (i.val,j.val))‖ ≤
        ∑ i, ∑ j, ‖(c i j : ℂ) * (K (x,y) - K (i.val,j.val))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, c i j * ε := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hix : φ i x = 0
      · simp [c, hix]
      by_cases hjy : φ j y = 0
      · simp [c, hjy]
      have hix' : x ∈ U i.val := hp i (subset_tsupport _ hix)
      have hjy' : y ∈ U j.val := hp j (subset_tsupport _ hjy)
      have he := hcontrol hix' hjy'
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcn i j)]
      exact mul_le_mul_of_nonneg_left he (hcn i j)
    _ = ε := by simp only [← Finset.sum_mul, hcs, one_mul]

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
