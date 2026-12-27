module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A variance bound from sparse local dual tests

A dual to a local observable is allowed to have unnormalized diagonal
pairing. Only a lower bound on the pairing and an upper bound on its
second moment relative to the pairing are needed. The overlap lists need
not be symmetric.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SparseTestVariance

open _root_.MeasureTheory

variable {ι : Type*} [Fintype ι] {A : ι → Finset ι} {D : ℕ}

/-- Row sparsity and symmetry of the Gram matrix suffice. -/
theorem matrix (hd : ∀ i, (A i).card ≤ D) {g : ι → ι → ℝ}
    (hs : ∀ i j, g i j = g j i) (hz : ∀ i j, i ∉ A j → g i j = 0)
    (hp : ∀ i, 0 ≤ g i i) (hcs : ∀ i j, 2*g i j ≤ g i i + g j j) :
    ∑ i, ∑ j, g i j ≤ D * ∑ i, g i i := by
  classical
  let v (i j : ι) := if j ∈ A i then g i i else 0
  have hv (i j : ι) : 0 ≤ v i j := by unfold v; split <;> simp [hp]
  have h1 (i j : ι) : 2*g i j ≤ v i j + v j i := by
    by_cases hi : i ∈ A j
    · by_cases hj : j ∈ A i
      · simpa [v,hi,hj] using hcs i j
      rw [hs i j, hz j i hj, mul_zero]
      exact add_nonneg (hv i j) (hv j i)
    rw [hz i j hi, mul_zero]
    exact add_nonneg (hv i j) (hv j i)
  have h2 : 2 * ∑ i, ∑ j, g i j ≤ ∑ i, ∑ j, (v i j + v j i) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
  simp only [Finset.sum_add_distrib] at h2
  rw [Finset.sum_comm (f := fun i j => v j i)] at h2
  have h3 : ∑ i, ∑ j, v i j ≤ D * ∑ i, g i i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [v, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd i) (hp i)
  linarith only [h2,h3]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem int {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem gram (hd : ∀ i, (A i).card ≤ D) {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i))
    (hz : ∀ i j, i ∉ A j → ∫ x, f i x * f j x ∂μ = 0) :
    (∫ x, (∑ i, f i x)^2 ∂μ) ≤ D * ∑ i, ∫ x, f i x ^ 2 ∂μ := by
  let g (i j : ι) := ∫ x, f i x * f j x ∂μ
  have hg (i j : ι) : g i j = g j i := by simp only [g,mul_comm (f i _) (f j _)]
  have hu (i : ι) : 0 ≤ g i i := integral_nonneg fun _ => mul_self_nonneg _
  have ht (i j : ι) : 2*g i j ≤ g i i + g j j := by
    unfold g
    erw [← integral_const_mul, ← integral_add (int ((hf i).mul (hf i)))
      (int ((hf j).mul (hf j)))]
    apply integral_mono (int (continuous_const.mul ((hf i).mul (hf j))))
      (int (((hf i).mul (hf i)).add ((hf j).mul (hf j))))
    intro x
    simp only [Pi.add_apply, Pi.mul_apply]
    nlinarith only [sq_nonneg (f i x - f j x)]
  have he : (∫ x, (∑ i, f i x)^2 ∂μ) = ∑ i, ∑ j, g i j := by
    simp only [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ (f := fun i x => ∑ j, f i x * f j x) (fun i _ =>
      int (continuous_finsetSum _ fun j _ => (hf i).mul (hf j)))]
    exact Finset.sum_congr rfl fun i _ =>
      integral_finsetSum _ (fun j _ => int ((hf i).mul (hf j)))
  rw [he]
  simpa only [g, sq] using matrix hd hg hz hu ht

/-- The diagonal pairings are encoded by the terms d i. -/
theorem bound (hd : ∀ i, (A i).card ≤ D) (hD : 0 < D)
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i))
    (hz : ∀ i j, i ∉ A j → ∫ x, f i x * f j x ∂μ = 0)
    {K : ℝ} (hK : 0 < K) {d : ι → ℝ}
    (h2 : ∀ i, ∫ x, f i x ^ 2 ∂μ ≤ K * d i)
    {F : X → ℝ} (hF : Continuous F) (hc : ∀ i, ∫ x, f i x * F x ∂μ = d i) :
    ∑ i, d i ≤ (D*K) * ∫ x, F x ^ 2 ∂μ := by
  let H := fun x => ∑ i, f i x
  let y : ℝ := D*K
  have hy : 0 < y := by unfold y; positivity
  have hH : Continuous H := continuous_finsetSum _ fun i _ => hf i
  have he : ∫ x, H x * F x ∂μ = ∑ i, d i := by
    simp only [H,Finset.sum_mul]
    rw [integral_finsetSum _ (f := fun i x => f i x * F x) (fun i _ => int ((hf i).mul hF))]
    simp_rw [hc]
  have hg : (∫ x, H x ^ 2 ∂μ) ≤ y * ∑ i, d i := by
    unfold y
    rw [mul_assoc, Finset.mul_sum]
    exact (gram hd hf hz).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => h2 i) (by positivity))
  have ha : (2*y) * ∫ x, H x * F x ∂μ ≤
      (∫ x, H x ^ 2 ∂μ) + y^2 * ∫ x, F x ^ 2 ∂μ := by
    erw [← integral_const_mul, ← integral_const_mul, ← integral_add (int (hH.pow 2))
      (int (continuous_const.mul (hF.pow 2)))]
    apply integral_mono (int (continuous_const.mul (hH.mul hF)))
      (int ((hH.pow 2).add (continuous_const.mul (hF.pow 2))))
    intro x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    nlinarith only [sq_nonneg (H x - y*F x)]
  rw [he] at ha
  change _ ≤ y * _
  apply le_of_mul_le_mul_left _ hy
  linarith only [hg,ha]

end TruthMines.Core.MeasureTheory.GaugeTheory.SparseTestVariance
