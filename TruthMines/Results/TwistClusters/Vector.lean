module

public import TruthMines.Results.TwistClusters.Statement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Finite Euclidean norms indexed by a selected family -/

variable {ι : Type*} {S : Finset ι}

def vec (S : Finset ι) (f : ι → ℂ) : EuclideanSpace ℂ S :=
  WithLp.toLp 2 fun x : S => f x

@[simp] theorem vec_coord (S : Finset ι) (f : ι → ℂ) (i : S) :
    (vec S f) i = f i := rfl

theorem vec_sq (S : Finset ι) (f : ι → ℂ) :
    ‖vec S f‖ ^ 2 = ∑ i ∈ S, ‖f i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_coe_sort S (fun i => ‖f i‖ ^ 2)

theorem vec_diff {f : ι → ℂ → ℂ} (hf : ∀ i ∈ S, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z => vec S (fun i => f i z)) :=
  (differentiable_piLp 2).mpr fun i => hf _ i.property

theorem vec_mul_le {f g : ι → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ S, ‖f i‖ ≤ C * ‖g i‖) :
    ‖vec S f‖ ≤ C * ‖vec S g‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,vec_sq,vec_sq,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i hi) 2

theorem vec_const_le {f : ι → ℂ} {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hs : (S.card : ℝ) ≤ Q ^ 2) (h : ∀ i ∈ S, ‖f i‖ ≤ C) :
    ‖vec S f‖ ≤ Q * C := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [vec_sq, mul_pow]
  refine (sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h i hi) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

theorem vec_sub (S : Finset ι) (f g : ι → ℂ) :
    vec S (fun i => f i - g i) = vec S f - vec S g := rfl

theorem vec_smul (S : Finset ι) (c : ℂ) (f : ι → ℂ) :
    vec S (fun i => c * f i) = c • vec S f := rfl

theorem vec_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ι → ℂ} (h : Integrable (fun t => vec S (f t)) μ) :
    vec S (fun i => ∫ t, f t i ∂μ) = ∫ t, vec S (f t) ∂μ := by
  ext i : 1
  exact (EuclideanSpace.proj i).integral_comp_comm h

end TruthMines.Results.TwistClusters
