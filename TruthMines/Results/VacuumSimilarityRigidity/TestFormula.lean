module

public import TruthMines.Results.VacuumSimilarityRigidity.ComponentFormula
public import TruthMines.Results.VacuumSimilarityRigidity.Pairings
import Mathlib.Tactic.Abel

/-! # Local integration by parts and the exact weak curvature formula -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Core.Analysis
local notation "μ" => (volume.restrict patch)
local notation "test" => IsC1TestOn (Metric.ball (0 : V) 1)

/-- No smoothness is demanded outside the chart. -/
def PatchC1 (g : V → ℝ) : Prop := ∀ x ∈ patch, ContDiffAt ℝ 1 g x

variable {f ψ : V → ℝ}

theorem PatchC1.cont (hf : PatchC1 f) : ContinuousOn f patch :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt

theorem PatchC1.diff (hf : PatchC1 f) (v : V) :
    ContinuousOn (fun x => fderiv ℝ f x v) patch := by
  intro x hx
  exact (((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply
    continuousAt_const).continuousWithinAt

private theorem test_product (hf : PatchC1 f) (hψ : test ψ) : test (f * ψ) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hψ.2.1.mul_left,
    tsupport_mul_subset_right.trans hψ.2.2⟩
  intro x
  by_cases h : x ∈ patch
  · exact (hf x h).mul hψ.1.contDiffAt
  have hx : x ∉ tsupport ψ := mt (fun e => Metric.ball_subset_closedBall (hψ.2.2 e)) h
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [locally_zero hx] with y hy
  rw [Pi.mul_apply, hy, mul_zero]

/-- Test against a derivative without extending the connection globally. -/
theorem patch_ibp (hf : PatchC1 f) (hψ : test ψ) (v : V) :
    (∫ x in patch, fderiv ℝ f x v * ψ x) = -(∫ x in patch, f x * fderiv ℝ ψ x v) := by
  have h := test_product hf hψ
  have zero : (∫ x in patch, fderiv ℝ (f*ψ) x v) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h.integral_fderiv_eq_zero]
    intro x hx
    have he : x ∉ tsupport (f*ψ) := mt (fun e => Metric.ball_subset_closedBall (h.2.2 e)) hx
    rw [fderiv_of_notMem_tsupport ℝ he, zero_apply]
  have hi : Integrable (fun x => f x * fderiv ℝ ψ x v) μ :=
    (hf.cont.mul (hψ.continuous_fderiv_apply v).continuousOn).integrableOn_compact compact_patch
  have hj : Integrable (fun x => fderiv ℝ f x v * ψ x) μ :=
    ((hf.diff v).mul hψ.1.continuous.continuousOn).integrableOn_compact compact_patch
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← integral_add hj hi, ← zero]
  refine setIntegral_congr_fun measurable_patch fun x hx => ?_
  rw [fderiv_mul ((hf x hx).differentiableAt one_ne_zero) (hψ.1.differentiable one_ne_zero x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [mul_comm _ (ψ x), add_comm]

theorem weak_curvature_integral (A : Symbols) (hA : ∀ a i b, PatchC1 (A a i b))
    (a b i j : Fin 4) (hψ : test ψ) :
    weakCurvature A a b i j ψ = ∫ x in patch, classicalCurvature A a b i j x * ψ x := by
  let u (i j : Fin 4) (x : V) := fderiv ℝ (A a j b) x (axes i) * ψ x
  let v (i j m : Fin 4) (x : V) := A m j b x * A a i m x * ψ x
  have hu (k l : Fin 4) : Integrable (u k l) μ :=
    (((hA a l b).diff (axes k)).mul hψ.1.continuous.continuousOn).integrableOn_compact compact_patch
  have hv (k l m : Fin 4) : Integrable (v k l m) μ :=
    (((hA m l b).cont.mul (hA a k m).cont).mul
      hψ.1.continuous.continuousOn).integrableOn_compact compact_patch
  let w (m : Fin 4) := v i j m - v j i m
  have hw (m : Fin 4) : Integrable (w m) μ := (hv i j m).sub (hv j i m)
  have he : (fun x => classicalCurvature A a b i j x * ψ x) =
      fun x => (u i j x - u j i x) + ∑ m, w m x := by
    funext x
    simp only [classicalCurvature, add_mul, Finset.sum_mul, sub_mul, w, u, v, Pi.sub_apply]
  rw [he, integral_add (f := fun x => u i j x - u j i x) ((hu i j).sub (hu j i))
    (integrable_finsetSum Finset.univ (fun m _ => hw m)), integral_sub (hu i j) (hu j i),
    integral_finsetSum _ (fun m _ => hw m)]
  unfold weakCurvature
  congr 1
  · unfold u
    rw [patch_ibp (hA a j b) hψ, patch_ibp (hA a i b) hψ]
    abel
  · refine Finset.sum_congr rfl fun m _ => ?_
    exact (integral_sub (hv i j m) (hv j i m)).symm

end TruthMines.Results.VacuumSimilarityRigidity
