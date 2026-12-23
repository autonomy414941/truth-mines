module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualLocalityMatrixProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutFourier
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology NNReal SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWPointJetsComplex OSWPositiveFrequencyUniqueness

namespace OSWActualLocalityMatrix

private theorem matrixHol_norm {F : ScalarFamily} (h : ReflectedOSTimeData F) (u v : Hilb h)
    {z : ℂ} (hz : 0≤z.im) : ‖matrixHol h u v z‖ ≤ ‖u‖*‖v‖ := by
  have hArg : -I*z∈closedHalf := by change 0≤(-I*z).re; simpa [Complex.mul_re] using hz
  have hNorm : ‖intrinsicHol h (-I*z) v‖≤‖v‖ :=
    ((intrinsicHol h (-I*z)).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((intrinsicHol_semigroup h).1 _ hArg))
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))

/-- A projectively summable expansion into actual OS Hilbert matrix
elements has one bounded analytic upper-half-plane continuation. -/
theorem intrinsic_matrixHol_summation {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {ι : Type*} (c : ι→ℂ) (u v : ι→Hilb h)
    (hCost : Summable (fun i=>‖c i‖*(‖u i‖*‖v i‖))) :
    ∃ D : ℂ→ℂ, ContinuousOn D {z|0≤z.im} ∧ DifferentiableOn ℂ D {z|0<z.im} ∧
      ∀ t : ℝ,D t=∑' i,c i*inner ℂ (u i) (intrinsicPhysicalTime h t (v i)) := by
  let A (i : ι) (z : ℂ) := c i * matrixHol h (u i) (v i) z
  have hB (i : ι) (z : ℂ) (hz : 0≤z.im) : ‖A i z‖≤‖c i‖*(‖u i‖*‖v i‖) := by
    rw [show A i z=c i*matrixHol h (u i) (v i) z from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left (matrixHol_norm h _ _ hz) (norm_nonneg _)
  refine ⟨fun z=>∑' i,A i z,?_,?_,fun _=>rfl⟩
  · exact continuousOn_tsum (fun i=>continuousOn_const.mul (matrixHol_cont h (u i) (v i))) hCost hB
  · exact Complex.differentiableOn_tsum_of_summable_norm hCost
      (fun i=>(differentiable_const (c i)).differentiableOn.mul (matrixHol_hol h (u i) (v i)))
      (isOpen_lt continuous_const Complex.continuous_im) (fun i z hz=>hB i z hz.le)

end OSWActualLocalityMatrix
