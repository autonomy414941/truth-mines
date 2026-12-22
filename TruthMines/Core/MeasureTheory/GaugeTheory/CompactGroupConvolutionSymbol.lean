module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupConvolutionCStar

/-!
# The integrated Fourier matrix of a continuous kernel

The symbol is `∫ f(g) ρ(g) dg`, for the right translation convention
`F(x) ↦ F(xg)`. The same matrix acts on the column coordinates in
every row of the Peter–Weyl block.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G]

def irrepActionCLM (a : IrrepClass G) (g : G) : IrrepCarrier a →L[ℂ] IrrepCarrier a :=
  (euclideanMatrixRep a.representative.matrices g).toContinuousLinearMap

theorem irrepActionCLM_apply_coordinates (a : IrrepClass G) (g : G) (x : IrrepCarrier a)
    (i : Fin a.dimension) :
    irrepActionCLM a g x i = ∑ j, (a.representative.matrices g).1 i j * x j := rfl

theorem continuous_irrepActionCLM (a : IrrepClass G) : Continuous (irrepActionCLM a) := by
  let L : Matrix (Fin a.dimension) (Fin a.dimension) ℂ ≃ₗ[ℂ]
      (IrrepCarrier a →L[ℂ] IrrepCarrier a) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  change Continuous (fun g : G => L (a.representative.matrices g).1)
  exact L.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_subtype_val.comp a.representative.continuous_matrices)

theorem norm_irrepActionCLM_apply (a : IrrepClass G) (g : G) (x : IrrepCarrier a) :
    ‖irrepActionCLM a g x‖ = ‖x‖ := by
  have h : ⟪irrepActionCLM a g x, irrepActionCLM a g x⟫_ℂ = ⟪x,x⟫_ℂ :=
    euclideanMatrixRep_preservesInner a.representative.matrices g x x
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (irrepActionCLM a g x),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) x, h]

theorem norm_irrepActionCLM_le_one (a : IrrepClass G) (g : G) : ‖irrepActionCLM a g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [norm_irrepActionCLM_apply, one_mul])

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ]

private theorem integrable_fourierIrrep (f : C(G, ℂ)) (a : IrrepClass G) :
    Integrable (fun g => f g • irrepActionCLM a g) μ :=
  (f.continuous.smul (continuous_irrepActionCLM a)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def fourierIrrepBlock (f : C(G, ℂ)) (a : IrrepClass G) :
    IrrepCarrier a →L[ℂ] IrrepCarrier a :=
  ∫ g, f g • irrepActionCLM a g ∂μ

theorem fourierIrrepBlock_apply (f : C(G, ℂ)) (a : IrrepClass G) (v : IrrepCarrier a) :
    fourierIrrepBlock μ f a v = ∫ g, f g • irrepActionCLM a g v ∂μ := by
  let ev := ContinuousLinearMap.apply ℂ (IrrepCarrier a) v
  change ev (∫ g, f g • irrepActionCLM a g ∂μ) = _
  rw [← ev.integral_comp_comm (integrable_fourierIrrep μ f a)]
  rfl

theorem norm_fourierIrrepBlock_le (f : C(G, ℂ)) (a : IrrepClass G) :
    ‖fourierIrrepBlock μ f a‖ ≤ ‖f‖ := by
  unfold fourierIrrepBlock
  apply (norm_integral_le_integral_norm _).trans
  calc
    (∫ g, ‖f g • irrepActionCLM a g‖ ∂μ) ≤ ∫ _ : G, ‖f‖ ∂μ :=
      integral_mono (integrable_fourierIrrep μ f a).norm (integrable_const _) (fun g => by
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (norm_irrepActionCLM_le_one a g) (norm_nonneg _)).trans
          (by simpa using f.norm_coe_le_norm g))
    _ = ‖f‖ := by simp

def compactGroupFourierSymbol (f : C(G, ℂ)) : CompactDualLinf G :=
  ⟨fourierIrrepBlock μ f, memℓp_infty_iff.mpr ⟨‖f‖, by
    rintro _ ⟨a,rfl⟩
    exact norm_fourierIrrepBlock_le μ f a⟩⟩

@[simp] theorem compactGroupFourierSymbol_apply (f : C(G, ℂ)) (a : IrrepClass G) :
    compactGroupFourierSymbol μ f a = fourierIrrepBlock μ f a :=
  rfl

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_irrep_apply (a : IrrepClass G) (x : IrrepCarrier a) :
    Continuous (fun g => irrepActionCLM a g x) :=
  (ContinuousLinearMap.apply ℂ (IrrepCarrier a) x).continuous.comp (continuous_irrepActionCLM a)

theorem integrable_fourierIrrep_apply (f : C(G, ℂ)) (a : IrrepClass G)
    (v : IrrepCarrier a) : Integrable (fun g => f g • irrepActionCLM a g v) μ :=
  (f.continuous.smul (continuous_irrep_apply a v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem fourierIrrepBlock_entry (f : C(G, ℂ)) (a : IrrepClass G) (i j : Fin a.dimension) :
    fourierIrrepBlock μ f a (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i =
      ∫ g, f g * (a.representative.matrices g).1 i j ∂μ := by
  let P₀ : IrrepCarrier a →ₗ[ℂ] ℂ :=
    (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℂ (Fin a.dimension → ℂ)).toLinearMap
  let P : IrrepCarrier a →L[ℂ] ℂ := P₀.toContinuousLinearMap
  rw [fourierIrrepBlock_apply]
  change P (∫ g, f g • irrepActionCLM a g (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) ∂μ) = _
  rw [← P.integral_comp_comm (integrable_fourierIrrep_apply μ f a _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change f g * irrepActionCLM a g (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i = _
  rw [irrepActionCLM_apply_coordinates]
  simp [EuclideanSpace.basisFun_apply, Finset.sum_ite_eq']

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
