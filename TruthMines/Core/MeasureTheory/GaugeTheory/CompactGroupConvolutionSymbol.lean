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

omit [CompactSpace G] [IsProbabilityMeasure μ] in
/-- Integrability of a Haar Fourier kernel needs only an integrable scalar function. -/
theorem integrable_fourierIrrepKernel {f : G → ℂ} (hf : Integrable f μ) (a : IrrepClass G) :
    Integrable (fun g => f g • irrepActionCLM a g) μ := by
  apply hf.norm.mono'
  · exact hf.aestronglyMeasurable.smul ((continuous_irrepActionCLM a).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall (fun g => ?_)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_irrepActionCLM_le_one a g) (norm_nonneg _)).trans_eq (mul_one _)

/-- The actual Fourier block of a scalar function. The non-adjoint convention
agrees with the existing right-translation action. The Bochner integral is
meaningful for any integrable kernel. -/
def fourierIrrepBlockOfFunction (f : G → ℂ) (a : IrrepClass G) :
    IrrepCarrier a →L[ℂ] IrrepCarrier a :=
  ∫ g, f g • irrepActionCLM a g ∂μ

/-- Fourier blocks on continuous kernels, with the original continuous-map API. -/
def fourierIrrepBlock (f : C(G, ℂ)) (a : IrrepClass G) :
    IrrepCarrier a →L[ℂ] IrrepCarrier a :=
  fourierIrrepBlockOfFunction μ f a

omit [CompactSpace G] [IsProbabilityMeasure μ] in
theorem fourierIrrepBlock_apply_of_integrable {f : G → ℂ} (hf : Integrable f μ)
    (a : IrrepClass G) (v : IrrepCarrier a) :
    fourierIrrepBlockOfFunction μ f a v = ∫ g, f g • irrepActionCLM a g v ∂μ := by
  let ev := ContinuousLinearMap.apply ℂ (IrrepCarrier a) v
  change ev (∫ g, f g • irrepActionCLM a g ∂μ) = _
  rw [← ev.integral_comp_comm (integrable_fourierIrrepKernel μ hf a)]
  rfl

theorem fourierIrrepBlock_apply (f : C(G, ℂ)) (a : IrrepClass G) (v : IrrepCarrier a) :
    fourierIrrepBlock μ f a v = ∫ g, f g • irrepActionCLM a g v ∂μ :=
  fourierIrrepBlock_apply_of_integrable μ
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) a v

omit [CompactSpace G] [IsProbabilityMeasure μ] in
theorem norm_fourierIrrepBlock_le_integral_norm {f : G → ℂ} (a : IrrepClass G) (hf : Integrable f μ) :
    ‖fourierIrrepBlockOfFunction μ f a‖ ≤ ∫ g, ‖f g‖ ∂μ := by
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (integrable_fourierIrrepKernel μ hf a).norm hf.norm
  intro g
  change ‖f g • irrepActionCLM a g‖ ≤ ‖f g‖
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (norm_irrepActionCLM_le_one a g) (norm_nonneg _)).trans_eq (mul_one _)

theorem norm_fourierIrrepBlock_le (f : C(G, ℂ)) (a : IrrepClass G) :
    ‖fourierIrrepBlock μ f a‖ ≤ ‖f‖ := by
  have hf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (norm_fourierIrrepBlock_le_integral_norm μ a hf).trans ?_
  calc
    _ ≤ ∫ _ : G, ‖f‖ ∂μ :=
      integral_mono hf.norm (integrable_const _) (fun g => f.norm_coe_le_norm g)
    _ = ‖f‖ := by simp

/-- The actual bounded Fourier symbol of an arbitrary integrable kernel. -/
def integrableFourierSymbol (f : G → ℂ) (hf : Integrable f μ) : CompactDualLinf G :=
  ⟨fourierIrrepBlockOfFunction μ f, memℓp_infty_iff.mpr ⟨∫ g, ‖f g‖ ∂μ, by
    rintro _ ⟨a,rfl⟩
    exact norm_fourierIrrepBlock_le_integral_norm μ a hf⟩⟩

omit [CompactSpace G] [IsProbabilityMeasure μ] in
/-- The p = 1 endpoint in the usual supremum of the block operator norms. -/
theorem norm_integrableFourierSymbol_le (f : G → ℂ) (hf : Integrable f μ) :
    ‖integrableFourierSymbol μ f hf‖ ≤ ∫ g, ‖f g‖ ∂μ := by
  apply lp.norm_le_of_forall_le (integral_nonneg (fun _ => norm_nonneg _))
  exact fun a => norm_fourierIrrepBlock_le_integral_norm μ a hf

def compactGroupFourierSymbol (f : C(G, ℂ)) : CompactDualLinf G :=
  integrableFourierSymbol μ f
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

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

omit [CompactSpace G] [IsProbabilityMeasure μ] in
theorem fourierIrrepBlock_entry_of_integrable {f : G → ℂ} (hf : Integrable f μ) (a : IrrepClass G)
    (i j : Fin a.dimension) :
    fourierIrrepBlockOfFunction μ f a (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i =
      ∫ g, f g * (a.representative.matrices g).1 i j ∂μ := by
  let Pi₀ : IrrepCarrier a →ₗ[ℂ] ℂ :=
    (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℂ (Fin a.dimension → ℂ)).toLinearMap
  let Pi' := Pi₀.toContinuousLinearMap
  let E := Pi'.comp (ContinuousLinearMap.apply ℂ (IrrepCarrier a)
    (EuclideanSpace.basisFun (Fin a.dimension) ℂ j))
  change E (∫ g, f g • irrepActionCLM a g ∂μ) = _
  rw [← E.integral_comp_comm (integrable_fourierIrrepKernel μ hf a)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change f g * irrepActionCLM a g (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i = _
  rw [irrepActionCLM_apply_coordinates]
  simp [EuclideanSpace.basisFun_apply, Finset.sum_ite_eq']

theorem fourierIrrepBlock_entry (f : C(G, ℂ)) (a : IrrepClass G) (i j : Fin a.dimension) :
    fourierIrrepBlock μ f a (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i =
      ∫ g, f g * (a.representative.matrices g).1 i j ∂μ :=
  fourierIrrepBlock_entry_of_integrable μ
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) a i j

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
