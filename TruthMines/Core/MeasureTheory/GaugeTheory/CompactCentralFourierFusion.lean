module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactCentralFourierAlgebra
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarRepresentationTrace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The product of compact central Fourier coefficients

Normalized characters multiply with positive mass-one coefficients. Their
absolutely summable sequences multiply by extending this kernel, and
character synthesis takes the resulting convolution to pointwise products
of continuous class functions, isometrically for the Fourier norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexOrder

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph Module

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

section Fusion

open scoped ComplexOrder

variable [T2Space G]

include μ in
theorem normalizedCharacter_positive (a : IrrepClass G) : IsPositiveType (normalizedCharacter a) := by
  apply (compactHausdorffGroupBochner μ _).1.mpr
  intro b
  by_cases hb : b = a
  · subst b
    change (fourierIrrepBlockCLM μ a (inverseFourierBlock a (((a.dimension : ℂ)⁻¹ ^ 2) • 1))).IsPositive
    rw [fourierIrrepBlockCLM_inverseFourierBlock_self]
    apply ContinuousLinearMap.isPositive_one.smul_of_nonneg
    refine pow_nonneg (inv_nonneg.mpr ?_) _
    exact Complex.nonneg_iff.mpr ⟨by simpa only [Complex.natCast_re] using (Nat.cast_nonneg a.dimension : (0 : ℝ) ≤ (a.dimension : ℝ)), by simp⟩
  · change (fourierIrrepBlockCLM μ b (inverseFourierBlock a (((a.dimension : ℂ)⁻¹ ^ 2) • 1))).IsPositive
    rw [fourierIrrepBlockCLM_inverseFourierBlock_ne μ hb]
    exact ContinuousLinearMap.isPositive_zero

include μ in
theorem normalizedCharacter_mul_positive (a b : IrrepClass G) :
    IsPositiveType (normalizedCharacter a * normalizedCharacter b : C(G, ℂ)) := by
  intro n x
  exact (normalizedCharacter_positive μ a n x).hadamard (normalizedCharacter_positive μ b n x)

theorem bochnerWeightedTrace_nonneg_of_positive {f : C(G, ℂ)} (hf : IsPositiveType f)
    (a : IrrepClass G) : 0 ≤ bochnerWeightedTrace μ f a := by
  rw [← bochnerFourierTerm_at_one]
  apply IsPositiveType.one_nonneg
  apply (compactHausdorffGroupBochner μ _).1.mpr
  intro b
  by_cases hb : b = a
  · subst b
    change (fourierIrrepBlockCLM μ a (inverseFourierBlock a (fourierIrrepBlock μ f a))).IsPositive
    rw [fourierIrrepBlockCLM_inverseFourierBlock_self]
    exact (compactHausdorffGroupBochner μ f).1.mp hf a
  · change (fourierIrrepBlockCLM μ b (inverseFourierBlock a (fourierIrrepBlock μ f a))).IsPositive
    rw [fourierIrrepBlockCLM_inverseFourierBlock_ne μ hb]
    exact ContinuousLinearMap.isPositive_zero

omit [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem IsCentral.mul {f g : C(G, ℂ)} (hf : IsCentral f) (hg : IsCentral g) : IsCentral (f*g) := by
  intro s
  ext x
  change f (s*x*s⁻¹) * g (s*x*s⁻¹) = f x * g x
  rw [show f (s*x*s⁻¹) = f x from congrArg (fun h : C(G, ℂ) => h x) (hf s),
    show g (s*x*s⁻¹) = g x from congrArg (fun h : C(G, ℂ) => h x) (hg s)]

/-- The Haar coefficients of the product of the two normalized characters. -/
def fusionWeights (a b : IrrepClass G) : IrrepClass G → ℂ :=
  bochnerWeightedTrace μ (normalizedCharacter a * normalizedCharacter b)

abbrev euclideanIrrep (a : IrrepClass G) :=
  euclideanMatrixRep a.representative.matrices

/-- The ordinary tensor-product multiplicity, expressed as the dimension of
the intertwining maps from the specified irreducible to the tensor product. -/
def fusionMultiplicity (a b c : IrrepClass G) : ℕ :=
  finrank ℂ ((euclideanIrrep c).IntertwiningMap
    ((euclideanIrrep a).tprod (euclideanIrrep b)))

omit [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem euclideanIrrep_character (a : IrrepClass G) (g : G) :
    (euclideanIrrep a).character g = (asRepresentation a.representative.matrices).character g := by
  have h : (asRepresentation a.representative.matrices).character g = (a.representative.matrices g).1.trace := by
    change LinearMap.trace ℂ (Fin a.dimension → ℂ) (a.representative.matrices g).1.toLin' = _
    simp
  rw [h]
  change LinearMap.trace ℂ (IrrepCarrier a) (irrepActionCLM a g).toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (irrepCoordinateBasis a), toMatrix_irrepActionCLM]

omit [T2Space G] [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] in
private theorem bochnerWeightedTrace_eq_integral (f : C(G, ℂ)) (c : IrrepClass G) :
    bochnerWeightedTrace μ f c =
      (c.dimension : ℂ) * ∫ g, f g * (euclideanIrrep c).character g ∂μ := by
  rw [bochnerWeightedTrace_eq_linearTrace]
  congr 1
  let L₀ := (LinearMap.trace ℂ (IrrepCarrier c)) ∘ₗ
    (LinearMap.toContinuousLinearMap : _ ≃ₗ[ℂ] (IrrepCarrier c →L[ℂ] IrrepCarrier c)).symm.toLinearMap
  let L := L₀.toContinuousLinearMap
  have hi : Integrable (fun g => f g • irrepActionCLM c g) μ :=
    (f.continuous.smul (continuous_irrepActionCLM c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = L (∫ g, f g • irrepActionCLM c g ∂μ) := rfl
    _ = ∫ g, L (f g • irrepActionCLM c g) ∂μ := (L.integral_comp_comm hi).symm
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun g => ?_)
      change L (f g • irrepActionCLM c g) = f g * (euclideanIrrep c).character g
      rw [map_smul]
      rfl

omit [T2Space G] in
/-- The actual Fourier coefficient of a normalized character product is
the normalized tensor multiplicity, not merely an arbitrary nonnegative kernel. -/
theorem fusionWeights_eq_multiplicity (a b c : IrrepClass G) :
    fusionWeights μ a b c = ((c.dimension : ℂ) / ((a.dimension : ℂ) * (b.dimension : ℂ))) * (fusionMultiplicity a b c : ℂ) := by
  let _ : Measure.IsMulRightInvariant μ := compactProbability_isMulRightInvariant μ
  let hR (x : IrrepClass G) := euclideanMatrixRep_continuousOrbits x.representative.matrices
    x.representative.continuous_matrices
  let ρ := euclideanIrrep c
  let σ := (euclideanIrrep a).tprod (euclideanIrrep b)
  have hinv := HaarRepresentation.integral_invLinHomCharacter_eq_finrank μ ρ σ
    (hR c) (tensor_continuousOrbits (euclideanIrrep a) (euclideanIrrep b) (hR a) (hR b))
  have hchar (g : G) : (ρ.linHom σ).character (g⁻¹) =
      (euclideanIrrep c).character g *
        ((euclideanIrrep a).character (g⁻¹) * (euclideanIrrep b).character (g⁻¹)) := by
    rw [Representation.char_linHom, inv_inv]
    change (euclideanIrrep c).character g * ((euclideanIrrep a).tprod (euclideanIrrep b)).character g⁻¹ = _
    rw [Representation.char_tensor]
    rfl
  change (∫ g, (ρ.linHom σ).character (g⁻¹) ∂μ) = (fusionMultiplicity a b c : ℂ) at hinv
  rw [fusionWeights, bochnerWeightedTrace_eq_integral, ← hinv, div_eq_mul_inv, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun g => ?_)
  change (normalizedCharacter a g * normalizedCharacter b g) * (euclideanIrrep c).character g =
    ((a.dimension : ℂ) * (b.dimension : ℂ))⁻¹ * (ρ.linHom σ).character g⁻¹
  rw [normalizedCharacter_apply, normalizedCharacter_apply,
    ← euclideanIrrep_character a, ← euclideanIrrep_character b, hchar, mul_inv_rev]
  ring

theorem fusionWeights_nonneg (a b c : IrrepClass G) : 0 ≤ fusionWeights μ a b c :=
  bochnerWeightedTrace_nonneg_of_positive μ (normalizedCharacter_mul_positive μ a b) c

theorem fusionWeights_norm_hasSum (a b : IrrepClass G) :
    HasSum (fun c => ‖fusionWeights μ a b c‖) (1 : ℝ) := by
  let f := normalizedCharacter a * normalizedCharacter b
  have h := ((compactHausdorffGroupBochner μ f).2 (normalizedCharacter_mul_positive μ a b)).2.2.2
  have hf : f 1 = 1 := by
    change normalizedCharacter a 1 * normalizedCharacter b 1 = 1
    simp only [normalizedCharacter_at_one, mul_one]
  rw [hf] at h
  have hh := h.map Complex.reCLM.toLinearMap.toAddMonoidHom Complex.reCLM.continuous
  have he (c : IrrepClass G) : ‖fusionWeights μ a b c‖ = (fusionWeights μ a b c).re := by
    obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (fusionWeights_nonneg μ a b c)
    rw [show fusionWeights μ a b c = ((fusionWeights μ a b c).re : ℂ) from Complex.ext rfl hi.symm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Complex.ofReal_re]
  change HasSum (fun c => (fusionWeights μ a b c).re) (1 : ℝ) at hh
  simpa only [he] using hh

/-- The dimension normalization and integer multiplicities force the
convolution of two irreducible point masses to have finite support. -/
theorem fusionWeights_finiteSupport (a b : IrrepClass G) :
    (Function.support (fusionWeights μ a b)).Finite := by
  let d := (a.dimension : ℝ) * (b.dimension : ℝ)
  have hpos (x : IrrepClass G) : (0 : ℝ) < x.dimension := by
    exact_mod_cast (Nat.zero_lt_succ x.representative.dimensionMinusOne)
  have hd : 0 < d := mul_pos (hpos a) (hpos b)
  have hevent : ∀ᶠ c in Filter.cofinite, ‖fusionWeights μ a b c‖ < d⁻¹ :=
    (fusionWeights_norm_hasSum μ a b).summable.tendsto_cofinite_zero.eventually
      (Iio_mem_nhds (inv_pos.mpr hd))
  refine (Filter.eventually_cofinite.mp hevent).subset ?_
  intro c hc
  have hc' : fusionWeights μ a b c ≠ 0 := hc
  have hn : 0 < fusionMultiplicity a b c := Nat.pos_of_ne_zero (fun h0 => hc' (by
    rw [fusionWeights_eq_multiplicity, h0, Nat.cast_zero, mul_zero]))
  have hn1 : (1 : ℝ) ≤ fusionMultiplicity a b c := by exact_mod_cast hn
  have hc1 : (1 : ℝ) ≤ c.dimension := by exact_mod_cast (Nat.zero_lt_succ c.representative.dimensionMinusOne)
  change ¬ ‖fusionWeights μ a b c‖ < d⁻¹
  apply not_lt_of_ge
  rw [fusionWeights_eq_multiplicity, norm_mul, norm_div, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  change d⁻¹ ≤ ((c.dimension : ℝ) / d) * (fusionMultiplicity a b c : ℝ)
  calc
    _ = 1 / d := (one_div d).symm
    _ ≤ (c.dimension : ℝ) / d := (div_le_div_iff_of_pos_right hd).2 hc1
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hn1

def fusionBasis (a b : IrrepClass G) : lp (fun _ : IrrepClass G => ℂ) 1 :=
  ⟨fusionWeights μ a b, memℓp_gen (by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using (fusionWeights_norm_hasSum μ a b).summable)⟩

theorem norm_fusionBasis (a b : IrrepClass G) : ‖fusionBasis μ a b‖ = 1 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (1 : ℝ≥0∞).toReal) (fusionBasis μ a b)
  change ‖fusionBasis μ a b‖ ^ (1 : ℝ≥0∞).toReal =
    ∑' c, ‖fusionWeights μ a b c‖ ^ (1 : ℝ≥0∞).toReal at h
  simpa only [ENNReal.toReal_one, Real.rpow_one, (fusionWeights_norm_hasSum μ a b).tsum_eq] using h

theorem normalizedCharacterSynthesis_fusionBasis (a b : IrrepClass G) :
    normalizedCharacterSynthesis (fusionBasis μ a b) = normalizedCharacter a * normalizedCharacter b := by
  let _ : Measure.IsMulRightInvariant μ := compactProbability_isMulRightInvariant μ
  let f := normalizedCharacter a * normalizedCharacter b
  have hc := (normalizedCharacter_central a).mul (normalizedCharacter_central b)
  have hsum : Summable (weightedFourierTraceSize μ f) := by
    exact (fusionWeights_norm_hasSum μ a b).summable.congr
      (fun c => norm_bochnerWeightedTrace_eq_of_central μ f hc c)
  obtain ⟨c,hc'⟩ := (compactCentralFourierAlgebra μ f hc).1.mp hsum
  have hcoef := ((compactCentralFourierAlgebra μ f hc).2 c hc').1
  have he : fusionBasis μ a b = c := by
    apply lp.ext
    funext x
    exact hcoef x
  rw [he, hc']

end Fusion

section Convolution

variable [T2Space G]

def dualFusionConvolution (c d : CompactDualL1 G) : CompactDualL1 G :=
  ∑' z : IrrepClass G × IrrepClass G, (c z.1 * d z.2) • fusionBasis μ z.1 z.2

theorem dualFusionConvolution_summableNorm (c d : CompactDualL1 G) :
    Summable (fun z : IrrepClass G × IrrepClass G => ‖(c z.1 * d z.2) • fusionBasis μ z.1 z.2‖) := by
  have h := (compactDualL1_summable_norm c).mul_of_nonneg (compactDualL1_summable_norm d) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  simpa only [norm_smul, norm_fusionBasis, mul_one, norm_mul] using h

theorem normalizedCharacterSynthesis_convolution (c d : CompactDualL1 G) :
    normalizedCharacterSynthesis (dualFusionConvolution μ c d) =
      normalizedCharacterSynthesis c * normalizedCharacterSynthesis d := by
  let L : CompactDualL1 G →L[ℂ] C(G, ℂ) := normalizedCharacterSynthesisCLM
  change L (∑' z : IrrepClass G × IrrepClass G, (c z.1 * d z.2) • fusionBasis μ z.1 z.2) = _
  rw [ContinuousLinearMap.map_tsum L (dualFusionConvolution_summableNorm μ c d).of_norm]
  rw [normalizedCharacterSynthesis, normalizedCharacterSynthesis,
    tsum_mul_tsum_of_summable_norm (normalizedCharacterSynthesis_summableNorm c)
      (normalizedCharacterSynthesis_summableNorm d)]
  refine tsum_congr (fun z => ?_)
  rw [map_smul]
  change (c z.1 * d z.2) • normalizedCharacterSynthesis (fusionBasis μ z.1 z.2) = _
  rw [normalizedCharacterSynthesis_fusionBasis]
  ext g
  simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul]
  ring

theorem norm_dualFusionConvolution_le (c d : CompactDualL1 G) :
    ‖dualFusionConvolution μ c d‖ ≤ ‖c‖ * ‖d‖ := by
  have hnorm (z : CompactDualL1 G) : ‖z‖ = ∑' a, ‖z a‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (1 : ℝ≥0∞).toReal) z
  calc
    _ ≤ ∑' z : IrrepClass G × IrrepClass G, ‖(c z.1 * d z.2) • fusionBasis μ z.1 z.2‖ :=
      norm_tsum_le_tsum_norm (dualFusionConvolution_summableNorm μ c d)
    _ = ∑' z : IrrepClass G × IrrepClass G, ‖c z.1‖ * ‖d z.2‖ := by
      simp only [norm_smul, norm_fusionBasis, mul_one, norm_mul]
    _ = _ := by
      rw [hnorm c, hnorm d]
      symm
      apply tsum_mul_tsum_of_summable_norm
      · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using compactDualL1_summable_norm c
      · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using compactDualL1_summable_norm d

omit [T2Space G] in
include μ in
/-- Injectivity of synthesis is literal coefficient recovery. -/
theorem normalizedCharacterSynthesis_injective :
    Function.Injective (normalizedCharacterSynthesis (G := G)) := by
  intro c d hcd
  apply lp.ext
  funext a
  rw [← bochnerWeightedTrace_normalizedCharacterSynthesis μ c a, hcd,
    bochnerWeightedTrace_normalizedCharacterSynthesis]

theorem dualFusionConvolution_assoc (c d e : CompactDualL1 G) :
    dualFusionConvolution μ (dualFusionConvolution μ c d) e =
      dualFusionConvolution μ c (dualFusionConvolution μ d e) := by
  apply normalizedCharacterSynthesis_injective μ
  simp only [normalizedCharacterSynthesis_convolution, mul_assoc]

theorem dualFusionConvolution_comm (c d : CompactDualL1 G) :
    dualFusionConvolution μ c d = dualFusionConvolution μ d c := by
  apply normalizedCharacterSynthesis_injective μ
  simp only [normalizedCharacterSynthesis_convolution, mul_comm]

/-- Fusion as a bounded bilinear map, without changing the Mathlib ℓ¹ multiplication. -/
def dualFusionConvolutionCLM : CompactDualL1 G →L[ℂ] CompactDualL1 G →L[ℂ] CompactDualL1 G := by
  let S : CompactDualL1 G →L[ℂ] C(G, ℂ) := normalizedCharacterSynthesisCLM
  have hadd (x y : CompactDualL1 G) : normalizedCharacterSynthesis (x + y) =
      normalizedCharacterSynthesis x + normalizedCharacterSynthesis y := S.map_add x y
  have hsmul (z : ℂ) (x : CompactDualL1 G) : normalizedCharacterSynthesis (z • x) =
      z • normalizedCharacterSynthesis x := S.map_smul z x
  refine (LinearMap.mk₂ ℂ (dualFusionConvolution μ) ?_ ?_ ?_ ?_).mkContinuous₂ 1 ?_
  · intro x y z
    apply normalizedCharacterSynthesis_injective μ
    simp only [normalizedCharacterSynthesis_convolution, hadd, add_mul]
  · intro z x y
    apply normalizedCharacterSynthesis_injective μ
    simp only [normalizedCharacterSynthesis_convolution, hsmul, smul_mul_assoc]
  · intro x y z
    apply normalizedCharacterSynthesis_injective μ
    simp only [normalizedCharacterSynthesis_convolution, hadd, mul_add]
  · intro z x y
    apply normalizedCharacterSynthesis_injective μ
    simp only [normalizedCharacterSynthesis_convolution, hsmul, mul_smul_comm]
  · intro x y
    simpa only [one_mul, LinearMap.mk₂_apply] using norm_dualFusionConvolution_le μ x y

@[simp] theorem dualFusionConvolutionCLM_apply (c d : CompactDualL1 G) :
    dualFusionConvolutionCLM μ c d = dualFusionConvolution μ c d := rfl

section Unit

omit [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
def trivialIrrepModel : IrrepModel G where
  dimensionMinusOne := 0
  matrices := 1
  continuous_matrices := continuous_const
  irreducible_matrices := by
    apply (Representation.irreducible_iff_isSimpleModule_asModule _).2
    rw [isSimpleModule_iff]
    apply is_simple_module_of_finrank_eq_one (K := ℂ)
    change finrank ℂ (Fin 1 → ℂ) = 1
    simp

omit [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
def trivialIrrep : IrrepClass G := Quotient.mk _ (trivialIrrepModel (G := G))

omit [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem normalizedCharacter_trivial : normalizedCharacter (trivialIrrep (G := G)) = 1 := by
  let a := trivialIrrep (G := G)
  have he : Nonempty (Representation.Equiv
    (asRepresentation a.representative.matrices) (asRepresentation (trivialIrrepModel (G := G)).matrices)) :=
    Quotient.exact (Quotient.out_eq a)
  obtain ⟨e⟩ := he
  have hd : a.dimension = 1 := by
    have h := e.toLinearEquiv.finrank_eq
    change finrank ℂ (Fin a.dimension → ℂ) = finrank ℂ (Fin 1 → ℂ) at h
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h
  have hc (s : G) : (asRepresentation (trivialIrrepModel (G := G)).matrices).character s = 1 := by
    change (LinearMap.trace ℂ (Fin 1 → ℂ)) ((asRepresentation
      (1 : G →* Matrix.unitaryGroup (Fin 1) ℂ)) s) = 1
    have hR : (asRepresentation (1 : G →* Matrix.unitaryGroup (Fin 1) ℂ)) s = 1 := by
      change Matrix.UnitaryGroup.toLin' ((1 : G →* Matrix.unitaryGroup (Fin 1) ℂ) s) = 1
      rw [MonoidHom.one_apply, Matrix.UnitaryGroup.toLin'_one]
      rfl
    rw [hR, LinearMap.trace_one]
    simp
  ext g
  change normalizedCharacter a g = 1
  rw [normalizedCharacter_apply, Representation.char_iso e, hc]
  simp [hd]

omit [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
def dualFusionUnit : CompactDualL1 G :=
  haveI := Classical.decEq (IrrepClass G)
  lp.single 1 (trivialIrrep (G := G)) (1 : ℂ)

omit [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem normalizedCharacterSynthesis_unit :
    normalizedCharacterSynthesis (dualFusionUnit (G := G)) = 1 := by
  classical
  let _ : DecidableEq (IrrepClass G) := Classical.decEq _
  suffices h : HasSum (fun a : IrrepClass G => dualFusionUnit (G := G) a • normalizedCharacter a) (1 : C(G, ℂ)) from
    (normalizedCharacterSynthesis_hasSum _).unique h
  convert hasSum_ite_eq (trivialIrrep (G := G)) (1 : C(G, ℂ)) using 1
  funext a
  by_cases h : a = trivialIrrep (G := G)
  · subst a
    simp only [dualFusionUnit, lp.single_apply_self, ite_true, one_smul, normalizedCharacter_trivial]
  · have hd : dualFusionUnit (G := G) a = (0 : ℂ) := by
      unfold dualFusionUnit
      exact lp.single_apply_ne _ _ _ h
    rw [hd, zero_smul, ite_eq_right h]

theorem dualFusionConvolution_unit (c : CompactDualL1 G) :
    dualFusionConvolution μ (dualFusionUnit (G := G)) c = c := by
  apply normalizedCharacterSynthesis_injective μ
  rw [normalizedCharacterSynthesis_convolution, normalizedCharacterSynthesis_unit, one_mul]

end Unit

end Convolution

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
