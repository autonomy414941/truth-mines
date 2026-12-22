module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupFourierAlgebra
public import Mathlib.RepresentationTheory.Character

/-!
# The central Fourier algebra of a compact Hausdorff group

The dimension-weighted Schatten-1 condition on a continuous class function
is equivalent to having an absolutely summable expansion in normalized
irreducible characters. The coefficients are unique and their ℓ¹ norm is
the Fourier norm. This is the compact character description from
Alaghmandan–Spronk, Section 1, equation (1.1).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph FiniteFourierTrace

variable {G : Type*} [Group G] [TopologicalSpace G]

private theorem action_mul (a : IrrepClass G) (g s : G) :
    irrepActionCLM a (g*s) = irrepActionCLM a g * irrepActionCLM a s := by
  apply ContinuousLinearMap.ext
  intro v
  change euclideanMatrixRep a.representative.matrices (g*s) v =
    euclideanMatrixRep a.representative.matrices g (euclideanMatrixRep a.representative.matrices s v)
  rw [map_mul]
  rfl

private theorem action_one (a : IrrepClass G) :
    irrepActionCLM a (1 : G) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change euclideanMatrixRep a.representative.matrices 1 v = v
  rw [map_one]
  rfl

variable [IsTopologicalGroup G]

def conjugateDomain (s : G) : G ≃ₜ G :=
  (Homeomorph.mulLeft s).trans (Homeomorph.mulRight s⁻¹)

@[simp] theorem conjugateDomain_apply (s x : G) : conjugateDomain s x = s*x*s⁻¹ := rfl

def conjugateFunction (s : G) (f : C(G, ℂ)) : C(G, ℂ) :=
  f.comp ⟨conjugateDomain s, (conjugateDomain s).continuous⟩

def IsCentral (f : C(G, ℂ)) : Prop := ∀ s : G, conjugateFunction s f = f

section Covariance

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsMulRightInvariant μ]

theorem fourierIrrepBlock_conjugate (f : C(G, ℂ)) (a : IrrepClass G) (s : G) :
    fourierIrrepBlock μ (conjugateFunction s f) a =
      irrepActionCLM a s⁻¹ * fourierIrrepBlock μ f a * irrepActionCLM a s := by
  apply ContinuousLinearMap.ext
  intro v
  change fourierIrrepBlock μ (conjugateFunction s f) a v =
    irrepActionCLM a s⁻¹ (fourierIrrepBlock μ f a (irrepActionCLM a s v))
  rw [fourierIrrepBlock_apply, fourierIrrepBlock_apply]
  let C := conjugateDomain s
  have hC : MeasurePreserving C μ μ :=
    (measurePreserving_mul_right μ s⁻¹).comp (measurePreserving_mul_left μ s)
  let L := irrepActionCLM a s⁻¹
  let W (g : G) := f g • irrepActionCLM a g (irrepActionCLM a s v)
  have hW := integrable_fourierIrrep_apply μ f a (irrepActionCLM a s v)
  change (∫ g, f (C g) • irrepActionCLM a g v ∂μ) = L (∫ y, W y ∂μ)
  rw [← L.integral_comp_comm hW]
  have hi : (∫ g, L (W (C g)) ∂μ) = ∫ y, L (W y) ∂μ := by
    simpa only [hC.map_eq] using (C.measurableEmbedding.integral_map (μ := μ) (fun y => L (W y))).symm
  rw [← hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun g => ?_)
  dsimp only [L,W,C]
  rw [LinearMapClass.map_smul]
  congr 1
  have he : irrepActionCLM a s⁻¹ *
      irrepActionCLM a (conjugateDomain s g) * irrepActionCLM a s = irrepActionCLM a g := by
    rw [conjugateDomain_apply, ← action_mul, ← action_mul, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel, one_mul, inv_mul_cancel_right]
  exact (congrArg (fun B : IrrepCarrier a →L[ℂ] IrrepCarrier a => B v) he).symm

theorem fourierIrrepBlock_commute_of_central {f : C(G, ℂ)} (hf : IsCentral f)
    (a : IrrepClass G) (s : G) :
    irrepActionCLM a s * fourierIrrepBlock μ f a =
      fourierIrrepBlock μ f a * irrepActionCLM a s := by
  have hc := fourierIrrepBlock_conjugate μ f a s
  rw [hf s] at hc
  nth_rw 1 [hc]
  rw [← mul_assoc, ← mul_assoc, ← action_mul, mul_inv_cancel, action_one, one_mul]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem toMatrix_irrepActionCLM (a : IrrepClass G) (g : G) :
    LinearMap.toMatrix (irrepCoordinateBasis a) (irrepCoordinateBasis a)
      (irrepActionCLM a g).toLinearMap = (a.representative.matrices g).1 := by
  let E := LinearMap.toMatrixAlgEquiv (irrepCoordinateBasis a)
  change E (E.symm (a.representative.matrices g).1) = _
  exact E.apply_symm_apply _

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem irrepBlock_scalar (a : IrrepClass G) (A : IrrepCarrier a →L[ℂ] IrrepCarrier a)
    (hA : ∀ s, irrepActionCLM a s * A = A * irrepActionCLM a s) :
    ∃ z : ℂ, A = z • (1 : IrrepCarrier a →L[ℂ] IrrepCarrier a) := by
  let b := irrepCoordinateBasis a
  let E := LinearMap.toMatrixAlgEquiv b
  let B := E A.toLinearMap
  let ρ := a.representative.matrices
  let R := asRepresentation ρ
  have hp (g : G) : (ρ g).1 * B = B * (ρ g).1 := by
    have h := congrArg (fun A : IrrepCarrier a →L[ℂ] IrrepCarrier a => E A.toLinearMap) (hA g)
    change E ((irrepActionCLM a g).toLinearMap * A.toLinearMap) =
      E (A.toLinearMap * (irrepActionCLM a g).toLinearMap) at h
    simp only [map_mul] at h
    change (LinearMap.toMatrix b b (irrepActionCLM a g).toLinearMap) * B =
      B * LinearMap.toMatrix b b (irrepActionCLM a g).toLinearMap at h
    rw [toMatrix_irrepActionCLM] at h
    exact h
  let T : R.IntertwiningMap R := ⟨B.toLin', fun g => by
    change B.toLin' ∘ₗ (ρ g).1.toLin' = (ρ g).1.toLin' ∘ₗ B.toLin'
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hp]⟩
  let : R.IsIrreducible := a.representative.irreducible_matrices
  obtain ⟨z,hz⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := R)).2 T
  have hB : B = z • 1 := by
    apply Matrix.toLin'.injective
    symm
    have h := congrArg (fun S : R.IntertwiningMap R => S.toLinearMap) hz
    have hid : (1 : R.IntertwiningMap R).toLinearMap = LinearMap.id := rfl
    simpa [Algebra.algebraMap_eq_smul_one, T, Matrix.toLin'_one, hid] using h
  refine ⟨z, ?_⟩
  apply ContinuousLinearMap.coe_injective
  apply E.injective
  change B = E (z • (1 : Module.End ℂ (IrrepCarrier a)))
  simpa only [map_smul, map_one] using hB

theorem fourierIrrepBlock_scalar_of_central {f : C(G, ℂ)} (hf : IsCentral f)
    (a : IrrepClass G) : ∃ z : ℂ, fourierIrrepBlock μ f a = z • 1 :=
  irrepBlock_scalar a _ (fourierIrrepBlock_commute_of_central μ hf a)

end Covariance

omit [IsTopologicalGroup G] in
private theorem dimension_cast_ne_zero (a : IrrepClass G) : (a.dimension : ℂ) ≠ 0 := by
  have h : a.dimension ≠ 0 := Nat.succ_ne_zero _
  exact_mod_cast h

omit [IsTopologicalGroup G] in
/-- The normalized conjugate character in the Fourier convention of this package. -/
def normalizedCharacter (a : IrrepClass G) : C(G, ℂ) :=
  inverseFourierBlock a (((a.dimension : ℂ)⁻¹ ^ 2) • 1)

omit [IsTopologicalGroup G] in
/-- In this convention the normalized character uses the inverse group element. -/
theorem normalizedCharacter_apply (a : IrrepClass G) (g : G) :
    normalizedCharacter a g =
      (a.dimension : ℂ)⁻¹ * (asRepresentation a.representative.matrices).character g⁻¹ := by
  rw [normalizedCharacter, inverseFourierBlock_apply]
  have hL : (((a.dimension : ℂ)⁻¹ ^ 2) • (1 : IrrepCarrier a →L[ℂ] IrrepCarrier a)).toLinearMap =
      ((a.dimension : ℂ)⁻¹ ^ 2) • (1 : Module.End ℂ (IrrepCarrier a)) := rfl
  rw [hL, map_smul, LinearMap.toMatrix_one, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have hρ : (a.representative.matrices g).1ᴴ = (a.representative.matrices g⁻¹).1 := by
    rw [map_inv]
    rfl
  rw [hρ]
  have ht : (asRepresentation a.representative.matrices).character g⁻¹ =
      (a.representative.matrices g⁻¹).1.trace := by
    change LinearMap.trace ℂ (Fin a.dimension → ℂ) (a.representative.matrices g⁻¹).1.toLin' = _
    simp
  rw [ht]
  field_simp [dimension_cast_ne_zero a]

omit [IsTopologicalGroup G] in
theorem normalizedCharacter_at_one (a : IrrepClass G) : normalizedCharacter a 1 = 1 := by
  rw [normalizedCharacter_apply, inv_one, Representation.char_one]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact inv_mul_cancel₀ (dimension_cast_ne_zero a)

variable [CompactSpace G]

omit [CompactSpace G] in
theorem normalizedCharacter_central (a : IrrepClass G) : IsCentral (normalizedCharacter a) := by
  intro s
  ext g
  change normalizedCharacter a (s*g*s⁻¹) = normalizedCharacter a g
  rw [normalizedCharacter_apply, normalizedCharacter_apply]
  have h : (s*g*s⁻¹)⁻¹ = s*g⁻¹*s⁻¹ := by simp [mul_assoc]
  rw [h, Representation.char_conj]

omit [IsTopologicalGroup G] in
theorem norm_normalizedCharacter_le_one (a : IrrepClass G) : ‖normalizedCharacter a‖ ≤ 1 := by
  refine (norm_inverseFourierBlock_le_traceSize a _).trans_eq ?_
  rw [finiteTraceNorm_smul_one, norm_pow, norm_inv, Complex.norm_natCast]
  have hE : Module.finrank ℂ (IrrepCarrier a) = a.dimension := by simp [IrrepCarrier]
  rw [hE]
  have hn : a.dimension ≠ 0 := Nat.succ_ne_zero _
  have hd : (a.dimension : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ] in
theorem bochnerWeightedTrace_eq_linearTrace (f : C(G, ℂ)) (a : IrrepClass G) :
    bochnerWeightedTrace μ f a =
      (a.dimension : ℂ) * LinearMap.trace ℂ (IrrepCarrier a) (fourierIrrepBlock μ f a).toLinearMap := by
  rw [bochnerWeightedTrace, LinearMap.trace_eq_matrix_trace ℂ (irrepCoordinateBasis a)]

variable [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] in
theorem bochnerWeightedTrace_of_scalar (f : C(G, ℂ)) (a : IrrepClass G) (z : ℂ)
    (hz : fourierIrrepBlock μ f a = z • 1) :
    bochnerWeightedTrace μ f a = (a.dimension : ℂ) ^ 2 * z := by
  rw [bochnerWeightedTrace_eq_linearTrace, hz, ContinuousLinearMap.toLinearMap_smul, map_smul]
  change (a.dimension : ℂ) * (z * LinearMap.trace ℂ (IrrepCarrier a) 1) = _
  rw [LinearMap.trace_one]
  have hd : Module.finrank ℂ (IrrepCarrier a) = a.dimension := by simp [IrrepCarrier]
  rw [hd]
  ring

theorem norm_bochnerWeightedTrace_eq_of_central (f : C(G, ℂ)) (hf : IsCentral f)
    (a : IrrepClass G) : ‖bochnerWeightedTrace μ f a‖ = weightedFourierTraceSize μ f a := by
  obtain ⟨z,hz⟩ := fourierIrrepBlock_scalar_of_central μ hf a
  rw [bochnerWeightedTrace_of_scalar μ f a z hz, norm_mul, norm_pow, Complex.norm_natCast,
    weightedFourierTraceSize, hz, finiteTraceNorm_smul_one]
  have hd : Module.finrank ℂ (IrrepCarrier a) = a.dimension := by simp [IrrepCarrier]
  rw [hd]
  ring

/-- Absolute coefficient sequences for normalized irreducible characters. -/
abbrev CompactDualL1 (G : Type*) [Group G] [TopologicalSpace G] :=
  lp (fun _ : IrrepClass G => ℂ) 1

section Synthesis

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
def normalizedCharacterSynthesis (c : CompactDualL1 G) : C(G, ℂ) :=
  ∑' a, c a • normalizedCharacter a

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem compactDualL1_summable_norm (c : CompactDualL1 G) :
    Summable (fun a => ‖c a‖) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    ((lp.memℓp c).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal))

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem norm_smul_normalizedCharacter_le (z : ℂ) (a : IrrepClass G) :
    ‖z • normalizedCharacter a‖ ≤ ‖z‖ := by
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (norm_normalizedCharacter_le_one a) (norm_nonneg _)).trans_eq (mul_one _)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem normalizedCharacterSynthesis_summableNorm (c : CompactDualL1 G) :
    Summable (fun a => ‖c a • normalizedCharacter a‖) :=
  (compactDualL1_summable_norm c).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun a => norm_smul_normalizedCharacter_le (c a) a)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem normalizedCharacterSynthesis_hasSum (c : CompactDualL1 G) :
    HasSum (fun a => c a • normalizedCharacter a) (normalizedCharacterSynthesis c) :=
  (normalizedCharacterSynthesis_summableNorm c).of_norm.hasSum

omit [MeasurableSpace G] [BorelSpace G] in
theorem normalizedCharacterSynthesis_central (c : CompactDualL1 G) :
    IsCentral (normalizedCharacterSynthesis c) := by
  intro s
  ext g
  let E (x : G) : C(G, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
  have h1 := (normalizedCharacterSynthesis_hasSum c).map (E (s*g*s⁻¹)).toLinearMap.toAddMonoidHom
    (E _).continuous
  have h2 := (normalizedCharacterSynthesis_hasSum c).map (E g).toLinearMap.toAddMonoidHom
    (E _).continuous
  have he (a : IrrepClass G) : E (s*g*s⁻¹) (c a • normalizedCharacter a) =
      E g (c a • normalizedCharacter a) := by
    change c a * normalizedCharacter a (s*g*s⁻¹) = c a * normalizedCharacter a g
    rw [show normalizedCharacter a (s*g*s⁻¹) = normalizedCharacter a g from
      congrArg (fun f : C(G, ℂ) => f g) (normalizedCharacter_central a s)]
  change HasSum (fun a => E (s*g*s⁻¹) (c a • normalizedCharacter a)) _ at h1
  simp only [he] at h1
  exact h1.unique h2

omit [Measure.IsMulRightInvariant μ] in
theorem fourierIrrepBlock_normalizedCharacterSynthesis (c : CompactDualL1 G)
    (a : IrrepClass G) :
    fourierIrrepBlock μ (normalizedCharacterSynthesis c) a = ((c a) * (a.dimension : ℂ)⁻¹ ^ 2) • 1 := by
  classical
  let F := fourierIrrepBlockCLM μ a
  let Z : IrrepCarrier a →L[ℂ] IrrepCarrier a := ((c a) * (a.dimension : ℂ)⁻¹ ^ 2) • 1
  have hs := (normalizedCharacterSynthesis_hasSum c).map F.toLinearMap.toAddMonoidHom F.continuous
  have he (b : IrrepClass G) : F (c b • normalizedCharacter b) = if b = a then Z else 0 := by
    by_cases hb : b = a
    · subst b
      rw [ite_eq_left rfl, map_smul, normalizedCharacter]
      change c a • fourierIrrepBlockCLM μ a (inverseFourierBlock a (((a.dimension : ℂ)⁻¹ ^ 2) • 1)) = Z
      rw [fourierIrrepBlockCLM_inverseFourierBlock_self, smul_smul]
    · rw [ite_eq_right hb, map_smul, normalizedCharacter]
      change c b • fourierIrrepBlockCLM μ a (inverseFourierBlock b (((b.dimension : ℂ)⁻¹ ^ 2) • 1)) = 0
      rw [fourierIrrepBlockCLM_inverseFourierBlock_ne μ (Ne.symm hb)]
      exact smul_zero (M := ℂ) (A := IrrepCarrier a →L[ℂ] IrrepCarrier a) (c b)
  change HasSum (fun b => F (c b • normalizedCharacter b)) (F (normalizedCharacterSynthesis c)) at hs
  have hz : HasSum (fun b => if b = a then Z else 0) (F (normalizedCharacterSynthesis c)) := by
    simpa only [he] using hs
  exact hz.unique (hasSum_ite_eq a Z)

omit [Measure.IsMulRightInvariant μ] in
theorem bochnerWeightedTrace_normalizedCharacterSynthesis (c : CompactDualL1 G)
    (a : IrrepClass G) : bochnerWeightedTrace μ (normalizedCharacterSynthesis c) a = c a := by
  rw [bochnerWeightedTrace_of_scalar _ _ _ _ (fourierIrrepBlock_normalizedCharacterSynthesis μ c a)]
  field_simp [dimension_cast_ne_zero a]

theorem inverseFourierBlock_central (f : C(G, ℂ)) (hf : IsCentral f) (a : IrrepClass G) :
    inverseFourierBlock a (fourierIrrepBlock μ f a) =
      bochnerWeightedTrace μ f a • normalizedCharacter a := by
  obtain ⟨z,hz⟩ := fourierIrrepBlock_scalar_of_central μ hf a
  rw [bochnerWeightedTrace_of_scalar μ f a z hz, hz, normalizedCharacter]
  let L := inverseFourierBlockL a
  change L (z • 1) = ((a.dimension : ℂ) ^ 2 * z) • L (((a.dimension : ℂ)⁻¹ ^ 2) • 1)
  rw [← map_smul, smul_smul]
  congr 2
  field_simp [dimension_cast_ne_zero a]

omit [Measure.IsMulRightInvariant μ] in
theorem compactCentralFourierAlgebra [T2Space G] (f : C(G, ℂ)) (hc : IsCentral f) :
    (Summable (weightedFourierTraceSize μ f) ↔
      ∃ c : CompactDualL1 G, normalizedCharacterSynthesis c = f) ∧
    (∀ c : CompactDualL1 G, normalizedCharacterSynthesis c = f →
      (∀ a, bochnerWeightedTrace μ f a = c a) ∧
        ‖c‖ = ∑' a, weightedFourierTraceSize μ f a) := by
  let _ : Measure.IsMulRightInvariant μ := compactProbability_isMulRightInvariant μ
  have hnorm (a : IrrepClass G) := norm_bochnerWeightedTrace_eq_of_central μ f hc a
  constructor
  · constructor
    · intro hsum
      let c : CompactDualL1 G := ⟨bochnerWeightedTrace μ f, memℓp_gen (by
        simpa only [ENNReal.toReal_one, Real.rpow_one, hnorm] using hsum)⟩
      refine ⟨c, ?_⟩
      have hinv := ((compactHausdorffFourierAlgebra μ f).2.2 hsum).2.2
      have hcong (a : IrrepClass G) : inverseFourierBlock a (fourierIrrepBlock μ f a) =
          c a • normalizedCharacter a := inverseFourierBlock_central μ f hc a
      exact (normalizedCharacterSynthesis_hasSum c).unique (by simpa only [hcong] using hinv)
    · rintro ⟨c,rfl⟩
      exact (compactDualL1_summable_norm c).congr (fun a => by
        rw [← bochnerWeightedTrace_normalizedCharacterSynthesis μ c a]
        exact hnorm a)
  · intro c he
    have hcoef (a : IrrepClass G) : bochnerWeightedTrace μ f a = c a := by
      rw [← he, bochnerWeightedTrace_normalizedCharacterSynthesis]
    refine ⟨hcoef, ?_⟩
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (1 : ℝ≥0∞).toReal) c
    simpa only [ENNReal.toReal_one, Real.rpow_one, ← hcoef, hnorm] using h

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem normalizedCharacterSynthesis_norm_le (c : CompactDualL1 G) :
    ‖normalizedCharacterSynthesis c‖ ≤ ‖c‖ := by
  have hsum := normalizedCharacterSynthesis_summableNorm c
  have hnorm : ‖c‖ = ∑' a, ‖c a‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (1 : ℝ≥0∞).toReal) c
  rw [hnorm]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  exact hsum.tsum_le_tsum (fun a => norm_smul_normalizedCharacter_le (c a) a)
    (compactDualL1_summable_norm c)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
def normalizedCharacterSynthesisCLM : CompactDualL1 G →L[ℂ] C(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := normalizedCharacterSynthesis
      map_add' := by
        intro c d
        apply (normalizedCharacterSynthesis_hasSum (c+d)).unique
        have h := (normalizedCharacterSynthesis_hasSum c).add (normalizedCharacterSynthesis_hasSum d)
        convert h using 1
        funext a
        change (c a + d a) • normalizedCharacter a = _
        exact add_smul (c a) (d a) _
      map_smul' := by
        intro z c
        apply (normalizedCharacterSynthesis_hasSum (z • c)).unique
        have h := (normalizedCharacterSynthesis_hasSum c).const_smul z
        convert h using 1
        funext a
        change (z * c a) • normalizedCharacter a = _
        exact mul_smul z (c a) _ }
    1 (fun c => (normalizedCharacterSynthesis_norm_le c).trans_eq (one_mul _).symm)

end Synthesis

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
