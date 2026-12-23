module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.FiniteGauge
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalMinimalPolynomials
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Independence of the finite gauge from the choice of minimal equation

A change between two minimal equations is integral with unit scale.
It preserves the identity formal disk, and the pushed-forward Haar
measures therefore agree since both give that disk the same volume.
The Euler factor and the absolute differential factor also agree.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory WeierstrassCurve IsLocalRing NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
open scoped Classical ENNReal

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

private def affineCoordinatesChange {F : Type*} [Field F] (A : VariableChange F) :
    F × F ≃ F × F where
  toFun z := (variableChangeX A z.1, variableChangeY A z.1 z.2)
  invFun z := (variableChangeXInv A z.1, variableChangeYInv A z.1 z.2)
  left_inv z := Prod.ext (variableChangeX_left_inv A z.1) (variableChangeY_left_inv A z.1 z.2)
  right_inv z := Prod.ext (variableChangeX_right_inv A z.1) (variableChangeY_right_inv A z.1 z.2)

private theorem affineCoordinatesChange_mul {F : Type*} [Field F] (A B : VariableChange F)
    (z : F × F) :
    affineCoordinatesChange (A * B) z = affineCoordinatesChange B (affineCoordinatesChange A z) := by
  simp only [affineCoordinatesChange, Equiv.coe_fn_mk, variableChangeX, variableChangeY]
  ext <;> simp only [VariableChange.mul_def, Units.val_mul] <;> ring

private theorem affineCoordinatesChange_one {F : Type*} [Field F] (z : F × F) :
    affineCoordinatesChange 1 z = z := by
  simp [affineCoordinatesChange, variableChangeX, variableChangeY, VariableChange.one_def]

private theorem affineCoordinatesChange_between {F : Type*} [Field F] (C D : VariableChange F)
    (z : F × F) :
    affineCoordinatesChange (D * C⁻¹) ((affineCoordinatesChange D).symm z) =
      (affineCoordinatesChange C).symm z := by
  apply (affineCoordinatesChange C).injective
  rw [← affineCoordinatesChange_mul, inv_mul_cancel_right, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
local notation "L" => v.place.Completion
local notation "O" => integers L
local notation "q" => Nat.card (ResidueField O)

private def IntegralPair (z : L × L) : Prop :=
  z.1 ∈ range (algebraMap O L) ∧ z.2 ∈ range (algebraMap O L)

omit [Fact p.Prime] in
private theorem integralPair_preserved (B : VariableChange O) (z : L × L)
    (hz : IntegralPair v z) : IntegralPair v (affineCoordinatesChange (B.baseChange L) z) := by
  rcases hz with ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  change (x : L) = z.1 at hx
  change (y : L) = z.2 at hy
  exact ⟨⟨(B.u : O) ^ 2 * x + B.r, by
      simp [affineCoordinatesChange, variableChangeX, VariableChange.baseChange, hx]⟩,
    ⟨(B.u : O) ^ 3 * y + (B.u : O) ^ 2 * B.s * x + B.t, by
      simp [affineCoordinatesChange, variableChangeY, VariableChange.baseChange, hx, hy]⟩⟩

omit [Fact p.Prime] in
private theorem integralPair_change_iff (B : VariableChange O) (z : L × L) :
    IntegralPair v (affineCoordinatesChange (B.baseChange L) z) ↔ IntegralPair v z := by
  refine ⟨fun h ↦ ?_, integralPair_preserved v B z⟩
  have h' := integralPair_preserved v B⁻¹ _ h
  rw [← affineCoordinatesChange_mul,
    show B.baseChange L * (B⁻¹).baseChange L = 1 from by
      change (VariableChange.mapHom (algebraMap O L)) B *
        (VariableChange.mapHom (algebraMap O L)) B⁻¹ = 1
      rw [← map_mul,mul_inv_cancel,map_one],
    affineCoordinatesChange_one] at h'
  exact h'

omit [Fact p.Prime] in
private theorem formalDisk_affine_iff (V : WeierstrassCurve L) [V.IsElliptic] [V.IsIntegral O]
    (x y : L) (h : V.toAffine.Nonsingular x y) :
    nativeProjectiveSpecializesInfinity V (.some x y h) ↔ ¬ IntegralPair v (x,y) := by
  refine ⟨fun hInf hInt ↦ ?_, fun hInt ↦ ?_⟩
  · obtain ⟨Y, hY⟩ := hInt.2
    change (Y : L) = y at hY
    have hy : ‖y‖ ≤ 1 := hY ▸ mem_integers.mp Y.property
    have hInfRay : nativeReducesInfinity V (.some x y h) :=
      (nativeProjectiveSpecializesInfinity_iff V _).mp hInf
    exact (not_lt_of_ge hy) (reduces_infinity_affine_iff.mp hInfRay).1
  · rcases nativeAffine_nonintegral_to_infinity V (normIntegral_of_isIntegral V) h with hxy | hInf
    · exact (hInt ⟨⟨⟨x,mem_integers.mpr hxy.1⟩,rfl⟩,
        ⟨⟨y,mem_integers.mpr hxy.2⟩,rfl⟩⟩).elim
    · exact hInf

private theorem minimalizingChangeTransition_integral (W : WeierstrassCurve K) [W.IsElliptic]
    (C D : MinimalizingHeightChangeAtPPlace v W) :
    ∃ B : VariableChange O, B.baseChange L = D.val * C.val⁻¹ := by
  let V := W.baseChange L
  let : (C.val • V).IsMinimal O := C.property
  let : (D.val • V).IsMinimal O := D.property
  have hE : (D.val * C.val⁻¹) • (C.val • V) = D.val • V := by
    rw [← mul_smul, inv_mul_cancel_right]
  exact dvr_exists_integral_variableChange_of_isMinimal O (C.val • V).Δ'.ne_zero hE

private def formalDiskOnOriginal (W : WeierstrassCurve K) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W) : Set (NativeCompletionPoint W v.place) :=
  let V := W.baseChange L
  let : (C.val • V).IsMinimal O := C.property
  (variableChangePointEquiv C.val V).symm ⁻¹' (placeNativeFormalDisc v (C.val • V) : Set _)

private theorem formalDiskOnOriginal_independent (W : WeierstrassCurve K) [W.IsElliptic]
    (C D : MinimalizingHeightChangeAtPPlace v W) :
    formalDiskOnOriginal v W C = formalDiskOnOriginal v W D := by
  let V := W.baseChange L
  let : (C.val • V).IsMinimal O := C.property
  let : (D.val • V).IsMinimal O := D.property
  obtain ⟨B, hB⟩ := minimalizingChangeTransition_integral v W C D
  ext P
  cases P with
  | zero => rfl
  | some x y h =>
    change nativeProjectiveSpecializesInfinity (C.val • V)
      (variableChangePointInvFun C.val V (.some x y h)) ↔
        nativeProjectiveSpecializesInfinity (D.val • V)
          (variableChangePointInvFun D.val V (.some x y h))
    simp only [variableChangePointInvFun, formalDisk_affine_iff]
    have hc := affineCoordinatesChange_between C.val D.val (x,y)
    rw [← hB] at hc
    change ¬ IntegralPair v ((affineCoordinatesChange C.val).symm (x,y)) ↔
      ¬ IntegralPair v ((affineCoordinatesChange D.val).symm (x,y))
    rw [← hc, integralPair_change_iff]

private theorem minimalGaugeOnOriginal_disk (W : WeierstrassCurve K) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W) :
    minimalGaugeOnOriginal v W C (formalDiskOnOriginal v W C) = ENNReal.ofReal ((q : ℝ)⁻¹) := by
  let V := W.baseChange L
  let T := C.val • V
  let : T.IsMinimal O := C.property
  let : TopologicalSpace T.toAffine.Point := nativePointAffineCompactificationTopology T
  let : MeasurableSpace T.toAffine.Point := nativePointAmbientBorel T
  let : BorelSpace T.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification T⟩
  let f := pointChangeHomeomorph C.val V
  let e := variableChangePointEquiv C.val V
  have heq : (f : T.toAffine.Point → V.toAffine.Point) = e :=
    funext (pointChangeHomeomorph_apply C.val V)
  have heqInv : (f.symm : V.toAffine.Point → T.toAffine.Point) = e.symm := by
    funext P
    apply f.injective
    calc
      f (f.symm P) = P := f.apply_symm_apply P
      _ = e (e.symm P) := (e.apply_symm_apply P).symm
      _ = f (e.symm P) := (pointChangeHomeomorph_apply C.val V (e.symm P)).symm
  have hd : MeasurableSet (placeNativeFormalDisc v T : Set T.toAffine.Point) :=
    (minimalFiniteGauge_spec v T).2.2.1
  have hM : MeasurableSet (formalDiskOnOriginal v W C) := by
    change MeasurableSet (e.symm ⁻¹' (placeNativeFormalDisc v T : Set _))
    rw [← heqInv]
    exact hd.preimage f.symm.continuous.measurable
  change Measure.map f (minimalFiniteGauge v T) (formalDiskOnOriginal v W C) = _
  rw [Measure.map_apply f.continuous.measurable hM, heq]
  change minimalFiniteGauge v T (e ⁻¹' (e.symm ⁻¹' (placeNativeFormalDisc v T : Set _))) = _
  simp only [← preimage_comp, AddEquiv.symm_comp_self]
  exact (minimalFiniteGauge_spec v T).2.2.2.1

private theorem compactHaar_eq_of_eq_mass {G : Type*}
    [AddGroup G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [CompactSpace G] [IsTopologicalAddGroup G]
    (μ ν : Measure G) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (A : Set G) (hν : ν A = μ A) (h1 : μ A ≠ 0) (h2 : μ A ≠ ∞) : μ = ν := by
  have heq := Measure.isAddInvariant_eq_smul_of_compactSpace μ ν
  have hh := congrArg (fun m : Measure G ↦ m A) heq
  rw [Measure.coe_nnreal_smul_apply, hν] at hh
  have H := congrArg (fun x : ℝ≥0∞ ↦ x * (μ A)⁻¹) hh
  simp only [mul_assoc, ENNReal.mul_inv_cancel h1 h2, mul_one] at H
  have J : μ.addHaarScalarFactor ν = 1 := by exact_mod_cast H.symm
  simpa only [J, one_smul] using heq

/-- The normalization on the actual formal disc fixes the otherwise
arbitrary constant of the additive Haar measure. -/
theorem minimalFiniteGauge_unique (V : WeierstrassCurve L) [V.IsElliptic] [V.IsMinimal O] :
    letI : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
    letI : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
    ∀ μ : Measure V.toAffine.Point, μ.IsAddHaarMeasure →
      μ (placeNativeFormalDisc v V : Set V.toAffine.Point) = ENNReal.ofReal ((q : ℝ)⁻¹) →
      μ = minimalFiniteGauge v V := by
  let : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
  let : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
  let : BorelSpace V.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification V⟩
  let : CompactSpace V.toAffine.Point := nativePointAffineCompactification_compactSpace V
  let : IsTopologicalAddGroup V.toAffine.Point := by
    change @IsTopologicalAddGroup V.toAffine.Point (nativePointAffineCompactificationTopology V) _
    rw [← finitePlacePointTopology_eq_affineCompactification v V]
    exact finitePlacePointMetric_topologicalGroup v V
  intro μ hμ hDisk
  let : μ.IsAddHaarMeasure := hμ
  let : (minimalFiniteGauge v V).IsAddHaarMeasure := (minimalFiniteGauge_spec v V).1
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.card_pos (α := ResidueField O))
  refine compactHaar_eq_of_eq_mass μ (minimalFiniteGauge v V)
    (placeNativeFormalDisc v V : Set V.toAffine.Point) ?_ ?_ ?_
  · rw [hDisk]
    exact (minimalFiniteGauge_spec v V).2.2.2.1
  · rw [hDisk]
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr hq)).ne'
  · rw [hDisk]
    exact ENNReal.ofReal_ne_top

/-- The minimal Haar gauge, pushed to the original curve, does not
depend on the chosen minimalizing variable change. -/
theorem minimalGaugeOnOriginal_independent (W : WeierstrassCurve K) [W.IsElliptic]
    (C D : MinimalizingHeightChangeAtPPlace v W) :
    minimalGaugeOnOriginal v W C = minimalGaugeOnOriginal v W D := by
  let μ := minimalGaugeOnOriginal v W C
  let ν := minimalGaugeOnOriginal v W D
  let : μ.IsAddHaarMeasure := minimalGaugeOnOriginal_isHaar v W C
  let : ν.IsAddHaarMeasure := minimalGaugeOnOriginal_isHaar v W D
  let A := formalDiskOnOriginal v W C
  have hμ : μ A = ENNReal.ofReal ((q : ℝ)⁻¹) := minimalGaugeOnOriginal_disk v W C
  have hν : ν A = μ A := by
    rw [hμ, show A = formalDiskOnOriginal v W D from formalDiskOnOriginal_independent v W C D]
    exact minimalGaugeOnOriginal_disk v W D
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.card_pos (α := ResidueField O))
  have h1 : μ A ≠ 0 := by rw [hμ]; exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr hq)).ne'
  have h2 : μ A ≠ ∞ := by rw [hμ]; exact ENNReal.ofReal_ne_top
  exact compactHaar_eq_of_eq_mass μ ν A hν h1 h2

/-- The differential modulus is independent of the choice of minimal
equation because the intermediate scale is a unit. -/
theorem finiteDifferentialScale_independent (W : WeierstrassCurve K) [W.IsElliptic]
    (C D : MinimalizingHeightChangeAtPPlace v W) :
    finiteDifferentialScale v C.val = finiteDifferentialScale v D.val := by
  obtain ⟨B,hB⟩ := minimalizingChangeTransition_integral v W C D
  have hu : ‖(((D.val * C.val⁻¹).u : Lˣ) : L)‖ = 1 := by
    rw [← hB]
    exact (isUnit_iff_norm (x := (B.u : O))).mp B.u.isUnit
  have hmul : ‖(D.val.u : L)‖ * ‖(C.val.u : L)‖⁻¹ = 1 := by
    simpa only [VariableChange.mul_def, VariableChange.inv_def, Units.val_mul,
      Units.val_inv_eq_inv_val, norm_mul, norm_inv] using hu
  have hn : ‖(C.val.u : L)‖ ≠ 0 := norm_ne_zero_iff.mpr C.val.u.ne_zero
  have hEq : ‖(D.val.u : L)‖ = ‖(C.val.u : L)‖ := by
    apply mul_right_cancel₀ (inv_ne_zero hn)
    rw [hmul, mul_inv_cancel₀ hn]
  simp only [finiteDifferentialScale, hEq]

/-- The corrected local gauge is independent of the auxiliary minimal
equation and the corresponding minimalizing change. -/
theorem finiteLocalGauge_independent (W : WeierstrassCurve K) [W.IsElliptic]
    (C D : MinimalizingHeightChangeAtPPlace v W) :
    finiteLocalGauge v W C = finiteLocalGauge v W D := by
  let V := W.baseChange L
  have hp : finiteEulerMass v (C.val • V) = finiteEulerMass v (D.val • V) := by
    unfold finiteEulerMass
    rw [dvr_localPolynomial_variableChange O V V.Δ'.ne_zero C.val,
      dvr_localPolynomial_variableChange O V V.Δ'.ne_zero D.val]
  change (finiteDifferentialScale v C.val * (finiteEulerMass v (C.val • V))⁻¹) •
    minimalGaugeOnOriginal v W C =
      (finiteDifferentialScale v D.val * (finiteEulerMass v (D.val • V))⁻¹) •
      minimalGaugeOnOriginal v W D
  rw [finiteDifferentialScale_independent v W C D, hp,
    minimalGaugeOnOriginal_independent v W C D]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
