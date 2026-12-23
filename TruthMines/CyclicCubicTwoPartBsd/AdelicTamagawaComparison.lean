module

public import TruthMines.CyclicCubicTwoPartBsd.AdelicGaugeVolume
public import TruthMines.Core.NumberTheory.Arith.Place.AdicCompletionComparison
import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.RationalEuler
import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointBaseChange
import TruthMines.CyclicCubicTwoPartBsd.NumberFieldTamagawaAndTorsion

/-!
# Identify the adelic elliptic Tamagawa volume with the existing BSD factors

At every finite place the smooth-reduction subgroup index in the
Euler-corrected native gauge is the Tamagawa number defined using Mathlib's
adic completion. The comparison transports the actual smooth-reduction
subgroup on an actual minimal Weierstrass model, including its
projective reduction to infinity. The finite differential correction for a
nonminimal equation remains a product of local scales. This identifies the
minimal-Weierstrass volume term of the BSD expressions, not the conjectural
leading-coefficient formula. The comparison with a fractional ideal norm or
the schematic Néron component groups is not stated here.

See Tate, *Algorithm for determining the type of a singular fiber in an
elliptic pencil*, §5, Theorem 5.2; and Conrad, *Néron models, Tamagawa factors,
and Tate-Shafarevich*, §6, equation (6.3), for the local and global formulas.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open NumberField WeierstrassCurve IsLocalRing Set
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open scoped Classical ENNReal BigOperators

namespace TruthMines.CyclicCubicTwoPartBsd

variable {K : Type*} [Field K] [NumberField K]

/-- The already defined field-equivalence point map respects actual addition. -/
private def pointAddEquivOfFieldEquiv {F L : Type*} [Field F] [Field L]
    (e : F ≃+* L) (V : WeierstrassCurve F) :
    V.toAffine.Point ≃+ (V.map e.toRingHom).toAffine.Point where
  __ := weierstrassPointEquivOfRingEquiv e V
  map_add' P Q := by
    let : Algebra F L := e.toRingHom.toAlgebra
    have hm (R : V.toAffine.Point) :
        weierstrassPointEquivOfRingEquiv e V R = baseChangePointHom L V R := by
      cases R with
      | zero => exact (map_zero (baseChangePointHom L V)).symm
      | some x y h =>
        obtain ⟨h', he⟩ := baseChangePointHom_some L V h
        rw [he]
        rfl
    change weierstrassPointEquivOfRingEquiv e V (P + Q) =
      weierstrassPointEquivOfRingEquiv e V P + weierstrassPointEquivOfRingEquiv e V Q
    simp only [hm, map_add]
    rfl

variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
local notation "F" => v.place.Completion
local notation "O" => integers F

/-- The existing BSD smooth-reduction set is exactly the native analytic
smooth-specialization subgroup on the same minimal model. -/
private theorem nativeSmoothSubgroup_set_eq (V : WeierstrassCurve F) [V.IsElliptic] [V.IsMinimal O] :
    (placeNativeSmoothReductionSubgroup v V : Set V.toAffine.Point) = nonsingularReductionSet O V := by
  ext P
  change (∃ Q, nativeSmoothSpecializes V P Q) ↔ P ∈ nonsingularReductionSet O V
  cases P with
  | zero =>
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨.zero, trivial⟩
  | some x y h =>
    change (∃ Q, nativeSmoothSpecializes V (.some x y h) Q) ↔
      (¬ ∃ X : O, algebraMap O F X = x) ∨
        ∃ (X Y : O), algebraMap O F X = x ∧ algebraMap O F Y = y ∧
          (V.reduction O).toAffine.Nonsingular (residue O X) (residue O Y)
    constructor
    · rintro ⟨Q, hQ⟩
      cases Q with
      | zero =>
        left
        intro ⟨X, hX⟩
        have hx : ‖x‖ ≤ 1 := by
          change (X : F) = x at hX
          exact hX ▸ mem_integers.mp X.property
        have hy := norm_y_le_one_of_integral_x V (normIntegral_of_isIntegral V) h.1 hx
        have hInf : nativeProjectiveSpecializesInfinity V (.some x y h) := hQ
        have hh : nativeReducesInfinity V (.some x y h) :=
          (nativeProjectiveSpecializesInfinity_iff V _).mp hInf
        exact (not_lt_of_ge hy) (reduces_infinity_affine_iff.mp hh).1
      | some xb yb hr =>
        right
        obtain ⟨X, Y, hX, hY, hrX, hrY⟩ := hQ
        refine ⟨X, Y, hX, hY, ?_⟩
        rwa [hrX, hrY]
    · rintro (hX | ⟨X, Y, hX, hY, hr⟩)
      · refine ⟨.zero, ?_⟩
        rcases nativeAffine_nonintegral_to_infinity V (normIntegral_of_isIntegral V) h with hx | hx
        · exact (hX ⟨⟨x,mem_integers.mpr hx.1⟩,rfl⟩).elim
        · exact hx
      · exact ⟨.some (residue O X) (residue O Y) hr, ⟨X, Y, hX, hY, rfl, rfl⟩⟩

/-- Thus the closure in the BSD definition is already the same subgroup. -/
private theorem nativeSmoothSubgroup_eq (V : WeierstrassCurve F) [V.IsElliptic] [V.IsMinimal O] :
    placeNativeSmoothReductionSubgroup v V = nonsingularReductionSubgroup O V := by
  unfold nonsingularReductionSubgroup
  rw [← nativeSmoothSubgroup_set_eq v V, AddSubgroup.closure_eq]


section DvrTransport

variable {R₁ R₂ F₁ F₂ : Type*}
  [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
  [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
  [Field F₁] [Field F₂]
  [Algebra R₁ F₁] [IsFractionRing R₁ F₁]
  [Algebra R₂ F₂] [IsFractionRing R₂ F₂]
  (eR : R₁ ≃+* R₂) (eF : F₁ ≃+* F₂)
  (hcomm : ∀ r : R₁, algebraMap R₂ F₂ (eR r) = eF (algebraMap R₁ F₁ r))

private theorem nonsingularReductionSet_transport (V : WeierstrassCurve F₁) [V.IsMinimal R₁]
    (P : V.toAffine.Point) :
    letI : (V.map eF.toRingHom).IsMinimal R₂ :=
      (dvrWeierstrass_isMinimal_map_iff eR eF hcomm V).mpr ‹_›
    pointAddEquivOfFieldEquiv eF V P ∈ nonsingularReductionSet R₂ (V.map eF.toRingHom) ↔
      P ∈ nonsingularReductionSet R₁ V := by
  let : (V.map eF.toRingHom).IsMinimal R₂ := (dvrWeierstrass_isMinimal_map_iff eR eF hcomm V).mpr ‹_›
  have hred := dvrWeierstrass_reduction_map eR eF hcomm V
  let eκ := ResidueField.mapEquiv eR
  have hr (X Y : R₁) :
      ((V.map eF.toRingHom).reduction R₂).toAffine.Nonsingular
        (residue R₂ (eR X)) (residue R₂ (eR Y)) ↔
          (V.reduction R₁).toAffine.Nonsingular (residue R₁ X) (residue R₁ Y) := by
    rw [hred]
    change ((V.reduction R₁).map eκ.toRingHom).toAffine.Nonsingular
      (eκ (residue R₁ X)) (eκ (residue R₁ Y)) ↔ _
    exact (V.reduction R₁).toAffine.map_nonsingular (f := eκ.toRingHom)
      eκ.injective (residue R₁ X) (residue R₁ Y)
  have hQ (X : R₂) (x : F₁) :
      algebraMap R₂ F₂ X = eF x ↔ algebraMap R₁ F₁ (eR.symm X) = x := by
    rw [← eF.injective.eq_iff, ← hcomm, eR.apply_symm_apply]
  have hx (x : F₁) : (∃ X : R₂, algebraMap R₂ F₂ X = eF x) ↔
      ∃ X : R₁, algebraMap R₁ F₁ X = x :=
    ⟨fun ⟨X, hX⟩ ↦ ⟨eR.symm X, (hQ _ _).mp hX⟩,
      fun ⟨X, hX⟩ ↦ ⟨eR X, (hcomm X).trans (congrArg eF hX)⟩⟩
  cases P with
  | zero => rfl
  | some x y hP =>
    change ((¬ ∃ X : R₂, algebraMap R₂ F₂ X = eF x) ∨
        ∃ X Y : R₂, algebraMap R₂ F₂ X = eF x ∧ algebraMap R₂ F₂ Y = eF y ∧
          ((V.map eF.toRingHom).reduction R₂).toAffine.Nonsingular (residue R₂ X) (residue R₂ Y)) ↔
      ((¬ ∃ X : R₁, algebraMap R₁ F₁ X = x) ∨
        ∃ X Y : R₁, algebraMap R₁ F₁ X = x ∧ algebraMap R₁ F₁ Y = y ∧
          (V.reduction R₁).toAffine.Nonsingular (residue R₁ X) (residue R₁ Y))
    refine or_congr (not_congr (hx x)) ⟨?_, ?_⟩
    · rintro ⟨X, Y, hX, hY,hS⟩
      refine ⟨eR.symm X,eR.symm Y,(hQ _ _).mp hX,(hQ _ _).mp hY,
        (hr _ _).mp ?_⟩
      simpa only [eR.apply_symm_apply] using hS
    · rintro ⟨X, Y, hX, hY,hS⟩
      exact ⟨eR X,eR Y,(hcomm _).trans (congrArg eF hX),
        (hcomm _).trans (congrArg eF hY),(hr _ _).mpr hS⟩

private theorem nonsingularReductionIndex_transport (V : WeierstrassCurve F₁) [V.IsMinimal R₁] :
    letI : (V.map eF.toRingHom).IsMinimal R₂ :=
      (dvrWeierstrass_isMinimal_map_iff eR eF hcomm V).mpr ‹_›
    (nonsingularReductionSubgroup R₂ (V.map eF.toRingHom)).index =
      (nonsingularReductionSubgroup R₁ V).index := by
  let : (V.map eF.toRingHom).IsMinimal R₂ := (dvrWeierstrass_isMinimal_map_iff eR eF hcomm V).mpr ‹_›
  let e := pointAddEquivOfFieldEquiv eF V
  have hs : nonsingularReductionSet R₂ (V.map eF.toRingHom) = e '' nonsingularReductionSet R₁ V := by
    ext Q
    obtain ⟨P,rfl⟩ := e.surjective Q
    refine (nonsingularReductionSet_transport eR eF hcomm V P).trans ⟨?_, ?_⟩
    · exact mem_image_of_mem e
    · rintro ⟨R, hR, hRP⟩
      exact (e.injective hRP) ▸ hR
  have hh : nonsingularReductionSubgroup R₂ (V.map eF.toRingHom) =
      (nonsingularReductionSubgroup R₁ V).map e.toAddMonoidHom := by
    unfold nonsingularReductionSubgroup
    rw [hs, AddMonoidHom.map_closure]
    rfl
  rw [hh]
  exact (nonsingularReductionSubgroup R₁ V).index_map_equiv e

end DvrTransport

private theorem index_at_mapped_minimalModel
    {L R : Type*} [Field L] [Algebra K L]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R L] [IsFractionRing R L]
    (e : F ≃ₐ[K] L) (eR : O ≃+* R)
    (heR : ∀ r : O, algebraMap R L (eR r) = e (algebraMap O F r))
    (W : WeierstrassCurve K) [W.IsElliptic] :
    finiteGaugeIndexAt v W =
      (nonsingularReductionSubgroup R ((W.baseChange L).minimal R)).index := by
  let D := ((W.baseChange L).exists_isMinimal R).choose
  let B : VariableChange F := D.map e.symm.toRingEquiv.toRingHom
  have hD : B.map e.toRingEquiv.toRingHom = D := by
    show (D.map e.symm.toRingEquiv.toRingHom).map e.toRingEquiv.toRingHom = D
    rw [VariableChange.map_map]
    have hid : e.toRingEquiv.toRingHom.comp e.symm.toRingEquiv.toRingHom = RingHom.id L :=
      RingHom.ext e.apply_symm_apply
    rw [hid, VariableChange.map_id]
  have hm : (B • W.baseChange F).map e.toRingEquiv.toRingHom = (W.baseChange L).minimal R := by
    rw [← (W.baseChange F).map_variableChange B, hD]
    change D • (W.baseChange F).map e.toRingEquiv.toRingHom = D • W.baseChange L
    exact congrArg (D • ·) (W.map_baseChange (S := K) e.toAlgHom)
  have hmin : (B • W.baseChange F).IsMinimal O := by
    apply (dvrWeierstrass_isMinimal_map_iff eR e.toRingEquiv heR _).mp
    show ((B • W.baseChange F).map e.toRingEquiv.toRingHom).IsMinimal R
    rw [hm]
    infer_instance
  let : (B • W.baseChange F).IsMinimal O := hmin
  let C : MinimalizingHeightChangeAtPPlace v W := ⟨B, hmin⟩
  have hidx : finiteGaugeIndexAt v W =
      (placeNativeSmoothReductionSubgroup v (B • W.baseChange F)).index :=
    finiteGaugeIndexAt_eq_index_of_minimalizing v W C
  have hN : (placeNativeSmoothReductionSubgroup v (B • W.baseChange F)).index =
      (nonsingularReductionSubgroup O (B • W.baseChange F)).index :=
    congrArg AddSubgroup.index (nativeSmoothSubgroup_eq v (B • W.baseChange F))
  let U := (B • W.baseChange F).map e.toRingEquiv.toRingHom
  let : U.IsMinimal R :=
    (dvrWeierstrass_isMinimal_map_iff eR e.toRingEquiv heR (B • W.baseChange F)).mpr hmin
  have hT : (nonsingularReductionSubgroup R U).index =
      (nonsingularReductionSubgroup O (B • W.baseChange F)).index :=
    nonsingularReductionIndex_transport eR e.toRingEquiv heR (B • W.baseChange F)
  have hreduce (U₁ U₂ : WeierstrassCurve L) (h : U₁ = U₂)
      [U₁.IsMinimal R] [U₂.IsMinimal R] :
      (nonsingularReductionSubgroup R U₁).index =
        (nonsingularReductionSubgroup R U₂).index := by
    subst U₂
    rfl
  exact hidx.trans (hN.trans (hT.symm.trans (hreduce U _ hm)))

private theorem bsd_index_at_pPlace {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (w : PPlace K p) (W : WeierstrassCurve K) [W.IsElliptic] :
    finiteGaugeIndexAt w W = numberFieldLocalTamagawa W w.val := by
  exact index_at_mapped_minimalModel (L := w.val.adicCompletion K)
    (R := ↥(w.val.adicCompletionIntegers K)) w (adicCompletionAlgEquivPlaceCompletion w.val)
    (completionAdicIntegersEquiv w.val) (completionAdicIntegersEquiv_compat w.val) W

private theorem finiteGaugeIndex_unwrap {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (z : FinPlace K) :
    letI : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
    let w : PPlace K z.resPrime.val := ⟨z, rfl⟩
    finiteGaugeIndex W z = finiteGaugeIndexAt w W := by
  dsimp only [finiteGaugeIndex, finiteGaugeDataAt]

/-- The native smooth-reduction index equals the existing BSD number at each finite place. -/
theorem finiteGaugeIndex_eq_numberFieldLocalTamagawa {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (z : FinPlace K) :
    finiteGaugeIndex W z = numberFieldLocalTamagawa W z := by
  let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  let w : PPlace K z.resPrime.val := ⟨z, rfl⟩
  have hf : finiteGaugeIndex W z = finiteGaugeIndexAt w W :=
    finiteGaugeIndex_unwrap W z
  have ha : finiteGaugeIndexAt w W = numberFieldLocalTamagawa W z :=
    bsd_index_at_pPlace w W
  exact hf.trans ha

/-- The usual local Tamagawa index is unchanged by a global change of Weierstrass coordinates. -/
theorem numberFieldLocalTamagawa_variableChange {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : VariableChange K) (z : FinPlace K) :
    numberFieldLocalTamagawa (A • W) z = numberFieldLocalTamagawa W z := by
  let L := z.adicCompletion K
  let R := z.adicCompletionIntegers K
  let V := W.baseChange L
  let V' := (A • W).baseChange L
  let C := (V.exists_isMinimal R).choose
  let D := (V'.exists_isMinimal R).choose
  let B := A.map (algebraMap K L)
  have hB : B • V = V' := W.map_variableChange A (algebraMap K L)
  have h : (D * B * C⁻¹) • V.minimal R = V'.minimal R := by
    change (D * B * C⁻¹) • (C • V) = D • V'
    simp only [mul_smul, inv_smul_smul, hB]
  have hΔ : (V.minimal R).Δ ≠ 0 := by
    change (C • W.baseChange L).Δ ≠ 0
    exact (C • W.baseChange L).isUnit_Δ.ne_zero
  unfold numberFieldLocalTamagawa
  exact nonsingularReductionSubgroup_index_eq_of_isMinimal R hΔ h

/-- The BSD local numbers have finite multiplicative support, not merely a formal finprod. -/
theorem numberFieldLocalTamagawa_finiteSupport {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (Function.mulSupport (numberFieldLocalTamagawa W)).Finite := by
  have h : numberFieldLocalTamagawa W = finiteGaugeIndex W :=
    funext fun z ↦ (finiteGaugeIndex_eq_numberFieldLocalTamagawa W z).symm
  rw [h]
  have hs : Function.mulSupport (finiteGaugeIndex W) =
      Function.mulSupport (fun z ↦ (finiteGaugeIndex W z : ℝ≥0∞)) := by
    ext z
    simp [Function.mem_mulSupport]
  rw [hs]
  exact finiteGaugeIndex_finiteSupport W

/-- The existing BSD scalar period, true finite Euler-corrected Haar factors, and
the existing BSD Tamagawa numbers agree for the same arbitrary equation.
The finite differential factors account for the equation not being minimal. -/
theorem adelicTamagawaVolume_eq_bsd {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    adelicTamagawaMeasure W Set.univ =
      ENNReal.ofReal (globalMinimalArchimedeanPeriod W) *
        (numberFieldGlobalTamagawa W : ℝ≥0∞) *
          ∏ᶠ z : FinPlace K, finiteGaugeScale W z := by
  rw [adelicTamagawaVolume_eq_infinitePlacePeriods]
  have hs : 0 < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hp (q : InfinitePlace K) : 0 ≤ infinitePlacePeriod W q := by
    apply (ENNReal.ofReal_pos.mp _).le
    rw [← infiniteLocalGauge_univ_eq_infinitePlacePeriod]
    exact (adelicLocalMass_pos_finite W (Place.inf q)).1
  have hc :
      (numberFieldGlobalTamagawa W : ℝ≥0∞) =
        ∏ᶠ z : FinPlace K, (numberFieldLocalTamagawa W z : ℝ≥0∞) :=
    map_finprod (Nat.castRingHom ℝ≥0∞) (numberFieldLocalTamagawa_finiteSupport W)
  rw [globalMinimalArchimedeanPeriod, ENNReal.ofReal_div_of_pos hs,
    ENNReal.ofReal_prod_of_nonneg (fun q _ ↦ hp q), hc]
  simp only [finiteGaugeIndex_eq_numberFieldLocalTamagawa, adelicDiscriminantFactor,
    div_eq_mul_inv]
  ac_rfl

/-- If the BSD model is minimal at all finite places, its period and Tamagawa
product give the adelic volume without a differential correction. -/
theorem adelicTamagawaVolume_eq_bsd_of_globalMinimal {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : IsNumberFieldGlobalMinimalModel W) :
    adelicTamagawaMeasure W Set.univ =
      ENNReal.ofReal (globalMinimalArchimedeanPeriod W) *
        (numberFieldGlobalTamagawa W : ℝ≥0∞) := by
  rw [adelicTamagawaVolume_eq_bsd]
  have hScale (z : FinPlace K) : finiteGaugeScale W z = 1 := by
    let e := adicCompletionAlgEquivPlaceCompletion z
    apply finiteGaugeScale_eq_one_of_isMinimal
    apply (dvrWeierstrass_isMinimal_map_iff (completionAdicIntegersEquiv z)
      e.toRingEquiv (completionAdicIntegersEquiv_compat z) _).mp
    change ((W.baseChange z.place.Completion).map e.toRingEquiv.toRingHom).IsMinimal
      (z.adicCompletionIntegers K)
    have he := W.map_baseChange (S := K) e.toAlgHom
    rw [show (W.baseChange z.place.Completion).map e.toRingEquiv.toRingHom =
        W.baseChange (z.adicCompletion K) from he]
    exact hW.2 z
  simp only [hScale, finprod_one, mul_one]


/-- The BSD volume term uses the period on the globally minimal equation
but may use the Tamagawa indices computed from the original equation. -/
theorem adelicTamagawaVolume_eq_bsd_from_globalMinimalModel {K : Type} [Field K] [NumberField K]
    (W W_min : WeierstrassCurve K) [W.IsElliptic] [W_min.IsElliptic]
    (h : IsNumberFieldGlobalMinimalModelFor W W_min) :
    adelicTamagawaMeasure W_min Set.univ =
      ENNReal.ofReal (globalMinimalArchimedeanPeriod W_min) *
        (numberFieldGlobalTamagawa W : ℝ≥0∞) := by
  obtain ⟨⟨A, rfl⟩, hmin⟩ := h
  rw [adelicTamagawaVolume_eq_bsd_of_globalMinimal _ hmin]
  simp only [numberFieldGlobalTamagawa, numberFieldLocalTamagawa_variableChange]

end TruthMines.CyclicCubicTwoPartBsd
