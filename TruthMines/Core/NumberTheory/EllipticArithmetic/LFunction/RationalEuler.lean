module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalMinimalPolynomials
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Rational Weierstrass local Euler factors

Transport the local factors under compatible discrete valuation ring
and fraction field equivalences; identify Mathlib's factors at rational
finite places with the corresponding p-adic factors. This consolidates
the local transport portion of SprungChromaticConjectures, without
moving its global coefficient construction or modularity assumptions.
-/


@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler

open Filter Topology Polynomial NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative
open scoped Classical BigOperators

section DvrTransport

variable {R₁ R₂ K₁ K₂ : Type*}
  [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
  [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
  [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
  [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]

theorem dvrValuation_map_eq (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r)) :
    ∀ x : K₁,
      ((IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂) (eK x) =
        ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁) x := by
  obtain ⟨ϖ₁, hϖ₁⟩ := exists_irreducible R₁
  have hϖ₂ : Irreducible (eR ϖ₁) :=
    (MulEquiv.irreducible_iff eR.toMulEquiv).mpr hϖ₁
  have hint : ∀ r : R₁,
      (IsDiscreteValuationRing.maximalIdeal R₂).intValuation (eR r) =
        (IsDiscreteValuationRing.maximalIdeal R₁).intValuation r := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    · obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hr hϖ₁
      have hu₁ : (IsDiscreteValuationRing.maximalIdeal R₁).intValuation (u : R₁) = 1 :=
        intValuation_eq_one_iff.mpr (by
          change (u : R₁) ∉ IsLocalRing.maximalIdeal R₁
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
          exact u.isUnit)
      have hu₂ : (IsDiscreteValuationRing.maximalIdeal R₂).intValuation (eR (u : R₁)) = 1 :=
        intValuation_eq_one_iff.mpr (by
          change eR (u : R₁) ∉ IsLocalRing.maximalIdeal R₂
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
          exact u.isUnit.map eR.toRingHom)
      have hp₁ : (IsDiscreteValuationRing.maximalIdeal R₁).intValuation ϖ₁ = WithZero.exp (-1 : ℤ) :=
        (IsDiscreteValuationRing.maximalIdeal R₁).intValuation_singleton hϖ₁.ne_zero
          hϖ₁.maximalIdeal_eq
      have hp₂ : (IsDiscreteValuationRing.maximalIdeal R₂).intValuation (eR ϖ₁) = WithZero.exp (-1 : ℤ) :=
        (IsDiscreteValuationRing.maximalIdeal R₂).intValuation_singleton hϖ₂.ne_zero
          hϖ₂.maximalIdeal_eq
      rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_mul, map_pow, map_pow,
        hu₁, hu₂, hp₁, hp₂]
  intro x
  obtain ⟨a, b, hb, hfrac⟩ := IsFractionRing.div_surjective R₁ x
  rw [← hfrac, map_div₀, ← hcomm a, ← hcomm b, Valuation.map_div, Valuation.map_div,
    valuation_of_algebraMap, valuation_of_algebraMap,
    valuation_of_algebraMap, valuation_of_algebraMap, hint a, hint b]

omit [IsDomain R₁] [IsDiscreteValuationRing R₁] [IsDomain R₂] [IsDiscreteValuationRing R₂]
  [IsFractionRing R₁ K₁] [IsFractionRing R₂ K₂] in
theorem dvrWeierstrass_isIntegral_map_iff (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) ↔ WeierstrassCurve.IsIntegral R₁ W := by
  have hsquare : (algebraMap R₂ K₂).comp eR.toRingHom =
      eK.toRingHom.comp (algebraMap R₁ K₁) := RingHom.ext hcomm
  constructor
  · rintro ⟨W₂, hW₂⟩
    refine ⟨W₂.map eR.symm.toRingHom, ?_⟩
    have hsymm : (algebraMap R₁ K₁).comp eR.symm.toRingHom =
        eK.symm.toRingHom.comp (algebraMap R₂ K₂) := by
      ext r₂
      change algebraMap R₁ K₁ (eR.symm r₂) = eK.symm (algebraMap R₂ K₂ r₂)
      apply eK.injective
      rw [← hcomm, eR.apply_symm_apply, eK.apply_symm_apply]
    have hid : eK.symm.toRingHom.comp eK.toRingHom = RingHom.id K₁ :=
      RingHom.ext eK.symm_apply_apply
    simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hsymm, hid,
      WeierstrassCurve.map_id] using
      congrArg (fun W' ↦ W'.map eK.symm.toRingHom) hW₂
  · rintro ⟨W₁, rfl⟩
    refine ⟨W₁.map eR.toRingHom, ?_⟩
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hsquare]

theorem dvrWeierstrass_valuation_Δ_aux_map_eq (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    WeierstrassCurve.valuation_Δ_aux R₂ (W.map eK.toRingHom) =
      WeierstrassCurve.valuation_Δ_aux R₁ W := by
  by_cases hInt : WeierstrassCurve.IsIntegral R₁ W
  · have hInt₂ : WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
      (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr hInt
    apply Subtype.ext
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₂ (W.map eK.toRingHom),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₁ W,
      WeierstrassCurve.map_Δ]
    exact dvrValuation_map_eq eR eK hcomm W.Δ
  · have hInt₂ : ¬ WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
      fun h ↦ hInt ((dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mp h)
    unfold WeierstrassCurve.valuation_Δ_aux
    rw [dite_eq_right_of_eq_false (eq_false hInt), dite_eq_right_of_eq_false (eq_false hInt₂)]

theorem dvrWeierstrass_isMinimal_map_iff (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) ↔ WeierstrassCurve.IsMinimal R₁ W := by
  have hsmul : ∀ (C : VariableChange K₁),
      (C.map eK.toRingHom) • (W.map eK.toRingHom) = (C • W).map eK.toRingHom :=
    fun C ↦ W.map_variableChange C eK.toRingHom
  have hsmul_symm : ∀ (C₂ : VariableChange K₂),
      C₂ • (W.map eK.toRingHom) = ((C₂.map eK.symm.toRingHom) • W).map eK.toRingHom := by
    intro C₂
    have hC : (C₂.map eK.symm.toRingHom).map eK.toRingHom = C₂ := by
      have hid : eK.toRingHom.comp eK.symm.toRingHom = RingHom.id K₂ :=
        RingHom.ext eK.apply_symm_apply
      rw [VariableChange.map_map, hid, VariableChange.map_id]
    rw [← hsmul, hC]
  rw [WeierstrassCurve.isMinimal_iff, WeierstrassCurve.isMinimal_iff]
  constructor
  · intro hmax₂
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [one_smul]
      have h1 := hmax₂.1
      dsimp only at h1
      rw [one_smul] at h1
      exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mp h1
    · intro C hIntC hle
      dsimp only at hIntC hle ⊢
      have hIntC₂ : WeierstrassCurve.IsIntegral R₂ ((C.map eK.toRingHom) • (W.map eK.toRingHom)) := by
        rw [hsmul]
        exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm (C • W)).mpr hIntC
      have hle₂ : WeierstrassCurve.valuation_Δ_aux R₂ ((1 : VariableChange K₂) • W.map eK.toRingHom) ≤
          WeierstrassCurve.valuation_Δ_aux R₂ ((C.map eK.toRingHom) • W.map eK.toRingHom) := by
        rw [one_smul, hsmul, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
          dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C • W)]
        simpa only [one_smul] using hle
      have hres := hmax₂.2 hIntC₂ hle₂
      dsimp only at hres
      rw [one_smul, hsmul, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
        dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C • W)] at hres
      simpa only [one_smul] using hres
  · intro hmax₁
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [one_smul]
      have h1 := hmax₁.1
      dsimp only at h1
      rw [one_smul] at h1
      exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr h1
    · intro C₂ hIntC₂ hle₂
      dsimp only at hIntC₂ hle₂ ⊢
      let C₁ := C₂.map eK.symm.toRingHom
      have hIntC₁ : WeierstrassCurve.IsIntegral R₁ (C₁ • W) := by
        rw [hsmul_symm C₂] at hIntC₂
        exact (dvrWeierstrass_isIntegral_map_iff eR eK hcomm (C₁ • W)).mp hIntC₂
      have hle₁ : WeierstrassCurve.valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W) ≤
          WeierstrassCurve.valuation_Δ_aux R₁ (C₁ • W) := by
        rw [one_smul, hsmul_symm C₂, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
          dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C₁ • W)] at hle₂
        simpa only [one_smul] using hle₂
      have hres := hmax₁.2 hIntC₁ hle₁
      dsimp only at hres
      rw [one_smul, hsmul_symm C₂, dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm W,
        dvrWeierstrass_valuation_Δ_aux_map_eq eR eK hcomm (C₁ • W)]
      simpa only [one_smul] using hres

omit [IsDomain R₁] [IsDiscreteValuationRing R₁] [IsDomain R₂] [IsDiscreteValuationRing R₂]
  [IsFractionRing R₁ K₁] in
theorem dvrWeierstrass_integralModel_map (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) [WeierstrassCurve.IsIntegral R₁ W] :
    letI : WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
      (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr ‹_›
    (W.map eK.toRingHom).integralModel R₂ = (W.integralModel R₁).map eR.toRingHom := by
  let _ : WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
    (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr ‹_›
  have hsquare : (algebraMap R₂ K₂).comp eR.toRingHom =
      eK.toRingHom.comp (algebraMap R₁ K₁) := RingHom.ext hcomm
  have hr : ((W.integralModel R₁).map eR.toRingHom).baseChange K₂ = W.map eK.toRingHom := by
    change ((W.integralModel R₁).map eR.toRingHom).map (algebraMap R₂ K₂) = _
    rw [WeierstrassCurve.map_map, hsquare, ← WeierstrassCurve.map_map]
    exact congrArg (fun W' ↦ W'.map eK.toRingHom)
      (WeierstrassCurve.baseChange_integralModel_eq R₁ W)
  apply WeierstrassCurve.map_injective (IsFractionRing.injective R₂ K₂)
  exact (WeierstrassCurve.baseChange_integralModel_eq R₂ (W.map eK.toRingHom)).trans hr.symm

theorem dvrWeierstrass_reduction_map (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) [WeierstrassCurve.IsMinimal R₁ W] :
    letI : WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) :=
      (dvrWeierstrass_isMinimal_map_iff eR eK hcomm W).mpr ‹_›
    (W.map eK.toRingHom).reduction R₂ =
      (W.reduction R₁).map (ResidueField.mapEquiv eR).toRingHom := by
  let _ : WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) :=
    (dvrWeierstrass_isMinimal_map_iff eR eK hcomm W).mpr ‹_›
  unfold WeierstrassCurve.reduction
  rw [dvrWeierstrass_integralModel_map eR eK hcomm W, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map]
  rfl

def weierstrassPointEquivOfRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point where
  toFun
    | 0 => 0
    | Point.some x y h =>
        Point.some (e x) (e y)
          ((W.toAffine.map_nonsingular (f := e.toRingHom) e.injective x y).2 h)
  invFun
    | 0 => 0
    | Point.some x y h =>
        Point.some (e.symm x) (e.symm y)
          ((W.toAffine.map_nonsingular (f := e.toRingHom) e.injective
            (e.symm x) (e.symm y)).1 (by simpa using h))
  left_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp
  right_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp

theorem dvrWeierstrass_reductionTypes_map_iff (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    (WeierstrassCurve.HasGoodReduction R₂ (W.map eK.toRingHom) ↔
      WeierstrassCurve.HasGoodReduction R₁ W) ∧
    (WeierstrassCurve.HasMultiplicativeReduction R₂ (W.map eK.toRingHom) ↔
      WeierstrassCurve.HasMultiplicativeReduction R₁ W) ∧
    (WeierstrassCurve.HasSplitMultiplicativeReduction R₂ (W.map eK.toRingHom) ↔
      WeierstrassCurve.HasSplitMultiplicativeReduction R₁ W) := by
  have hmin := dvrWeierstrass_isMinimal_map_iff eR eK hcomm W
  have hvΔ : ((IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂) (W.map eK.toRingHom).Δ =
      ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁) W.Δ := by
    rw [WeierstrassCurve.map_Δ]
    exact dvrValuation_map_eq eR eK hcomm W.Δ
  have hvc₄ : ((IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂) (W.map eK.toRingHom).c₄ =
      ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁) W.c₄ := by
    rw [WeierstrassCurve.map_c₄]
    exact dvrValuation_map_eq eR eK hcomm W.c₄
  have hgood :
      WeierstrassCurve.HasGoodReduction R₂ (W.map eK.toRingHom) ↔
        WeierstrassCurve.HasGoodReduction R₁ W := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff, hmin, hvΔ]
  have hmult :
      WeierstrassCurve.HasMultiplicativeReduction R₂ (W.map eK.toRingHom) ↔
        WeierstrassCurve.HasMultiplicativeReduction R₁ W := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff, hmin, hvΔ, hvc₄]
  refine ⟨hgood, hmult, ?_⟩
  rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff,
    WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
  have hmap_poly₁ : ∀ (I : WeierstrassCurve R₁),
      Polynomial.map (algebraMap R₁ (IsLocalRing.ResidueField R₁))
        (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
          C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
      C (IsLocalRing.residue R₁ I.c₄) * X ^ 2 +
        C (IsLocalRing.residue R₁ (I.a₁ * I.c₄)) * X -
        C (IsLocalRing.residue R₁ (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) := by
    intro I
    change Polynomial.map (IsLocalRing.residue R₁) _ = _
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
  have hmap_poly₂ : ∀ (I : WeierstrassCurve R₂),
      Polynomial.map (algebraMap R₂ (IsLocalRing.ResidueField R₂))
        (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
          C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
      C (IsLocalRing.residue R₂ I.c₄) * X ^ 2 +
        C (IsLocalRing.residue R₂ (I.a₁ * I.c₄)) * X -
        C (IsLocalRing.residue R₂ (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) := by
    intro I
    change Polynomial.map (IsLocalRing.residue R₂) _ = _
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
  constructor
  · rintro ⟨hm₂, hsp₂⟩
    have hm₁ := hmult.mp hm₂
    let _ := hm₁.toIsMinimal
    let _ := hm₂.toIsMinimal
    refine ⟨hm₁, ?_⟩
    have hIM : (W.map eK.toRingHom).integralModel R₂ = (W.integralModel R₁).map eR.toRingHom :=
      dvrWeierstrass_integralModel_map eR eK hcomm W
    have hc₁ : IsLocalRing.residue R₁ (W.integralModel R₁).c₄ ≠ 0 := by
      intro h0
      rw [IsLocalRing.residue_eq_zero_iff] at h0
      have hlt : ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁)
          (algebraMap R₁ K₁ (W.integralModel R₁).c₄) < 1 :=
        (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R₁) _).mpr h0
      rw [WeierstrassCurve.integralModel_c₄_eq] at hlt
      exact hlt.ne hm₁.multiplicativeReduction
    have hc₂ : IsLocalRing.residue R₂ ((W.map eK.toRingHom).integralModel R₂).c₄ ≠ 0 := by
      rw [hIM, WeierstrassCurve.map_c₄]
      change IsLocalRing.residue R₂ (eR (W.integralModel R₁).c₄) ≠ 0
      exact (map_ne_zero (ResidueField.mapEquiv eR)).mpr hc₁
    rw [hmap_poly₂ ((W.map eK.toRingHom).integralModel R₂),
      quadratic_splits_iff_exists_root hc₂] at hsp₂
    rw [hmap_poly₁ (W.integralModel R₁), quadratic_splits_iff_exists_root hc₁]
    obtain ⟨y, hy⟩ := hsp₂
    refine ⟨(ResidueField.mapEquiv eR).symm y, ?_⟩
    apply (ResidueField.mapEquiv eR).injective
    rw [map_zero, map_sub, map_add, map_mul, map_pow, map_mul,
      (ResidueField.mapEquiv eR).apply_symm_apply]
    rw [hIM] at hy
    simpa [WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, map_ofNat] using hy
  · rintro ⟨hm₁, hsp₁⟩
    have hm₂ := hmult.mpr hm₁
    let _ := hm₁.toIsMinimal
    let _ := hm₂.toIsMinimal
    refine ⟨hm₂, ?_⟩
    have hIM : (W.map eK.toRingHom).integralModel R₂ = (W.integralModel R₁).map eR.toRingHom :=
      dvrWeierstrass_integralModel_map eR eK hcomm W
    have hc₁ : IsLocalRing.residue R₁ (W.integralModel R₁).c₄ ≠ 0 := by
      intro h0
      rw [IsLocalRing.residue_eq_zero_iff] at h0
      have hlt : ((IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁)
          (algebraMap R₁ K₁ (W.integralModel R₁).c₄) < 1 :=
        (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R₁) _).mpr h0
      rw [WeierstrassCurve.integralModel_c₄_eq] at hlt
      exact hlt.ne hm₁.multiplicativeReduction
    have hc₂ : IsLocalRing.residue R₂ ((W.map eK.toRingHom).integralModel R₂).c₄ ≠ 0 := by
      rw [hIM, WeierstrassCurve.map_c₄]
      change IsLocalRing.residue R₂ (eR (W.integralModel R₁).c₄) ≠ 0
      exact (map_ne_zero (ResidueField.mapEquiv eR)).mpr hc₁
    rw [hmap_poly₁ (W.integralModel R₁), quadratic_splits_iff_exists_root hc₁] at hsp₁
    rw [hmap_poly₂ ((W.map eK.toRingHom).integralModel R₂),
      quadratic_splits_iff_exists_root hc₂]
    obtain ⟨x, hx⟩ := hsp₁
    refine ⟨ResidueField.mapEquiv eR x, ?_⟩
    rw [hIM]
    have hm := congrArg (ResidueField.mapEquiv eR) hx
    simpa [WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, map_ofNat] using hm

theorem dvrWeierstrass_localEulerFactor_map_eq (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) (hΔ : W.Δ ≠ 0) :
    (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ ∧
    (W.map eK.toRingHom).localPowerSeries R₂ = W.localPowerSeries R₁ ∧
    (W.map eK.toRingHom).localEulerFactor R₂ = W.localEulerFactor R₁ := by
  let C₁ := (W.exists_isMinimal R₁).choose
  let W₁ := W.minimal R₁
  have hW₁_eq : W₁ = C₁ • W := rfl
  have hΔ₁ : W₁.Δ ≠ 0 := by
    rw [hW₁_eq, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have _ : WeierstrassCurve.IsMinimal R₂ (W₁.map eK.toRingHom) :=
    (dvrWeierstrass_isMinimal_map_iff eR eK hcomm W₁).mpr inferInstance
  have hΔ₂ : (W.map eK.toRingHom).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero eK).mpr hΔ
  have hΔ₁_map : (W₁.map eK.toRingHom).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero eK).mpr hΔ₁
  have hsmul_map : (C₁.map eK.toRingHom) • (W.map eK.toRingHom) = W₁.map eK.toRingHom := by
    rw [WeierstrassCurve.map_variableChange, hW₁_eq]
  have hpoly : (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ := by
    rw [← dvr_localPolynomial_variableChange R₂ (W.map eK.toRingHom) hΔ₂ (C₁.map eK.toRingHom),
      hsmul_map, ← dvr_localPolynomial_variableChange R₁ W hΔ C₁]
    change (W₁.map eK.toRingHom).localPolynomial R₂ = W₁.localPolynomial R₁
    rw [dvr_localPolynomial_eq_of_isMinimal R₂ (W₁.map eK.toRingHom) hΔ₁_map,
      dvr_localPolynomial_eq_of_isMinimal R₁ W₁ hΔ₁]
    have hq_card : Nat.card (IsLocalRing.ResidueField R₂) =
        Nat.card (IsLocalRing.ResidueField R₁) :=
      Nat.card_congr (ResidueField.mapEquiv eR).symm.toEquiv
    have hpt_card : Nat.card ((W₁.map eK.toRingHom).reduction R₂).toAffine.Point =
        Nat.card (W₁.reduction R₁).toAffine.Point := by
      rw [dvrWeierstrass_reduction_map eR eK hcomm W₁]
      exact Nat.card_congr
        (weierstrassPointEquivOfRingEquiv (ResidueField.mapEquiv eR) (W₁.reduction R₁)).symm
    obtain ⟨hgood, hmult, hsplit⟩ := dvrWeierstrass_reductionTypes_map_iff eR eK hcomm W₁
    dsimp only
    rw [hq_card]
    exact localPolyBranch_congr (by rw [hpt_card]) hgood hsplit hmult
  have hps : (W.map eK.toRingHom).localPowerSeries R₂ = W.localPowerSeries R₁ := by
    unfold WeierstrassCurve.localPowerSeries
    rw [hpoly]
  have hef : (W.map eK.toRingHom).localEulerFactor R₂ = W.localEulerFactor R₁ := by
    unfold WeierstrassCurve.localEulerFactor
    rw [hps, Nat.card_congr (ResidueField.mapEquiv eR).symm.toEquiv]
  exact ⟨hpoly, hps, hef⟩

end DvrTransport

section AdicPadicEquivalence

theorem localEulerFactor_adicCompletion_eq_padic (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    (W.baseChange ℚ_[p.1]).localPolynomial ℤ_[p.1] =
      (W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) ∧
    (W.baseChange ℚ_[p.1]).localPowerSeries ℤ_[p.1] =
      (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ) ∧
    (W.baseChange ℚ_[p.1]).localEulerFactor ℤ_[p.1] =
      (W.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hΔ_ne : (W.baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ (v.adicCompletion ℚ))).mpr W.Δ'.ne_zero
  have htr := dvrWeierstrass_localEulerFactor_map_eq
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply v)
    (W.baseChange (v.adicCompletion ℚ)) hΔ_ne
  have hmap : (W.baseChange (v.adicCompletion ℚ)).map
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv.toRingHom =
        W.baseChange ℚ_[p.1] :=
    W.map_baseChange (S := ℚ)
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv.toAlgHom
  rwa [hmap] at htr

end AdicPadicEquivalence


end TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
