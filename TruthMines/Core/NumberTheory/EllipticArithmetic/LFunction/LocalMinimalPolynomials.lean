module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange
public import Mathlib.Tactic.LinearCombination
import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.SingularWeierstrass
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Minimal Weierstrass local polynomials

Integral variable changes preserve the reduction data of a minimal
Weierstrass equation and hence its Mathlib local polynomial. This
consolidates the former proof in SprungChromaticConjectures.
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

export TruthMines.Core.NumberTheory.EllipticArithmetic (
  variableChangeX
  variableChangeY
  variableChangeXInv
  variableChangeYInv
  variableChangeX_left_inv
  variableChangeX_right_inv
  variableChangeY_left_inv
  variableChangeY_right_inv
  variableChange_equation_iff
  variableChange_nonsingular_iff
  variableChangeAffinePointEquiv
)

/-- Constant subtracted in the tangent-direction polynomial used by Mathlib's split
multiplicative reduction test. -/
def localNodeConstant {S : Type*} [CommRing S] (V : WeierstrassCurve S) : S :=
  54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄

/-- The polynomial whose image in the residue field is Mathlib's split reduction test. -/
def localNodePolynomial {S : Type*} [CommRing S] (V : WeierstrassCurve S) : S[X] :=
  C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X - C (localNodeConstant V)

theorem map_localNodePolynomial_coefficients {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (V : WeierstrassCurve S) :
    (localNodePolynomial V).map f =
      C (f V.c₄) * X ^ 2 + C (f (V.a₁ * V.c₄)) * X - C (f (localNodeConstant V)) := by
  simp only [localNodePolynomial, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]

theorem map_localNodePolynomial {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (V : WeierstrassCurve S) :
    (localNodePolynomial V).map f = localNodePolynomial (V.map f) := by
  simp [localNodePolynomial, localNodeConstant, map_c₄, map_a₁, map_a₂, map_b₂, map_b₄,
    map_b₆, map_ofNat]

theorem quadratic_splits_iff_exists_root {F : Type*} [Field F] {a b d : F} (ha : a ≠ 0) :
    Splits (C a * X ^ 2 + C b * X - C d) ↔ ∃ x : F, a * x ^ 2 + b * x - d = 0 := by
  let P : F[X] := C a * X ^ 2 + C b * X - C d
  have hdeg : P.degree = 2 := by
    simpa only [P, sub_eq_add_neg, map_neg] using
      (Polynomial.degree_quadratic (a := a) (b := b) (c := -d) ha)
  constructor
  · intro hsp
    have hne : P.degree ≠ 0 := by rw [hdeg]; decide
    obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero hne
    exact ⟨x, by simpa [P] using hx⟩
  · rintro ⟨x, hx⟩
    exact Splits.of_degree_eq_two (f := P) hdeg (x := x) (by simpa [P] using hx)

section MinimalLocalPolynomial

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- For multiplicative reduction, the split condition is the splitting of the shared
node polynomial on the genuine reduced minimal equation. -/
theorem hasSplitMultiplicativeReduction_iff_nodePolynomial_splits
    {W : WeierstrassCurve K} [W.IsMinimal R] (hm : W.HasMultiplicativeReduction R) :
    W.HasSplitMultiplicativeReduction R ↔ (localNodePolynomial (W.reduction R)).Splits := by
  have hp : localNodePolynomial (W.reduction R) =
      (localNodePolynomial (W.integralModel R)).map (algebraMap R (IsLocalRing.ResidueField R)) :=
    (map_localNodePolynomial _ _).symm
  rw [hp]
  have : W.HasMultiplicativeReduction R := hm
  exact ⟨fun h ↦ h.splitMultiplicativeReduction, fun h ↦ ⟨h⟩⟩

theorem dvr_exists_integral_variableChange_of_isMinimal
    {W₁ W₂ : WeierstrassCurve K} [hmin₁ : WeierstrassCurve.IsMinimal R W₁]
    [hmin₂ : WeierstrassCurve.IsMinimal R W₂] (hΔ : W₁.Δ ≠ 0)
    {C : VariableChange K} (hC : C • W₁ = W₂) :
    ∃ CR : VariableChange R, CR.baseChange K = C := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hle₁ : WeierstrassCurve.valuation_Δ_aux R W₂ ≤ WeierstrassCurve.valuation_Δ_aux R W₁ := by
    have hmax₁ := hmin₁.val_Δ_maximal
    have hIntC : WeierstrassCurve.IsIntegral R (C • W₁) := hC ▸ inferInstance
    by_contra hnot
    push Not at hnot
    have h1 := hmax₁.2 hIntC (by
      dsimp only
      simpa only [one_smul, hC] using hnot.le)
    dsimp only at h1
    rw [one_smul, hC] at h1
    exact hnot.not_ge h1
  have hle₂ : WeierstrassCurve.valuation_Δ_aux R W₁ ≤ WeierstrassCurve.valuation_Δ_aux R W₂ := by
    have hmax₂ := hmin₂.val_Δ_maximal
    have hCinv : C⁻¹ • W₂ = W₁ := by rw [← hC, inv_smul_smul]
    have hIntC : WeierstrassCurve.IsIntegral R (C⁻¹ • W₂) := hCinv ▸ inferInstance
    by_contra hnot
    push Not at hnot
    have h2 := hmax₂.2 hIntC (by
      dsimp only
      simpa only [one_smul, hCinv] using hnot.le)
    dsimp only at h2
    rw [one_smul, hCinv] at h2
    exact hnot.not_ge h2
  have hv_aux := le_antisymm hle₁ hle₂
  have hv_eq : v W₂.Δ = v W₁.Δ := by
    have hval := congrArg Subtype.val hv_aux
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₂,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₁] at hval
  rw [← hC, WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val,
    Valuation.map_mul, map_pow, map_inv₀] at hv_eq
  have hvΔ_ne : v W₁.Δ ≠ 0 := (Valuation.ne_zero_iff v).mpr hΔ
  have hu12 : (v (C.u : K))⁻¹ ^ 12 = 1 := by
    have hmul : (v (C.u : K))⁻¹ ^ 12 * v W₁.Δ = 1 * v W₁.Δ := by rw [one_mul, hv_eq]
    exact mul_right_cancel₀ hvΔ_ne hmul
  have hu_pos : 0 < v (C.u : K) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr C.u.ne_zero)
  have hu_eq1 : v (C.u : K) = 1 := by
    have hpow12 : v (C.u : K) ^ 12 = 1 := by
      rw [inv_pow] at hu12
      exact inv_eq_one.mp hu12
    rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
    · have hlt12 : v (C.u : K) ^ 12 < 1 := pow_lt_one₀ hu_pos.le hlt (by decide)
      exact absurd hpow12 hlt12.ne
    · exact heq
    · have hgt12 : 1 < v (C.u : K) ^ 12 := one_lt_pow₀ hgt (by decide)
      exact absurd hpow12 hgt12.ne'
  have hmem : (C.u : K) ∈ MonoidHom.mker v := hu_eq1
  rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hmem
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hmem
  have hu₀_unit : IsUnit u₀ := hu₀_mem
  exact WeierstrassCurve.variableChange_integral_of_u_integral hC
    (u := hu₀_unit.unit) (by rw [IsUnit.unit_spec]; exact hu₀_eq)

theorem dvr_reduction_and_classes_of_integral_variableChange
    {W₁ W₂ : WeierstrassCurve K} [WeierstrassCurve.IsMinimal R W₁]
    [WeierstrassCurve.IsMinimal R W₂] (CR : VariableChange R)
    (hCR : CR.baseChange K • W₁ = W₂) :
    Nat.card (W₂.reduction R).toAffine.Point = Nat.card (W₁.reduction R).toAffine.Point ∧
    (W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R) ∧
    (W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R) ∧
    (W₂.HasSplitMultiplicativeReduction R ↔ W₁.HasSplitMultiplicativeReduction R) := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hu_unit : v ((CR.baseChange K).u : K) = 1 := by
    have hmap : ((CR.baseChange K).u : K) = algebraMap R K (CR.u : R) := rfl
    rw [hmap]
    have hmem : algebraMap R K (CR.u : R) ∈ (IsUnit.submonoid R).map (algebraMap R K) :=
      ⟨(CR.u : R), CR.u.isUnit, rfl⟩
    rw [← IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hmem
    exact hmem
  have hvΔ : v W₂.Δ = v W₁.Δ := by
    rw [← hCR, WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val,
      Valuation.map_mul, map_pow, map_inv₀, hu_unit, inv_one, one_pow, one_mul]
  have hvc₄ : v W₂.c₄ = v W₁.c₄ := by
    rw [← hCR, WeierstrassCurve.variableChange_c₄, Units.val_inv_eq_inv_val,
      Valuation.map_mul, map_pow, map_inv₀, hu_unit, inv_one, one_pow, one_mul]
  have hIM : W₂.integralModel R = CR • (W₁.integralModel R) := by
    have hbc : (CR • W₁.integralModel R).baseChange K = W₂ := calc
      _ = CR.baseChange K • (W₁.integralModel R).baseChange K :=
        (WeierstrassCurve.map_variableChange (W₁.integralModel R) CR (algebraMap R K)).symm
      _ = W₂ := by rw [WeierstrassCurve.baseChange_integralModel_eq, hCR]
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    exact (WeierstrassCurve.baseChange_integralModel_eq R W₂).trans hbc.symm
  have hred : W₂.reduction R = (CR.map (IsLocalRing.residue R)) • (W₁.reduction R) := by
    unfold WeierstrassCurve.reduction
    rw [hIM, ← WeierstrassCurve.map_variableChange]
  have hcard : Nat.card (W₂.reduction R).toAffine.Point =
      Nat.card (W₁.reduction R).toAffine.Point := by
    rw [hred]
    exact Nat.card_congr
      (variableChangeAffinePointEquiv (CR.map (IsLocalRing.residue R)) (W₁.reduction R))
  have hgood : W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff, hvΔ]
    exact ⟨fun h ↦ ⟨‹_›, h.2⟩, fun h ↦ ⟨‹_›, h.2⟩⟩
  have hmult : W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff, hvΔ, hvc₄]
    exact ⟨fun h ↦ ⟨‹_›, h.2.1, h.2.2⟩, fun h ↦ ⟨‹_›, h.2.1, h.2.2⟩⟩
  refine ⟨hcard, hgood, hmult, ?_⟩
  rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff,
    WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
  let I₁ := W₁.integralModel R
  let I₂ := W₂.integralModel R
  let res := IsLocalRing.residue R
  let u_bar : IsLocalRing.ResidueField R := res (CR.u : R)
  let s_bar : IsLocalRing.ResidueField R := res CR.s
  have hu_inv_mul : u_bar * res (↑(CR.u⁻¹) : R) = 1 := by
    change res (CR.u : R) * res (↑(CR.u⁻¹) : R) = 1
    rw [← map_mul, Units.mul_inv, map_one]
  have hu_bar_ne : u_bar ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hu_inv_mul
    exact zero_ne_one hu_inv_mul
  have hu_inv_eq : res (↑(CR.u⁻¹) : R) = u_bar⁻¹ :=
    eq_inv_of_mul_eq_one_right hu_inv_mul
  have hc₄_def : res I₁.c₄ = res I₁.b₂ ^ 2 - 24 * res I₁.b₄ := by
    simp [WeierstrassCurve.c₄, map_ofNat]
  have hquad_rel : ∀ x : IsLocalRing.ResidueField R,
      u_bar ^ 6 *
        (res I₂.c₄ * x ^ 2 + res (I₂.a₁ * I₂.c₄) * x -
          res (localNodeConstant I₂)) =
      res I₁.c₄ * (u_bar * x + s_bar) ^ 2 +
        res (I₁.a₁ * I₁.c₄) * (u_bar * x + s_bar) -
        res (localNodeConstant I₁) := by
    intro x
    have hI₂_eq : I₂ = CR • I₁ := hIM
    dsimp [I₂] at hI₂_eq ⊢
    rw [hI₂_eq]
    simp only [localNodeConstant, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_b₂,
      WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆,
      map_mul, map_add, map_sub, map_pow, map_ofNat, hu_inv_eq, hc₄_def]
    dsimp [s_bar]
    field_simp [hu_bar_ne]
    ring
  constructor
  · rintro ⟨hm₂, hsp₂⟩
    have hm₁ := hmult.mp hm₂
    refine ⟨hm₁, ?_⟩
    have hc₁ : res I₁.c₄ ≠ 0 :=
      (LocalReduction.integralModel_residue_c4_ne_zero_iff W₁).mpr hm₁.multiplicativeReduction
    have hc₂ : res I₂.c₄ ≠ 0 :=
      (LocalReduction.integralModel_residue_c4_ne_zero_iff W₂).mpr hm₂.multiplicativeReduction
    change ((localNodePolynomial I₂).map res).Splits at hsp₂
    change ((localNodePolynomial I₁).map res).Splits
    rw [map_localNodePolynomial_coefficients, quadratic_splits_iff_exists_root hc₂] at hsp₂
    rw [map_localNodePolynomial_coefficients, quadratic_splits_iff_exists_root hc₁]
    obtain ⟨x₂, hx₂⟩ := hsp₂
    refine ⟨u_bar * x₂ + s_bar, ?_⟩
    rw [← hquad_rel x₂, hx₂, mul_zero]
  · rintro ⟨hm₁, hsp₁⟩
    have hm₂ := hmult.mpr hm₁
    refine ⟨hm₂, ?_⟩
    have hc₁ : res I₁.c₄ ≠ 0 :=
      (LocalReduction.integralModel_residue_c4_ne_zero_iff W₁).mpr hm₁.multiplicativeReduction
    have hc₂ : res I₂.c₄ ≠ 0 :=
      (LocalReduction.integralModel_residue_c4_ne_zero_iff W₂).mpr hm₂.multiplicativeReduction
    change ((localNodePolynomial I₁).map res).Splits at hsp₁
    change ((localNodePolynomial I₂).map res).Splits
    rw [map_localNodePolynomial_coefficients, quadratic_splits_iff_exists_root hc₁] at hsp₁
    rw [map_localNodePolynomial_coefficients, quadratic_splits_iff_exists_root hc₂]
    obtain ⟨x₁, hx₁⟩ := hsp₁
    let x₂ : IsLocalRing.ResidueField R := u_bar⁻¹ * (x₁ - s_bar)
    refine ⟨x₂, ?_⟩
    have hx_sub : u_bar * x₂ + s_bar = x₁ := by
      dsimp [x₂]
      rw [← mul_assoc, mul_inv_cancel₀ hu_bar_ne, one_mul, sub_add_cancel]
    have hmul0 : u_bar ^ 6 *
        (res I₂.c₄ * x₂ ^ 2 + res (I₂.a₁ * I₂.c₄) * x₂ -
          res (localNodeConstant I₂)) = 0 := by
      rw [hquad_rel x₂, hx_sub, hx₁]
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 6 hu_bar_ne)

/-- The local polynomial is unchanged when its point-count and reduction-class inputs agree. -/
theorem localPolyBranch_congr {g₁ g₂ s₁ s₂ m₁ m₂ : Prop} {q a₁ a₂ : ℤ}
    (ha : a₁ = a₂) (hg : g₁ ↔ g₂) (hs : s₁ ↔ s₂) (hm : m₁ ↔ m₂) :
    (if g₁ then (1 - C a₁ * X + C q * X ^ 2 : ℤ[X])
     else if s₁ then 1 - X
     else if m₁ then 1 + X
     else 1) =
    (if g₂ then 1 - C a₂ * X + C q * X ^ 2
     else if s₂ then 1 - X
     else if m₂ then 1 + X
     else 1) := by
  by_cases h₂ : g₂
  · rw [ite_eq_left (hg.mpr h₂), ite_eq_left h₂, ha]
  · rw [ite_eq_right (fun h₁ ↦ h₂ (hg.mp h₁)), ite_eq_right h₂]
    by_cases hs₂ : s₂
    · rw [ite_eq_left (hs.mpr hs₂), ite_eq_left hs₂]
    · rw [ite_eq_right (fun hs₁ ↦ hs₂ (hs.mp hs₁)), ite_eq_right hs₂]
      by_cases hm₂ : m₂
      · rw [ite_eq_left (hm.mpr hm₂), ite_eq_left hm₂]
      · rw [ite_eq_right (fun hm₁ ↦ hm₂ (hm.mp hm₁)), ite_eq_right hm₂]

theorem dvr_localPolynomial_eq_of_isMinimal (W : WeierstrassCurve K)
    [WeierstrassCurve.IsMinimal R W] (hΔ : W.Δ ≠ 0) :
    W.localPolynomial R =
      let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
      let a : ℤ := q + 1 - Nat.card (W.reduction R).toAffine.Point
      if W.HasGoodReduction R then 1 - C a * X + C q * X ^ 2
      else if W.HasSplitMultiplicativeReduction R then 1 - X
      else if W.HasMultiplicativeReduction R then 1 + X
      else 1 := by
  let C₀ := (W.exists_isMinimal R).choose
  have hmin_def : C₀ • W = W.minimal R := rfl
  obtain ⟨CR, hCR⟩ := dvr_exists_integral_variableChange_of_isMinimal R hΔ hmin_def
  have hCR_smul : CR.baseChange K • W = W.minimal R := by rw [hCR]; exact hmin_def
  obtain ⟨hcard, hgood, hmult, hsplit⟩ :=
    dvr_reduction_and_classes_of_integral_variableChange R CR hCR_smul
  unfold WeierstrassCurve.localPolynomial
  exact localPolyBranch_congr (by rw [hcard]) hgood hsplit hmult

theorem dvr_localPolynomial_variableChange (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (C : VariableChange K) :
    (C • W).localPolynomial R = W.localPolynomial R := by
  let W₁ := W.minimal R
  let W₂ := (C • W).minimal R
  have hW₁_eq : W₁ = (W.exists_isMinimal R).choose • W := rfl
  have hW₂_eq : W₂ = ((C • W).exists_isMinimal R).choose • (C • W) := rfl
  have hΔ₁ : W₁.Δ ≠ 0 := by
    rw [hW₁_eq, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have hrel : (((C • W).exists_isMinimal R).choose * C * (W.exists_isMinimal R).choose⁻¹) • W₁ = W₂ := by
    rw [hW₂_eq, hW₁_eq, smul_smul, smul_smul]
    simp [mul_assoc]
  obtain ⟨CR, hCR⟩ := dvr_exists_integral_variableChange_of_isMinimal R hΔ₁ hrel
  have hCR_smul : CR.baseChange K • W₁ = W₂ := by rw [hCR]; exact hrel
  obtain ⟨hcard, hgood, hmult, hsplit⟩ :=
    dvr_reduction_and_classes_of_integral_variableChange R CR hCR_smul
  unfold WeierstrassCurve.localPolynomial
  exact localPolyBranch_congr (by change _ - (Nat.card (W₂.reduction R).toAffine.Point : ℤ) =
    _ - (Nat.card (W₁.reduction R).toAffine.Point : ℤ); rw [hcard]) hgood hsplit hmult

/-- The local polynomial of an integral equation with nonzero residue discriminant
is the good-reduction polynomial of that equation. -/
theorem localPolynomial_of_integral_residue_delta_ne_zero
    (I : WeierstrassCurve R)
    (hΔ_res : IsLocalRing.residue R I.Δ ≠ 0) :
    let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
    let a : ℤ := q + 1 - Nat.card (I.map (IsLocalRing.residue R)).toAffine.Point
    (I.baseChange K).localPolynomial R = 1 - C a * X + C q * X ^ 2 := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let W : WeierstrassCurve K := I.baseChange K
  have hIntW : WeierstrassCurve.IsIntegral R W := ⟨⟨I, rfl⟩⟩
  have hΔ_not_mem : I.Δ ∉ (IsDiscreteValuationRing.maximalIdeal R).asIdeal := by
    change I.Δ ∉ IsLocalRing.maximalIdeal R
    intro hmem
    exact hΔ_res (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have hv_WΔ : v W.Δ = 1 := by
    have hmapΔ : W.Δ = algebraMap R K I.Δ := WeierstrassCurve.map_Δ I (algebraMap R K)
    rw [hmapΔ]
    have hle : v (algebraMap R K I.Δ) ≤ 1 :=
      IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ I.Δ
    have hnot_lt : ¬ v (algebraMap R K I.Δ) < 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact hΔ_not_mem
    exact le_antisymm hle (not_lt.mp hnot_lt)
  have hΔ_ne : W.Δ ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hv_WΔ]; exact one_ne_zero)
  have hMinW : WeierstrassCurve.IsMinimal R W := by
    refine ⟨⟨by dsimp only; rwa [one_smul], fun C hIntC _ ↦ ?_⟩⟩
    have hv_le : v (C • W).Δ ≤ 1 := by
      obtain ⟨d, hd⟩ := WeierstrassCurve.Δ_integral_of_isIntegral R (C • W)
      rw [← hd]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ d
    change (valuation_Δ_aux R (C • W)).1 ≤ (valuation_Δ_aux R ((1 : VariableChange K) • W)).1
    rw [one_smul, valuation_Δ_aux_eq_of_isIntegral R (C • W),
      valuation_Δ_aux_eq_of_isIntegral R W, hv_WΔ]
    exact hv_le
  have hgood : W.HasGoodReduction R :=
    (WeierstrassCurve.hasGoodReduction_iff (R := R) (W := W)).mpr ⟨hMinW, hv_WΔ⟩
  have hIM : W.integralModel R = I := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    exact WeierstrassCurve.baseChange_integralModel_eq R W
  have hred : W.reduction R = I.map (IsLocalRing.residue R) := by
    unfold WeierstrassCurve.reduction
    rw [hIM]
  rw [RationalEuler.dvr_localPolynomial_eq_of_isMinimal R W hΔ_ne]
  simp only [hgood, ↓reduceIte, hred]

end MinimalLocalPolynomial

end TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
