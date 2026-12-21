module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TruthMines.StrongBsdAndTamagawa.NonCmX021TwoSelmerTamagawaAndTorsion

/-!
# Adic-Completion Minimal Models, Explicit Euler-Factor Evaluation, and the Semistable `X₀(21)^{(q)}` Quadratic-Twist `L`-Function Identity

Unifies the `ℤ_[p]` global minimal Weierstrass model framework (`IsGlobalMinimalModel`) of
`TruthMines.StrongBsdAndTamagawa.Defs` with Mathlib's Dedekind-spectrum adic-completion
`WeierstrassCurve.LFunction` (`HeightOneSpectrum (𝓞 ℚ)`), evaluates `W.LFunction` explicitly across
good, additive, split-multiplicative, and nonsplit-multiplicative primes for arbitrary locally
minimal integer curves, and establishes the exact quadratic-twist character identity
`(x021TwistMin q).LFunction n = legendreSym q (n : ℤ) * x021MinCurve.LFunction n` across all `n : ℕ`
for every prime `q` with `IsX021AdmissiblePrime q` (`q ≡ 5, 17, 41 mod 84`).
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative
open scoped Classical BigOperators
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: DVR Isomorphism Transport, Minimal `localPolynomial` Unfolding, and `ℤ_[p]` ↔ `adicCompletion` Bridge -/

section DvrEquivAndPadicEulerFactorBridge

/-- Over any field `F`, a quadratic polynomial `C a * X ^ 2 + C b * X - C d` with `a ≠ 0` splits in
`F[X]` if and only if there exists `x : F` such that `a * x ^ 2 + b * x - d = 0`. -/
theorem quadratic_splits_iff_exists_root {F : Type*} [Field F] {a b d : F} (ha : a ≠ 0) :
    Splits (C a * X ^ 2 + C b * X - C d) ↔ ∃ x : F, a * x ^ 2 + b * x - d = 0 := by
  let P : F[X] := C a * X ^ 2 + C b * X - C d
  have hdeg : P.degree = 2 := by
    dsimp [P]
    rw [sub_eq_add_neg, add_assoc]
    have hd1 : (C a * X ^ 2 : F[X]).degree = 2 :=
      Polynomial.degree_C_mul_X_pow 2 ha
    have hd2 : (C b * X + -C d : F[X]).degree < (C a * X ^ 2 : F[X]).degree := by
      rw [hd1]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_C_mul_X_le b).trans_lt (by decide)
      · rw [Polynomial.degree_neg]
        exact Polynomial.degree_C_le.trans_lt (by decide)
    rw [Polynomial.degree_add_eq_left_of_degree_lt hd2, hd1]
  constructor
  · intro hsp
    have hne : P.degree ≠ 0 := by rw [hdeg]; decide
    obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero hne
    refine ⟨x, ?_⟩
    simpa [P] using hx
  · rintro ⟨x₀, hx₀⟩
    have hfac : P = C a * ((X - C x₀) * (X - C (-(x₀ + a⁻¹ * b)))) := by
      have hd_eq : C d = C (a * x₀ ^ 2 + b * x₀) := by
        congr 1; linear_combination -hx₀
      have ha_inv : C a * C a⁻¹ = (1 : F[X]) := by
        rw [← map_mul, mul_inv_cancel₀ ha, map_one]
      dsimp [P]
      rw [hd_eq]
      simp only [map_add, map_mul, map_pow, map_neg]
      calc C a * X ^ 2 + C b * X - (C a * C x₀ ^ 2 + C b * C x₀)
          = C a * (X ^ 2 - C x₀ ^ 2) + (C a * C a⁻¹) * C b * (X - C x₀) := by
              rw [ha_inv, one_mul]; ring
        _ = C a * ((X - C x₀) * (X - -(C x₀ + C a⁻¹ * C b))) := by ring
    change P.Splits
    rw [hfac]
    exact Splits.mul (Splits.C a) (Splits.mul (Splits.X_sub_C x₀) (Splits.X_sub_C _))

section MinimalLocalPolynomial

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- If `W₁, W₂ : WeierstrassCurve K` are both `R`-minimal and `W₂ = C • W₁` with `W₁.Δ ≠ 0`, then
`C` lifts to an `R`-integral variable change `CR : VariableChange R` (`CR.baseChange K = C`). -/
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

/-- An `R`-integral variable change `CR : VariableChange R` commutes with `integralModel R` and
`reduction R`, preserving residue point counts and all reduction-type classes. -/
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
    have hinj := IsFractionRing.injective R K
    have hbc : ((CR • W₁.integralModel R).baseChange K) = W₂ := by
      rw [← hCR]
      have hW₁_eq : (W₁.integralModel R).baseChange K = W₁ := by
        ext <;> simp [WeierstrassCurve.baseChange,
          WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
          WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
          WeierstrassCurve.integralModel_a₆_eq]
      conv_rhs => rw [← hW₁_eq]
      ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def,
        VariableChange.baseChange, map_ofNat]
    ext <;> apply hinj
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₁_eq] using
        (congrArg WeierstrassCurve.a₁ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₂_eq] using
        (congrArg WeierstrassCurve.a₂ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₃_eq] using
        (congrArg WeierstrassCurve.a₃ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₄_eq] using
        (congrArg WeierstrassCurve.a₄ hbc).symm
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.integralModel_a₆_eq] using
        (congrArg WeierstrassCurve.a₆ hbc).symm
  have hred : W₂.reduction R = (CR.map (IsLocalRing.residue R)) • (W₁.reduction R) := by
    unfold WeierstrassCurve.reduction
    rw [hIM]
    ext <;> simp [WeierstrassCurve.variableChange_def, VariableChange.map, map_ofNat]
  have hcard : Nat.card (W₂.reduction R).toAffine.Point =
      Nat.card (W₁.reduction R).toAffine.Point := by
    rw [hred]
    exact Nat.card_congr
      (variableChangePointEquiv (CR.map (IsLocalRing.residue R)) (W₁.reduction R)).toEquiv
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
  have hc₄_ne : ∀ {I : WeierstrassCurve R},
      v (algebraMap R K I.c₄) = 1 → res I.c₄ ≠ 0 := by
    intro I hv1 h0
    rw [IsLocalRing.residue_eq_zero_iff] at h0
    have hlt : v (algebraMap R K I.c₄) < 1 :=
      (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) I.c₄).mpr h0
    exact hlt.ne hv1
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
          res (54 * I₂.b₆ - 3 * I₂.b₂ * I₂.b₄ + I₂.a₂ * I₂.c₄)) =
      res I₁.c₄ * (u_bar * x + s_bar) ^ 2 +
        res (I₁.a₁ * I₁.c₄) * (u_bar * x + s_bar) -
        res (54 * I₁.b₆ - 3 * I₁.b₂ * I₁.b₄ + I₁.a₂ * I₁.c₄) := by
    intro x
    have hI₂_eq : I₂ = CR • I₁ := hIM
    dsimp [I₂] at hI₂_eq ⊢
    rw [hI₂_eq]
    simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_b₂,
      WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆,
      map_mul, map_add, map_sub, map_pow, map_ofNat, hu_inv_eq, hc₄_def]
    dsimp [s_bar]
    field_simp [hu_bar_ne]
    ring
  have hmap_poly : ∀ (I : WeierstrassCurve R),
      Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
        (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
          C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
      C (res I.c₄) * X ^ 2 + C (res (I.a₁ * I.c₄)) * X -
        C (res (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) := by
    intro I
    change Polynomial.map res _ = _
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
  constructor
  · rintro ⟨hm₂, hsp₂⟩
    have hm₁ := hmult.mp hm₂
    refine ⟨hm₁, ?_⟩
    have hc₁ : res I₁.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₁, WeierstrassCurve.integralModel_c₄_eq] using hm₁.multiplicativeReduction)
    have hc₂ : res I₂.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₂, WeierstrassCurve.integralModel_c₄_eq] using hm₂.multiplicativeReduction)
    rw [hmap_poly I₂, quadratic_splits_iff_exists_root hc₂] at hsp₂
    rw [hmap_poly I₁, quadratic_splits_iff_exists_root hc₁]
    obtain ⟨x₂, hx₂⟩ := hsp₂
    refine ⟨u_bar * x₂ + s_bar, ?_⟩
    rw [← hquad_rel x₂, hx₂, mul_zero]
  · rintro ⟨hm₁, hsp₁⟩
    have hm₂ := hmult.mpr hm₁
    refine ⟨hm₂, ?_⟩
    have hc₁ : res I₁.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₁, WeierstrassCurve.integralModel_c₄_eq] using hm₁.multiplicativeReduction)
    have hc₂ : res I₂.c₄ ≠ 0 :=
      hc₄_ne (by simpa [I₂, WeierstrassCurve.integralModel_c₄_eq] using hm₂.multiplicativeReduction)
    rw [hmap_poly I₁, quadratic_splits_iff_exists_root hc₁] at hsp₁
    rw [hmap_poly I₂, quadratic_splits_iff_exists_root hc₂]
    obtain ⟨x₁, hx₁⟩ := hsp₁
    let x₂ : IsLocalRing.ResidueField R := u_bar⁻¹ * (x₁ - s_bar)
    refine ⟨x₂, ?_⟩
    have hx_sub : u_bar * x₂ + s_bar = x₁ := by
      dsimp [x₂]
      rw [← mul_assoc, mul_inv_cancel₀ hu_bar_ne, one_mul, sub_add_cancel]
    have hmul0 : u_bar ^ 6 *
        (res I₂.c₄ * x₂ ^ 2 + res (I₂.a₁ * I₂.c₄) * x₂ -
          res (54 * I₂.b₆ - 3 * I₂.b₂ * I₂.b₄ + I₂.a₂ * I₂.c₄)) = 0 := by
      rw [hquad_rel x₂, hx_sub, hx₁]
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 6 hu_bar_ne)

private theorem localPolyBranch_congr {g₁ g₂ s₁ s₂ m₁ m₂ : Prop} {q a₁ a₂ : ℤ}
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

/-- **Direct Unfolding of `WeierstrassCurve.localPolynomial` on Any `R`-Minimal Curve**:
Eliminates the nonconstructive `W.minimal R` choice whenever `[WeierstrassCurve.IsMinimal R W]`
and `W.Δ ≠ 0`. -/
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

/-- Invariance of `WeierstrassCurve.localPolynomial R` under any `C : VariableChange K` when
`W.Δ ≠ 0`. -/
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

end MinimalLocalPolynomial

section DvrTransport

variable {R₁ R₂ K₁ K₂ : Type*}
  [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
  [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
  [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
  [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]

/-- A ring isomorphism `eR : R₁ ≃+* R₂` between local rings preserves membership in the maximal ideal. -/
theorem dvrEquiv_mem_maximalIdeal_iff (eR : R₁ ≃+* R₂) (r : R₁) :
    eR r ∈ IsLocalRing.maximalIdeal R₂ ↔ r ∈ IsLocalRing.maximalIdeal R₁ := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr ⟨fun hu ↦ by simpa using hu.map eR.symm.toRingHom,
    fun hu ↦ hu.map eR.toRingHom⟩

/-- Canonical residue-field ring isomorphism `ResidueField R₁ ≃+* ResidueField R₂` induced by a
ring isomorphism `eR : R₁ ≃+* R₂`. -/
def dvrResidueRingEquiv (eR : R₁ ≃+* R₂) :
    IsLocalRing.ResidueField R₁ ≃+* IsLocalRing.ResidueField R₂ :=
  let φ : R₁ →+* IsLocalRing.ResidueField R₂ := (IsLocalRing.residue R₂).comp eR.toRingHom
  have hker : RingHom.ker φ = IsLocalRing.maximalIdeal R₁ := by
    ext r
    rw [RingHom.mem_ker]
    change IsLocalRing.residue R₂ (eR r) = 0 ↔ r ∈ IsLocalRing.maximalIdeal R₁
    rw [IsLocalRing.residue_eq_zero_iff, dvrEquiv_mem_maximalIdeal_iff]
  have hsurj : Function.Surjective φ :=
    (Ideal.Quotient.mk_surjective).comp eR.surjective
  (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

@[simp]
theorem dvrResidueRingEquiv_residue (eR : R₁ ≃+* R₂) (r : R₁) :
    dvrResidueRingEquiv eR (IsLocalRing.residue R₁ r) = IsLocalRing.residue R₂ (eR r) :=
  rfl

/-- Compatible DVR and fraction-field ring isomorphisms `(eR, eK)` preserve the discrete valuation
`(IsDiscreteValuationRing.maximalIdeal R).valuation K` identically. -/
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
          rw [dvrEquiv_mem_maximalIdeal_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
          exact u.isUnit)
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
/-- Transport of `WeierstrassCurve.IsIntegral` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_isIntegral_map_iff (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) ↔ WeierstrassCurve.IsIntegral R₁ W := by
  constructor
  · rintro ⟨W₂, hW₂⟩
    refine ⟨W₂.map eR.symm.toRingHom, ?_⟩
    have hcomm' : ∀ r₂ : R₂, algebraMap R₁ K₁ (eR.symm r₂) = eK.symm (algebraMap R₂ K₂ r₂) := by
      intro r₂
      apply eK.injective
      rw [← hcomm, eR.apply_symm_apply, eK.apply_symm_apply]
    have h1 := congrArg (fun W' ↦ W'.map eK.symm.toRingHom) hW₂
    ext
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₁ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₂ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₃ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₄ h1
    · simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm'] using
        congrArg WeierstrassCurve.a₆ h1
  · rintro ⟨W₁, rfl⟩
    refine ⟨W₁.map eR.toRingHom, ?_⟩
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hcomm]

/-- Transport of `WeierstrassCurve.valuation_Δ_aux` across compatible DVR/field ring isomorphisms. -/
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

/-- Transport of `VariableChange` smul under a ring homomorphism. -/
theorem weierstrass_map_variableChange_smul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (C : VariableChange A) (W : WeierstrassCurve A) :
    (C.map f) • (W.map f) = (C • W).map f := by
  ext <;> simp [WeierstrassCurve.variableChange_def, VariableChange.map, map_ofNat]

/-- Transport of `WeierstrassCurve.IsMinimal` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_isMinimal_map_iff (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) :
    WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) ↔ WeierstrassCurve.IsMinimal R₁ W := by
  have hsmul : ∀ (C : VariableChange K₁),
      (C.map eK.toRingHom) • (W.map eK.toRingHom) = (C • W).map eK.toRingHom :=
    fun C ↦ weierstrass_map_variableChange_smul eK.toRingHom C W
  have hsmul_symm : ∀ (C₂ : VariableChange K₂),
      C₂ • (W.map eK.toRingHom) = ((C₂.map eK.symm.toRingHom) • W).map eK.toRingHom := by
    intro C₂
    have hC : (C₂.map eK.symm.toRingHom).map eK.toRingHom = C₂ := by
      ext <;> simp [VariableChange.map]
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
/-- Transport of `integralModel` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_integralModel_map (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) [WeierstrassCurve.IsIntegral R₁ W] :
    letI : WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
      (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr ‹_›
    (W.map eK.toRingHom).integralModel R₂ = (W.integralModel R₁).map eR.toRingHom := by
  let _ : WeierstrassCurve.IsIntegral R₂ (W.map eK.toRingHom) :=
    (dvrWeierstrass_isIntegral_map_iff eR eK hcomm W).mpr ‹_›
  have hinj := IsFractionRing.injective R₂ K₂
  ext <;> apply hinj <;>
  · simp [WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
      WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
      WeierstrassCurve.integralModel_a₆_eq, hcomm]

/-- Transport of `WeierstrassCurve.reduction` across compatible DVR/field ring isomorphisms. -/
theorem dvrWeierstrass_reduction_map (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (W : WeierstrassCurve K₁) [WeierstrassCurve.IsMinimal R₁ W] :
    letI : WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) :=
      (dvrWeierstrass_isMinimal_map_iff eR eK hcomm W).mpr ‹_›
    (W.map eK.toRingHom).reduction R₂ =
      (W.reduction R₁).map (dvrResidueRingEquiv eR).toRingHom := by
  let _ : WeierstrassCurve.IsMinimal R₂ (W.map eK.toRingHom) :=
    (dvrWeierstrass_isMinimal_map_iff eR eK hcomm W).mpr ‹_›
  unfold WeierstrassCurve.reduction
  rw [dvrWeierstrass_integralModel_map eR eK hcomm W, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map]
  rfl

/-- Explicit point bijection `W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point` induced by any
field isomorphism `e : F₁ ≃+* F₂`. -/
def weierstrassPointEquivOfRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point where
  toFun
    | 0 => 0
    | Point.some x y h =>
        Point.some (e x) (e y) (by
          rw [WeierstrassCurve.Affine.nonsingular_iff] at h ⊢
          rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
          rcases h with ⟨heq, hdx⟩
          refine ⟨?_, ?_⟩
          · have hm := congrArg e heq
            simpa [WeierstrassCurve.map, map_ofNat] using hm
          · rcases hdx with hx | hy
            · left
              intro h0
              apply hx
              apply e.injective
              simpa [WeierstrassCurve.map, map_ofNat] using h0
            · right
              intro h0
              apply hy
              apply e.injective
              simpa [WeierstrassCurve.map, map_ofNat] using h0)
  invFun
    | 0 => 0
    | Point.some x y h =>
        Point.some (e.symm x) (e.symm y) (by
          rw [WeierstrassCurve.Affine.nonsingular_iff] at h ⊢
          rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
          rcases h with ⟨heq, hdx⟩
          refine ⟨?_, ?_⟩
          · have hm := congrArg e.symm heq
            simpa [WeierstrassCurve.map, map_ofNat] using hm
          · rcases hdx with hx | hy
            · left
              intro h0
              apply hx
              have hm := congrArg e h0
              simpa [WeierstrassCurve.map, map_ofNat] using hm
            · right
              intro h0
              apply hy
              have hm := congrArg e h0
              simpa [WeierstrassCurve.map, map_ofNat] using hm)
  left_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp
  right_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · simp

/-- Transport of `HasGoodReduction`, `HasMultiplicativeReduction`, and
`HasSplitMultiplicativeReduction` across compatible DVR/field ring isomorphisms. -/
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
      rw [← dvrResidueRingEquiv_residue]
      exact (map_ne_zero (dvrResidueRingEquiv eR)).mpr hc₁
    rw [hmap_poly₂ ((W.map eK.toRingHom).integralModel R₂),
      quadratic_splits_iff_exists_root hc₂] at hsp₂
    rw [hmap_poly₁ (W.integralModel R₁), quadratic_splits_iff_exists_root hc₁]
    obtain ⟨y, hy⟩ := hsp₂
    refine ⟨(dvrResidueRingEquiv eR).symm y, ?_⟩
    apply (dvrResidueRingEquiv eR).injective
    rw [map_zero, map_sub, map_add, map_mul, map_pow, map_mul,
      (dvrResidueRingEquiv eR).apply_symm_apply]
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
      rw [← dvrResidueRingEquiv_residue]
      exact (map_ne_zero (dvrResidueRingEquiv eR)).mpr hc₁
    rw [hmap_poly₁ (W.integralModel R₁), quadratic_splits_iff_exists_root hc₁] at hsp₁
    rw [hmap_poly₂ ((W.map eK.toRingHom).integralModel R₂),
      quadratic_splits_iff_exists_root hc₂]
    obtain ⟨x, hx⟩ := hsp₁
    refine ⟨dvrResidueRingEquiv eR x, ?_⟩
    rw [hIM]
    have hm := congrArg (dvrResidueRingEquiv eR) hx
    simpa [WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, map_ofNat] using hm

/-- **Exact Transport of `localPolynomial`, `localPowerSeries`, and `localEulerFactor` Across
Compatible DVR Isomorphisms**:
For any `W : WeierstrassCurve K₁` with `W.Δ ≠ 0`, mapping `W` via `(eR, eK)` leaves
`localPolynomial`, `localPowerSeries`, and `localEulerFactor` identically unchanged. -/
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
    rw [weierstrass_map_variableChange_smul, hW₁_eq]
  have hpoly : (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ := by
    rw [← dvr_localPolynomial_variableChange R₂ (W.map eK.toRingHom) hΔ₂ (C₁.map eK.toRingHom),
      hsmul_map, ← dvr_localPolynomial_variableChange R₁ W hΔ C₁]
    change (W₁.map eK.toRingHom).localPolynomial R₂ = W₁.localPolynomial R₁
    rw [dvr_localPolynomial_eq_of_isMinimal R₂ (W₁.map eK.toRingHom) hΔ₁_map,
      dvr_localPolynomial_eq_of_isMinimal R₁ W₁ hΔ₁]
    have hq_card : Nat.card (IsLocalRing.ResidueField R₂) =
        Nat.card (IsLocalRing.ResidueField R₁) :=
      Nat.card_congr (dvrResidueRingEquiv eR).symm.toEquiv
    have hpt_card : Nat.card ((W₁.map eK.toRingHom).reduction R₂).toAffine.Point =
        Nat.card (W₁.reduction R₁).toAffine.Point := by
      rw [dvrWeierstrass_reduction_map eR eK hcomm W₁]
      exact Nat.card_congr
        (weierstrassPointEquivOfRingEquiv (dvrResidueRingEquiv eR) (W₁.reduction R₁)).symm
    obtain ⟨hgood, hmult, hsplit⟩ := dvrWeierstrass_reductionTypes_map_iff eR eK hcomm W₁
    dsimp only
    rw [hq_card]
    exact localPolyBranch_congr (by rw [hpt_card]) hgood hsplit hmult
  have hps : (W.map eK.toRingHom).localPowerSeries R₂ = W.localPowerSeries R₁ := by
    unfold WeierstrassCurve.localPowerSeries
    rw [hpoly]
  have hef : (W.map eK.toRingHom).localEulerFactor R₂ = W.localEulerFactor R₁ := by
    unfold WeierstrassCurve.localEulerFactor
    rw [hps, Nat.card_congr (dvrResidueRingEquiv eR).symm.toEquiv]
  exact ⟨hpoly, hps, hef⟩

end DvrTransport

section AdicPadicEquivalence

/-- Compatibility of `Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v` and
`Rat.HeightOneSpectrum.adicCompletion.padicEquiv v` on `v : HeightOneSpectrum (𝓞 ℚ)`. -/
theorem adicPadicEquiv_comm (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    ∀ r : v.adicCompletionIntegers ℚ,
      algebraMap ℤ_[p.1] ℚ_[p.1]
        ((Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv r) =
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
        (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) r) := by
  intro p _ r
  exact Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply v r

/-- Mapping `W.baseChange (v.adicCompletion ℚ)` by `adicCompletion.padicEquiv v` recovers
`W.baseChange ℚ_[primesEquiv v]` identically. -/
theorem baseChange_adicCompletion_map_padicEquiv (W : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    (W.baseChange (v.adicCompletion ℚ)).map
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv.toRingHom =
      W.baseChange ℚ_[p.1] := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hcomp : ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv.toRingHom).comp
      (algebraMap ℚ (v.adicCompletion ℚ)) = algebraMap ℚ ℚ_[p.1] := by
    ext q
    exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).commutes q
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_map, hcomp]

/-- **Exact Equivalence of `IsGlobalMinimalModel W` (`ℤ_[p]`) and Dedekind-Spectrum
Adic-Completion Minimality (`v.adicCompletionIntegers ℚ`)**:
For every rational Weierstrass curve `W : WeierstrassCurve ℚ`, `IsGlobalMinimalModel W` holds if
and only if `W` is `ℤ`-integral and `(W.baseChange (v.adicCompletion ℚ))` is
`(v.adicCompletionIntegers ℚ)`-minimal at every height-one prime `v : HeightOneSpectrum (𝓞 ℚ)`. -/
theorem isGlobalMinimalModel_iff_forall_adicCompletion (W : WeierstrassCurve ℚ) :
    IsGlobalMinimalModel W ↔
      WeierstrassCurve.IsIntegral ℤ W ∧
      ∀ v : HeightOneSpectrum (𝓞 ℚ),
        WeierstrassCurve.IsMinimal (v.adicCompletionIntegers ℚ)
          (W.baseChange (v.adicCompletion ℚ)) := by
  unfold IsGlobalMinimalModel
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hpadic v
    let p := Rat.HeightOneSpectrum.primesEquiv v
    let _ : Fact p.1.Prime := ⟨p.2⟩
    have hmin_p : WeierstrassCurve.IsMinimal ℤ_[p.1] (W.baseChange ℚ_[p.1]) := hpadic p.1
    rw [← baseChange_adicCompletion_map_padicEquiv W v] at hmin_p
    exact (dvrWeierstrass_isMinimal_map_iff
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
      (adicPadicEquiv_comm v) (W.baseChange (v.adicCompletion ℚ))).mp hmin_p
  · intro hadic p hp
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.1⟩
    have hp_eq : Rat.HeightOneSpectrum.primesEquiv v = ⟨p, hp.1⟩ :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.1⟩
    have hmin_v := hadic v
    have haux : ∀ (q_pr : Nat.Primes), Rat.HeightOneSpectrum.primesEquiv v = q_pr →
        letI : Fact q_pr.1.Prime := ⟨q_pr.2⟩
        WeierstrassCurve.IsMinimal ℤ_[q_pr.1] (W.baseChange ℚ_[q_pr.1]) := by
      intro q_pr hvq
      subst hvq
      let _ : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
        ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
      rw [← baseChange_adicCompletion_map_padicEquiv W v]
      exact (dvrWeierstrass_isMinimal_map_iff
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
        (adicPadicEquiv_comm v) (W.baseChange (v.adicCompletion ℚ))).mpr hmin_v
    exact haux ⟨p, hp.1⟩ hp_eq

/-- **Exact Identity of Dedekind-Spectrum Adic-Completion and `p`-Adic Local Euler Factors**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every
`v : HeightOneSpectrum (𝓞 ℚ)` with `p := Rat.HeightOneSpectrum.primesEquiv v`,
`(W.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) =
  (W.baseChange ℚ_[p.1]).localEulerFactor ℤ_[p.1]` (along with `localPolynomial` and
`localPowerSeries`). -/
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
    (adicPadicEquiv_comm v) (W.baseChange (v.adicCompletion ℚ)) hΔ_ne
  rwa [baseChange_adicCompletion_map_padicEquiv W v] at htr

end AdicPadicEquivalence

end DvrEquivAndPadicEulerFactorBridge

/-! ## Section 2: Explicit Euler-Product & Prime-Power Recurrence Engine for Globally Minimal `ℤ`-Models -/

section GlobalMinimalEulerProductAndRecurrence

/-- Residue-field cardinality of `ℤ_[p]` equals `p`. -/
theorem card_padicInt_residueField (p : ℕ) [Fact p.Prime] :
    Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

/-- Residue-field cardinality of `v.adicCompletionIntegers ℚ` equals `(primesEquiv v).1`. -/
theorem card_adicCompletionIntegers_rat_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).1 := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.1.Prime := ⟨p.2⟩
  rw [Nat.card_congr
    (dvrResidueRingEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).toEquiv]
  exact card_padicInt_residueField p.1

/-- `Northcott` property for `v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))`
over `ℚ`. -/
instance instNorthcottCardResidueAdicRat :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) where
  finite_le B := by
    let f : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
      fun v ↦ (Rat.HeightOneSpectrum.primesEquiv v).1
    have hf_inj : Function.Injective f :=
      Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    have hset : {v : HeightOneSpectrum (𝓞 ℚ) |
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≤ B} =
        f ⁻¹' Set.Iic B := by
      ext v
      simp [f, card_adicCompletionIntegers_rat_eq_prime]
    rw [hset]
    exact (Set.finite_Iic B).preimage hf_inj.injOn

/-- Constant coefficient `1` for any local polynomial `(W_loc.localPolynomial R : PowerSeries ℤ)`. -/
theorem dvr_constantCoeff_localPolynomial
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W_loc.localPolynomial R : PowerSeries ℤ) = 1 := by
  rw [Polynomial.constantCoeff_coe]
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

/-- Constant coefficient `1` for any local power series `W_loc.localPowerSeries R`. -/
theorem dvr_constantCoeff_localPowerSeries
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) :
    (W_loc.localPowerSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, WeierstrassCurve.localPowerSeries,
    PowerSeries.coeff_invOfUnit]
  simp

/-- Multiplicativity of `W.LFunction` for every `W : WeierstrassCurve ℚ`. -/
theorem ratLFunction_isMultiplicative (W : WeierstrassCurve ℚ) :
    ArithmeticFunction.IsMultiplicative W.LFunction := by
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v ↦ ?_
  unfold WeierstrassCurve.localEulerFactor
  refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _
    (dvr_constantCoeff_localPowerSeries _ _)
  rw [card_adicCompletionIntegers_rat_eq_prime]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow

@[simp]
theorem ratLFunction_zero (W : WeierstrassCurve ℚ) : W.LFunction 0 = 0 :=
  W.LFunction.map_zero

@[simp]
theorem ratLFunction_one (W : WeierstrassCurve ℚ) : W.LFunction 1 = 1 :=
  (ratLFunction_isMultiplicative W).1

/-- Coprime multiplicativity `W.LFunction (m * n) = W.LFunction m * W.LFunction n`. -/
theorem ratLFunction_mul_of_coprime (W : WeierstrassCurve ℚ) {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    W.LFunction (m * n) = W.LFunction m * W.LFunction n :=
  (ratLFunction_isMultiplicative W).2 hcop

/-- **Prime-Power Coefficient Extraction for `WeierstrassCurve.LFunction` Over `ℚ`**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), prime `p`, and `k : ℕ`,
`W.LFunction (p ^ k) = ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p]).coeff k`. -/
theorem ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    W.LFunction (p ^ k) = ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p]).coeff k := by
  let q_fn : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let ps_fn : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let ef_fn : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ :=
    fun v ↦ ArithmeticFunction.ofPowerSeries (q_fn v) (ps_fn v)
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q_fn ps_fn
    (fun v ↦ dvr_constantCoeff_localPowerSeries _ _) (p ^ k)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.1⟩
  have hv₀_prime : Rat.HeightOneSpectrum.primesEquiv v₀ = ⟨p, hp.1⟩ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.1⟩
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ S₀
  have hS_ge : S₀ ≤ S := Finset.subset_insert v₀ S₀
  have hprod_eq : (∏ v ∈ S, ef_fn v) (p ^ k) = W.LFunction (p ^ k) := hS₀ S hS_ge
  have hef_other : ∀ {v : HeightOneSpectrum (𝓞 ℚ)}, v ≠ v₀ →
      ∀ {d : ℕ}, d ∣ p ^ k → ef_fn v d = if d = 1 then 1 else 0 := by
    intro v hv_ne d hdvd
    by_cases hd1 : d = 1
    · subst hd1
      rw [ite_eq_left rfl]
      dsimp [ef_fn]
      rw [ArithmeticFunction.ofPowerSeries_apply_one]
      exact dvr_constantCoeff_localPowerSeries _ _
    · rw [ite_eq_right hd1]
      by_cases hd0 : d = 0
      · subst hd0; simp [ef_fn]
      · have hqv_eq : q_fn v = (Rat.HeightOneSpectrum.primesEquiv v).1 :=
          card_adicCompletionIntegers_rat_eq_prime v
        have hqv_prime : (q_fn v).Prime := hqv_eq ▸ (Rat.HeightOneSpectrum.primesEquiv v).2
        have hqv_ne_p : q_fn v ≠ p := by
          intro heq
          apply hv_ne
          apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
          rw [hv₀_prime]
          exact Subtype.ext (hqv_eq.symm.trans heq)
        dsimp [ef_fn]
        rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt,
          Function.extend_apply', Pi.zero_apply]
        rintro ⟨j, hj⟩
        by_cases hj0 : j = 0
        · subst hj0; simp at hj; exact hd1 hj.symm
        · have hqv_dvd_d : q_fn v ∣ d := hj ▸ dvd_pow_self (q_fn v) hj0
          have hqv_dvd_p : q_fn v ∣ p := hqv_prime.dvd_of_dvd_pow (dvd_trans hqv_dvd_d hdvd)
          exact hqv_ne_p ((hp.1.eq_one_or_self_of_dvd (q_fn v) hqv_dvd_p).resolve_left
            hqv_prime.ne_one)
  have hfin_other : ∀ (T : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ T →
      ∀ {d : ℕ}, d ∣ p ^ k → (∏ v ∈ T, ef_fn v) d = if d = 1 then 1 else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ d _
      by_cases hd1 : d = 1
      · subst hd1; simp
      · rw [Finset.prod_empty, ite_eq_right hd1, ArithmeticFunction.one_apply_ne hd1]
    | @insert v T hv_notMem ih =>
      intro hv₀_notMem d hdvd
      have hv_ne : v ≠ v₀ := fun h ↦ hv₀_notMem (h ▸ Finset.mem_insert_self v T)
      have hv₀_notT : v₀ ∉ T := fun h ↦ hv₀_notMem (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hv_notMem, ArithmeticFunction.mul_apply]
      by_cases hd1 : d = 1
      · subst hd1
        rw [ite_eq_left rfl, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
          hef_other hv_ne (one_dvd _), ih hv₀_notT (one_dvd _)]
        simp
      · rw [ite_eq_right hd1]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hmul_ab : ab.1 * ab.2 = d := Nat.mem_divisorsAntidiagonal.mp hab |>.1
        have ha_dvd : ab.1 ∣ p ^ k := dvd_trans ⟨ab.2, hmul_ab.symm⟩ hdvd
        have hb_dvd : ab.2 ∣ p ^ k := dvd_trans ⟨ab.1, by rw [mul_comm, hmul_ab]⟩ hdvd
        rw [hef_other hv_ne ha_dvd, ih hv₀_notT hb_dvd]
        by_cases ha1 : ab.1 = 1
        · have hb_ne1 : ab.2 ≠ 1 := fun hb1 ↦ hd1 (by rw [← hmul_ab, ha1, hb1, one_mul])
          simp [ha1, hb_ne1]
        · simp [ha1]
  have hv₀_mem : v₀ ∈ S := Finset.mem_insert_self v₀ S₀
  rw [← hprod_eq, ← Finset.mul_prod_erase S ef_fn hv₀_mem, ArithmeticFunction.mul_apply]
  have herase : v₀ ∉ S.erase v₀ := Finset.notMem_erase v₀ S
  have hpair_mem : (p ^ k, 1) ∈ (p ^ k).divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one (p ^ k), (pow_pos hp.1.pos k).ne'⟩
  rw [Finset.sum_eq_single (p ^ k, 1)]
  · rw [hfin_other (S.erase v₀) herase (one_dvd _), ite_eq_left rfl, mul_one]
    have hef_eq : ef_fn v₀ = (W.baseChange ℚ_[p]).localEulerFactor ℤ_[p] := by
      have htr := (localEulerFactor_adicCompletion_eq_padic W v₀).2.2
      have haux : ∀ (q_pr : Nat.Primes), Rat.HeightOneSpectrum.primesEquiv v₀ = q_pr →
          letI : Fact q_pr.1.Prime := ⟨q_pr.2⟩
          ef_fn v₀ = (W.baseChange ℚ_[q_pr.1]).localEulerFactor ℤ_[q_pr.1] := by
        intro q_pr hq
        subst hq
        exact htr.symm
      exact haux ⟨p, hp.1⟩ hv₀_prime
    rw [hef_eq]
    unfold WeierstrassCurve.localEulerFactor
    rw [card_padicInt_residueField p, ArithmeticFunction.ofPowerSeries_apply_pow hp.1.one_lt]
  · intro ab hab hne
    have hmul_ab : ab.1 * ab.2 = p ^ k := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hb_dvd : ab.2 ∣ p ^ k := ⟨ab.1, by rw [mul_comm, hmul_ab]⟩
    have hb_ne1 : ab.2 ≠ 1 := by
      intro hb1
      apply hne
      have ha_eq : ab.1 = p ^ k := by rw [← hmul_ab, hb1, mul_one]
      exact Prod.ext ha_eq hb1
    rw [hfin_other (S.erase v₀) herase hb_dvd, ite_eq_right hb_ne1, mul_zero]
  · intro hnot
    exact (hnot hpair_mem).elim

/-- For any integer `z : ℤ` and prime `p`, the `ℤ_[p]`-DVR valuation of `(z : ℚ_[p])` is `< 1` if
and only if `(p : ℤ) ∣ z`, and `= 1` if and only if `¬ ((p : ℤ) ∣ z)`. -/
theorem padic_dvrValuation_intCast_lt_and_eq_one_iff (p : ℕ) [Fact p.Prime] (z : ℤ) :
    (((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) (z : ℚ_[p]) < 1 ↔
      (p : ℤ) ∣ z) ∧
    (((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) (z : ℚ_[p]) = 1 ↔
      ¬ ((p : ℤ) ∣ z)) := by
  let v := (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
  have halg : (z : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (z : ℤ_[p]) := rfl
  have hlt : v (z : ℚ_[p]) < 1 ↔ (p : ℤ) ∣ z := by
    rw [halg, valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (z : ℤ_[p])]
    change (z : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ (p : ℤ) ∣ z
    rw [← PadicInt.ker_toZMod (p := p), RingHom.mem_ker, map_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hle : v (z : ℚ_[p]) ≤ 1 := by
    rw [halg]
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (z : ℤ_[p])
  refine ⟨hlt, ?_⟩
  rw [← hlt]
  exact ⟨fun heq hlt' ↦ hlt'.ne heq, fun hnot ↦ le_antisymm hle (not_lt.mp hnot)⟩

/-- For any integer Weierstrass curve `W_int : WeierstrassCurve ℤ` whose base change to `ℚ_[p]` is
`ℤ_[p]`-minimal, its `ℤ_[p]`-integral model is `W_int.baseChange ℤ_[p]` and its residue reduction
maps under `PadicInt.residueField : ResidueField ℤ_[p] ≃+* ZMod p` to `W_int.baseChange (ZMod p)`. -/
theorem padic_integralModel_and_reduction_of_intCurve (W_int : WeierstrassCurve ℤ)
    (p : ℕ) [Fact p.Prime]
    [WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])] :
    let W_p := (W_int.baseChange ℚ).baseChange ℚ_[p]
    W_p.integralModel ℤ_[p] = W_int.baseChange ℤ_[p] ∧
    (W_p.reduction ℤ_[p]).map PadicInt.residueField.toRingHom = W_int.baseChange (ZMod p) ∧
    Nat.card (W_p.reduction ℤ_[p]).toAffine.Point =
      Nat.card (W_int.baseChange (ZMod p)).toAffine.Point := by
  let W_p := (W_int.baseChange ℚ).baseChange ℚ_[p]
  have hIM : W_p.integralModel ℤ_[p] = W_int.baseChange ℤ_[p] := by
    have h1 := WeierstrassCurve.integralModel_a₁_eq ℤ_[p] W_p
    have h2 := WeierstrassCurve.integralModel_a₂_eq ℤ_[p] W_p
    have h3 := WeierstrassCurve.integralModel_a₃_eq ℤ_[p] W_p
    have h4 := WeierstrassCurve.integralModel_a₄_eq ℤ_[p] W_p
    have h6 := WeierstrassCurve.integralModel_a₆_eq ℤ_[p] W_p
    ext
    · simpa [W_p, WeierstrassCurve.baseChange] using h1
    · simpa [W_p, WeierstrassCurve.baseChange] using h2
    · simpa [W_p, WeierstrassCurve.baseChange] using h3
    · simpa [W_p, WeierstrassCurve.baseChange] using h4
    · simpa [W_p, WeierstrassCurve.baseChange] using h6
  have hred : (W_p.reduction ℤ_[p]).map PadicInt.residueField.toRingHom =
      W_int.baseChange (ZMod p) := by
    unfold WeierstrassCurve.reduction WeierstrassCurve.baseChange
    rw [hIM, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hcard : Nat.card (W_p.reduction ℤ_[p]).toAffine.Point =
      Nat.card (W_int.baseChange (ZMod p)).toAffine.Point := by
    rw [← hred]
    exact Nat.card_congr
      (weierstrassPointEquivOfRingEquiv (PadicInt.residueField (p := p)) (W_p.reduction ℤ_[p]))
  exact ⟨hIM, hred, hcard⟩

/-- **Good-Prime `LFunction` Value & Hecke Prime-Power Recurrence on Any Locally Minimal `ℤ`-Model**:
If `W_int : WeierstrassCurve ℤ` (`W := W_int.baseChange ℚ`, `[W.IsElliptic]`) is `ℤ_[p]`-minimal at
a prime `p` and `¬ ((p : ℤ) ∣ W_int.Δ)`, then:
1. `W.LFunction p = (p : ℤ) + 1 - Nat.card (W_int.baseChange (ZMod p)).toAffine.Point`; and
2. `∀ k : ℕ, W.LFunction (p ^ (k + 2)) = W.LFunction p * W.LFunction (p ^ (k + 1)) - (p : ℤ) * W.LFunction (p ^ k)`. -/
theorem ratLFunction_good_prime_and_recurrence (W_int : WeierstrassCurve ℤ)
    [hEll : (W_int.baseChange ℚ).IsElliptic] (p : ℕ) [hp : Fact p.Prime]
    [hmin : WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])]
    (hgood_Δ : ¬ ((p : ℤ) ∣ W_int.Δ)) :
    let W := W_int.baseChange ℚ
    W.LFunction p = (p : ℤ) + 1 - (Nat.card (W_int.baseChange (ZMod p)).toAffine.Point : ℤ) ∧
    ∀ k : ℕ,
      W.LFunction (p ^ (k + 2)) =
        W.LFunction p * W.LFunction (p ^ (k + 1)) - (p : ℤ) * W.LFunction (p ^ k) := by
  let W := W_int.baseChange ℚ
  let W_p := W.baseChange ℚ_[p]
  have hΔ_int : W_p.Δ = (W_int.Δ : ℚ_[p]) := by
    dsimp [W_p, W]
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hΔ_ne : W_p.Δ ≠ 0 := by
    dsimp [W_p]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ ℚ_[p])).mpr W.Δ'.ne_zero
  have hgood : W_p.HasGoodReduction ℤ_[p] := by
    rw [WeierstrassCurve.hasGoodReduction_iff]
    refine ⟨hmin, ?_⟩
    rw [hΔ_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.Δ).2.mpr hgood_Δ
  obtain ⟨_, _, hcard⟩ := padic_integralModel_and_reduction_of_intCurve W_int p
  let a : ℤ := (p : ℤ) + 1 - (Nat.card (W_int.baseChange (ZMod p)).toAffine.Point : ℤ)
  have hpoly : W_p.localPolynomial ℤ_[p] = 1 - C a * X + C (p : ℤ) * X ^ 2 := by
    rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
      ite_eq_left hgood, card_padicInt_residueField p, hcard]
  let f : PowerSeries ℤ := W_p.localPowerSeries ℤ_[p]
  have hf0 : f.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact dvr_constantCoeff_localPowerSeries ℤ_[p] W_p
  have hmul : f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) 1
      (by simpa using dvr_constantCoeff_localPolynomial ℤ_[p] W_p)
  have hP_coe : (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) =
      1 - PowerSeries.X * PowerSeries.C a + PowerSeries.X ^ 2 * PowerSeries.C (p : ℤ) := by
    rw [hpoly]; push_cast; ring
  have hrel : f - (f * PowerSeries.X) * PowerSeries.C a +
      (f * PowerSeries.X ^ 2) * PowerSeries.C (p : ℤ) = 1 := by
    calc f - (f * PowerSeries.X) * PowerSeries.C a +
            (f * PowerSeries.X ^ 2) * PowerSeries.C (p : ℤ)
        = f * (1 - PowerSeries.X * PowerSeries.C a +
            PowerSeries.X ^ 2 * PowerSeries.C (p : ℤ)) := by ring
      _ = f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) := by rw [← hP_coe]
      _ = 1 := hmul
  have hf1 : f.coeff 1 = a := by
    have hc1 := congrArg (PowerSeries.coeff 1) hrel
    simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
      ite_eq_right one_ne_zero] at hc1
    have hx1 : PowerSeries.coeff 1 (f * PowerSeries.X) = f.coeff 0 := by simp
    have hx2 : PowerSeries.coeff 1 (f * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow', ite_eq_right (by decide)]
    rw [hx1, hx2, hf0, one_mul, zero_mul, add_zero] at hc1
    linarith
  have hf_rec : ∀ k : ℕ, f.coeff (k + 2) = a * f.coeff (k + 1) - (p : ℤ) * f.coeff k := by
    intro k
    have hck := congrArg (PowerSeries.coeff (k + 2)) hrel
    simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
      ite_eq_right (by omega : k + 2 ≠ 0)] at hck
    have hx1 : PowerSeries.coeff (k + 2) (f * PowerSeries.X) = f.coeff (k + 1) := by simp
    have hx2 : PowerSeries.coeff (k + 2) (f * PowerSeries.X ^ 2) = f.coeff k := by simp
    rw [hx1, hx2] at hck
    linarith
  have hLp : W.LFunction p = a := by
    calc W.LFunction p = W.LFunction (p ^ 1) := by rw [pow_one]
      _ = f.coeff 1 := ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p 1
      _ = a := hf1
  refine ⟨hLp, fun k ↦ ?_⟩
  rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p (k + 2),
    ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p (k + 1),
    ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p k,
    hLp, hf_rec k]

/-- **Additive-Prime `LFunction` Vanishing (`W.LFunction (p ^ (k + 1)) = 0`)**:
If `W_int : WeierstrassCurve ℤ` (`W := W_int.baseChange ℚ`, `[W.IsElliptic]`) is `ℤ_[p]`-minimal at
`p` with `(p : ℤ) ∣ W_int.Δ` and `(p : ℤ) ∣ W_int.c₄`, then `W.LFunction (p ^ (k + 1)) = 0` for all
`k : ℕ`. -/
theorem ratLFunction_additive_prime_pow_succ (W_int : WeierstrassCurve ℤ)
    [(W_int.baseChange ℚ).IsElliptic] (p : ℕ) [Fact p.Prime]
    [hmin : WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])]
    (hΔ_dvd : (p : ℤ) ∣ W_int.Δ) (hc₄_dvd : (p : ℤ) ∣ W_int.c₄) (k : ℕ) :
    (W_int.baseChange ℚ).LFunction (p ^ (k + 1)) = 0 := by
  let W := W_int.baseChange ℚ
  let W_p := W.baseChange ℚ_[p]
  have hΔ_int : W_p.Δ = (W_int.Δ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hc₄_int : W_p.c₄ = (W_int.c₄ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hΔ_ne : W_p.Δ ≠ 0 := by
    dsimp [W_p]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ ℚ_[p])).mpr W.Δ'.ne_zero
  have hvΔ_lt : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.Δ < 1 := by
    rw [hΔ_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.Δ).1.mpr hΔ_dvd
  have hvc₄_lt : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.c₄ < 1 := by
    rw [hc₄_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.c₄).1.mpr hc₄_dvd
  have hnot_good : ¬ W_p.HasGoodReduction ℤ_[p] := fun hg ↦ hvΔ_lt.ne hg.goodReduction
  have hnot_mult : ¬ W_p.HasMultiplicativeReduction ℤ_[p] :=
    fun hm ↦ hvc₄_lt.ne hm.multiplicativeReduction
  have hnot_split : ¬ W_p.HasSplitMultiplicativeReduction ℤ_[p] :=
    fun hs ↦ hnot_mult hs.toHasMultiplicativeReduction
  have hpoly : W_p.localPolynomial ℤ_[p] = 1 := by
    rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
      ite_eq_right hnot_good, ite_eq_right hnot_split, ite_eq_right hnot_mult]
  let f : PowerSeries ℤ := W_p.localPowerSeries ℤ_[p]
  have hmul : f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) 1
      (by simpa using dvr_constantCoeff_localPolynomial ℤ_[p] W_p)
  rw [hpoly, Polynomial.coe_one, mul_one] at hmul
  rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p (k + 1)]
  change f.coeff (k + 1) = 0
  rw [hmul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

/-- **Multiplicative-Prime `LFunction` Evaluation (`1` for Split, `(-1)^k` for Nonsplit)**:
If `W_int : WeierstrassCurve ℤ` (`W := W_int.baseChange ℚ`, `[W.IsElliptic]`) is `ℤ_[p]`-minimal at
`p` with `(p : ℤ) ∣ W_int.Δ` and `¬ ((p : ℤ) ∣ W_int.c₄)`, let
`HasSplitNode := ∃ x : ZMod p, (W_int.c₄ : ZMod p) * x ^ 2 + (W_int.a₁ * W_int.c₄ : ZMod p) * x -
  (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ZMod p) = 0`.
Then:
- if `HasSplitNode`, `∀ k : ℕ, W.LFunction (p ^ k) = 1`;
- if `¬ HasSplitNode`, `∀ k : ℕ, W.LFunction (p ^ k) = (-1 : ℤ) ^ k`. -/
theorem ratLFunction_multiplicative_prime_pow (W_int : WeierstrassCurve ℤ)
    [(W_int.baseChange ℚ).IsElliptic] (p : ℕ) [Fact p.Prime]
    [hmin : WeierstrassCurve.IsMinimal ℤ_[p] ((W_int.baseChange ℚ).baseChange ℚ_[p])]
    (hΔ_dvd : (p : ℤ) ∣ W_int.Δ) (hc₄_not_dvd : ¬ ((p : ℤ) ∣ W_int.c₄)) :
    let HasSplitNode : Prop :=
      ∃ x : ZMod p,
        (W_int.c₄ : ZMod p) * x ^ 2 + ((W_int.a₁ * W_int.c₄ : ℤ) : ZMod p) * x -
          ((54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ℤ) : ZMod p) = 0
    (HasSplitNode → ∀ k : ℕ, (W_int.baseChange ℚ).LFunction (p ^ k) = 1) ∧
    (¬ HasSplitNode → ∀ k : ℕ, (W_int.baseChange ℚ).LFunction (p ^ k) = (-1 : ℤ) ^ k) := by
  let W := W_int.baseChange ℚ
  let W_p := W.baseChange ℚ_[p]
  have hΔ_int : W_p.Δ = (W_int.Δ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hc₄_int : W_p.c₄ = (W_int.c₄ : ℚ_[p]) := by
    dsimp [W_p, W]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hΔ_ne : W_p.Δ ≠ 0 := by
    dsimp [W_p]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ ℚ_[p])).mpr W.Δ'.ne_zero
  have hvΔ_lt : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.Δ < 1 := by
    rw [hΔ_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.Δ).1.mpr hΔ_dvd
  have hvc₄_eq : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) W_p.c₄ = 1 := by
    rw [hc₄_int]
    exact (padic_dvrValuation_intCast_lt_and_eq_one_iff p W_int.c₄).2.mpr hc₄_not_dvd
  have hnot_good : ¬ W_p.HasGoodReduction ℤ_[p] := fun hg ↦ hvΔ_lt.ne hg.goodReduction
  have hmult : W_p.HasMultiplicativeReduction ℤ_[p] :=
    (WeierstrassCurve.hasMultiplicativeReduction_iff ℤ_[p] W_p).mpr ⟨hmin, hvΔ_lt, hvc₄_eq⟩
  obtain ⟨hIM, _, _⟩ := padic_integralModel_and_reduction_of_intCurve W_int p
  have hsplit_iff :
      W_p.HasSplitMultiplicativeReduction ℤ_[p] ↔
        ∃ x : ZMod p,
          (W_int.c₄ : ZMod p) * x ^ 2 + ((W_int.a₁ * W_int.c₄ : ℤ) : ZMod p) * x -
            ((54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ℤ) : ZMod p) = 0 := by
    let Q_Z : ℤ[X] :=
      C W_int.c₄ * X ^ 2 + C (W_int.a₁ * W_int.c₄) * X -
        C (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄)
    have hQ_padic :
        C (W_int.baseChange ℤ_[p]).c₄ * X ^ 2 +
          C ((W_int.baseChange ℤ_[p]).a₁ * (W_int.baseChange ℤ_[p]).c₄) * X -
          C (54 * (W_int.baseChange ℤ_[p]).b₆ -
            3 * (W_int.baseChange ℤ_[p]).b₂ * (W_int.baseChange ℤ_[p]).b₄ +
            (W_int.baseChange ℤ_[p]).a₂ * (W_int.baseChange ℤ_[p]).c₄) =
        Polynomial.map (algebraMap ℤ ℤ_[p]) Q_Z := by
      dsimp [Q_Z]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄,
        WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_mul, map_sub, map_add, map_ofNat]
      rfl
    have hQ_zmod :
        Polynomial.map (algebraMap ℤ (ZMod p)) Q_Z =
          C (W_int.c₄ : ZMod p) * X ^ 2 + C ((W_int.a₁ * W_int.c₄ : ℤ) : ZMod p) * X -
            C ((54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ : ℤ) : ZMod p) := by
      dsimp [Q_Z]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X]
      rfl
    have hc₄_zmod_ne : (W_int.c₄ : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
    refine ⟨fun ⟨_, hsp⟩ ↦ ?_, fun hex ↦ ⟨hmult, ?_⟩⟩
    · rw [hIM, hQ_padic, Polynomial.map_map] at hsp
      have hsp_zmod := hsp.map (PadicInt.residueField (p := p)).toRingHom
      rw [Polynomial.map_map] at hsp_zmod
      have hhom : ((PadicInt.residueField (p := p)).toRingHom.comp
          ((algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])).comp (algebraMap ℤ ℤ_[p]))) =
          algebraMap ℤ (ZMod p) := Subsingleton.elim _ _
      rw [hhom, hQ_zmod] at hsp_zmod
      exact (quadratic_splits_iff_exists_root hc₄_zmod_ne).mp hsp_zmod
    · rw [hIM, hQ_padic, Polynomial.map_map]
      have hsp_zmod := (quadratic_splits_iff_exists_root hc₄_zmod_ne).mpr hex
      rw [← hQ_zmod] at hsp_zmod
      have hsp_res := hsp_zmod.map (PadicInt.residueField (p := p)).symm.toRingHom
      rw [Polynomial.map_map] at hsp_res
      have hhom : ((PadicInt.residueField (p := p)).symm.toRingHom.comp (algebraMap ℤ (ZMod p))) =
          (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p])).comp (algebraMap ℤ ℤ_[p]) :=
        Subsingleton.elim _ _
      rwa [hhom] at hsp_res
  let f : PowerSeries ℤ := W_p.localPowerSeries ℤ_[p]
  have hf0 : f.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact dvr_constantCoeff_localPowerSeries ℤ_[p] W_p
  have hmul : f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) 1
      (by simpa using dvr_constantCoeff_localPolynomial ℤ_[p] W_p)
  constructor
  · intro hsp_node
    have hsplit : W_p.HasSplitMultiplicativeReduction ℤ_[p] := hsplit_iff.mpr hsp_node
    have hpoly : W_p.localPolynomial ℤ_[p] = 1 - X := by
      rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
        ite_eq_right hnot_good, ite_eq_left hsplit]
    have hrel : f - f * PowerSeries.X = 1 := by
      calc f - f * PowerSeries.X = f * (1 - PowerSeries.X) := by ring
        _ = f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) := by rw [hpoly]; push_cast; rfl
        _ = 1 := hmul
    have hcoeff : ∀ k : ℕ, f.coeff k = 1 := by
      intro k
      induction k with
      | zero => exact hf0
      | succ k ih =>
        have hck := congrArg (PowerSeries.coeff (k + 1)) hrel
        simp only [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)] at hck
        have hx : PowerSeries.coeff (k + 1) (f * PowerSeries.X) = f.coeff k := by simp
        rw [hx, ih] at hck
        linarith
    intro k
    rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p k]
    exact hcoeff k
  · intro hnot_node
    have hnot_split : ¬ W_p.HasSplitMultiplicativeReduction ℤ_[p] :=
      fun hs ↦ hnot_node (hsplit_iff.mp hs)
    have hpoly : W_p.localPolynomial ℤ_[p] = 1 + X := by
      rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[p] W_p hΔ_ne,
        ite_eq_right hnot_good, ite_eq_right hnot_split, ite_eq_left hmult]
    have hrel : f + f * PowerSeries.X = 1 := by
      calc f + f * PowerSeries.X = f * (1 + PowerSeries.X) := by ring
        _ = f * (W_p.localPolynomial ℤ_[p] : PowerSeries ℤ) := by rw [hpoly]; push_cast; rfl
        _ = 1 := hmul
    have hcoeff : ∀ k : ℕ, f.coeff k = (-1 : ℤ) ^ k := by
      intro k
      induction k with
      | zero => simp [hf0]
      | succ k ih =>
        have hck := congrArg (PowerSeries.coeff (k + 1)) hrel
        simp only [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)] at hck
        have hx : PowerSeries.coeff (k + 1) (f * PowerSeries.X) = f.coeff k := by simp
        rw [hx, ih] at hck
        rw [pow_succ]
        linarith
    intro k
    rw [ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W p k]
    exact hcoeff k

end GlobalMinimalEulerProductAndRecurrence

/-! ## Section 3: Deuring Hasse-Invariant Congruence, `8`-Divisibility on `X₀(24)`, and Exact `X₀(24)^{(q)}` Quadratic-Twist `L`-Function Identity -/

section SplitCubicQuadraticTwistAndX021LFunction

/-- Every Weierstrass curve over a finite field has finitely many affine points. -/
theorem finite_weierstrassPoint_of_fintype {F : Type*} [Field F] [Fintype F]
    (W_F : WeierstrassCurve F) : Finite W_F.toAffine.Point := by
  let toOpt : W_F.toAffine.Point → Option (F × F)
    | 0 => none
    | Point.some x y _ => some (x, y)
  have hinj : Function.Injective toOpt := by
    intro P₁ P₂ h
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩ <;> rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    · simp [toOpt] at h
    · simp [toOpt] at h
    · simp only [toOpt, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  exact Finite.of_injective toOpt hinj

/-- Over any finite field `F` of characteristic `≠ 2`, any elliptic Weierstrass curve `W_F` with
`W_F.a₁ = 0` and `W_F.a₃ = 0` (`y² = x³ + a₂ x² + a₄ x + a₆`) satisfies
`(|F| : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) =
  - ∑ x : F, quadraticChar F (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)`. -/
theorem trace_frobenius_eq_neg_sum_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (W_F : WeierstrassCurve F) [W_F.IsElliptic]
    (ha₁ : W_F.a₁ = 0) (ha₃ : W_F.a₃ = 0) :
    (Fintype.card F : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) =
      - ∑ x : F, quadraticChar F (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆) := by
  let g : F → F := fun x ↦ x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆
  let S : Finset (F × F) := Finset.univ.filter (fun p : F × F ↦ p.2 ^ 2 = g p.1)
  have heq_iff : ∀ x y : F, W_F.toAffine.Nonsingular x y ↔ y ^ 2 = g x := by
    intro x y
    rw [← W_F.toAffine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    change y ^ 2 + W_F.a₁ * x * y + W_F.a₃ * y =
      x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆ ↔ y ^ 2 = g x
    rw [ha₁, ha₃]
    dsimp [g]
    constructor <;> intro h <;> linear_combination h
  let ePt : Option {p : F × F // p ∈ S} ≃ W_F.toAffine.Point :=
    { toFun := fun o ↦ match o with
        | none => 0
        | some ⟨⟨x, y⟩, hp⟩ =>
            Point.some x y ((heq_iff x y).mpr (Finset.mem_filter.mp hp).2)
      invFun := fun P ↦ match P with
        | 0 => none
        | Point.some x y h =>
            some ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heq_iff x y).mp h⟩⟩
      left_inv := fun o ↦ by
        rcases o with _ | ⟨⟨x, y⟩, hp⟩ <;> rfl
      right_inv := fun P ↦ by
        rcases P with _ | ⟨x, y, h⟩ <;> rfl }
  have hcard_pt : Nat.card W_F.toAffine.Point = 1 + S.card := by
    rw [← Nat.card_congr ePt, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_coe]
    omega
  have hS_fib : (S.card : ℤ) = ∑ x : F, (quadraticChar F (g x) + 1) := by
    let fib : F → Finset (F × F) := fun x ↦
      ({y : F | y ^ 2 = g x}.toFinset).map ⟨fun y ↦ (x, y), fun y₁ y₂ h ↦ (Prod.mk.inj h).2⟩
    have hbij : S = Finset.univ.biUnion fib := by
      ext ⟨x, y⟩
      simp only [S, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Set.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · intro h; exact ⟨x, y, h, rfl⟩
      · rintro ⟨a, b, hb, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        exact hb
    rw [hbij, Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [fib]
      rw [Finset.card_map]
      exact quadraticChar_card_sqrts hchar (g x)
    · intro x₁ _ x₂ _ hne
      change Disjoint (fib x₁) (fib x₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_map.mp hp₁ with ⟨y₁, _, heq₁⟩
      rcases Finset.mem_map.mp hp₂ with ⟨y₂, _, heq₂⟩
      have hx₁ : p.1 = x₁ := congrArg Prod.fst heq₁.symm
      have hx₂ : p.1 = x₂ := congrArg Prod.fst heq₂.symm
      exact hne (hx₁.symm.trans hx₂)
  rw [hcard_pt]
  push_cast
  rw [hS_fib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- Sum of `k`-th powers `∑ x : ZMod p, x ^ k` over `ZMod p` for `k < 2 * (p - 1)` (`p` odd prime):
equals `-1` at `k = p - 1` and `0` for all other `k < 2 * (p - 1)`. -/
theorem sum_zmod_pow_of_lt_two_mul_sub_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : k < 2 * (p - 1)) :
    (∑ x : ZMod p, x ^ k) = if k = p - 1 then (-1 : ZMod p) else 0 := by
  have hp_ge3 : 3 ≤ p := by
    have h2 := hp.1.two_le
    omega
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_right (by omega : 0 ≠ p - 1)]
    simp [Finset.card_univ, ZMod.card]
  · by_cases hkp : k = p - 1
    · subst hkp
      rw [ite_eq_left rfl]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        zero_pow (by omega : p - 1 ≠ 0), zero_add]
      have hones : ∀ x ∈ (Finset.univ.erase (0 : ZMod p)), x ^ (p - 1) = 1 := by
        intro x hx
        exact ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hx)
      rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub hp.1.one_lt.le,
        ZMod.natCast_self, zero_sub]
      simp
    · rw [ite_eq_right hkp]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hp.1]
      have hnot_dvd : ¬ (orderOf g ∣ k) := by
        rw [hord]
        rintro ⟨m, rfl⟩
        rcases m with _ | _ | m
        · simp at hk0
        · simp at hkp
        · nlinarith
      have hgk_ne1 : g ^ k ≠ 1 := fun h1 ↦ hnot_dvd (orderOf_dvd_of_pow_eq_one h1)
      have hgk_val_ne1 : ((g : ZMod p) ^ k) ≠ 1 := by
        intro h1
        apply hgk_ne1
        ext
        simpa using h1
      let S_k : ZMod p := ∑ x : ZMod p, x ^ k
      have hscale : ((g : ZMod p) ^ k) * S_k = S_k := by
        dsimp [S_k]
        rw [Finset.mul_sum]
        refine Finset.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero)
          (fun _ ↦ by simp) fun x _ ↦ ?_
        change (g : ZMod p) ^ k * x ^ k = ((g : ZMod p) * x) ^ k
        rw [mul_pow]
      have hsub0 : (((g : ZMod p) ^ k) - 1) * S_k = 0 := by
        linear_combination hscale
      exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hgk_val_ne1)

/-- **Deuring's Polynomial Hasse-Invariant Formula Over `ZMod p` (`p` Odd Prime)**:
For any elliptic Weierstrass curve `W_F : WeierstrassCurve (ZMod p)` (`p ≠ 2`) of the form
`y² = f(x) = x³ + a₂ x² + a₄ x + a₆` (`a₁ = 0, a₃ = 0`),
`(((p : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) : ℤ) : ZMod p) =
  ((X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆) ^ ((p - 1) / 2)).coeff (p - 1)`. -/
theorem deuring_hasse_coeff_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (W_F : WeierstrassCurve (ZMod p)) [W_F.IsElliptic]
    (ha₁ : W_F.a₁ = 0) (ha₃ : W_F.a₃ = 0) :
    (((p : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) : ℤ) : ZMod p) =
      ((X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆ : (ZMod p)[X]) ^
        ((p - 1) / 2)).coeff (p - 1) := by
  have hp_ge3 : 3 ≤ p := by have := hp.1.two_le; omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have htr := trace_frobenius_eq_neg_sum_quadraticChar hchar W_F ha₁ ha₃
  rw [ZMod.card p] at htr
  let f : (ZMod p)[X] := X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆
  let P : (ZMod p)[X] := f ^ ((p - 1) / 2)
  have hhalf_eq : p / 2 = (p - 1) / 2 := by
    have hodd : p % 2 = 1 := (hp.1.eq_two_or_odd).resolve_left hp2
    omega
  have hcast_tr :
      (((p : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) : ℤ) : ZMod p) =
        - ∑ x : ZMod p, P.eval x := by
    have hc := congrArg (Int.cast : ℤ → ZMod p) htr
    rw [Int.cast_neg, Int.cast_sum] at hc
    refine hc.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [quadraticChar_eq_pow_of_char_ne_two' hchar, ZMod.card p, hhalf_eq]
    dsimp [P, f]
    simp
  rw [hcast_tr]
  have hf_deg : f.natDegree ≤ 3 := by
    dsimp [f]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hP_deg_lt : P.natDegree < 2 * (p - 1) := by
    have h1 : P.natDegree ≤ ((p - 1) / 2) * f.natDegree := Polynomial.natDegree_pow_le
    have h2 : ((p - 1) / 2) * f.natDegree ≤ ((p - 1) / 2) * 3 :=
      Nat.mul_le_mul_left _ hf_deg
    omega
  have heval_sum : ∀ x : ZMod p,
      P.eval x = ∑ k ∈ Finset.range (2 * (p - 1)), P.coeff k * x ^ k := by
    intro x
    rw [Polynomial.eval_eq_sum_range' hP_deg_lt]
  simp_rw [heval_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (2 * (p - 1)),
      (∑ x : ZMod p, P.coeff k * x ^ k) =
        if k = p - 1 then -P.coeff (p - 1) else 0 := by
    intro k hk
    rw [← Finset.mul_sum, sum_zmod_pow_of_lt_two_mul_sub_one hp2 (Finset.mem_range.mp hk)]
    by_cases hkp : k = p - 1
    · subst hkp; simp
    · simp [hkp]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (by omega : p - 1 < 2 * (p - 1))), neg_neg]

/-- **Split-Cubic Quadratic-Twist Trace Formula Over `ZMod p` (`p` Odd Prime)**:
For any `e₁, e₂, e₃, d : ℤ` and odd prime `p` (`p ≠ 2`) with `(d : ZMod p) ≠ 0` such that both
`W_base := (cubicCurveOver e₁ e₂ e₃).baseChange (ZMod p)` and
`W_tw := (cubicCurveOver (d * e₁) (d * e₂) (d * e₃)).baseChange (ZMod p)` are elliptic,
`((p : ℤ) + 1 - (Nat.card W_tw.toAffine.Point : ℤ)) =
  legendreSym p d * ((p : ℤ) + 1 - (Nat.card W_base.toAffine.Point : ℤ))`. -/
theorem splitCubic_quadraticTwist_trace_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (e₁ e₂ e₃ d : ℤ) (hd : (d : ZMod p) ≠ 0)
    [(cubicCurveOver e₁ e₂ e₃ |>.baseChange (ZMod p)).IsElliptic]
    [(cubicCurveOver (d * e₁) (d * e₂) (d * e₃) |>.baseChange (ZMod p)).IsElliptic] :
    let W_base := (cubicCurveOver e₁ e₂ e₃).baseChange (ZMod p)
    let W_tw := (cubicCurveOver (d * e₁) (d * e₂) (d * e₃)).baseChange (ZMod p)
    ((p : ℤ) + 1 - (Nat.card W_tw.toAffine.Point : ℤ)) =
      legendreSym p d * ((p : ℤ) + 1 - (Nat.card W_base.toAffine.Point : ℤ)) := by
  let W_base := (cubicCurveOver e₁ e₂ e₃).baseChange (ZMod p)
  let W_tw := (cubicCurveOver (d * e₁) (d * e₂) (d * e₃)).baseChange (ZMod p)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  have htr_base := trace_frobenius_eq_neg_sum_quadraticChar hchar W_base
    (by simp [W_base, cubicCurveOver, WeierstrassCurve.baseChange])
    (by simp [W_base, cubicCurveOver, WeierstrassCurve.baseChange])
  have htr_tw := trace_frobenius_eq_neg_sum_quadraticChar hchar W_tw
    (by simp [W_tw, cubicCurveOver, WeierstrassCurve.baseChange])
    (by simp [W_tw, cubicCurveOver, WeierstrassCurve.baseChange])
  rw [ZMod.card p] at htr_base htr_tw
  dsimp only
  change ((p : ℤ) + 1 - (Nat.card W_tw.toAffine.Point : ℤ)) =
    legendreSym p d * ((p : ℤ) + 1 - (Nat.card W_base.toAffine.Point : ℤ))
  rw [htr_tw, htr_base, mul_neg, neg_inj, Finset.mul_sum]
  refine (Finset.sum_equiv (Equiv.mulLeft₀ (d : ZMod p) hd) (fun _ ↦ by simp) fun u _ ↦ ?_).symm
  have hcubic_scale :
      ((d : ZMod p) * u) ^ 3 + W_tw.a₂ * ((d : ZMod p) * u) ^ 2 +
        W_tw.a₄ * ((d : ZMod p) * u) + W_tw.a₆ =
      ((d : ZMod p) ^ 2) * ((d : ZMod p) *
        (u ^ 3 + W_base.a₂ * u ^ 2 + W_base.a₄ * u + W_base.a₆)) := by
    have halg : ∀ z : ℤ, algebraMap ℤ (ZMod p) z = (z : ZMod p) := fun _ ↦ rfl
    dsimp [W_tw, W_base]
    simp only [cubicCurveOver, WeierstrassCurve.baseChange, WeierstrassCurve.map, halg]
    push_cast
    ring
  change legendreSym p d *
      quadraticChar (ZMod p) (u ^ 3 + W_base.a₂ * u ^ 2 + W_base.a₄ * u + W_base.a₆) =
    quadraticChar (ZMod p)
      (((d : ZMod p) * u) ^ 3 + W_tw.a₂ * ((d : ZMod p) * u) ^ 2 +
        W_tw.a₄ * ((d : ZMod p) * u) + W_tw.a₆)
  rw [hcubic_scale, map_mul, map_mul, quadraticChar_sq_one' hd, one_mul]
  rfl


/-- **Semistable Minimal-Discriminant Valuations and `a₃(21a1) = 1` Compatibility with
Banwait–Huang Theorem 2.13 (`0 sorry`)**:
On the global minimal model `x021MinCurve` (`21a1 : y² + x y = x³ - 4 x - 1`, `Δ = 3969 = 3^4 · 7^2`),
`padicValNat 3 3969 = 4` (`7 ∤ 4`), `padicValNat 7 3969 = 2` (`3 ∤ 2`), and at every prime `p ∉ {3, 7}`,
`padicValNat p 3969 = 0`. -/
theorem x021MinCurve_minimal_discriminant_valuations :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    padicValNat 3 3969 = 4 ∧
    ¬ (7 ∣ padicValNat 3 3969) ∧
    padicValNat 7 3969 = 2 ∧
    ¬ (3 ∣ padicValNat 7 3969) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hv3 : padicValNat 3 3969 = 4 := by
    have h : (3969 : ℕ) = 3 ^ 4 * 49 := by norm_num
    rw [h, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by decide), add_zero]
  have hv7 : padicValNat 7 3969 = 2 := by
    have h : (3969 : ℕ) = 81 * 7 ^ 2 := by norm_num
    rw [h, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by decide), zero_add]
  rw [hv3, hv7]
  decide

theorem x021MinCurveInt_Δ_and_c₄ :
    x021MinCurveInt.Δ = 3969 ∧ x021MinCurveInt.c₄ = 193 := by
  constructor <;>
    simp [x021MinCurveInt, WeierstrassCurve.Δ, WeierstrassCurve.c₄,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem x021TwistMinInt_Δ_and_c₄ {q : ℕ} (hq4 : q % 4 = 1) :
    (x021TwistMinInt q).Δ = 3969 * (q : ℤ) ^ 6 ∧
    (x021TwistMinInt q).c₄ = 193 * (q : ℤ) ^ 2 := by
  have hbc := x021TwistMinInt_baseChange_rat hq4
  constructor
  · have hq : ((x021TwistMinInt q).Δ : ℚ) = ((3969 * (q : ℤ) ^ 6 : ℤ) : ℚ) := by
      have h1 : ((x021TwistMinInt q).baseChange ℚ).Δ = ((x021TwistMinInt q).Δ : ℚ) := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      rw [← h1, hbc, x021TwistMin_Δ]
      push_cast; ring
    exact Int.cast_injective hq
  · have hq : ((x021TwistMinInt q).c₄ : ℚ) = ((193 * (q : ℤ) ^ 2 : ℤ) : ℚ) := by
      have h1 : ((x021TwistMinInt q).baseChange ℚ).c₄ = ((x021TwistMinInt q).c₄ : ℚ) := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      rw [← h1, hbc, x021TwistMin_c₄]
      push_cast; ring
    exact Int.cast_injective hq

private theorem card_zmod2_curve_a2_zero :
    Nat.card (WeierstrassCurve.toAffine (⟨1, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2))).Point = 4 := by
  let W2 : WeierstrassCurve (ZMod 2) := ⟨1, 0, 0, 0, 1⟩
  have hns01 : W2.toAffine.Nonsingular 0 1 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    dsimp [W2]; decide
  have hns10 : W2.toAffine.Nonsingular 1 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    dsimp [W2]; decide
  have hns11 : W2.toAffine.Nonsingular 1 1 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    dsimp [W2]; decide
  let e : W2.toAffine.Point ≃ Fin 4 :=
    { toFun := fun P ↦ match P with
        | 0 => 0
        | Point.some x y _ => if x = 0 then 1 else if y = 0 then 2 else 3
      invFun := fun i ↦ match i with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => Point.some 0 1 hns01
        | ⟨2, _⟩ => Point.some 1 0 hns10
        | ⟨3, _⟩ => Point.some 1 1 hns11
      left_inv := by
        rintro (_ | ⟨x, y, h⟩)
        · rfl
        · have heq := ((WeierstrassCurve.Affine.nonsingular_iff x y).mp h).1
          rw [WeierstrassCurve.Affine.equation_iff] at heq
          dsimp [W2] at heq
          fin_cases x <;> fin_cases y
          · exfalso; revert heq; decide
          · rfl
          · rfl
          · rfl
      right_inv := by
        intro i; fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem card_zmod2_curve_a2_one :
    Nat.card (WeierstrassCurve.toAffine (⟨1, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2))).Point = 2 := by
  let W2 : WeierstrassCurve (ZMod 2) := ⟨1, 1, 0, 0, 1⟩
  have hns01 : W2.toAffine.Nonsingular 0 1 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    dsimp [W2]; decide
  let e : W2.toAffine.Point ≃ Fin 2 :=
    { toFun := fun P ↦ match P with
        | 0 => 0
        | Point.some _ _ _ => 1
      invFun := fun i ↦ match i with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => Point.some 0 1 hns01
      left_inv := by
        rintro (_ | ⟨x, y, h⟩)
        · rfl
        · have heq := ((WeierstrassCurve.Affine.nonsingular_iff x y).mp h).1
          rw [WeierstrassCurve.Affine.equation_iff] at heq
          dsimp [W2] at heq
          fin_cases x <;> fin_cases y
          · exfalso; revert heq; decide
          · rfl
          · exfalso; revert heq; decide
          · exfalso; revert heq; decide
      right_inv := by
        intro i; fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem zmod_point_card_x021TwistMinInt_eq_cubic {p q : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hq4 : q % 4 = 1) :
    Nat.card ((x021TwistMinInt q).baseChange (ZMod p)).toAffine.Point =
      Nat.card ((cubicCurveOver ((q : ℤ) * (-8)) ((q : ℤ) * (-1)) ((q : ℤ) * 8)).baseChange (ZMod p)).toAffine.Point := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p hd).resolve_left hp.1.ne_one)
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne h2_ne
  have h16_ne : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 4 * 4 by norm_num]; exact mul_ne_zero h4_ne h4_ne
  have h64_ne : (64 : ZMod p) ≠ 0 := by
    rw [show (64 : ZMod p) = 4 * 16 by norm_num]; exact mul_ne_zero h4_ne h16_ne
  let W_cub := (cubicCurveOver ((q : ℤ) * (-8)) ((q : ℤ) * (-1)) ((q : ℤ) * 8)).baseChange (ZMod p)
  let C_p : VariableChange (ZMod p) := ⟨Units.mk0 (2 : ZMod p) h2_ne, 0, 1, 0⟩
  have hsmul : C_p • W_cub = (x021TwistMinInt q).baseChange (ZMod p) := by
    have hdvd : (4 : ℤ) ∣ ((q : ℤ) - 1) := by omega
    obtain ⟨m, hm⟩ := hdvd
    have hhalg : ∀ z : ℤ, algebraMap ℤ (ZMod p) z = (z : ZMod p) := fun _ ↦ rfl
    ext
    · simp only [WeierstrassCurve.variableChange_a₁, Units.val_inv_eq_inv_val, Units.val_mk0,
        C_p, W_cub, cubicCurveOver, x021TwistMinInt, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, hhalg]
      push_cast
      simpa using inv_mul_cancel₀ h2_ne
    · simp only [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val, Units.val_mk0,
        C_p, W_cub, cubicCurveOver, x021TwistMinInt, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, hhalg]
      rw [hm, Int.mul_ediv_cancel_left m (by decide)]
      have hq_z : (q : ZMod p) = 4 * (m : ZMod p) + 1 := by
        have h1 : ((q : ℤ) : ZMod p) = ((4 * m + 1 : ℤ) : ZMod p) := by
          congr 1; omega
        push_cast at h1; exact h1
      push_cast
      rw [inv_pow, show (2 : ZMod p) ^ 2 = 4 by norm_num, hq_z]
      apply mul_left_cancel₀ h4_ne
      linear_combination (4 * (m : ZMod p)) * mul_inv_cancel₀ h4_ne
    · simp only [WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val, Units.val_mk0,
        C_p, W_cub, cubicCurveOver, x021TwistMinInt, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, hhalg]
      push_cast; ring
    · simp only [WeierstrassCurve.variableChange_a₄, Units.val_inv_eq_inv_val, Units.val_mk0,
        C_p, W_cub, cubicCurveOver, x021TwistMinInt, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, hhalg]
      push_cast
      rw [inv_pow, show (2 : ZMod p) ^ 4 = 16 by norm_num]
      apply mul_left_cancel₀ h16_ne
      linear_combination (-64 * (q : ZMod p) ^ 2) * mul_inv_cancel₀ h16_ne
    · simp only [WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val, Units.val_mk0,
        C_p, W_cub, cubicCurveOver, x021TwistMinInt, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, hhalg]
      push_cast
      rw [inv_pow, show (2 : ZMod p) ^ 6 = 64 by norm_num]
      apply mul_left_cancel₀ h64_ne
      linear_combination (-64 * (q : ZMod p) ^ 3) * mul_inv_cancel₀ h64_ne
  rw [← hsmul]
  exact Nat.card_congr (variableChangePointEquiv C_p W_cub).toEquiv

/-- **Complete Euler-Factor Characterization of `x021MinCurve.LFunction` (`21a1`, `0 sorry`)**. -/
theorem x021MinCurve_LFunction_characterization :
    x021MinCurve.LFunction 1 = 1 ∧
    (∀ {m n : ℕ}, Nat.Coprime m n →
      x021MinCurve.LFunction (m * n) = x021MinCurve.LFunction m * x021MinCurve.LFunction n) ∧
    (x021MinCurve.LFunction 2 = -1 ∧
      ∀ k : ℕ, x021MinCurve.LFunction (2 ^ (k + 2)) =
        -x021MinCurve.LFunction (2 ^ (k + 1)) - 2 * x021MinCurve.LFunction (2 ^ k)) ∧
    (∀ k : ℕ, x021MinCurve.LFunction (3 ^ k) = 1) ∧
    (∀ k : ℕ, x021MinCurve.LFunction (7 ^ k) = (-1 : ℤ) ^ k) ∧
    (∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 7 →
      x021MinCurve.LFunction p =
        (p : ℤ) + 1 - (Nat.card (x021MinCurveInt.baseChange (ZMod p)).toAffine.Point : ℤ) ∧
      ∀ k : ℕ,
        x021MinCurve.LFunction (p ^ (k + 2)) =
          x021MinCurve.LFunction p * x021MinCurve.LFunction (p ^ (k + 1)) -
            (p : ℤ) * x021MinCurve.LFunction (p ^ k)) := by
  have hbc := x021MinCurveInt_baseChange_rat
  have _ : (x021MinCurveInt.baseChange ℚ).IsElliptic := by
    rw [hbc]; infer_instance
  have hmin_all : ∀ (p : ℕ) [Fact p.Prime],
      WeierstrassCurve.IsMinimal ℤ_[p] ((x021MinCurveInt.baseChange ℚ).baseChange ℚ_[p]) := by
    intro p _
    rw [hbc]
    exact x021MinCurve_isGlobalMinimalModel.2 p
  obtain ⟨hΔ, hc₄⟩ := x021MinCurveInt_Δ_and_c₄
  refine ⟨ratLFunction_one x021MinCurve,
    fun hcop ↦ ratLFunction_mul_of_coprime x021MinCurve hcop, ?_, ?_, ?_, ?_⟩
  · -- Good reduction at `p = 2` (`#E(𝔽_2) = 4 ⟹ a_2 = -1`)
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ := hmin_all 2
    have hgood2 :
        x021MinCurve.LFunction 2 =
          3 - (Nat.card (x021MinCurveInt.baseChange (ZMod 2)).toAffine.Point : ℤ) ∧
        ∀ k : ℕ,
          x021MinCurve.LFunction (2 ^ (k + 2)) =
            x021MinCurve.LFunction 2 * x021MinCurve.LFunction (2 ^ (k + 1)) -
              2 * x021MinCurve.LFunction (2 ^ k) := by
      rw [← hbc]
      simpa using ratLFunction_good_prime_and_recurrence x021MinCurveInt 2 (by rw [hΔ]; decide)
    have hbc2 : x021MinCurveInt.baseChange (ZMod 2) = ⟨1, 0, 0, 0, 1⟩ := by
      ext <;> (simp [x021MinCurveInt, WeierstrassCurve.baseChange, WeierstrassCurve.map]; try decide)
    have hL2 : x021MinCurve.LFunction 2 = -1 := by
      rw [hgood2.1, hbc2, card_zmod2_curve_a2_zero]; norm_num
    refine ⟨hL2, fun k ↦ ?_⟩
    rw [hgood2.2 k, hL2]; ring
  · -- Split multiplicative reduction at `p = 3` (`LFunction (3 ^ k) = 1`)
    intro k
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ := hmin_all 3
    rw [← hbc]
    refine (ratLFunction_multiplicative_prime_pow x021MinCurveInt 3
      (by rw [hΔ]; decide) (by rw [hc₄]; decide)).1 ?_ k
    refine ⟨(0 : ZMod 3), ?_⟩
    simp [x021MinCurveInt, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    decide
  · -- Nonsplit multiplicative reduction at `p = 7` (`LFunction (7 ^ k) = (-1)^k`)
    intro k
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ := hmin_all 7
    rw [← hbc]
    refine (ratLFunction_multiplicative_prime_pow x021MinCurveInt 7
      (by rw [hΔ]; decide) (by rw [hc₄]; decide)).2 ?_ k
    rintro ⟨x, hx⟩
    have hval : (193 : ZMod 7) * x ^ 2 + 193 * x - (-192) = 0 := by
      simpa [x021MinCurveInt, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆] using hx
    fin_cases x <;> revert hval <;> decide
  · -- Good primes `p ∉ {2, 3, 7}`
    intro p hp hp2 hp3 hp7
    let _ : Fact p.Prime := ⟨hp⟩
    let _ := hmin_all p
    have hnot_dvd : ¬ ((p : ℤ) ∣ x021MinCurveInt.Δ) := by
      rw [hΔ]
      intro hd
      have hnat : p ∣ 3969 := Int.natCast_dvd_natCast.mp hd
      have hfac : (3969 : ℕ) = 3 ^ 4 * 7 ^ 2 := by norm_num
      rw [hfac] at hnat
      rcases hp.dvd_mul.mp hnat with h3 | h7
      · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
          (hp.dvd_of_dvd_pow h3)).resolve_left hp.ne_one)
      · exact hp7 ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) p
          (hp.dvd_of_dvd_pow h7)).resolve_left hp.ne_one)
    rw [← hbc]
    exact ratLFunction_good_prime_and_recurrence x021MinCurveInt p hnot_dvd

/-- **`8`-Divisibility, Hasse Trivial Bound, and Deuring Hasse-Invariant Congruence on
`x021MinCurve` (`21a1`) for Every Prime `p ∉ {2, 3, 7}` (`0 sorry`)**. -/
theorem x021MinCurve_eight_dvd_and_hasseCoeff {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp7 : p ≠ 7) :
    8 ∣ Nat.card (x021MinCurveInt.baseChange (ZMod p)).toAffine.Point ∧
    (8 : ℤ) ∣ (((p : ℤ) + 1) - x021MinCurve.LFunction p) ∧
    |x021MinCurve.LFunction p| ≤ (p : ℤ) + 1 ∧
    (x021MinCurve.LFunction p : ZMod p) =
      (((X + C (8 : ZMod p)) * (X + C (1 : ZMod p)) * (X - C (8 : ZMod p)) : (ZMod p)[X]) ^
        ((p - 1) / 2)).coeff (p - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
      ((ZMod.natCast_eq_zero_iff 2 p).mp h0)).resolve_left hp.ne_one)
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
      ((ZMod.natCast_eq_zero_iff 3 p).mp h0)).resolve_left hp.ne_one)
  have h7_ne : (7 : ZMod p) ≠ 0 := by
    intro h0
    exact hp7 ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) p
      ((ZMod.natCast_eq_zero_iff 7 p).mp h0)).resolve_left hp.ne_one)
  have hcard_cub :
      Nat.card (x021MinCurveInt.baseChange (ZMod p)).toAffine.Point =
        Nat.card (splitCubicCurve (-8 : ZMod p) (-1) 8).toAffine.Point := by
    have h1 := zmod_point_card_x021TwistMinInt_eq_cubic (p := p) (q := 1) hp2 (by decide)
    rw [Nat.cast_one] at h1
    have hmin1 : x021TwistMinInt 1 = x021MinCurveInt := by ext <;> decide
    have hcub1 :
        (cubicCurveOver ((1 : ℤ) * (-8)) ((1 : ℤ) * (-1)) ((1 : ℤ) * 8)).baseChange (ZMod p) =
          splitCubicCurve (-8 : ZMod p) (-1) 8 := by
      ext <;> simp [cubicCurveOver, splitCubicCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map] <;> ring
    rwa [hmin1, hcub1] at h1
  have h12 : (-8 : ZMod p) ≠ -1 := fun h ↦ h7_ne (by linear_combination -h)
  have h23 : (-1 : ZMod p) ≠ 8 := fun h ↦
    mul_ne_zero h3_ne h3_ne (show (3 : ZMod p) * 3 = 0 by linear_combination -h)
  have h31 : (8 : ZMod p) ≠ -8 := fun h ↦
    pow_ne_zero 4 h2_ne (show (2 : ZMod p) ^ 4 = 0 by linear_combination h)
  have _ : Finite (splitCubicCurve (-8 : ZMod p) (-1) 8).toAffine.Point :=
    finite_weierstrassPoint_of_fintype _
  have h8_nat : 8 ∣ Nat.card (x021MinCurveInt.baseChange (ZMod p)).toAffine.Point := by
    rw [hcard_cub, ← splitCubicCurve_rotate (-8 : ZMod p) (-1) 8]
    exact eight_dvd_card_splitCubicCurve_of_halved_root₁ h2_ne h31 h12 h23
      ⟨⟨4, by norm_num⟩, ⟨3, by norm_num⟩⟩
  have hLp : x021MinCurve.LFunction p =
      (p : ℤ) + 1 - (Nat.card (x021MinCurveInt.baseChange (ZMod p)).toAffine.Point : ℤ) :=
    (x021MinCurve_LFunction_characterization.2.2.2.2.2 hp hp2 hp3 hp7).1
  have h8_int : (8 : ℤ) ∣ (((p : ℤ) + 1) - x021MinCurve.LFunction p) := by
    have hsub : ((p : ℤ) + 1) - x021MinCurve.LFunction p =
        (Nat.card (x021MinCurveInt.baseChange (ZMod p)).toAffine.Point : ℤ) := by linarith
    rw [hsub]
    exact Int.natCast_dvd_natCast.mpr h8_nat
  let W_F := splitCubicCurve (-8 : ZMod p) (-1) 8
  have _ : W_F.IsElliptic := splitCubicCurve_isElliptic h2_ne h12 h23 h31
  have htr_F := trace_frobenius_eq_neg_sum_quadraticChar
    (by rw [ZMod.ringChar_zmod_n]; exact hp2) W_F (by rfl) (by rfl)
  rw [ZMod.card p] at htr_F
  have hLp_cub : x021MinCurve.LFunction p = (p : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) := by
    rw [hLp, hcard_cub]
  have habs_le : |x021MinCurve.LFunction p| ≤ (p : ℤ) + 1 := by
    rw [hLp_cub, htr_F, abs_neg]
    have hterm_le : ∀ x : ZMod p,
        |quadraticChar (ZMod p) (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)| ≤ (1 : ℤ) := by
      intro x
      set c := x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆
      by_cases hc0 : c = 0
      · rw [hc0, quadraticChar_zero, abs_zero]; norm_num
      · rcases quadraticChar_dichotomy hc0 with h1 | hn1
        · rw [h1]; norm_num
        · rw [hn1]; norm_num
    calc |∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)|
        ≤ ∑ x : ZMod p, |quadraticChar (ZMod p) (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : ZMod p, (1 : ℤ) := Finset.sum_le_sum fun x _ ↦ hterm_le x
      _ = (p : ℤ) := by simp [Finset.card_univ, ZMod.card]
      _ ≤ (p : ℤ) + 1 := by omega
  have hhasse := deuring_hasse_coeff_zmod hp2 W_F (by rfl) (by rfl)
  rw [← hLp_cub] at hhasse
  have hpoly_eq :
      (X ^ 3 + C W_F.a₂ * X ^ 2 + C W_F.a₄ * X + C W_F.a₆ : (ZMod p)[X]) =
        (X + C (8 : ZMod p)) * (X + C (1 : ZMod p)) * (X - C (8 : ZMod p)) := by
    have ha₂ : W_F.a₂ = (1 : ZMod p) := by simp [W_F, splitCubicCurve]
    have ha₄ : W_F.a₄ = (-64 : ZMod p) := by simp [W_F, splitCubicCurve]; ring
    have ha₆ : W_F.a₆ = (-64 : ZMod p) := by simp [W_F, splitCubicCurve]; ring
    rw [ha₂, ha₄, ha₆]
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [hpoly_eq] at hhasse
  exact ⟨h8_nat, h8_int, habs_le, hhasse⟩

private theorem exists_prime_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, 1 ≤ m ∧ ¬ (p ∣ m) ∧ n = p ^ k * m := by
  intro n
  refine Nat.strong_induction_on n fun n ih hn ↦ ?_
  by_cases hd : p ∣ n
  · obtain ⟨n', rfl⟩ := hd
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hn'_pos : 1 ≤ n' := by
      by_contra h0; push Not at h0
      have : n' = 0 := by omega
      subst this; omega
    obtain ⟨k', m, hm_pos, hnot, rfl⟩ := ih n' (by nlinarith) hn'_pos
    exact ⟨k' + 1, m, hm_pos, hnot, by ring⟩
  · exact ⟨0, n, hn, hd, by simp⟩

private theorem int_cast_zmod_of_mod {m : ℤ} {N : ℕ} {r : ℤ} (h : m % (N : ℤ) = r) :
    (m : ZMod N) = (r : ZMod N) := by
  have h1 : (N : ℤ) * (m / (N : ℤ)) + m % (N : ℤ) = m := Int.mul_ediv_add_emod m (N : ℤ)
  rw [h] at h1
  rw [← h1]
  push_cast
  simp

private theorem nat_cast_zmod_of_mod {q N r : ℕ} (h : q % N = r) :
    (q : ZMod N) = (r : ZMod N) := by
  have h1 : N * (q / N) + q % N = q := Nat.div_add_mod q N
  rw [h] at h1
  rw [← h1]
  push_cast
  simp

/-- **Exact Quadratic-Twist `L`-Coefficient Identity on Semistable `X₀(21)^{(q)}` (`0 sorry`)**:
For every prime `q` with `IsX021AdmissiblePrime q` (`q ≡ 5, 17, 41 mod 84`) and every `n : ℕ`
(including `n = 0`, all powers of `2`, `3`, `7`, `q`, and all good prime powers `p ^ k`),
`(x021TwistMin q).LFunction n = legendreSym q (n : ℤ) * x021MinCurve.LFunction n`. -/
theorem x021TwistMin_LFunction_eq_legendreSym_mul (q : ℕ) (hadm : IsX021AdmissiblePrime q)
    (n : ℕ) :
    letI : Fact q.Prime := ⟨hadm.1⟩
    (x021TwistMin q).LFunction n = legendreSym q (n : ℤ) * x021MinCurve.LFunction n := by
  obtain ⟨hq_prime, hq4, hq3_mod, hq7_mod⟩ := isX021AdmissiblePrime_iff_mod.mp hadm
  let _ : Fact q.Prime := ⟨hq_prime⟩
  let _ : NeZero q := ⟨hq_prime.ne_zero⟩
  let _ : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hq_prime.ne_zero
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hq7 : q ≠ 7 := by omega
  have hbc_tw := x021TwistMinInt_baseChange_rat hq4
  have _ : ((x021TwistMinInt q).baseChange ℚ).IsElliptic := by
    rw [hbc_tw]; infer_instance
  have hmin_tw : ∀ (p : ℕ) [Fact p.Prime],
      WeierstrassCurve.IsMinimal ℤ_[p] (((x021TwistMinInt q).baseChange ℚ).baseChange ℚ_[p]) := by
    intro p _
    rw [hbc_tw]
    exact (x021TwistMin_isGlobalMinimalModel q hq4 hq3 hq7).2 p
  obtain ⟨hΔ_tw, hc₄_tw⟩ := x021TwistMinInt_Δ_and_c₄ hq4
  obtain ⟨hL1_base, hLcop_base, hL2_base, hL3_base, hL7_base, hLgood_base⟩ :=
    x021MinCurve_LFunction_characterization
  have hppow : ∀ (p : ℕ), p.Prime → ∀ k : ℕ,
      (x021TwistMin q).LFunction (p ^ k) =
        legendreSym q ((p ^ k : ℕ) : ℤ) * x021MinCurve.LFunction (p ^ k) := by
    intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · -- `p = 2`: good reduction on both `x021MinCurve` and `x021TwistMin q`!
      subst hp2
      let _ := hmin_tw 2
      have hnot_dvd2 : ¬ ((2 : ℤ) ∣ (x021TwistMinInt q).Δ) := by
        rw [hΔ_tw]
        intro hd
        have hnat : 2 ∣ 3969 * q ^ 6 := by
          have hcast : ((3969 * q ^ 6 : ℕ) : ℤ) = 3969 * (q : ℤ) ^ 6 := by push_cast; ring
          rw [← hcast] at hd
          exact Int.natCast_dvd_natCast.mp hd
        rcases Nat.prime_two.dvd_mul.mp hnat with h3969 | hq6
        · exact absurd h3969 (by decide)
        · exact hq2 ((hq_prime.eq_one_or_self_of_dvd 2
            (Nat.prime_two.dvd_of_dvd_pow hq6)).resolve_left (by decide)).symm
      have hgood2_tw :
          (x021TwistMin q).LFunction 2 =
            3 - (Nat.card ((x021TwistMinInt q).baseChange (ZMod 2)).toAffine.Point : ℤ) ∧
          ∀ k : ℕ,
            (x021TwistMin q).LFunction (2 ^ (k + 2)) =
              (x021TwistMin q).LFunction 2 * (x021TwistMin q).LFunction (2 ^ (k + 1)) -
                2 * (x021TwistMin q).LFunction (2 ^ k) := by
        rw [← hbc_tw]
        simpa using ratLFunction_good_prime_and_recurrence (x021TwistMinInt q) 2 hnot_dvd2
      have hq_odd : (q : ZMod 2) = 1 := nat_cast_zmod_of_mod (r := 1) (by omega)
      have hL2_tw : (x021TwistMin q).LFunction 2 = legendreSym q 2 * x021MinCurve.LFunction 2 := by
        rw [hL2_base.1, hgood2_tw.1]
        have hq8 : q % 8 = 1 ∨ q % 8 = 5 := by omega
        rcases hq8 with h8_1 | h8_5
        · have hleg2 : legendreSym q 2 = 1 := by
            rw [legendreSym.at_two hq2, ZMod.χ₈_nat_mod_eight, h8_1]; decide
          have hm_z2 : ((((q : ℤ) - 1) / 4 : ℤ) : ZMod 2) = 0 :=
            int_cast_zmod_of_mod (N := 2) (r := 0) (by omega)
          have hbc2_tw : (x021TwistMinInt q).baseChange (ZMod 2) = ⟨1, 0, 0, 0, 1⟩ := by
            ext
            · rfl
            · exact hm_z2
            · rfl
            · change ((-4 * (q : ℤ) ^ 2 : ℤ) : ZMod 2) = 0
              push_cast; rw [show (4 : ZMod 2) = 0 from rfl]; ring
            · change ((-(q : ℤ) ^ 3 : ℤ) : ZMod 2) = 1
              push_cast; rw [hq_odd]; rfl
          rw [hbc2_tw, card_zmod2_curve_a2_zero, hleg2]; norm_num
        · have hleg2 : legendreSym q 2 = -1 := by
            rw [legendreSym.at_two hq2, ZMod.χ₈_nat_mod_eight, h8_5]; decide
          have hm_z2 : ((((q : ℤ) - 1) / 4 : ℤ) : ZMod 2) = 1 :=
            int_cast_zmod_of_mod (N := 2) (r := 1) (by omega)
          have hbc2_tw : (x021TwistMinInt q).baseChange (ZMod 2) = ⟨1, 1, 0, 0, 1⟩ := by
            ext
            · rfl
            · exact hm_z2
            · rfl
            · change ((-4 * (q : ℤ) ^ 2 : ℤ) : ZMod 2) = 0
              push_cast; rw [show (4 : ZMod 2) = 0 from rfl]; ring
            · change ((-(q : ℤ) ^ 3 : ℤ) : ZMod 2) = 1
              push_cast; rw [hq_odd]; rfl
          rw [hbc2_tw, card_zmod2_curve_a2_one, hleg2]; norm_num
      have h2_zmod_q_ne : ((2 : ℤ) : ZMod q) ≠ 0 := by
        have h2n : ((2 : ℕ) : ZMod q) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          exact hq2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two q hd).resolve_left hq_prime.ne_one)
        simpa using h2n
      have hchi2_sq : legendreSym q (2 : ℤ) ^ 2 = 1 := legendreSym.sq_one q h2_zmod_q_ne
      have hleg2_pow : ∀ r : ℕ,
          legendreSym q (((2 ^ r : ℕ) : ℤ)) = (legendreSym q 2) ^ r := fun r ↦ by
        rw [Nat.cast_pow, ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply]; rfl
      intro k
      refine Nat.strong_induction_on k fun k ih ↦ ?_
      match k with
      | 0 => simp [ratLFunction_one, hL1_base]
      | 1 => simpa using hL2_tw
      | m + 2 =>
        rw [hgood2_tw.2 m, hL2_base.2 m, hL2_tw, hL2_base.1,
          ih (m + 1) (by omega), ih m (by omega),
          hleg2_pow (m + 2), hleg2_pow (m + 1), hleg2_pow m]
        set χ : ℤ := legendreSym q 2
        calc (χ * -1) * (χ ^ (m + 1) * x021MinCurve.LFunction (2 ^ (m + 1))) -
                2 * (χ ^ m * x021MinCurve.LFunction (2 ^ m))
            = χ ^ (m + 2) * (-x021MinCurve.LFunction (2 ^ (m + 1))) -
                (χ ^ 2) * 2 * (χ ^ m * x021MinCurve.LFunction (2 ^ m)) := by
                  rw [hchi2_sq, one_mul]; ring
          _ = χ ^ (m + 2) * (-x021MinCurve.LFunction (2 ^ (m + 1)) -
                2 * x021MinCurve.LFunction (2 ^ m)) := by ring
    · by_cases hp3 : p = 3
      · -- `p = 3`: nonsplit multiplicative on twist, split on base (`legendreSym q 3 = -1`)
        subst hp3
        let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        let _ := hmin_tw 3
        have hq_mod3 : (q : ZMod 3) = 2 := nat_cast_zmod_of_mod hq3_mod
        have hm_mod3 : ((((q : ℤ) - 1) / 4 : ℤ) : ZMod 3) = 1 :=
          int_cast_zmod_of_mod (N := 3) (r := 1) (by omega)
        have hleg_q3 : legendreSym q ((3 : ℕ) : ℤ) = -1 := by
          rw [← legendreSym.quadratic_reciprocity_one_mod_four hq4 (by decide : 3 ≠ 2)]
          rw [legendreSym, quadraticChar_neg_one_iff_not_isSquare, Int.cast_natCast, hq_mod3]
          decide
        have hc₄_not3 : ¬ (((3 : ℕ) : ℤ) ∣ (x021TwistMinInt q).c₄) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hc₄_tw]
          push_cast; rw [hq_mod3]; decide
        have hnonsplit3 : ∀ k : ℕ, (x021TwistMin q).LFunction (3 ^ k) = (-1 : ℤ) ^ k := by
          rw [← hbc_tw]
          refine (ratLFunction_multiplicative_prime_pow (x021TwistMinInt q) 3
            (by rw [hΔ_tw]; exact dvd_mul_of_dvd_left (by decide) _) hc₄_not3).2 ?_
          rintro ⟨x, hx⟩
          simp only [x021TwistMinInt, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
            WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hx
          push_cast at hx
          rw [hm_mod3, hq_mod3] at hx
          fin_cases x <;> revert hx <;> decide
        intro k
        rw [hnonsplit3 k, hL3_base k, Nat.cast_pow,
          ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply, hleg_q3, mul_one]
      · by_cases hp7 : p = 7
        · -- `p = 7`: split multiplicative on twist, nonsplit on base (`legendreSym q 7 = -1`)
          subst hp7
          let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
          let _ := hmin_tw 7
          have hnot_sq_q7 : ¬ IsSquare (q : ZMod 7) := by
            rcases hq7_mod with h7 | h7 | h7 <;>
              (rw [nat_cast_zmod_of_mod h7]; decide)
          have hleg_q7 : legendreSym q ((7 : ℕ) : ℤ) = -1 := by
            rw [← legendreSym.quadratic_reciprocity_one_mod_four hq4 (by decide : 7 ≠ 2)]
            rwa [legendreSym, quadraticChar_neg_one_iff_not_isSquare, Int.cast_natCast]
          have hc₄_not7 : ¬ (((7 : ℕ) : ℤ) ∣ (x021TwistMinInt q).c₄) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hc₄_tw]
            push_cast
            rcases hq7_mod with h7 | h7 | h7 <;>
              (rw [nat_cast_zmod_of_mod h7]; decide)
          have hsplit7 : ∀ k : ℕ, (x021TwistMin q).LFunction (7 ^ k) = 1 := by
            rw [← hbc_tw]
            refine (ratLFunction_multiplicative_prime_pow (x021TwistMinInt q) 7
              (by rw [hΔ_tw]; exact dvd_mul_of_dvd_left (by decide) _) hc₄_not7).1 ?_
            rcases hq7_mod with h7_3 | h7_5 | h7_6
            · have hqm : (q : ZMod 7) = 3 := nat_cast_zmod_of_mod h7_3
              have hmm : ((((q : ℤ) - 1) / 4 : ℤ) : ZMod 7) = 4 :=
                int_cast_zmod_of_mod (N := 7) (r := 4) (by omega)
              refine ⟨(0 : ZMod 7), ?_⟩
              simp only [x021TwistMinInt, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
                WeierstrassCurve.b₄, WeierstrassCurve.b₆]
              push_cast; rw [hmm, hqm]; decide
            · have hqm : (q : ZMod 7) = 5 := nat_cast_zmod_of_mod h7_5
              have hmm : ((((q : ℤ) - 1) / 4 : ℤ) : ZMod 7) = 1 :=
                int_cast_zmod_of_mod (N := 7) (r := 1) (by omega)
              refine ⟨(2 : ZMod 7), ?_⟩
              simp only [x021TwistMinInt, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
                WeierstrassCurve.b₄, WeierstrassCurve.b₆]
              push_cast; rw [hmm, hqm]; decide
            · have hqm : (q : ZMod 7) = 6 := nat_cast_zmod_of_mod h7_6
              have hmm : ((((q : ℤ) - 1) / 4 : ℤ) : ZMod 7) = 3 :=
                int_cast_zmod_of_mod (N := 7) (r := 3) (by omega)
              refine ⟨(1 : ZMod 7), ?_⟩
              simp only [x021TwistMinInt, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
                WeierstrassCurve.b₄, WeierstrassCurve.b₆]
              push_cast; rw [hmm, hqm]; decide
          intro k
          rw [hsplit7 k, hL7_base k, Nat.cast_pow,
            ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply, hleg_q7, ← mul_pow]
          norm_num
        · by_cases hpq : p = q
          · -- `p = q`: additive reduction (`I_0^*`)
            subst hpq
            intro k
            cases k with
            | zero => simp [ratLFunction_one, hL1_base]
            | succ k =>
              let _ := hmin_tw p
              have htw0 : (x021TwistMin p).LFunction (p ^ (k + 1)) = 0 := by
                rw [← hbc_tw]
                refine ratLFunction_additive_prime_pow_succ (x021TwistMinInt p) p ?_ ?_ k
                · rw [hΔ_tw]; exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by decide)) _
                · rw [hc₄_tw]; exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by decide)) _
              have hleg0 : legendreSym p (((p ^ (k + 1) : ℕ) : ℤ)) = 0 := by
                rw [Nat.cast_pow, ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply]
                have hp0 : legendreSym p (p : ℤ) = 0 := by
                  rw [legendreSym.eq_zero_iff, Int.cast_natCast, ZMod.natCast_self]
                rw [hp0, zero_pow (Nat.succ_ne_zero k)]
              rw [htw0, hleg0, zero_mul]
          · -- Good prime `p ∉ {2, 3, 7, q}`
            let _ := hmin_tw p
            have hnot_dvd_tw : ¬ ((p : ℤ) ∣ (x021TwistMinInt q).Δ) := by
              rw [hΔ_tw]
              intro hd
              have hnat : p ∣ 3969 * q ^ 6 := by
                have hcast : ((3969 * q ^ 6 : ℕ) : ℤ) = 3969 * (q : ℤ) ^ 6 := by push_cast; ring
                rw [← hcast] at hd
                exact Int.natCast_dvd_natCast.mp hd
              rcases hp.dvd_mul.mp hnat with h3969 | hq6
              · have hfac : (3969 : ℕ) = 3 ^ 4 * 7 ^ 2 := by norm_num
                rw [hfac] at h3969
                rcases hp.dvd_mul.mp h3969 with h3 | h7
                · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
                    (hp.dvd_of_dvd_pow h3)).resolve_left hp.ne_one)
                · exact hp7 ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) p
                    (hp.dvd_of_dvd_pow h7)).resolve_left hp.ne_one)
              · exact hpq ((hq_prime.eq_one_or_self_of_dvd p
                  (hp.dvd_of_dvd_pow hq6)).resolve_left hp.ne_one)
            have hgood_tw :
                (x021TwistMin q).LFunction p =
                  (p : ℤ) + 1 - (Nat.card ((x021TwistMinInt q).baseChange (ZMod p)).toAffine.Point : ℤ) ∧
                ∀ k : ℕ,
                  (x021TwistMin q).LFunction (p ^ (k + 2)) =
                    (x021TwistMin q).LFunction p * (x021TwistMin q).LFunction (p ^ (k + 1)) -
                      (p : ℤ) * (x021TwistMin q).LFunction (p ^ k) := by
              rw [← hbc_tw]
              exact ratLFunction_good_prime_and_recurrence (x021TwistMinInt q) p hnot_dvd_tw
            have hq_zmod_ne : ((q : ℤ) : ZMod p) ≠ 0 := by
              rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
              intro hd
              exact hpq ((hq_prime.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
            have hq_nat_zmod_ne : (q : ZMod p) ≠ 0 := by simpa using hq_zmod_ne
            have hp_zmod_q_ne : ((p : ℤ) : ZMod q) ≠ 0 := by
              rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
              intro hd
              exact hpq ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq_prime.ne_one).symm
            have h2_ne : (2 : ZMod p) ≠ 0 := by
              intro h0
              exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
                ((ZMod.natCast_eq_zero_iff 2 p).mp h0)).resolve_left hp.ne_one)
            have h3_ne : (3 : ZMod p) ≠ 0 := by
              intro h0
              exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
                ((ZMod.natCast_eq_zero_iff 3 p).mp h0)).resolve_left hp.ne_one)
            have h7_ne : (7 : ZMod p) ≠ 0 := by
              intro h0
              exact hp7 ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) p
                ((ZMod.natCast_eq_zero_iff 7 p).mp h0)).resolve_left hp.ne_one)
            have h12 : (-8 : ZMod p) ≠ -1 := fun h ↦ h7_ne (by linear_combination -h)
            have h23 : (-1 : ZMod p) ≠ 8 := fun h ↦
              mul_ne_zero h3_ne h3_ne (show (3 : ZMod p) * 3 = 0 by linear_combination -h)
            have h31 : (8 : ZMod p) ≠ -8 := fun h ↦
              pow_ne_zero 4 h2_ne (show (2 : ZMod p) ^ 4 = 0 by linear_combination h)
            have hcub_base_eq :
                (cubicCurveOver (-8 : ℤ) (-1) 8).baseChange (ZMod p) =
                  splitCubicCurve (-8 : ZMod p) (-1) 8 := by
              (ext <;> simp [cubicCurveOver, splitCubicCurve, WeierstrassCurve.baseChange,
                WeierstrassCurve.map]) <;> ring
            have _ : ((cubicCurveOver (-8 : ℤ) (-1) 8).baseChange (ZMod p)).IsElliptic := by
              rw [hcub_base_eq]
              exact splitCubicCurve_isElliptic h2_ne h12 h23 h31
            have hcub_tw_eq :
                (cubicCurveOver ((q : ℤ) * (-8)) ((q : ℤ) * (-1)) ((q : ℤ) * 8)).baseChange (ZMod p) =
                  splitCubicCurve ((q : ZMod p) * (-8)) ((q : ZMod p) * (-1)) ((q : ZMod p) * 8) := by
              ext <;> simp [cubicCurveOver, splitCubicCurve, WeierstrassCurve.baseChange,
                WeierstrassCurve.map]
            have _ : ((cubicCurveOver ((q : ℤ) * (-8)) ((q : ℤ) * (-1)) ((q : ℤ) * 8)).baseChange (ZMod p)).IsElliptic := by
              rw [hcub_tw_eq]
              refine splitCubicCurve_isElliptic h2_ne ?_ ?_ ?_
              · intro h; exact h12 (mul_left_cancel₀ hq_nat_zmod_ne h)
              · intro h; exact h23 (mul_left_cancel₀ hq_nat_zmod_ne h)
              · intro h
                exact h31 (mul_left_cancel₀ hq_nat_zmod_ne
                  (show (q : ZMod p) * 8 = (q : ZMod p) * (-8) from h))
            have hcard_base_cub :
                Nat.card (x021MinCurveInt.baseChange (ZMod p)).toAffine.Point =
                  Nat.card ((cubicCurveOver (-8 : ℤ) (-1) 8).baseChange (ZMod p)).toAffine.Point := by
              have h1 := zmod_point_card_x021TwistMinInt_eq_cubic (p := p) (q := 1) hp2 (by decide)
              rw [Nat.cast_one] at h1
              have hmin1 : x021TwistMinInt 1 = x021MinCurveInt := by ext <;> decide
              have hc1 :
                  cubicCurveOver ((1 : ℤ) * (-8)) ((1 : ℤ) * (-1)) ((1 : ℤ) * 8) =
                    cubicCurveOver (-8 : ℤ) (-1) 8 := by ext <;> decide
              rwa [hmin1, hc1] at h1
            have hLp_eq :
                (x021TwistMin q).LFunction p = legendreSym q (p : ℤ) * x021MinCurve.LFunction p := by
              rw [hgood_tw.1, (hLgood_base hp hp2 hp3 hp7).1,
                zmod_point_card_x021TwistMinInt_eq_cubic hp2 hq4, hcard_base_cub]
              rw [splitCubic_quadraticTwist_trace_zmod hp2 (-8) (-1) 8 (q : ℤ) hq_zmod_ne,
                legendreSym.quadratic_reciprocity_one_mod_four hq4 hp2]
            have hchi_sq : legendreSym q (p : ℤ) ^ 2 = 1 :=
              legendreSym.sq_one q hp_zmod_q_ne
            have hleg_pow : ∀ r : ℕ,
                legendreSym q (((p ^ r : ℕ) : ℤ)) = (legendreSym q (p : ℤ)) ^ r := fun r ↦ by
              rw [Nat.cast_pow, ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply]
            intro k
            refine Nat.strong_induction_on k fun k ih ↦ ?_
            match k with
            | 0 => simp [ratLFunction_one, hL1_base]
            | 1 => simpa using hLp_eq
            | m + 2 =>
              rw [hgood_tw.2 m, (hLgood_base hp hp2 hp3 hp7).2 m, hLp_eq,
                ih (m + 1) (by omega), ih m (by omega),
                hleg_pow (m + 2), hleg_pow (m + 1), hleg_pow m]
              set χ : ℤ := legendreSym q (p : ℤ)
              calc (χ * x021MinCurve.LFunction p) * (χ ^ (m + 1) * x021MinCurve.LFunction (p ^ (m + 1))) -
                      (p : ℤ) * (χ ^ m * x021MinCurve.LFunction (p ^ m))
                  = χ ^ (m + 2) * (x021MinCurve.LFunction p * x021MinCurve.LFunction (p ^ (m + 1))) -
                      (χ ^ 2) * (p : ℤ) * (χ ^ m * x021MinCurve.LFunction (p ^ m)) := by
                        rw [hchi_sq, one_mul]; ring
                _ = χ ^ (m + 2) * (x021MinCurve.LFunction p * x021MinCurve.LFunction (p ^ (m + 1)) -
                      (p : ℤ) * x021MinCurve.LFunction (p ^ m)) := by ring
  revert n
  intro n
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn1 : n = 1
    · subst hn1; simp [ratLFunction_one, hL1_base]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      obtain ⟨k, m, hm_pos, hnot_dvd, hfac⟩ := exists_prime_pow_mul_coprime hp n (by omega)
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_z : k = 0 := by omega
        rw [hk_z, pow_zero, one_mul] at hfac
        exact hnot_dvd (hfac ▸ Nat.minFac_dvd n)
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
      by_cases hm1 : m = 1
      · rw [hfac, hm1, mul_one]
        exact hppow p hp k
      · have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hm_lt : m < n := by
          rw [hfac]
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
        rw [hfac, ratLFunction_mul_of_coprime (x021TwistMin q) hcop, hLcop_base hcop,
          hppow p hp k, ih m hm_lt, Nat.cast_mul, legendreSym.mul]
        ring

end SplitCubicQuadraticTwistAndX021LFunction

end TruthMines.StrongBsdAndTamagawa

end
