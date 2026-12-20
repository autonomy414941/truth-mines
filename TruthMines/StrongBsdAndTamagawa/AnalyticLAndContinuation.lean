module

public import TruthMines.StrongBsdAndTamagawa.Defs
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Analytic Continuation Uniqueness, Minimal-Model `L`-Series Invariance, and Period–Regulator Canonicity

Establishes the analytic and archimedean invariance foundations of
`TruthMines.StrongBsdAndTamagawa` (`0 sorry`):

* `HasEntireHasseWeilL.unique`: any two entire analytic continuations of `W.LSeries` agreeing on
  the Hasse half-plane `{s ∈ ℂ | 3 / 2 < s.re}` are identically equal on `ℂ`.
* `valuation_u_eq_one_and_integral_variableChange_of_isMinimal`: any `VariableChange K` between two
  `R`-minimal Weierstrass models of a non-singular curve (`W.Δ ≠ 0`) over a discrete valuation ring
  `R` has unit scaling factor `valuation K (maximalIdeal R) (CK.u : K) = 1` and descends to
  `CR : VariableChange R`.
* `localPolynomial_variableChange`, `localEulerFactor_variableChange`, `LFunction_variableChange`,
  `LSeries_variableChange`, and `HasEntireHasseWeilL_iff_variableChange`: exact invariance of
  Mathlib's minimal-model Hasse–Weil `L`-series under every `VariableChange`.
* `realPeriod_pos` and `realPeriod_eq_of_isGlobalMinimalModelFor`: strict positivity of
  `realPeriod W` (`[W.IsElliptic]`) and independence of `realPeriod W_min` from the choice of
  global minimal Weierstrass model `W_min` for `W / ℚ`.
* `rank_and_bsdRegulator_eq_of_isMordellWeilBasisModTorsion`: uniqueness of the Mordell–Weil rank
  `r` and BSD regulator `bsdRegulator W P` across all `ℤ`-bases of `W(ℚ)` modulo torsion.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial Matrix WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Identity-Theorem Uniqueness of Entire Hasse–Weil Analytic Continuations -/

/-- Any two entire analytic continuations `L₁, L₂ : ℂ → ℂ` of `W.LSeries` agreeing with
`W.LSeries` on `{s ∈ ℂ | 3 / 2 < s.re}` coincide everywhere on `ℂ`. -/
theorem HasEntireHasseWeilL.unique {W : WeierstrassCurve ℚ} {L₁ L₂ : ℂ → ℂ}
    (h₁ : HasEntireHasseWeilL W L₁) (h₂ : HasEntireHasseWeilL W L₂) :
    L₁ = L₂ := by
  have hev : L₁ =ᶠ[𝓝 (2 : ℂ)] L₂ := by
    have hopen : IsOpen {s : ℂ | (3 : ℝ) / 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | (3 : ℝ) / 2 < s.re} := by
      change (3 : ℝ) / 2 < (2 : ℂ).re
      norm_num
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact (h₁.2 s hs).trans (h₂.2 s hs).symm
  funext s
  exact h₁.1.eqOn_of_preconnected_of_eventuallyEq h₂.1 isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ s)

/-! ## Section 2: DVR Minimal-Model Isomorphisms and `VariableChange` Invariance of `W.LSeries` -/

section MinimalDVRInvariance

open IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Any `CK : VariableChange K` carrying an `R`-minimal Weierstrass equation `W` (`W.Δ ≠ 0`) to
another `R`-minimal Weierstrass equation `W' = CK • W` has unit scaling factor
`valuation K (maximalIdeal R) (CK.u : K) = 1` and lifts to an integral variable change
`CR : VariableChange R` with `CR.baseChange K = CK`. -/
theorem valuation_u_eq_one_and_integral_variableChange_of_isMinimal
    {W W' : WeierstrassCurve K} (hΔ : W.Δ ≠ 0)
    [hW : WeierstrassCurve.IsMinimal R W] [hW' : WeierstrassCurve.IsMinimal R W']
    {CK : VariableChange K} (hCK : CK • W = W') :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (CK.u : K) = 1 ∧
      ∃ CR : VariableChange R, CR.baseChange K = CK := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hIntW : WeierstrassCurve.IsIntegral R W := inferInstance
  have hIntW' : WeierstrassCurve.IsIntegral R W' := inferInstance
  have hle1 : valuation_Δ_aux R (CK • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) := by
    have hIntCK : WeierstrassCurve.IsIntegral R (CK • W) := hCK.symm ▸ hIntW'
    by_contra hnot
    have hlt : valuation_Δ_aux R ((1 : VariableChange K) • W) < valuation_Δ_aux R (CK • W) :=
      lt_of_not_ge hnot
    exact hlt.ne (le_antisymm hlt.le (hW.val_Δ_maximal.2 hIntCK hlt.le))
  have hCK_inv : CK⁻¹ • W' = W := by rw [← hCK, inv_smul_smul]
  have hle2 : valuation_Δ_aux R (CK⁻¹ • W') ≤ valuation_Δ_aux R ((1 : VariableChange K) • W') := by
    have hIntInv : WeierstrassCurve.IsIntegral R (CK⁻¹ • W') := hCK_inv.symm ▸ hIntW
    by_contra hnot
    have hlt : valuation_Δ_aux R ((1 : VariableChange K) • W') < valuation_Δ_aux R (CK⁻¹ • W') :=
      lt_of_not_ge hnot
    exact hlt.ne (le_antisymm hlt.le (hW'.val_Δ_maximal.2 hIntInv hlt.le))
  rw [one_smul, hCK] at hle1
  rw [one_smul, hCK_inv] at hle2
  have hval_aux_eq : valuation_Δ_aux R W' = valuation_Δ_aux R W := le_antisymm hle1 hle2
  have hval_Δ_eq : v W'.Δ = v W.Δ := by
    have h1 := congrArg Subtype.val hval_aux_eq
    rwa [valuation_Δ_aux_eq_of_isIntegral R W', valuation_Δ_aux_eq_of_isIntegral R W] at h1
  have hval_Δ_ne0 : v W.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ
  have hval_u12 : (v (CK.u : K))⁻¹ ^ 12 = 1 := by
    have hΔ_rel : W'.Δ = (↑CK.u⁻¹ : K) ^ 12 * W.Δ := by
      rw [← hCK, variableChange_Δ]
    rw [hΔ_rel, Valuation.map_mul, Valuation.map_pow, Units.val_inv_eq_inv_val, map_inv₀] at hval_Δ_eq
    exact mul_right_cancel₀ hval_Δ_ne0 (hval_Δ_eq.trans (one_mul _).symm)
  have hval_u_ne0 : v (CK.u : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr CK.u.ne_zero
  have hval_u_eq1 : v (CK.u : K) = 1 := by
    rcases lt_trichotomy (v (CK.u : K)) 1 with hlt | heq | hgt
    · have hgt_inv : (1 : ℤᵐ⁰) < (v (CK.u : K))⁻¹ :=
        one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hval_u_ne0, hlt⟩
      exact absurd hval_u12 (one_lt_pow' hgt_inv (by decide : 12 ≠ 0)).ne'
    · exact heq
    · have hlt_inv : (v (CK.u : K))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have hpow_lt : (v (CK.u : K))⁻¹ ^ 12 < 1 ^ 12 :=
        pow_lt_pow_left₀ hlt_inv zero_le (by decide : 12 ≠ 0)
      rw [one_pow] at hpow_lt
      exact absurd hval_u12 hpow_lt.ne
  refine ⟨hval_u_eq1, ?_⟩
  obtain ⟨u₀, hu₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hval_u_eq1.le
  have hinv1 : v (↑CK.u⁻¹ : K) ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hval_u_eq1, inv_one]
  obtain ⟨v₀, hv₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hinv1
  have huv : u₀ * v₀ = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_one, hu₀, hv₀, Units.mul_inv]
  let u_unit : Rˣ := ⟨u₀, v₀, huv, mul_comm u₀ v₀ ▸ huv⟩
  exact variableChange_integral_of_u_integral hCK (u := u_unit) hu₀

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Explicit isomorphism between the integral models of two `R`-minimal Weierstrass equations
linked by `CK • W = W'` (`CK = CR.baseChange K`). -/
private theorem integralModel_smul_eq_of_baseChange
    {W W' : WeierstrassCurve K} [WeierstrassCurve.IsIntegral R W]
    [WeierstrassCurve.IsIntegral R W']
    {CR : VariableChange R} (hCR : CR.baseChange K • W = W') :
    CR • W.integralModel R = W'.integralModel R := by
  have hinj := IsFractionRing.injective R K
  have heq_map : (CR • W.integralModel R).baseChange K = (W'.integralModel R).baseChange K := by
    calc (CR • W.integralModel R).baseChange K
        = (CR.map (algebraMap R K)) • ((W.integralModel R).map (algebraMap R K)) :=
            (WeierstrassCurve.map_variableChange (W.integralModel R) CR (algebraMap R K)).symm
      _ = CR.baseChange K • (W.integralModel R).baseChange K := rfl
      _ = W' := by rw [baseChange_integralModel_eq R W, hCR]
      _ = (W'.integralModel R).baseChange K := (baseChange_integralModel_eq R W').symm
  ext <;> apply hinj
  · exact congrArg WeierstrassCurve.a₁ heq_map
  · exact congrArg WeierstrassCurve.a₂ heq_map
  · exact congrArg WeierstrassCurve.a₃ heq_map
  · exact congrArg WeierstrassCurve.a₄ heq_map
  · exact congrArg WeierstrassCurve.a₆ heq_map

/-- Under an `R`-integral variable change `CR` (`CR • I = I'`), the split-multiplicative nodal
tangent quadratic polynomial transforms by `(CR.u⁻¹)⁶` under `X ↦ u⁻¹ X - u⁻¹ s`, preserving
`Polynomial.Splits` over `ResidueField R`. -/
private theorem splits_tangentQuad_iff_of_integral_smul
    {I I' : WeierstrassCurve R} {CR : VariableChange R} (hCR : CR • I = I') :
    Polynomial.Splits (Polynomial.map (algebraMap R (ResidueField R))
      (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X - C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄))) ↔
    Polynomial.Splits (Polynomial.map (algebraMap R (ResidueField R))
      (C I'.c₄ * X ^ 2 + C (I'.a₁ * I'.c₄) * X -
        C (54 * I'.b₆ - 3 * I'.b₂ * I'.b₄ + I'.a₂ * I'.c₄))) := by
  let Q₁ : R[X] :=
    C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X - C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)
  let Q₂ : R[X] :=
    C I'.c₄ * X ^ 2 + C (I'.a₁ * I'.c₄) * X - C (54 * I'.b₆ - 3 * I'.b₂ * I'.b₄ + I'.a₂ * I'.c₄)
  let L₁_R : R[X] := C (↑CR.u⁻¹ : R) * X - C ((↑CR.u⁻¹ : R) * CR.s)
  let L₂_R : R[X] := C (CR.u : R) * X + C CR.s
  have hrel_R : Q₂.comp L₁_R = C ((↑CR.u⁻¹ : R) ^ 6) * Q₁ := by
    subst hCR
    dsimp [Q₁, Q₂, L₁_R]
    simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hL_inv_R : L₁_R.comp L₂_R = X := by
    dsimp [L₁_R, L₂_R]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [mul_add, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul, ← C_mul, add_sub_cancel_right]
  have hQ₂_R : Q₂ = C ((↑CR.u⁻¹ : R) ^ 6) * (Q₁.comp L₂_R) := by
    have h : (Q₂.comp L₁_R).comp L₂_R = (C ((↑CR.u⁻¹ : R) ^ 6) * Q₁).comp L₂_R :=
      congrArg (fun P : R[X] ↦ P.comp L₂_R) hrel_R
    rw [Polynomial.comp_assoc, hL_inv_R, Polynomial.comp_X, Polynomial.mul_comp, C_comp] at h
    exact h
  have hQ₁_R : Q₁ = C ((CR.u : R) ^ 6) * (Q₂.comp L₁_R) := by
    rw [hrel_R, ← mul_assoc, ← C_mul, ← mul_pow, Units.mul_inv, one_pow, C_1, one_mul]
  let φ : R →+* ResidueField R := algebraMap R (ResidueField R)
  have hdeg_lin : ∀ a b : ResidueField R, (C a * X + C b).degree ≤ 1 := fun a b ↦
    (Polynomial.degree_add_le _ _).trans <| max_le
      ((Polynomial.degree_mul_le _ _).trans <| by
        simpa using add_le_add (Polynomial.degree_C_le (a := a))
          (Polynomial.degree_X_le (R := ResidueField R)))
      ((Polynomial.degree_C_le (a := b)).trans zero_le_one)
  have hL₁_deg : (L₁_R.map φ).degree ≤ 1 := by
    dsimp [L₁_R]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    rw [sub_eq_add_neg, ← C_neg]
    exact hdeg_lin _ _
  have hL₂_deg : (L₂_R.map φ).degree ≤ 1 := by
    dsimp [L₂_R]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    exact hdeg_lin _ _
  change (Q₁.map φ).Splits ↔ (Q₂.map φ).Splits
  constructor
  · intro hsp₁
    have hmap₂ := congrArg (Polynomial.map φ) hQ₂_R
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp] at hmap₂
    rw [hmap₂]
    exact Polynomial.Splits.mul (Polynomial.Splits.C _) (hsp₁.comp_of_degree_le_one hL₂_deg)
  · intro hsp₂
    have hmap₁ := congrArg (Polynomial.map φ) hQ₁_R
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp] at hmap₁
    rw [hmap₁]
    exact Polynomial.Splits.mul (Polynomial.Splits.C _) (hsp₂.comp_of_degree_le_one hL₁_deg)

/-- `WeierstrassCurve.localPolynomial R W` is invariant under every `CV : VariableChange K` when
`W.Δ ≠ 0`. -/
theorem localPolynomial_variableChange {W : WeierstrassCurve K} (hΔ : W.Δ ≠ 0)
    (CV : VariableChange K) :
    (CV • W).localPolynomial R = W.localPolynomial R := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let W₁ := W.minimal R
  let W₂ := (CV • W).minimal R
  let C₁ : VariableChange K := (W.exists_isMinimal R).choose
  let C₂ : VariableChange K := ((CV • W).exists_isMinimal R).choose
  have hW₁_eq : W₁ = C₁ • W := rfl
  have hW₂_eq : W₂ = C₂ • (CV • W) := rfl
  let CK : VariableChange K := C₂ * CV * C₁⁻¹
  have hCK : CK • W₁ = W₂ := by
    change ((C₂ * CV) * C₁⁻¹) • (C₁ • W) = C₂ • (CV • W)
    rw [mul_smul, inv_smul_smul, mul_smul]
  have hΔ₁ : W₁.Δ ≠ 0 := by
    rw [hW₁_eq, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  obtain ⟨hval_u, CR, hCR⟩ :=
    valuation_u_eq_one_and_integral_variableChange_of_isMinimal R hΔ₁ hCK
  have hIM : CR • W₁.integralModel R = W₂.integralModel R :=
    integralModel_smul_eq_of_baseChange R (hCR.symm ▸ hCK)
  have hred : (CR.map (residue R)) • W₁.reduction R = W₂.reduction R := by
    dsimp [WeierstrassCurve.reduction]
    rw [WeierstrassCurve.map_variableChange (W₁.integralModel R) CR (residue R), hIM]
  have hcard : Nat.card (W₂.reduction R).toAffine.Point =
      Nat.card (W₁.reduction R).toAffine.Point := by
    rw [← hred]
    exact Nat.card_congr (variableChangePointEquiv (CR.map (residue R)) (W₁.reduction R)).toEquiv
  have hval_Δ12 : v W₂.Δ = v W₁.Δ := by
    rw [← hCK, variableChange_Δ, Valuation.map_mul, Valuation.map_pow,
      Units.val_inv_eq_inv_val, map_inv₀, hval_u, inv_one, one_pow, one_mul]
  have hval_c4 : v W₂.c₄ = v W₁.c₄ := by
    rw [← hCK, variableChange_c₄, Valuation.map_mul, Valuation.map_pow,
      Units.val_inv_eq_inv_val, map_inv₀, hval_u, inv_one, one_pow, one_mul]
  have hgood_iff : W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R := by
    rw [hasGoodReduction_iff, hasGoodReduction_iff]
    change (_ ∧ v W₂.Δ = 1) ↔ (_ ∧ v W₁.Δ = 1)
    rw [hval_Δ12]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨inferInstance, h⟩, fun ⟨_, h⟩ ↦ ⟨inferInstance, h⟩⟩
  have hmult_iff : W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R := by
    rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff]
    change (_ ∧ v W₂.Δ < 1 ∧ v W₂.c₄ = 1) ↔ (_ ∧ v W₁.Δ < 1 ∧ v W₁.c₄ = 1)
    rw [hval_Δ12, hval_c4]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨inferInstance, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨inferInstance, h1, h2⟩⟩
  have hsplit_iff : W₂.HasSplitMultiplicativeReduction R ↔ W₁.HasSplitMultiplicativeReduction R := by
    rw [hasSplitMultiplicativeReduction_iff, hasSplitMultiplicativeReduction_iff]
    refine ⟨fun ⟨hm₂, hs₂⟩ ↦ ⟨hmult_iff.mp hm₂, ?_⟩, fun ⟨hm₁, hs₁⟩ ↦ ⟨hmult_iff.mpr hm₁, ?_⟩⟩
    · convert (splits_tangentQuad_iff_of_integral_smul R hIM).mpr hs₂
    · convert (splits_tangentQuad_iff_of_integral_smul R hIM).mp hs₁
  dsimp only [W₁, W₂] at hcard hgood_iff hsplit_iff hmult_iff
  simp only [WeierstrassCurve.localPolynomial, hcard, hgood_iff, hsplit_iff, hmult_iff]

/-- `WeierstrassCurve.localEulerFactor R W` is invariant under `VariableChange K` (`W.Δ ≠ 0`). -/
theorem localEulerFactor_variableChange {W : WeierstrassCurve K} (hΔ : W.Δ ≠ 0)
    (CV : VariableChange K) :
    (CV • W).localEulerFactor R = W.localEulerFactor R := by
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  simp only [localPolynomial_variableChange R hΔ CV]

end MinimalDVRInvariance

section NumberFieldLSeriesInvariance

variable {K : Type*} [Field K] [NumberField K]

/-- Over any number field `K`, the formal Dirichlet series `(CV • W).LFunction` coincides with
`W.LFunction` for every elliptic curve `W : WeierstrassCurve K` (`[W.IsElliptic]`) and every
`CV : VariableChange K`. -/
theorem LFunction_variableChange (W : WeierstrassCurve K) [hW : W.IsElliptic]
    (CV : VariableChange K) :
    (CV • W).LFunction = W.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  let Kp := p.adicCompletion K
  let Rp := p.adicCompletionIntegers K
  have hbc : (CV • W).baseChange Kp = (CV.baseChange Kp) • (W.baseChange Kp) :=
    (WeierstrassCurve.map_variableChange W CV (algebraMap K Kp)).symm
  have hΔp : (W.baseChange Kp).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap K Kp)).mpr hW.1.ne_zero
  rw [hbc]
  exact localEulerFactor_variableChange Rp hΔp (CV.baseChange Kp)

/-- Over any number field `K`, the Hasse–Weil `L`-series `(CV • W).LSeries` coincides identically
with `W.LSeries` for every elliptic curve `W : WeierstrassCurve K` (`[W.IsElliptic]`) and every
`CV : VariableChange K`. -/
theorem LSeries_variableChange (W : WeierstrassCurve K) [W.IsElliptic]
    (CV : VariableChange K) :
    (CV • W).LSeries = W.LSeries := by
  funext s
  unfold WeierstrassCurve.LSeries
  rw [LFunction_variableChange W CV]

end NumberFieldLSeriesInvariance

/-- `HasEntireHasseWeilL` is invariant under every rational Weierstrass change of variables
`CV : VariableChange ℚ`. -/
theorem HasEntireHasseWeilL_iff_variableChange (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (CV : VariableChange ℚ) (L_an : ℂ → ℂ) :
    HasEntireHasseWeilL (CV • W) L_an ↔ HasEntireHasseWeilL W L_an := by
  unfold HasEntireHasseWeilL
  rw [LSeries_variableChange W CV]

/-! ## Section 3: Positivity and Global-Minimal-Model Uniqueness of `realPeriod` -/

/-- For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), the archimedean Néron
real period `realPeriod W` is strictly positive (`0 < realPeriod W`). -/
theorem realPeriod_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 < realPeriod W := by
  let CV := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : CV • W = E := shortIntegralChange_smul_eq W
  let _ : E.IsElliptic := shortIntegralModel_isElliptic W
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have hΔE : E.Δ = -16 * ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) := by
      simp only [E, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast; ring
    rw [h0, Int.cast_zero, mul_zero] at hΔE
    exact (shortIntegralModel_isElliptic W).1.ne_zero hΔE
  obtain ⟨τ, q_r, ω₁, hqr0, hqr1, hω₁, hq_eq, hA_qr, hB_qr⟩ :=
    exists_real_tate_uniformization_params_all A B hΔ
  have hE_per : realPeriod E = (if 4 * A ^ 3 + 27 * B ^ 2 < 0 then (2 : ℝ) else 1) * ω₁ :=
    realPeriod_shortIntegral_eq_mul_omega1 A B hqr0 hqr1 hω₁ hq_eq hA_qr hB_qr
  have hE_pos : 0 < realPeriod E := by
    rw [hE_per]
    split_ifs <;> positivity
  have hscale : realPeriod E = |((CV.u : ℚ) : ℝ)| * realPeriod W := by
    rw [← hEq]; exact realPeriod_variableChange CV W
  have hu_pos : 0 < |((CV.u : ℚ) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr CV.u.ne_zero)
  exact pos_of_mul_pos_right (hscale ▸ hE_pos) hu_pos.le

/-- Helper: in `ℚ_[p]`, an integer `n : ℤ` satisfies
`valuation ℚ_[p] (maximalIdeal ℤ_[p]) (n : ℚ_[p]) < 1 ↔ (p : ℤ) ∣ n` and has valuation `= 1`
whenever `¬ (p : ℤ) ∣ n`. -/
private theorem padic_dvr_valuation_intCast (p : ℕ) [hp_fact : Fact p.Prime] (n : ℤ) :
    (IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (n : ℚ_[p]) < 1 ↔ (p : ℤ) ∣ n) ∧
    (¬ (p : ℤ) ∣ n →
      IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (n : ℚ_[p]) = 1) := by
  let m_p := IsDiscreteValuationRing.maximalIdeal ℤ_[p]
  have halg : algebraMap ℤ_[p] ℚ_[p] (n : ℤ_[p]) = (n : ℚ_[p]) := by simp
  have hlt_iff : m_p.valuation ℚ_[p] (n : ℚ_[p]) < 1 ↔ (p : ℤ) ∣ n := by
    rw [← halg, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem m_p (n : ℤ_[p])]
    change (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ (p : ℤ) ∣ n
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    constructor
    · intro hdvd_zp
      by_contra hnot_dvd
      let k : ℕ := n.natAbs
      have hcop_nat : Nat.Coprime p k :=
        hp_fact.out.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hnot_dvd)
      have hbez : (p : ℤ) * Nat.gcdA p k + (k : ℤ) * Nat.gcdB p k = 1 := by
        have h := Nat.gcd_eq_gcd_ab p k
        rw [hcop_nat.gcd_eq_one, Nat.cast_one] at h
        exact h.symm
      have hnk : n = (k : ℤ) ∨ n = -(k : ℤ) := Int.natAbs_eq n
      obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * (p : ℤ) + b * n = 1 := by
        rcases hnk with hn | hn
        · refine ⟨Nat.gcdA p k, Nat.gcdB p k, ?_⟩
          rw [hn]; linarith
        · refine ⟨Nat.gcdA p k, -Nat.gcdB p k, ?_⟩
          rw [hn]; linarith
      have h1_mem : (1 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
        obtain ⟨k, hk⟩ := hdvd_zp
        refine ⟨(a : ℤ_[p]) + (b : ℤ_[p]) * k, ?_⟩
        have hab_zp : (a : ℤ_[p]) * (p : ℤ_[p]) + (b : ℤ_[p]) * (n : ℤ_[p]) = 1 := by
          exact_mod_cast hab
        rw [← hab_zp, hk]
        ring
      exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top
        ((Ideal.eq_top_iff_one _).mpr h1_mem)
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℤ_[p]), by push_cast; rfl⟩
  refine ⟨hlt_iff, fun hnot ↦ ?_⟩
  have hle : m_p.valuation ℚ_[p] (n : ℚ_[p]) ≤ 1 := by
    rw [← halg]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one m_p (n : ℤ_[p])
  exact le_antisymm hle (not_lt.mp (mt hlt_iff.mp hnot))

/-- Any nonzero rational number `q : ℚ` whose `p`-adic valuation (in `ℤ_[p]`) is `1` at every prime
`p` satisfies `|q| = 1`. -/
private theorem rat_abs_eq_one_of_padic_norm_eq_one {q : ℚ}
    (hall : ∀ (p : ℕ) [Fact p.Prime],
      IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (q : ℚ_[p]) = 1) :
    |q| = 1 := by
  have hnum_abs : q.num.natAbs = 1 := by
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    let _ : Fact p.Prime := ⟨hp⟩
    have hdvd_num : (p : ℤ) ∣ q.num := Int.natCast_dvd.mpr hdvd
    have hnot_dvd_den : ¬ (p : ℤ) ∣ (q.den : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      intro hden
      have h1 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hdvd hden
      rw [q.reduced] at h1
      exact hp.not_dvd_one h1
    have hv_num_lt : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
        (q.num : ℚ_[p]) < 1 :=
      (padic_dvr_valuation_intCast p q.num).1.mpr hdvd_num
    have hv_den_eq : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
        ((q.den : ℤ) : ℚ_[p]) = 1 :=
      (padic_dvr_valuation_intCast p (q.den : ℤ)).2 hnot_dvd_den
    have hq_cast : (q : ℚ_[p]) = (q.num : ℚ_[p]) / ((q.den : ℤ) : ℚ_[p]) := by
      conv_lhs => rw [← q.num_div_den]
      push_cast
      rfl
    have hv_q : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (q : ℚ_[p]) < 1 := by
      rw [hq_cast, map_div₀, hv_den_eq, div_one]
      exact hv_num_lt
    exact hv_q.ne (hall p)
  have hden_eq1 : q.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    let _ : Fact p.Prime := ⟨hp⟩
    have hdvd_den : (p : ℤ) ∣ (q.den : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have hnot_dvd_num : ¬ (p : ℤ) ∣ q.num := by
      rw [Int.natCast_dvd, hnum_abs]
      exact hp.not_dvd_one
    have hv_den_lt : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
        ((q.den : ℤ) : ℚ_[p]) < 1 :=
      (padic_dvr_valuation_intCast p (q.den : ℤ)).1.mpr hdvd_den
    have hv_num_eq : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
        (q.num : ℚ_[p]) = 1 :=
      (padic_dvr_valuation_intCast p q.num).2 hnot_dvd_num
    have hq_cast : (q : ℚ_[p]) = (q.num : ℚ_[p]) / ((q.den : ℤ) : ℚ_[p]) := by
      conv_lhs => rw [← q.num_div_den]
      push_cast
      rfl
    have hv_inv : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (q : ℚ_[p])⁻¹ < 1 := by
      rw [hq_cast, inv_div, map_div₀, hv_num_eq, div_one]
      exact hv_den_lt
    rw [map_inv₀, hall p, inv_one] at hv_inv
    exact lt_irrefl 1 hv_inv
  rw [← q.num_div_den, hden_eq1, Nat.cast_one, div_one]
  rcases Int.natAbs_eq_iff.mp hnum_abs with h1 | hm1
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

/-- **Uniqueness of `realPeriod W_min` Across Global Minimal Models**:
If `W₁` and `W₂` are any two global minimal Weierstrass models for `W : WeierstrassCurve ℚ`
(`[W.IsElliptic]`), then `realPeriod W₁ = realPeriod W₂`. -/
theorem realPeriod_eq_of_isGlobalMinimalModelFor
    {W W₁ W₂ : WeierstrassCurve ℚ} [hW : W.IsElliptic]
    (h₁ : IsGlobalMinimalModelFor W W₁) (h₂ : IsGlobalMinimalModelFor W W₂) :
    realPeriod W₁ = realPeriod W₂ := by
  obtain ⟨⟨C₁, hC₁⟩, _, hmin₁⟩ := h₁
  obtain ⟨⟨C₂, hC₂⟩, _, hmin₂⟩ := h₂
  let CV : VariableChange ℚ := C₂ * C₁⁻¹
  have hCW : CV • W₁ = W₂ := by
    dsimp [CV]
    rw [← hC₁, ← hC₂, mul_smul, inv_smul_smul]
  have hΔ₁ : W₁.Δ ≠ 0 := by
    rw [← hC₁, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hW.1.ne_zero
  have hall_p : ∀ (p : ℕ) [Fact p.Prime],
      IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) ((CV.u : ℚ) : ℚ_[p]) = 1 := by
    intro p _
    have : WeierstrassCurve.IsMinimal ℤ_[p] (W₁.baseChange ℚ_[p]) := hmin₁ p
    have : WeierstrassCurve.IsMinimal ℤ_[p] (W₂.baseChange ℚ_[p]) := hmin₂ p
    have hΔp : (W₁.baseChange ℚ_[p]).Δ ≠ 0 := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      exact (map_ne_zero (algebraMap ℚ ℚ_[p])).mpr hΔ₁
    have hCKp : (CV.baseChange ℚ_[p]) • (W₁.baseChange ℚ_[p]) = W₂.baseChange ℚ_[p] := by
      rw [← hCW]
      exact WeierstrassCurve.map_variableChange W₁ CV (algebraMap ℚ ℚ_[p])
    exact (valuation_u_eq_one_and_integral_variableChange_of_isMinimal ℤ_[p] hΔp hCKp).1
  have hu_abs : |(CV.u : ℚ)| = 1 := rat_abs_eq_one_of_padic_norm_eq_one hall_p
  have hu_abs_R : |((CV.u : ℚ) : ℝ)| = 1 := by
    rw [← Rat.cast_abs, hu_abs, Rat.cast_one]
  rw [← hCW, realPeriod_variableChange, hu_abs_R, one_mul]

/-! ## Section 4: Uniqueness of Mordell–Weil Rank `r` and `bsdRegulator` Modulo Torsion -/

/-- `neronTatePairing W T Q = 0` whenever `T` is a torsion point (`IsOfFinAddOrder T`). -/
private theorem neronTatePairing_torsion_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {T : W.toAffine.Point} (hT : IsOfFinAddOrder T) (Q : W.toAffine.Point) :
    neronTatePairing W T Q = 0 := by
  obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT
  have h1 : (m : ℝ) * neronTatePairing W T Q = 0 := by
    have h_zsmul := neronTatePairing_zsmul_left W (m : ℤ) T Q
    rw [natCast_zsmul, hm0, neronTatePairing_zero_left, Int.cast_natCast] at h_zsmul
    exact h_zsmul.symm
  exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')

/-- Bilinearity of `neronTatePairing` over finite `ℤ`-linear combinations plus torsion. -/
private theorem neronTatePairing_torsion_add_sum_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} (P : Fin r → W.toAffine.Point)
    {T : W.toAffine.Point} (hT : IsOfFinAddOrder T) (c : Fin r → ℤ) (R : W.toAffine.Point) :
    neronTatePairing W (T + ∑ i : Fin r, c i • P i) R =
      ∑ i : Fin r, (c i : ℝ) * neronTatePairing W (P i) R := by
  rw [neronTatePairing_add_left, neronTatePairing_torsion_left W hT, zero_add]
  induction r with
  | zero => simp [neronTatePairing_zero_left]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, neronTatePairing_add_left,
      ih (fun i ↦ P i.castSucc) (fun i ↦ c i.castSucc), neronTatePairing_zsmul_left]

/-- **Uniqueness of Mordell–Weil Rank `r` and `bsdRegulator` Modulo Torsion**:
If `P : Fin r₁ → W.toAffine.Point` and `Q : Fin r₂ → W.toAffine.Point` are any two `ℤ`-bases of
`W(ℚ)` modulo torsion (`[W.IsElliptic]`), then `r₁ = r₂` and `bsdRegulator W P = bsdRegulator W Q`. -/
theorem rank_and_bsdRegulator_eq_of_isMordellWeilBasisModTorsion
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r₁ r₂ : ℕ} {P : Fin r₁ → W.toAffine.Point} {Q : Fin r₂ → W.toAffine.Point}
    (hP : IsMordellWeilBasisModTorsion W P) (hQ : IsMordellWeilBasisModTorsion W Q) :
    r₁ = r₂ ∧ bsdRegulator W P = bsdRegulator W Q := by
  have helper_left_inv : ∀ {m₁ m₂ : ℕ} {U : Fin m₁ → W.toAffine.Point}
      {V : Fin m₂ → W.toAffine.Point},
      LinearIndependent ℤ U →
      ∀ (T_V : Fin m₂ → W.toAffine.Point) (C_V : Fin m₂ → Fin m₁ → ℤ)
        (T_U : Fin m₁ → W.toAffine.Point) (C_U : Fin m₁ → Fin m₂ → ℤ),
      (∀ j, IsOfFinAddOrder (T_V j)) → (∀ j, V j = T_V j + ∑ i, C_V j i • U i) →
      (∀ i, IsOfFinAddOrder (T_U i)) → (∀ i, U i = T_U i + ∑ j, C_U i j • V j) →
      Matrix.of (fun i j ↦ C_V j i) * Matrix.of (fun j i ↦ C_U i j) =
        (1 : Matrix (Fin m₁) (Fin m₁) ℤ) := by
    intro m₁ m₂ U V hU T_V C_V T_U C_U hTV hV_eq hTU hU_eq
    ext i₀ i₁
    have hUi₁ : U i₁ =
        (T_U i₁ + ∑ j : Fin m₂, C_U i₁ j • T_V j) +
          ∑ i : Fin m₁, (∑ j : Fin m₂, C_V j i * C_U i₁ j) • U i := by
      calc U i₁ = T_U i₁ + ∑ j : Fin m₂, C_U i₁ j • V j := hU_eq i₁
        _ = T_U i₁ + ∑ j : Fin m₂, C_U i₁ j • (T_V j + ∑ i : Fin m₁, C_V j i • U i) := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [← hV_eq j]
        _ = (T_U i₁ + ∑ j : Fin m₂, C_U i₁ j • T_V j) +
              ∑ j : Fin m₂, ∑ i : Fin m₁, (C_U i₁ j * C_V j i) • U i := by
              rw [Finset.sum_congr rfl fun j _ ↦ smul_add (C_U i₁ j) (T_V j) _,
                Finset.sum_add_distrib, ← add_assoc]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
        _ = (T_U i₁ + ∑ j : Fin m₂, C_U i₁ j • T_V j) +
              ∑ i : Fin m₁, (∑ j : Fin m₂, C_V j i * C_U i₁ j) • U i := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_smul]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hT_comb : IsOfFinAddOrder (T_U i₁ + ∑ j : Fin m₂, C_U i₁ j • T_V j) := by
      refine (hTU i₁).add ?_
      have hsum_tors : ∀ s : Finset (Fin m₂),
          IsOfFinAddOrder (∑ j ∈ s, C_U i₁ j • T_V j) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, smul_zero 1⟩
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj]
          refine IsOfFinAddOrder.add ?_ ih
          obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hTV j)
          refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm_pos, ?_⟩
          rw [← natCast_zsmul, smul_comm, natCast_zsmul, hm0, smul_zero]
      exact hsum_tors Finset.univ
    obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT_comb
    let δ : Fin m₁ → ℤ := fun i ↦ if i = i₁ then 1 else 0
    have hm_eq : (m : ℤ) • U i₁ =
        ∑ i : Fin m₁, (m : ℤ) • ((∑ j : Fin m₂, C_V j i * C_U i₁ j) • U i) := by
      calc (m : ℤ) • U i₁
          = (m : ℤ) • ((T_U i₁ + ∑ j : Fin m₂, C_U i₁ j • T_V j) +
              ∑ i : Fin m₁, (∑ j : Fin m₂, C_V j i * C_U i₁ j) • U i) :=
            congrArg (fun X ↦ (m : ℤ) • X) hUi₁
        _ = (m : ℤ) • (T_U i₁ + ∑ j : Fin m₂, C_U i₁ j • T_V j) +
              (m : ℤ) • ∑ i : Fin m₁, (∑ j : Fin m₂, C_V j i * C_U i₁ j) • U i := by
            rw [zsmul_add]
        _ = ∑ i : Fin m₁, (m : ℤ) • ((∑ j : Fin m₂, C_V j i * C_U i₁ j) • U i) := by
            rw [natCast_zsmul, hm0, zero_add, Finset.smul_sum]
    have hlin : ∑ i : Fin m₁,
        ((m : ℤ) * ((∑ j : Fin m₂, C_V j i * C_U i₁ j) - δ i)) • U i = 0 := by
      have h_lhs : (m : ℤ) • U i₁ = ∑ i : Fin m₁, ((m : ℤ) * δ i) • U i := by
        rw [Finset.sum_eq_single i₁]
        · simp [δ]
        · intro i _ hne; simp [δ, hne]
        · intro hnot; exact (hnot (Finset.mem_univ i₁)).elim
      have hsub := sub_eq_zero.mpr hm_eq.symm
      rw [h_lhs, ← Finset.sum_sub_distrib] at hsub
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsub
      rw [mul_sub, sub_smul, smul_smul]
    have hcoeff0 := Fintype.linearIndependent_iff.mp hU _ hlin i₀
    have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm_pos.ne'
    have hdiff0 := (mul_eq_zero.mp hcoeff0).resolve_left hm_ne
    change ∑ j : Fin m₂, C_V j i₀ * C_U i₁ j = δ i₀
    exact sub_eq_zero.mp hdiff0
  choose T_Q A hTQ_tors hQ_eq using fun j : Fin r₂ ↦ hP.2 (Q j)
  choose T_P B hTP_tors hP_eq using fun i : Fin r₁ ↦ hQ.2 (P i)
  let M_A : Matrix (Fin r₁) (Fin r₂) ℤ := Matrix.of (fun i j ↦ A j i)
  let M_B : Matrix (Fin r₂) (Fin r₁) ℤ := Matrix.of (fun j i ↦ B i j)
  have hAB : M_A * M_B = 1 :=
    helper_left_inv hP.1 T_Q A T_P B hTQ_tors hQ_eq hTP_tors hP_eq
  have hBA : M_B * M_A = 1 :=
    helper_left_inv hQ.1 T_P B T_Q A hTP_tors hP_eq hTQ_tors hQ_eq
  have hr_eq : r₁ = r₂ := by
    have htr1 := congrArg Matrix.trace hAB
    have htr2 := congrArg Matrix.trace hBA
    rw [Matrix.trace_mul_comm M_B M_A] at htr2
    have htr_int : Matrix.trace (1 : Matrix (Fin r₁) (Fin r₁) ℤ) =
        Matrix.trace (1 : Matrix (Fin r₂) (Fin r₂) ℤ) := htr1.symm.trans htr2
    simp only [Matrix.trace_one, Fintype.card_fin] at htr_int
    exact Int.ofNat.inj htr_int
  subst hr_eq
  refine ⟨rfl, ?_⟩
  have hdet_one : M_A.det * M_B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hdet_sq_R : ((M_A.det : ℤ) : ℝ) ^ 2 = 1 := by
    have hpm : M_A.det = 1 ∨ M_A.det = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet_one
    rcases hpm with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  let M_AR : Matrix (Fin r₁) (Fin r₁) ℝ := M_A.map (Int.cast : ℤ → ℝ)
  have hdet_MAR : M_AR.det = (M_A.det : ℝ) := by
    dsimp [M_AR]
    simpa using (RingHom.map_det (Int.castRingHom ℝ) M_A).symm
  have hgram : bsdHeightMatrix W Q = M_AR.transpose * bsdHeightMatrix W P * M_AR := by
    ext j₁ j₂
    change neronTatePairing W (Q j₁) (Q j₂) = _
    rw [hQ_eq j₁, neronTatePairing_torsion_add_sum_left W P (hTQ_tors j₁) (A j₁) (Q j₂)]
    have h_inner : ∀ i₁ : Fin r₁,
        neronTatePairing W (P i₁) (Q j₂) =
          ∑ i₂ : Fin r₁, (A j₂ i₂ : ℝ) * neronTatePairing W (P i₁) (P i₂) := by
      intro i₁
      rw [neronTatePairing_comm W (P i₁) (Q j₂), hQ_eq j₂,
        neronTatePairing_torsion_add_sum_left W P (hTQ_tors j₂) (A j₂) (P i₁)]
      refine Finset.sum_congr rfl fun i₂ _ ↦ by
        rw [neronTatePairing_comm W (P i₂) (P i₁)]
    simp only [h_inner, Matrix.mul_apply, Matrix.transpose_apply, bsdHeightMatrix, M_AR,
      Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    dsimp only [M_A]
    simp only [Matrix.of_apply]
    ring
  unfold bsdRegulator
  symm
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_MAR]
  calc (M_A.det : ℝ) * (bsdHeightMatrix W P).det * (M_A.det : ℝ)
      = ((M_A.det : ℝ) ^ 2) * (bsdHeightMatrix W P).det := by ring
    _ = (bsdHeightMatrix W P).det := by rw [hdet_sq_R, one_mul]

end TruthMines.StrongBsdAndTamagawa

end
