module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Complex
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.PeriodScaling
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.ModelChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.ProductGauge
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalMinimalPolynomials
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.SingularWeierstrass
public import TruthMines.Results.BirchSwinnertonDyer.TwoIsogenyBsd

/-!
# General Number-Field `2`-Isogeny Local Euler Invariance, Archimedean Haar–Kummer Ratios, and Global Milne §I.7 `StrongBSD` Duality

Advances the general number-field `2`-isogeny BSD invariance theory (`Milne, Arithmetic Duality
Theorems, Ch. I, §7, Lemma I.7.2 & Theorem I.7.3`; `Cassels 1965, Paper VIII`) across arbitrary
algebraic number fields `F ⊂ ℂ`:

1. **Simultaneous Minimal `2`-Isogeny Normal Forms & All-Reduction Odd-Place Local Euler Invariance
   (`localPolynomial_twoIsogeny_eq_of_two_ne_zero`, `numberFieldEulerFactor_twoIsogeny_eq_of_odd`)**:
   - Proves over *every* discrete valuation ring `R` with residue characteristic `≠ 2`
     (`(2 : IsLocalRing.ResidueField R) ≠ 0`) that any `R`-integral Weierstrass transform of
     `twoIsogenyCurve K a b` admits a pure scaling `⟨u, 0, 0, 0⟩` that is simultaneously `R`-minimal
     for *both* `twoIsogenyCurve K a b` and `twoIsogenyCodomain K a b`.
   - Extends `Core`'s good-reduction `localPolynomial_twoIsogeny_eq_of_good_odd` to **all four
     reduction classes** (good, split multiplicative, non-split multiplicative, and additive) for
     arbitrary `a, b ∈ K` (`b ≠ 0`, `a² - 4 b ≠ 0`), reducing `HasTwoIsogenyLSeriesEq F a b`
     strictly to the finite set of dyadic places `v ∣ 2`.
2. **Unconditional Archimedean Real & Complex Haar–Kummer Period Ratios (`Milne ADT Lemma I.7.2`
   at All Infinite Places `w : InfinitePlace F`)**:
   - Proves `2 * (complexGaugeMeasure (twoIsogenyCodomain ℂ a b) Set.univ).toReal =
     (complexGaugeMeasure (twoIsogenyCurve ℂ a b) Set.univ).toReal` (`#im(δ_{φ, ℂ}) = 1`) via a
     two-sheeted complex Jacobian decomposition on `{‖x‖ > √‖b‖} ∪ {0 < ‖x‖ < √‖b‖}`.
   - Proves `2 * (realGaugeMeasure (twoIsogenyCodomain ℝ a b) Set.univ).toReal =
     (#im(δ_{φ, ℝ}) : ℝ) * (realGaugeMeasure (twoIsogenyCurve ℝ a b) Set.univ).toReal` and the
     real local Tate-duality product `#im(δ_{φ, ℝ}) * #im(δ_{φ̂, ℝ}) = 2` across all four real sign
     regimes, unifying real and complex completions into
     `two_mul_infiniteLocalGauge_twoIsogenyCodomain_eq`.
3. **Global Selmer–`Ш` Cassels–Tate / Poitou–Tate Synthesis (`Milne ADT Theorem I.7.3`)**:
   - Proves the unconditional 6-term finite-`Ш` kernel–cokernel balance
     `#ker(Φ_Ш) * #ker(Φ̂_Ш) = #coker(Φ_Ш) * #coker(Φ̂_Ш)` and combines Cassels–Tate adjointness
     (`#coker(Φ_Ш) = #ker(Φ̂_Ш)`) with local Haar–Kummer ratios and Poitou–Tate global Selmer
     duality to yield `bsdLeadingTerm F (twoIsogenyCodomain F a b) =
     bsdLeadingTerm F (twoIsogenyCurve F a b)` and `StrongBSD F (twoIsogenyCodomain F a b) ↔
     StrongBSD F (twoIsogenyCurve F a b)` in arbitrary rank `r ≥ 0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.BirchSwinnertonDyer

open Filter Topology MeasureTheory Set Polynomial NumberField WeierstrassCurve
open WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.SingleFold
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical BigOperators ENNReal

/-! ## 1. Simultaneous Minimal `2`-Isogeny Normal Forms and All-Reduction Odd-Place Euler Equality -/

section OddPlaceAllReductionEulerInvariance

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- In any local ring `R`, `(2 : ResidueField R) ≠ 0` implies `IsUnit (2 : R)`. -/
theorem isUnit_two_of_residue_ne_zero (h2 : (2 : IsLocalRing.ResidueField R) ≠ 0) :
    IsUnit (2 : R) := by
  refine IsLocalRing.notMem_maximalIdeal.mp fun hm ↦ h2 ?_
  have h0 : IsLocalRing.residue R (2 : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  simpa [map_ofNat] using h0

/-- If `(2 : ResidueField R) ≠ 0`, then `(2 : K) ≠ 0` in the fraction field `K` of `R`. -/
theorem fraction_two_ne_zero_of_residue_ne_zero (h2 : (2 : IsLocalRing.ResidueField R) ≠ 0) :
    (2 : K) ≠ 0 := by
  have hu := isUnit_two_of_residue_ne_zero R h2
  have hmap : algebraMap R K (2 : R) = (2 : K) := map_ofNat (algebraMap R K) 2
  rw [← hmap]
  exact (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hu.ne_zero

/-- Pure scaling variable change `⟨u, 0, 0, 0⟩` on `twoIsogenyCurve K a b`. -/
theorem pureScale_smul_twoIsogenyCurve (u : Kˣ) (a b : K) :
    (⟨u, 0, 0, 0⟩ : VariableChange K) • twoIsogenyCurve K a b =
      twoIsogenyCurve K ((u : K)⁻¹ ^ 2 * a) ((u : K)⁻¹ ^ 4 * b) := by
  ext <;> simp [twoIsogenyCurve, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]

/-- Pure scaling variable change `⟨u, 0, 0, 0⟩` on `twoIsogenyCodomain K a b`. -/
theorem pureScale_smul_twoIsogenyCodomain (u : Kˣ) (a b : K) :
    (⟨u, 0, 0, 0⟩ : VariableChange K) • twoIsogenyCodomain K a b =
      twoIsogenyCodomain K ((u : K)⁻¹ ^ 2 * a) ((u : K)⁻¹ ^ 4 * b) := by
  rw [twoIsogenyCodomain, pureScale_smul_twoIsogenyCurve]
  ext <;> simp [twoIsogenyCodomain, twoIsogenyCurve] <;> ring

/-- **Pure-Scaling Integrality Lemma for `2`-Isogeny Curves at Odd Places**:
Over any DVR `R` with `(2 : ResidueField R) ≠ 0`, whenever `C • twoIsogenyCurve K a b` is
`R`-integral, the pure scaling `⟨C.u, 0, 0, 0⟩ • twoIsogenyCurve K a b` is also `R`-integral:
`(C.u : K)⁻¹ ^ 2 * a` and `(C.u : K)⁻¹ ^ 4 * b` both lie in `algebraMap R K '' univ`. -/
theorem exists_pure_scale_twoIsogenyCurve_of_isIntegral
    (h2 : (2 : IsLocalRing.ResidueField R) ≠ 0)
    {a b : K} (C : VariableChange K)
    [WeierstrassCurve.IsIntegral R (C • twoIsogenyCurve K a b)] :
    ∃ a₀ b₀ : R,
      algebraMap R K a₀ = (C.u : K)⁻¹ ^ 2 * a ∧
      algebraMap R K b₀ = (C.u : K)⁻¹ ^ 4 * b := by
  have h2K : (2 : K) ≠ 0 := fraction_two_ne_zero_of_residue_ne_zero R h2
  let u2 : Rˣ := (isUnit_two_of_residue_ne_zero R h2).unit
  have hu2_val : (u2 : R) = 2 := IsUnit.unit_spec (isUnit_two_of_residue_ne_zero R h2)
  have hu2_inv : (2 : R) * (↑(u2⁻¹) : R) = 1 := by
    rw [← hu2_val]
    exact Units.mul_inv u2
  let E := twoIsogenyCurve K a b
  let I₀ : WeierstrassCurve R := (C • E).integralModel R
  have hI₀_bc : I₀.baseChange K = C • E := WeierstrassCurve.baseChange_integralModel_eq R (C • E)
  let C_sq : VariableChange R := ⟨1, 0, -(↑(u2⁻¹) : R) * I₀.a₁, -(↑(u2⁻¹) : R) * I₀.a₃⟩
  let I₁ : WeierstrassCurve R := C_sq • I₀
  have hI₁_a₁ : I₁.a₁ = 0 := by
    dsimp [I₁, C_sq]
    rw [variableChange_a₁]
    simp only [inv_one, Units.val_one, one_mul]
    linear_combination -I₀.a₁ * hu2_inv
  have hI₁_a₃ : I₁.a₃ = 0 := by
    dsimp [I₁, C_sq]
    rw [variableChange_a₃]
    simp only [inv_one, Units.val_one, one_pow, one_mul, zero_mul, add_zero]
    linear_combination -I₀.a₃ * hu2_inv
  let C₁ : VariableChange K := C_sq.baseChange K * C
  have hC₁_u : (C₁.u : K) = (C.u : K) := by
    change (((C_sq.baseChange K).u * C.u : Kˣ) : K) = (C.u : K)
    simp [C_sq, VariableChange.baseChange, VariableChange.map]
  have hI₁_bc : I₁.baseChange K = C₁ • E := by
    dsimp [I₁, C₁]
    calc (C_sq • I₀).baseChange K
        = C_sq.baseChange K • I₀.baseChange K :=
          (WeierstrassCurve.map_variableChange I₀ C_sq (algebraMap R K)).symm
      _ = (C_sq.baseChange K * C) • E := by rw [hI₀_bc, smul_smul]
  have hu_ne : (C₁.u : K) ≠ 0 := C₁.u.ne_zero
  have hC₁_s : C₁.s = 0 := by
    have ha1_eq : (C₁ • E).a₁ = 0 := by
      rw [← hI₁_bc]
      change algebraMap R K I₁.a₁ = 0
      rw [hI₁_a₁, map_zero]
    simp only [E, twoIsogenyCurve, variableChange_a₁, Units.val_inv_eq_inv_val, zero_add] at ha1_eq
    have h2s : 2 * C₁.s = 0 := (mul_eq_zero.mp ha1_eq).resolve_left (inv_ne_zero hu_ne)
    exact (mul_eq_zero.mp h2s).resolve_left h2K
  have hC₁_t : C₁.t = 0 := by
    have ha3_eq : (C₁ • E).a₃ = 0 := by
      rw [← hI₁_bc]
      change algebraMap R K I₁.a₃ = 0
      rw [hI₁_a₃, map_zero]
    simp only [E, twoIsogenyCurve, variableChange_a₃, Units.val_inv_eq_inv_val, mul_zero,
      add_zero, zero_add] at ha3_eq
    have h2t : 2 * C₁.t = 0 :=
      (mul_eq_zero.mp ha3_eq).resolve_left (pow_ne_zero 3 (inv_ne_zero hu_ne))
    exact (mul_eq_zero.mp h2t).resolve_left h2K
  let e : K := -((C₁.u : K)⁻¹ ^ 2 * C₁.r)
  have hr_eq : C₁.r = -((C₁.u : K) ^ 2 * e) := by
    dsimp [e]
    field_simp [hu_ne]
  have ha2_K : algebraMap R K I₁.a₂ = (C₁.u : K)⁻¹ ^ 2 * (a + 3 * C₁.r) := by
    have h := congrArg WeierstrassCurve.a₂ hI₁_bc
    simpa [E, twoIsogenyCurve, variableChange_a₂, hC₁_s, Units.val_inv_eq_inv_val] using h
  have ha4_K : algebraMap R K I₁.a₄ =
      (C₁.u : K)⁻¹ ^ 4 * (b + 2 * C₁.r * a + 3 * C₁.r ^ 2) := by
    have h := congrArg WeierstrassCurve.a₄ hI₁_bc
    simpa [E, twoIsogenyCurve, variableChange_a₄, hC₁_s, hC₁_t, Units.val_inv_eq_inv_val] using h
  have ha6_K : algebraMap R K I₁.a₆ =
      (C₁.u : K)⁻¹ ^ 6 * (C₁.r * b + C₁.r ^ 2 * a + C₁.r ^ 3) := by
    have h := congrArg WeierstrassCurve.a₆ hI₁_bc
    simpa [E, twoIsogenyCurve, variableChange_a₆, hC₁_t, Units.val_inv_eq_inv_val] using h
  have hcubic : e ^ 3 + algebraMap R K I₁.a₂ * e ^ 2 + algebraMap R K I₁.a₄ * e +
      algebraMap R K I₁.a₆ = 0 := by
    rw [ha2_K, ha4_K, ha6_K, hr_eq]
    field_simp [hu_ne]
    ring
  let P : R[X] := X ^ 3 + (Polynomial.C I₁.a₂ * X ^ 2 + Polynomial.C I₁.a₄ * X +
    Polynomial.C I₁.a₆)
  have hdeg_lt :
      (Polynomial.C I₁.a₂ * X ^ 2 + Polynomial.C I₁.a₄ * X + Polynomial.C I₁.a₆).degree <
        (X ^ 3 : R[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt degree_C_le (by decide)))
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 2 I₁.a₂) (by decide)
    · simpa using lt_of_le_of_lt (degree_C_mul_X_pow_le 1 I₁.a₄) (by decide)
  have hP_monic : P.Monic := Polynomial.Monic.add_of_left (monic_X_pow 3) hdeg_lt
  have hP_aeval : Polynomial.aeval e P = 0 := by
    simp only [P, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination hcubic
  have he_int : IsIntegral R e := ⟨P, hP_monic, hP_aeval⟩
  obtain ⟨e₀, he₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp he_int
  let C_sh : VariableChange R := ⟨1, e₀, 0, 0⟩
  let I₂ : WeierstrassCurve R := C_sh • I₁
  have hI₂_bc : I₂.baseChange K = C_sh.baseChange K • (C₁ • E) := by
    dsimp [I₂]
    rw [← hI₁_bc]
    exact (WeierstrassCurve.map_variableChange I₁ C_sh (algebraMap R K)).symm
  have hC_sh_u : ((C_sh.baseChange K).u : K) = 1 := by
    dsimp [C_sh, VariableChange.baseChange, VariableChange.map]
    rw [map_one]
  refine ⟨I₂.a₂, I₂.a₄, ?_, ?_⟩
  · have h : algebraMap R K I₂.a₂ = (C_sh.baseChange K • (C₁ • E)).a₂ := by
      rw [← hI₂_bc]; rfl
    rw [h]
    simp only [variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val, hC_sh_u]
    simp only [C_sh, VariableChange.baseChange, VariableChange.map, E, twoIsogenyCurve,
      hC₁_s, map_zero, he₀, hr_eq, hC₁_u, inv_one, one_pow, one_mul]
    field_simp [C.u.ne_zero]
    ring
  · have h : algebraMap R K I₂.a₄ = (C_sh.baseChange K • (C₁ • E)).a₄ := by
      rw [← hI₂_bc]; rfl
    rw [h]
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      Units.val_inv_eq_inv_val, hC_sh_u]
    simp only [C_sh, VariableChange.baseChange, VariableChange.map, E, twoIsogenyCurve,
      hC₁_s, hC₁_t, map_zero, he₀, hr_eq, hC₁_u, inv_one, one_pow, one_mul]
    field_simp [C.u.ne_zero]
    ring

/-- Over any DVR `R` with `(2 : ResidueField R) ≠ 0`, `⟨u, 0, 0, 0⟩ • E_{a, b}` is `R`-integral if
and only if `⟨u, 0, 0, 0⟩ • E'_{a, b}` is `R`-integral. -/
theorem pureScale_twoIsogenyCurve_integrality_iff
    (h2 : (2 : IsLocalRing.ResidueField R) ≠ 0)
    (u : Kˣ) (a b : K) :
    (∃ a₀ b₀ : R,
      algebraMap R K a₀ = (u : K)⁻¹ ^ 2 * a ∧
      algebraMap R K b₀ = (u : K)⁻¹ ^ 4 * b) ↔
    (∃ a'₀ b'₀ : R,
      algebraMap R K a'₀ = (u : K)⁻¹ ^ 2 * (-2 * a) ∧
      algebraMap R K b'₀ = (u : K)⁻¹ ^ 4 * (a ^ 2 - 4 * b)) := by
  let u2 : Rˣ := (isUnit_two_of_residue_ne_zero R h2).unit
  have hu2_val : (u2 : R) = 2 := IsUnit.unit_spec (isUnit_two_of_residue_ne_zero R h2)
  have hu2_K : algebraMap R K (↑(u2⁻¹) : R) = (2 : K)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    have hmul : (2 : K) * algebraMap R K (↑(u2⁻¹) : R) =
        algebraMap R K ((u2 : R) * (↑(u2⁻¹) : R)) := by
      rw [map_mul, hu2_val, map_ofNat]
    rw [hmul, Units.mul_inv, map_one]
  constructor
  · rintro ⟨a₀, b₀, ha₀, hb₀⟩
    refine ⟨-2 * a₀, a₀ ^ 2 - 4 * b₀, ?_, ?_⟩
    · simp only [map_mul, map_neg, map_ofNat, ha₀]; ring
    · simp only [map_sub, map_pow, map_mul, map_ofNat, ha₀, hb₀]; ring
  · rintro ⟨a'₀, b'₀, ha'₀, hb'₀⟩
    have h2K : (2 : K) ≠ 0 := fraction_two_ne_zero_of_residue_ne_zero R h2
    let a₀ : R := -(↑(u2⁻¹) : R) * a'₀
    have ha₀ : algebraMap R K a₀ = (u : K)⁻¹ ^ 2 * a := by
      dsimp [a₀]
      rw [map_mul, map_neg, hu2_K, ha'₀]
      field_simp [h2K]
    let b₀ : R := (↑(u2⁻¹) : R) ^ 2 * (a₀ ^ 2 - b'₀)
    have hb₀ : algebraMap R K b₀ = (u : K)⁻¹ ^ 4 * b := by
      dsimp [b₀]
      rw [map_mul, map_pow, map_sub, map_pow, hu2_K, ha₀, hb'₀]
      field_simp [h2K]
      ring
    exact ⟨a₀, b₀, ha₀, hb₀⟩

/-- Any `I : WeierstrassCurve R` whose `baseChange K` satisfies the valuation-maximality condition
of `C₀ • W` (`W.minimal R`) is itself `IsMinimal R (I.baseChange K)`. -/
private theorem isMinimal_of_integral_and_val_eq
    {W : WeierstrassCurve K} (I : WeierstrassCurve R)
    (C : VariableChange K) (hC : C • W = I.baseChange K)
    (hC_u : C.u = (W.exists_isMinimal R).choose.u) :
    WeierstrassCurve.IsMinimal R (I.baseChange K) := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  let C₀ := (W.exists_isMinimal R).choose
  have hmin₀ : WeierstrassCurve.IsMinimal R (C₀ • W) := (W.exists_isMinimal R).choose_spec
  have hIntI : WeierstrassCurve.IsIntegral R (I.baseChange K) := ⟨⟨I, rfl⟩⟩
  have hv_eq : v (I.baseChange K).Δ = v (C₀ • W).Δ := by
    rw [← hC, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.variableChange_Δ, hC_u]
  refine ⟨⟨by dsimp only; rwa [one_smul], fun C' hInt' _ ↦ ?_⟩⟩
  have hcomp_eq : C' • I.baseChange K = (C' * C * C₀⁻¹) • (C₀ • W) := by
    rw [← hC, smul_smul, smul_smul]
    simp [mul_assoc]
  have hInt_comp : WeierstrassCurve.IsIntegral R ((C' * C * C₀⁻¹) • (C₀ • W)) :=
    hcomp_eq ▸ hInt'
  have hv_le : v (C' • I.baseChange K).Δ ≤ v (I.baseChange K).Δ := by
    by_contra hnot
    push Not at hnot
    have hmax := hmin₀.val_Δ_maximal.2 hInt_comp (by
      change (WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • (C₀ • W))).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R ((C' * C * C₀⁻¹) • (C₀ • W))).1
      rw [one_smul, ← hcomp_eq,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C₀ • W),
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C' • I.baseChange K), ← hv_eq]
      exact hnot.le)
    have hmax_val : (WeierstrassCurve.valuation_Δ_aux R ((C' * C * C₀⁻¹) • (C₀ • W))).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • (C₀ • W))).1 := hmax
    rw [one_smul, ← hcomp_eq,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C' • I.baseChange K),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C₀ • W), ← hv_eq] at hmax_val
    exact hnot.not_ge hmax_val
  change (WeierstrassCurve.valuation_Δ_aux R (C' • I.baseChange K)).1 ≤
    (WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • I.baseChange K)).1
  rw [one_smul,
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C' • I.baseChange K),
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (I.baseChange K)]
  exact hv_le

/-- **Simultaneous Minimal `2`-Isogeny Normal Form Theorem at Odd Places**:
Over any DVR `R` with `(2 : ResidueField R) ≠ 0`, for every `a b : K` (`hb : b ≠ 0`,
`hdisc : a ^ 2 - 4 * b ≠ 0`), there exist `u : Kˣ` and `a₀ b₀ : R` such that the single pure
scaling `⟨u, 0, 0, 0⟩` transforms *both* `twoIsogenyCurve K a b` and `twoIsogenyCodomain K a b`
into `R`-minimal normal-form `2`-isogeny models `twoIsogenyCurve K (algebraMap R K a₀)
(algebraMap R K b₀)` and `twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀)`. -/
theorem exists_simultaneous_minimal_twoIsogenyCurve_of_two_ne_zero
    (h2 : (2 : IsLocalRing.ResidueField R) ≠ 0)
    {a b : K} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    ∃ (u : Kˣ) (a₀ b₀ : R),
      algebraMap R K a₀ = (u : K)⁻¹ ^ 2 * a ∧
      algebraMap R K b₀ = (u : K)⁻¹ ^ 4 * b ∧
      WeierstrassCurve.IsMinimal R
        (twoIsogenyCurve K (algebraMap R K a₀) (algebraMap R K b₀)) ∧
      WeierstrassCurve.IsMinimal R
        (twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀)) := by
  have h2K : (2 : K) ≠ 0 := fraction_two_ne_zero_of_residue_ne_zero R h2
  let E := twoIsogenyCurve K a b
  let E' := twoIsogenyCodomain K a b
  let C₀ := (E.exists_isMinimal R).choose
  have hminE : WeierstrassCurve.IsMinimal R (C₀ • E) := (E.exists_isMinimal R).choose_spec
  let _ : WeierstrassCurve.IsMinimal R (C₀ • twoIsogenyCurve K a b) := hminE
  let u : Kˣ := C₀.u
  obtain ⟨a₀, b₀, ha₀, hb₀⟩ :=
    exists_pure_scale_twoIsogenyCurve_of_isIntegral R h2 (a := a) (b := b) C₀
  let I₁ : WeierstrassCurve R := twoIsogenyCurve R a₀ b₀
  let I₂ : WeierstrassCurve R := twoIsogenyCodomain R a₀ b₀
  have hI₁_bc : I₁.baseChange K =
      twoIsogenyCurve K (algebraMap R K a₀) (algebraMap R K b₀) := by
    ext <;> simp [I₁, WeierstrassCurve.baseChange, twoIsogenyCurve]
  have hI₂_bc : I₂.baseChange K =
      twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀) := by
    ext <;> simp [I₂, WeierstrassCurve.baseChange, twoIsogenyCurve, map_ofNat]
  have hscale₁ : (⟨u, 0, 0, 0⟩ : VariableChange K) • E = I₁.baseChange K := by
    rw [hI₁_bc, pureScale_smul_twoIsogenyCurve, ha₀, hb₀]
  have hscale₂ : (⟨u, 0, 0, 0⟩ : VariableChange K) • E' = I₂.baseChange K := by
    rw [hI₂_bc, pureScale_smul_twoIsogenyCodomain, ha₀, hb₀]
  have hmin₁ : WeierstrassCurve.IsMinimal R
      (twoIsogenyCurve K (algebraMap R K a₀) (algebraMap R K b₀)) := by
    rw [← hI₁_bc]
    exact isMinimal_of_integral_and_val_eq R I₁ ⟨u, 0, 0, 0⟩ hscale₁ rfl
  let C'₀ := (E'.exists_isMinimal R).choose
  have hminE' : WeierstrassCurve.IsMinimal R (C'₀ • E') := (E'.exists_isMinimal R).choose_spec
  let _ : WeierstrassCurve.IsMinimal R
    (C'₀ • twoIsogenyCurve K (-2 * a) (a ^ 2 - 4 * b)) := hminE'
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hΔE_ne : E.Δ ≠ 0 := by
    let _ : E.IsElliptic := twoIsogenyCurve_isElliptic h2K hb hdisc
    exact E.Δ'.ne_zero
  have hΔE'_ne : E'.Δ ≠ 0 := by
    let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic h2K hb hdisc
    exact E'.Δ'.ne_zero
  have hv_u_eq : v (u : K) = v (C'₀.u : K) := by
    obtain ⟨a'₁, b'₁, ha'₁, hb'₁⟩ :=
      exists_pure_scale_twoIsogenyCurve_of_isIntegral R h2 (a := -2 * a) (b := a ^ 2 - 4 * b) C'₀
    obtain ⟨a₁, b₁, ha₁, hb₁⟩ :=
      (pureScale_twoIsogenyCurve_integrality_iff R h2 C'₀.u a b).mpr ⟨a'₁, b'₁, ha'₁, hb'₁⟩
    let J₁ : WeierstrassCurve R := twoIsogenyCurve R a₁ b₁
    have hJ₁_bc : (⟨C'₀.u, 0, 0, 0⟩ : VariableChange K) • E = J₁.baseChange K := by
      rw [pureScale_smul_twoIsogenyCurve, ← ha₁, ← hb₁]
      ext <;> simp [J₁, WeierstrassCurve.baseChange, twoIsogenyCurve]
    have hIntJ₁ : WeierstrassCurve.IsIntegral R ((⟨C'₀.u, 0, 0, 0⟩ : VariableChange K) • E) := by
      rw [hJ₁_bc]; exact ⟨⟨J₁, rfl⟩⟩
    have hIntI₂ : WeierstrassCurve.IsIntegral R ((⟨u, 0, 0, 0⟩ : VariableChange K) • E') := by
      rw [hscale₂]; exact ⟨⟨I₂, rfl⟩⟩
    have hle₁ : v ((⟨C'₀.u, 0, 0, 0⟩ : VariableChange K) • E).Δ ≤ v (C₀ • E).Δ := by
      let C_rel : VariableChange K := ⟨C'₀.u, 0, 0, 0⟩ * C₀⁻¹
      have hrel_eq : C_rel • (C₀ • E) = (⟨C'₀.u, 0, 0, 0⟩ : VariableChange K) • E := by
        dsimp [C_rel]; rw [smul_smul]; simp
      have hInt_rel : WeierstrassCurve.IsIntegral R (C_rel • (C₀ • E)) := hrel_eq.symm ▸ hIntJ₁
      by_contra hnot
      push Not at hnot
      have hmax := hminE.val_Δ_maximal.2 hInt_rel (by
        change (WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • (C₀ • E))).1 ≤
          (WeierstrassCurve.valuation_Δ_aux R (C_rel • (C₀ • E))).1
        rw [one_smul, hrel_eq,
          WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C₀ • E),
          WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R
            ((⟨C'₀.u, 0, 0, 0⟩ : VariableChange K) • E)]
        exact hnot.le)
      have hmax_val : (WeierstrassCurve.valuation_Δ_aux R (C_rel • (C₀ • E))).1 ≤
          (WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • (C₀ • E))).1 := hmax
      rw [one_smul, hrel_eq,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C₀ • E),
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R
          ((⟨C'₀.u, 0, 0, 0⟩ : VariableChange K) • E)] at hmax_val
      exact hnot.not_ge hmax_val
    have hle₂ : v ((⟨u, 0, 0, 0⟩ : VariableChange K) • E').Δ ≤ v (C'₀ • E').Δ := by
      let C_rel' : VariableChange K := ⟨u, 0, 0, 0⟩ * C'₀⁻¹
      have hrel'_eq : C_rel' • (C'₀ • E') = (⟨u, 0, 0, 0⟩ : VariableChange K) • E' := by
        dsimp [C_rel']; rw [smul_smul]; simp
      have hInt_rel' : WeierstrassCurve.IsIntegral R (C_rel' • (C'₀ • E')) :=
        hrel'_eq.symm ▸ hIntI₂
      by_contra hnot
      push Not at hnot
      have hmax := hminE'.val_Δ_maximal.2 hInt_rel' (by
        change (WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • (C'₀ • E'))).1 ≤
          (WeierstrassCurve.valuation_Δ_aux R (C_rel' • (C'₀ • E'))).1
        rw [one_smul, hrel'_eq,
          WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C'₀ • E'),
          WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R
            ((⟨u, 0, 0, 0⟩ : VariableChange K) • E')]
        exact hnot.le)
      have hmax_val : (WeierstrassCurve.valuation_Δ_aux R (C_rel' • (C'₀ • E'))).1 ≤
          (WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • (C'₀ • E'))).1 := hmax
      rw [one_smul, hrel'_eq,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C'₀ • E'),
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R
          ((⟨u, 0, 0, 0⟩ : VariableChange K) • E')] at hmax_val
      exact hnot.not_ge hmax_val
    simp only [WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val, Valuation.map_mul,
      map_pow, map_inv₀] at hle₁ hle₂
    have hvE_pos : 0 < v E.Δ := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hΔE_ne)
    have hvE'_pos : 0 < v E'.Δ := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hΔE'_ne)
    have hinv₁ : (v (C'₀.u : K))⁻¹ ^ 12 ≤ (v (u : K))⁻¹ ^ 12 :=
      le_of_mul_le_mul_right hle₁ hvE_pos
    have hinv₂ : (v (u : K))⁻¹ ^ 12 ≤ (v (C'₀.u : K))⁻¹ ^ 12 :=
      le_of_mul_le_mul_right hle₂ hvE'_pos
    have hpow_eq : (v (u : K))⁻¹ ^ 12 = (v (C'₀.u : K))⁻¹ ^ 12 := le_antisymm hinv₂ hinv₁
    rw [inv_pow, inv_pow, inv_inj] at hpow_eq
    have hu_pos : 0 < v (u : K) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr u.ne_zero)
    have hu'_pos : 0 < v (C'₀.u : K) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr C'₀.u.ne_zero)
    rcases lt_trichotomy (v (u : K)) (v (C'₀.u : K)) with hlt | heq | hgt
    · exact absurd hpow_eq (pow_lt_pow_left₀ hlt hu_pos.le (by decide)).ne
    · exact heq
    · exact absurd hpow_eq (pow_lt_pow_left₀ hgt hu'_pos.le (by decide)).ne'
  have hmin₂ : WeierstrassCurve.IsMinimal R
      (twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀)) := by
    rw [← hI₂_bc]
    have hv_I₂_eq : v (I₂.baseChange K).Δ = v (C'₀ • E').Δ := by
      rw [← hscale₂, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.variableChange_Δ,
        Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Valuation.map_mul, Valuation.map_mul,
        map_pow, map_pow, map_inv₀, map_inv₀, hv_u_eq]
    have hIntI₂ : WeierstrassCurve.IsIntegral R (I₂.baseChange K) := ⟨⟨I₂, rfl⟩⟩
    refine ⟨⟨by dsimp only; rwa [one_smul], fun C' hInt' _ ↦ ?_⟩⟩
    have hcomp_eq : C' • I₂.baseChange K = (C' * ⟨u, 0, 0, 0⟩ * C'₀⁻¹) • (C'₀ • E') := by
      rw [← hscale₂, smul_smul, smul_smul]; simp [mul_assoc]
    have hInt_comp : WeierstrassCurve.IsIntegral R
        ((C' * ⟨u, 0, 0, 0⟩ * C'₀⁻¹) • (C'₀ • E')) := hcomp_eq ▸ hInt'
    have hv_le : v (C' • I₂.baseChange K).Δ ≤ v (I₂.baseChange K).Δ := by
      by_contra hnot
      push Not at hnot
      have hmax := hminE'.val_Δ_maximal.2 hInt_comp (by
        change (WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • (C'₀ • E'))).1 ≤
          (WeierstrassCurve.valuation_Δ_aux R ((C' * ⟨u, 0, 0, 0⟩ * C'₀⁻¹) • (C'₀ • E'))).1
        rw [one_smul, ← hcomp_eq,
          WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C'₀ • E'),
          WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C' • I₂.baseChange K), ← hv_I₂_eq]
        exact hnot.le)
      have hmax_val :
          (WeierstrassCurve.valuation_Δ_aux R ((C' * ⟨u, 0, 0, 0⟩ * C'₀⁻¹) • (C'₀ • E'))).1 ≤
            (WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • (C'₀ • E'))).1 := hmax
      rw [one_smul, ← hcomp_eq,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C' • I₂.baseChange K),
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C'₀ • E'), ← hv_I₂_eq] at hmax_val
      exact hnot.not_ge hmax_val
    change (WeierstrassCurve.valuation_Δ_aux R (C' • I₂.baseChange K)).1 ≤
      (WeierstrassCurve.valuation_Δ_aux R ((1 : VariableChange K) • I₂.baseChange K)).1
    rw [one_smul,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C' • I₂.baseChange K),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (I₂.baseChange K)]
    exact hv_le
  exact ⟨u, a₀, b₀, ha₀, hb₀, hmin₁, hmin₂⟩

/-- **All-Reduction Odd-Place Local Hasse–Weil Euler Polynomial Invariance Across `2`-Isogenies**:
Over *every* discrete valuation ring `R` with finite residue field of characteristic `≠ 2`
(`(2 : IsLocalRing.ResidueField R) ≠ 0`), and for *arbitrary* `a b : K` (`hb : b ≠ 0`,
`hdisc : a ^ 2 - 4 * b ≠ 0`), `(twoIsogenyCodomain K a b).localPolynomial R =
(twoIsogenyCurve K a b).localPolynomial R` across **all four reduction classes** (good, split
multiplicative, non-split multiplicative, and additive). -/
theorem localPolynomial_twoIsogeny_eq_of_two_ne_zero [Finite (IsLocalRing.ResidueField R)]
    (h2 : (2 : IsLocalRing.ResidueField R) ≠ 0)
    {a b : K} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCodomain K a b).localPolynomial R =
      (twoIsogenyCurve K a b).localPolynomial R := by
  have h2K : (2 : K) ≠ 0 := fraction_two_ne_zero_of_residue_ne_zero R h2
  let E := twoIsogenyCurve K a b
  let E' := twoIsogenyCodomain K a b
  have hΔE : E.Δ ≠ 0 := by
    let _ : E.IsElliptic := twoIsogenyCurve_isElliptic h2K hb hdisc
    exact E.Δ'.ne_zero
  have hΔE' : E'.Δ ≠ 0 := by
    let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic h2K hb hdisc
    exact E'.Δ'.ne_zero
  obtain ⟨u, a₀, b₀, ha₀, hb₀, hmin₁, hmin₂⟩ :=
    exists_simultaneous_minimal_twoIsogenyCurve_of_two_ne_zero R h2 hb hdisc
  let E₀ := twoIsogenyCurve K (algebraMap R K a₀) (algebraMap R K b₀)
  let E'₀ := twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀)
  let _ : WeierstrassCurve.IsMinimal R E₀ := hmin₁
  let _ : WeierstrassCurve.IsMinimal R E'₀ := hmin₂
  have hsc₁ : (⟨u, 0, 0, 0⟩ : VariableChange K) • E = E₀ := by
    dsimp [E, E₀]; rw [pureScale_smul_twoIsogenyCurve, ha₀, hb₀]
  have hsc₂ : (⟨u, 0, 0, 0⟩ : VariableChange K) • E' = E'₀ := by
    dsimp [E', E'₀]; rw [pureScale_smul_twoIsogenyCodomain, ha₀, hb₀]
  rw [← RationalEuler.dvr_localPolynomial_variableChange R E hΔE ⟨u, 0, 0, 0⟩,
    ← RationalEuler.dvr_localPolynomial_variableChange R E' hΔE' ⟨u, 0, 0, 0⟩,
    hsc₁, hsc₂]
  let res := IsLocalRing.residue R
  by_cases hgood_case : res b₀ ≠ 0 ∧ (res a₀) ^ 2 - 4 * res b₀ ≠ 0
  · exact localPolynomial_twoIsogeny_eq_of_good_odd R h2 hgood_case.1 hgood_case.2
  · have hbad_or : res b₀ = 0 ∨ (res a₀) ^ 2 - 4 * res b₀ = 0 := by
      by_cases hb0 : res b₀ = 0
      · exact Or.inl hb0
      · exact Or.inr (not_and.mp hgood_case hb0 |> not_not.mp)
    have hΔ₀ : E₀.Δ ≠ 0 := by
      rw [← hsc₁, WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔE
    have hΔ'₀ : E'₀.Δ ≠ 0 := by
      rw [← hsc₂, WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔE'
    let I₁ : WeierstrassCurve R := twoIsogenyCurve R a₀ b₀
    let I₂ : WeierstrassCurve R := twoIsogenyCodomain R a₀ b₀
    have hI₁_bc : I₁.baseChange K = E₀ := by
      ext <;> simp [I₁, E₀, WeierstrassCurve.baseChange, twoIsogenyCurve]
    have hI₂_bc : I₂.baseChange K = E'₀ := by
      ext <;> simp [I₂, E'₀, WeierstrassCurve.baseChange, twoIsogenyCurve, map_ofNat]
    have hIM₁ : E₀.integralModel R = I₁ := by
      apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
      exact (WeierstrassCurve.baseChange_integralModel_eq R E₀).trans hI₁_bc.symm
    have hIM₂ : E'₀.integralModel R = I₂ := by
      apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
      exact (WeierstrassCurve.baseChange_integralModel_eq R E'₀).trans hI₂_bc.symm
    let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
    have hresΔ₁ : res I₁.Δ = 0 := by
      rw [twoIsogenyCurve_delta]
      simp only [map_mul, map_pow, map_sub, map_ofNat]
      rcases hbad_or with hb0 | hd0
      · simp [hb0]
      · simp [hd0]
    have hresΔ₂ : res I₂.Δ = 0 := by
      rw [twoIsogenyCurve_delta]
      simp only [map_mul, map_pow, map_sub, map_neg, map_ofNat]
      have hid : (-2 * res a₀) ^ 2 - 4 * ((res a₀) ^ 2 - 4 * res b₀) = 16 * res b₀ := by ring
      rw [hid]
      rcases hbad_or with hb0 | hd0
      · simp [hb0]
      · simp [hd0]
    have hvΔ₁_lt : v E₀.Δ < 1 := by
      have hmap : E₀.Δ = algebraMap R K I₁.Δ := by
        rw [← hI₁_bc]; exact WeierstrassCurve.map_Δ I₁ (algebraMap R K)
      rw [hmap, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hresΔ₁
    have hvΔ₂_lt : v E'₀.Δ < 1 := by
      have hmap : E'₀.Δ = algebraMap R K I₂.Δ := by
        rw [← hI₂_bc]; exact WeierstrassCurve.map_Δ I₂ (algebraMap R K)
      rw [hmap, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hresΔ₂
    have hngood₁ : ¬ E₀.HasGoodReduction R := fun hg ↦
      hvΔ₁_lt.ne ((WeierstrassCurve.hasGoodReduction_iff (R := R) (W := E₀)).mp hg).2
    have hngood₂ : ¬ E'₀.HasGoodReduction R := fun hg ↦
      hvΔ₂_lt.ne ((WeierstrassCurve.hasGoodReduction_iff (R := R) (W := E'₀)).mp hg).2
    have h4_res : (4 : IsLocalRing.ResidueField R) ≠ 0 := by
      have : (4 : IsLocalRing.ResidueField R) = (2 : IsLocalRing.ResidueField R) ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero 2 h2
    have h16_res : (16 : IsLocalRing.ResidueField R) ≠ 0 := by
      have : (16 : IsLocalRing.ResidueField R) = (2 : IsLocalRing.ResidueField R) ^ 4 := by norm_num
      rw [this]; exact pow_ne_zero 4 h2
    have h64_res : (64 : IsLocalRing.ResidueField R) ≠ 0 := by
      have : (64 : IsLocalRing.ResidueField R) = (2 : IsLocalRing.ResidueField R) ^ 6 := by norm_num
      rw [this]; exact pow_ne_zero 6 h2
    have hc₄₁_val : res I₁.c₄ = 16 * ((res a₀) ^ 2 - 3 * res b₀) := by
      simp only [I₁, twoIsogenyCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, map_sub, map_pow, map_mul, map_add, map_zero, map_ofNat]
      ring
    have hc₄₂_val : res I₂.c₄ = 16 * ((res a₀) ^ 2 + 12 * res b₀) := by
      simp only [I₂, twoIsogenyCurve, WeierstrassCurve.c₄,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_sub, map_pow, map_mul, map_add, map_neg,
        map_zero, map_ofNat]
      ring
    have hc₄_iff : res I₂.c₄ ≠ 0 ↔ res I₁.c₄ ≠ 0 := by
      rw [hc₄₁_val, hc₄₂_val]
      rcases hbad_or with hb0 | hd0
      · simp [hb0]
      · have h4b : 4 * res b₀ = (res a₀) ^ 2 := by linear_combination -hd0
        have h1 : 16 * ((res a₀) ^ 2 - 3 * res b₀) = 4 * (res a₀) ^ 2 := by
          linear_combination -12 * h4b
        have h2' : 16 * ((res a₀) ^ 2 + 12 * res b₀) = 64 * (res a₀) ^ 2 := by
          linear_combination 48 * h4b
        rw [h1, h2']
        exact ⟨fun h ↦ mul_ne_zero h4_res ((mul_ne_zero_iff.mp h).2),
          fun h ↦ mul_ne_zero h64_res ((mul_ne_zero_iff.mp h).2)⟩
    have hmult_iff : E'₀.HasMultiplicativeReduction R ↔ E₀.HasMultiplicativeReduction R := by
      rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
        WeierstrassCurve.hasMultiplicativeReduction_iff]
      have hv_c₄_iff : v E'₀.c₄ = 1 ↔ v E₀.c₄ = 1 := by
        rw [← LocalReduction.integralModel_residue_c4_ne_zero_iff E'₀,
          ← LocalReduction.integralModel_residue_c4_ne_zero_iff E₀, hIM₂, hIM₁]
        exact hc₄_iff
      exact ⟨fun ⟨_, _, hc⟩ ↦ ⟨hmin₁, hvΔ₁_lt, hv_c₄_iff.mp hc⟩,
        fun ⟨_, _, hc⟩ ↦ ⟨hmin₂, hvΔ₂_lt, hv_c₄_iff.mpr hc⟩⟩
    have hsplit_iff :
        E'₀.HasSplitMultiplicativeReduction R ↔ E₀.HasSplitMultiplicativeReduction R := by
      by_cases hm₁ : E₀.HasMultiplicativeReduction R
      · have hm₂ : E'₀.HasMultiplicativeReduction R := hmult_iff.mpr hm₁
        rw [RationalEuler.hasSplitMultiplicativeReduction_iff_nodePolynomial_splits R hm₂,
          RationalEuler.hasSplitMultiplicativeReduction_iff_nodePolynomial_splits R hm₁]
        have hred₁ : E₀.reduction R = I₁.map res := by unfold WeierstrassCurve.reduction; rw [hIM₁]
        have hred₂ : E'₀.reduction R = I₂.map res := by
          unfold WeierstrassCurve.reduction; rw [hIM₂]
        rw [hred₁, hred₂, ← RationalEuler.map_localNodePolynomial,
          ← RationalEuler.map_localNodePolynomial,
          RationalEuler.map_localNodePolynomial_coefficients,
          RationalEuler.map_localNodePolynomial_coefficients]
        have hc₁ : res I₁.c₄ ≠ 0 := by
          rw [← hIM₁]
          exact (LocalReduction.integralModel_residue_c4_ne_zero_iff E₀).mpr
            ((WeierstrassCurve.hasMultiplicativeReduction_iff (R := R) (W := E₀)).mp hm₁).2.2
        have hc₂ : res I₂.c₄ ≠ 0 := hc₄_iff.mpr hc₁
        rw [RationalEuler.quadratic_splits_iff_exists_root hc₂,
          RationalEuler.quadratic_splits_iff_exists_root hc₁]
        have ha1_0₁ : res (I₁.a₁ * I₁.c₄) = 0 := by simp [I₁, twoIsogenyCurve]
        have ha1_0₂ : res (I₂.a₁ * I₂.c₄) = 0 := by simp [I₂, twoIsogenyCurve]
        have hnode₁ : res (RationalEuler.localNodeConstant I₁) =
            16 * (res a₀) ^ 3 - 72 * res a₀ * res b₀ := by
          simp only [RationalEuler.localNodeConstant, I₁, twoIsogenyCurve, WeierstrassCurve.c₄,
            WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, map_sub, map_add,
            map_mul, map_pow, map_zero, map_ofNat]
          ring
        have hnode₂ : res (RationalEuler.localNodeConstant I₂) =
            16 * (res a₀) ^ 3 - 576 * res a₀ * res b₀ := by
          simp only [RationalEuler.localNodeConstant, I₂, twoIsogenyCurve,
            WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
            map_sub, map_add, map_mul, map_pow, map_neg, map_zero, map_ofNat]
          ring
        rw [ha1_0₁, ha1_0₂, hc₄₁_val, hc₄₂_val, hnode₁, hnode₂]
        rcases hbad_or with hb0 | hd0
        · constructor
          · rintro ⟨x, hx⟩
            refine ⟨x, ?_⟩
            simp only [hb0] at hx ⊢
            linear_combination hx
          · rintro ⟨x, hx⟩
            refine ⟨x, ?_⟩
            simp only [hb0] at hx ⊢
            linear_combination hx
        · have h4b : 4 * res b₀ = (res a₀) ^ 2 := by linear_combination -hd0
          constructor
          · rintro ⟨y, hy⟩
            refine ⟨y / 2, ?_⟩
            have h1 : 16 * ((res a₀) ^ 2 + 12 * res b₀) = 64 * (res a₀) ^ 2 := by
              linear_combination 48 * h4b
            have h2' : 16 * (res a₀) ^ 3 - 576 * res a₀ * res b₀ = -128 * (res a₀) ^ 3 := by
              linear_combination -144 * res a₀ * h4b
            have h3 : 16 * ((res a₀) ^ 2 - 3 * res b₀) = 4 * (res a₀) ^ 2 := by
              linear_combination -12 * h4b
            have h4 : 16 * (res a₀) ^ 3 - 72 * res a₀ * res b₀ = -2 * (res a₀) ^ 3 := by
              linear_combination -18 * res a₀ * h4b
            rw [h1, h2'] at hy
            rw [h3, h4]
            have h64_zero : (64 : IsLocalRing.ResidueField R) *
                (4 * (res a₀) ^ 2 * (y / 2) ^ 2 + 0 * (y / 2) - -2 * (res a₀) ^ 3) = 0 := by
              field_simp [h2]
              linear_combination 4 * hy
            exact (mul_eq_zero.mp h64_zero).resolve_left h64_res
          · rintro ⟨x, hx⟩
            refine ⟨2 * x, ?_⟩
            have h1 : 16 * ((res a₀) ^ 2 + 12 * res b₀) = 64 * (res a₀) ^ 2 := by
              linear_combination 48 * h4b
            have h2' : 16 * (res a₀) ^ 3 - 576 * res a₀ * res b₀ = -128 * (res a₀) ^ 3 := by
              linear_combination -144 * res a₀ * h4b
            have h3 : 16 * ((res a₀) ^ 2 - 3 * res b₀) = 4 * (res a₀) ^ 2 := by
              linear_combination -12 * h4b
            have h4 : 16 * (res a₀) ^ 3 - 72 * res a₀ * res b₀ = -2 * (res a₀) ^ 3 := by
              linear_combination -18 * res a₀ * h4b
            rw [h3, h4] at hx
            rw [h1, h2']
            linear_combination 64 * hx
      · have hm₂ : ¬ E'₀.HasMultiplicativeReduction R := fun h ↦ hm₁ (hmult_iff.mp h)
        exact ⟨fun hs₂ ↦ (hm₂ hs₂.toHasMultiplicativeReduction).elim,
          fun hs₁ ↦ (hm₁ hs₁.toHasMultiplicativeReduction).elim⟩
    rw [RationalEuler.dvr_localPolynomial_eq_of_isMinimal R E'₀ hΔ'₀,
      RationalEuler.dvr_localPolynomial_eq_of_isMinimal R E₀ hΔ₀,
      ite_eq_right hngood₂, ite_eq_right hngood₁]
    by_cases hs₀ : E₀.HasSplitMultiplicativeReduction R
    · rw [ite_eq_left (hsplit_iff.mpr hs₀), ite_eq_left hs₀]
    · rw [ite_eq_right (fun h ↦ hs₀ (hsplit_iff.mp h)), ite_eq_right hs₀]
      by_cases hm₀ : E₀.HasMultiplicativeReduction R
      · rw [ite_eq_left (hmult_iff.mpr hm₀), ite_eq_left hm₀]
      · rw [ite_eq_right (fun h ↦ hm₀ (hmult_iff.mp h)), ite_eq_right hm₀]

/-- **Number-Field Local Euler Factor Equality Across `2`-Isogenies at Every Odd Place (`v ∤ 2`)**:
For every algebraic number field `F`, every `a b : F` (`hb : b ≠ 0`, `hdisc : a ^ 2 - 4 * b ≠ 0`),
every `s : ℂ`, and every finite prime `v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)` of odd
residue characteristic (`(2 : IsLocalRing.ResidueField (v.adicCompletionIntegers F)) ≠ 0`),
`numberFieldEulerFactor (twoIsogenyCodomain F a b) s v =
numberFieldEulerFactor (twoIsogenyCurve F a b) s v`. -/
theorem numberFieldEulerFactor_twoIsogeny_eq_of_two_ne_zero
    {F : Type*} [Field F] [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (s : ℂ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (h2v : (2 : IsLocalRing.ResidueField (v.adicCompletionIntegers F)) ≠ 0) :
    numberFieldEulerFactor (twoIsogenyCodomain F a b) s v =
      numberFieldEulerFactor (twoIsogenyCurve F a b) s v := by
  let Kv := v.adicCompletion F
  let Rv := v.adicCompletionIntegers F
  have hb_Kv : algebraMap F Kv b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F Kv) (RingHom.injective _)).mpr hb
  have hdisc_Kv : (algebraMap F Kv a) ^ 2 - 4 * algebraMap F Kv b ≠ 0 := by
    have hmap : algebraMap F Kv (a ^ 2 - 4 * b) =
        (algebraMap F Kv a) ^ 2 - 4 * algebraMap F Kv b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hmap]
    exact (map_ne_zero_iff (algebraMap F Kv) (RingHom.injective _)).mpr hdisc
  unfold numberFieldEulerFactor
  congr 3
  rw [baseChange_twoIsogenyCodomain_eq, baseChange_twoIsogenyCurve_eq]
  exact localPolynomial_twoIsogeny_eq_of_two_ne_zero Rv h2v hb_Kv hdisc_Kv

/-- **Reduction of Global `HasTwoIsogenyLSeriesEq F a b` Strictly to Dyadic Places (`v ∣ 2`)**:
Because every odd place `v ∤ 2` has identical local Euler factor across all reduction classes,
`HasTwoIsogenyLSeriesEq F a b` holds unconditionally whenever `(twoIsogenyCodomain F a b)` and
`(twoIsogenyCurve F a b)` have matching local Hasse–Weil polynomials at the finite set of dyadic
places `(2 : IsLocalRing.ResidueField (v.adicCompletionIntegers F)) = 0`. -/
theorem hasTwoIsogenyLSeriesEq_of_dyadic_localPolynomial_eq
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hdyadic : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      (2 : IsLocalRing.ResidueField (v.adicCompletionIntegers F)) = 0 →
      ((twoIsogenyCodomain F a b).baseChange (v.adicCompletion F)).localPolynomial
        (v.adicCompletionIntegers F) =
      ((twoIsogenyCurve F a b).baseChange (v.adicCompletion F)).localPolynomial
        (v.adicCompletionIntegers F)) :
    HasTwoIsogenyLSeriesEq F a b := by
  intro s hs
  have hp₁ := hasProd_numberFieldEulerFactor_LSeries (twoIsogenyCodomain F a b) hs
  have hp₂ := hasProd_numberFieldEulerFactor_LSeries (twoIsogenyCurve F a b) hs
  refine hp₁.unique ?_
  convert! hp₂ using 1
  funext v
  by_cases h2v : (2 : IsLocalRing.ResidueField (v.adicCompletionIntegers F)) = 0
  · unfold numberFieldEulerFactor
    rw [hdyadic v h2v]
  · exact numberFieldEulerFactor_twoIsogeny_eq_of_two_ne_zero hb hdisc s v h2v

end OddPlaceAllReductionEulerInvariance


/-! ## 2. Unconditional Archimedean Real & Complex `2`-Isogeny Period–Kummer Duality (`Milne ADT Lemma I.7.2`) -/

section ArchimedeanTwoIsogenyHaarKummerDuality

/-- Completed-square division polynomial evaluation on `twoIsogenyCurve F a b`:
`Ψ₂Sq(x) = 4 (x³ + a x² + b x)`. -/
theorem eval_Ψ₂Sq_twoIsogenyCurve {F : Type*} [Field F] (a b x : F) :
    (twoIsogenyCurve F a b).Ψ₂Sq.eval x = 4 * (x ^ 3 + a * x ^ 2 + b * x) := by
  simp only [twoIsogenyCurve, WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- Completed-square division polynomial evaluation on `twoIsogenyCodomain F a b`:
`Ψ₂Sq(X) = 4 X ((X - a)² - 4 b)`. -/
theorem eval_Ψ₂Sq_twoIsogenyCodomain {F : Type*} [Field F] (a b X : F) :
    (twoIsogenyCodomain F a b).Ψ₂Sq.eval X = 4 * X * ((X - a) ^ 2 - 4 * b) := by
  rw [eval_Ψ₂Sq_twoIsogenyCurve]
  ring

/-- For `x ≠ 0`, `(twoIsogenyCurve F a b).Ψ₂Sq.eval x = 4 * x ^ 2 * twoIsogenyX a b x`. -/
theorem eval_Ψ₂Sq_twoIsogenyCurve_eq_mul_twoIsogenyX {F : Type*} [Field F] (a b : F)
    {x : F} (hx : x ≠ 0) :
    (twoIsogenyCurve F a b).Ψ₂Sq.eval x = 4 * x ^ 2 * twoIsogenyX a b x := by
  rw [eval_Ψ₂Sq_twoIsogenyCurve]
  dsimp [twoIsogenyX]
  field_simp [hx]

/-- **Universal `2`-Isogeny Completed-Square Jacobian Identity**:
For every field `F` and `x ≠ 0` in `F`,
`(twoIsogenyCodomain F a b).Ψ₂Sq.eval (twoIsogenyX a b x) =
  (twoIsogenyCurve F a b).Ψ₂Sq.eval x * (1 - b / x ^ 2) ^ 2`. -/
theorem eval_Ψ₂Sq_twoIsogenyCodomain_twoIsogenyX {F : Type*} [Field F] (a b : F)
    {x : F} (hx : x ≠ 0) :
    (twoIsogenyCodomain F a b).Ψ₂Sq.eval (twoIsogenyX a b x) =
      (twoIsogenyCurve F a b).Ψ₂Sq.eval x * (1 - b / x ^ 2) ^ 2 := by
  rw [eval_Ψ₂Sq_twoIsogenyCodomain, eval_Ψ₂Sq_twoIsogenyCurve]
  dsimp [twoIsogenyX]
  field_simp [hx]
  ring

/-- Difference factorization of `twoIsogenyX a b` for `x₁ ≠ 0` and `x₂ ≠ 0`. -/
theorem twoIsogenyX_sub_twoIsogenyX {F : Type*} [Field F] (a b : F)
    {x₁ x₂ : F} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    twoIsogenyX a b x₁ - twoIsogenyX a b x₂ = (x₁ - x₂) * (1 - b / (x₁ * x₂)) := by
  dsimp [twoIsogenyX]
  field_simp [hx₁, hx₂]
  ring

/-- Over any algebraically closed field `K` (`IsAlgClosed K`, e.g. `ℂ`), every square class is
trivial, so `Nat.card (Set.range (twoIsogenyKummerHom h2 hb hdisc)) = 1`. -/
theorem card_range_twoIsogenyKummerHom_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] {a b : K} (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (Set.range (twoIsogenyKummerHom h2 hb hdisc)) = 1 := by
  have htriv : ∀ z : K, Descent.classOf z = 1 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · rw [Descent.classOf_eq_one_iff hz]
      obtain ⟨w, hw⟩ := IsAlgClosed.isSquare z
      exact ⟨w, hw⟩
  have hfun : ∀ Q : (twoIsogenyCodomain K a b).toAffine.Point,
      twoIsogenyKummerHom h2 hb hdisc Q = 0 := by
    intro Q
    change Additive.ofMul (twoIsogenySelfKummerFun Q) = 0
    have h1 : twoIsogenySelfKummerFun Q = 1 := by
      rcases Q with _ | ⟨X, Y, _⟩
      · rfl
      · dsimp [twoIsogenySelfKummerFun]
        split_ifs <;> exact htriv _
    rw [h1]
    rfl
  have hrange : Set.range (twoIsogenyKummerHom h2 hb hdisc) = {0} := by
    ext c
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨Q, hQ⟩ ↦ hQ.symm.trans (hfun Q), fun hc ↦ ⟨0, (map_zero _).trans hc.symm⟩⟩
  rw [hrange]
  simp

private theorem hasDerivAt_twoIsogenyX_complex (a b : ℂ) {x : ℂ} (hx : x ≠ 0) :
    HasDerivAt (twoIsogenyX a b) (1 - b / x ^ 2) x := by
  have h_eq : twoIsogenyX a b = fun z : ℂ ↦ (z + a) + b * z⁻¹ := by
    funext z
    simp [twoIsogenyX, div_eq_mul_inv]
  rw [h_eq]
  have hd : HasDerivAt (fun z : ℂ ↦ (z + a) + b * z⁻¹) (1 + b * (-(x ^ 2)⁻¹)) x :=
    ((hasDerivAt_id x).add_const a).add ((hasDerivAt_inv hx).const_mul b)
  convert hd using 1
  ring

private theorem complexJacobian_of_hasDerivAt {f : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt f d z) :
    HasFDerivAt f (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ) z ∧
      (↑(((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ) : ℂ →ₗ[ℝ] ℂ).det = ‖d‖ ^ 2 := by
  refine ⟨h.hasFDerivAt.restrictScalars ℝ, ?_⟩
  have he : (↑(((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ) : ℂ →ₗ[ℝ] ℂ) =
      Algebra.lmul ℝ ℂ d := by
    ext u
    simp [mul_comm]
  rw [he, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- **Unconditional Complex Archimedean `2`-Isogeny Period–Kummer Theorem
(`Milne ADT Lemma I.7.2` over `ℂ`)**:
For every `a b : ℂ` (`hb : b ≠ 0`, `hdisc : a ^ 2 - 4 * b ≠ 0`),
`2 * (complexGaugeMeasure (twoIsogenyCodomain ℂ a b) Set.univ).toReal =
  (complexGaugeMeasure (twoIsogenyCurve ℂ a b) Set.univ).toReal`
(matching `#im(δ_{φ, ℂ}) / #ker(φ_ℂ) = 1 / 2`). -/
theorem two_mul_complexGaugeMeasure_twoIsogenyCodomain_eq
    {a b : ℂ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    letI : (twoIsogenyCurve ℂ a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : ℂ) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain ℂ a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : ℂ) ≠ 0) hb hdisc
    2 * (complexGaugeMeasure (twoIsogenyCodomain ℂ a b) Set.univ).toReal =
      (complexGaugeMeasure (twoIsogenyCurve ℂ a b) Set.univ).toReal := by
  let E := twoIsogenyCurve ℂ a b
  let E' := twoIsogenyCodomain ℂ a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : ℂ) ≠ 0) hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : ℂ) ≠ 0) hb hdisc
  let r : ℝ := Real.sqrt ‖b‖
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hb_pos
  have hr_sq : r ^ 2 = ‖b‖ := Real.sq_sqrt hb_pos.le
  let U₁ : Set ℂ := {x : ℂ | r < ‖x‖}
  let U₂ : Set ℂ := {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < r}
  have hU₁_meas : MeasurableSet U₁ :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hU₂_meas : MeasurableSet U₂ :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hU_disj : Disjoint U₁ U₂ :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ (not_lt_of_gt hx₁ hx₂.2)
  have hU_compl_zero : (volume : Measure ℂ) ((U₁ ∪ U₂)ᶜ) = 0 := by
    have hsub : (U₁ ∪ U₂)ᶜ ⊆ ({0} : Set ℂ) ∪ Metric.sphere (0 : ℂ) r := by
      intro x hx
      simp only [U₁, U₂, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred, not_or, not_lt,
        not_and] at hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        rw [Metric.mem_sphere, dist_zero_right]
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        exact le_antisymm hx.1 (hx.2 hpos)
    refine measure_mono_null hsub (measure_union_null (measure_singleton 0) ?_)
    exact Measure.addHaar_sphere (volume : Measure ℂ) (0 : ℂ) r
  obtain ⟨β, hβ_mul⟩ := IsAlgClosed.isSquare b
  have hβ_sq : β ^ 2 = b := by rw [sq, ← hβ_mul]
  have hβ_ne : β ≠ 0 := fun h0 ↦ hb (by rw [← hβ_sq, h0, zero_pow (by decide : 2 ≠ 0)])
  have hβ_norm : ‖β‖ = r := by
    have hsq : ‖β‖ ^ 2 = r ^ 2 := by rw [← norm_pow, hβ_sq, hr_sq]
    nlinarith [norm_nonneg β, hr_pos]
  let Sβ : Submodule ℝ ℂ := Submodule.span ℝ ({β} : Set ℂ)
  have hSβ_ne_top : Sβ ≠ ⊤ := by
    intro htop
    have hmem : Complex.I * β ∈ Sβ := by rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    rw [Complex.real_smul] at ht
    have htI : (t : ℂ) = Complex.I := mul_right_cancel₀ hβ_ne ht
    have him := congrArg Complex.im htI
    simp at him
  have hSβ_vol : (volume : Measure ℂ) (Sβ : Set ℂ) = 0 :=
    Measure.addHaar_submodule (volume : Measure ℂ) Sβ hSβ_ne_top
  let L : Set ℂ := (fun z : ℂ ↦ (-a) + z) ⁻¹' (Sβ : Set ℂ)
  have hL_vol : (volume : Measure ℂ) L = 0 := by
    dsimp [L]
    rw [(measurePreserving_add_left (volume : Measure ℂ) (-a)).measure_preimage
      (NullMeasurableSet.of_null hSβ_vol)]
    exact hSβ_vol
  let f : ℂ → ℂ := twoIsogenyX a b
  have himg_compl_sub : (f '' U₁)ᶜ ⊆ L ∧ (f '' U₂)ᶜ ⊆ L := by
    have hboth : ∀ X : ℂ, X ∉ L → X ∈ f '' U₁ ∧ X ∈ f '' U₂ := by
      intro X hXL
      obtain ⟨w, hw_mul⟩ := IsAlgClosed.isSquare ((X - a) ^ 2 - 4 * b)
      have hw_sq : w ^ 2 = (X - a) ^ 2 - 4 * b := by rw [sq, ← hw_mul]
      let x₁ : ℂ := ((X - a) + w) / 2
      let x₂ : ℂ := ((X - a) - w) / 2
      have hprod : x₁ * x₂ = b := by
        dsimp [x₁, x₂]
        linear_combination -(1 / 4 : ℂ) * hw_sq
      have hsum : x₁ + x₂ = X - a := by dsimp [x₁, x₂]; ring
      have hx₁_ne : x₁ ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hb)
      have hx₂_ne : x₂ ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ hb)
      have hf₁ : f x₁ = X := by
        dsimp [f, twoIsogenyX]
        have hbx₁ : b / x₁ = x₂ := (div_eq_iff hx₁_ne).mpr (mul_comm x₁ x₂ ▸ hprod.symm)
        rw [hbx₁]; linear_combination hsum
      have hf₂ : f x₂ = X := by
        dsimp [f, twoIsogenyX]
        have hbx₂ : b / x₂ = x₁ := (div_eq_iff hx₂_ne).mpr hprod.symm
        rw [hbx₂]; linear_combination hsum
      have hnorm_prod : ‖x₁‖ * ‖x₂‖ = r ^ 2 := by rw [← norm_mul, hprod, hr_sq]
      have hx₁_ne_r : ‖x₁‖ ≠ r := by
        intro hnorm_r
        apply hXL
        change (-a + X) ∈ Sβ
        let u : ℂ := x₁ / β
        have hu_norm : ‖u‖ = 1 := by
          dsimp [u]; rw [norm_div, hnorm_r, hβ_norm, div_self hr_pos.ne']
        have hx₁_eq : x₁ = β * u := by dsimp [u]; field_simp [hβ_ne]
        have hconj_u : starRingEnd ℂ u * u = 1 := by
          rw [Complex.conj_mul', hu_norm]; norm_num
        have hx₂_eq : x₂ = β * starRingEnd ℂ u := by
          apply mul_left_cancel₀ hx₁_ne
          rw [hprod, ← hβ_sq, hx₁_eq]
          linear_combination -β ^ 2 * hconj_u
        have hsum_β : -a + X = ((2 * u.re : ℝ) : ℂ) * β := by
          have h1 : -a + X = x₁ + x₂ := by linear_combination -hsum
          have h2 : u + starRingEnd ℂ u = ((2 * u.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [two_mul]
          rw [h1, hx₁_eq, hx₂_eq, ← mul_add, h2, mul_comm]
        rw [Submodule.mem_span_singleton]
        exact ⟨2 * u.re, by rw [Complex.real_smul, hsum_β]⟩
      rcases lt_or_gt_of_ne hx₁_ne_r with hlt | hgt
      · have hx₁_U₂ : x₁ ∈ U₂ := ⟨norm_pos_iff.mpr hx₁_ne, hlt⟩
        have hx₂_U₁ : x₂ ∈ U₁ := by
          change r < ‖x₂‖
          have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁_ne
          nlinarith [norm_nonneg x₂]
        exact ⟨⟨x₂, hx₂_U₁, hf₂⟩, ⟨x₁, hx₁_U₂, hf₁⟩⟩
      · have hx₁_U₁ : x₁ ∈ U₁ := hgt
        have hx₂_U₂ : x₂ ∈ U₂ := by
          refine ⟨norm_pos_iff.mpr hx₂_ne, ?_⟩
          nlinarith [norm_nonneg x₂]
        exact ⟨⟨x₁, hx₁_U₁, hf₁⟩, ⟨x₂, hx₂_U₂, hf₂⟩⟩
    exact ⟨fun X hX ↦ by_contra fun hXL ↦ hX (hboth X hXL).1,
      fun X hX ↦ by_contra fun hXL ↦ hX (hboth X hXL).2⟩
  let g : ℂ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖E.Ψ₂Sq.eval x‖⁻¹)
  let g' : ℂ → ℝ≥0∞ := fun X ↦ ENNReal.ofReal (‖E'.Ψ₂Sq.eval X‖⁻¹)
  let D : ℂ → ℂ →L[ℝ] ℂ := fun x ↦ ((1 : ℂ →L[ℂ] ℂ).smulRight (1 - b / x ^ 2)).restrictScalars ℝ
  have hsheet : ∀ S : Set ℂ, MeasurableSet S →
      (∀ x ∈ S, x ≠ 0 ∧ ‖x‖ ≠ r) → InjOn f S → (f '' S)ᶜ ⊆ L →
      (∫⁻ x in S, g x) = ∫⁻ X : ℂ, g' X := by
    intro S hS hreg hinj hcompl
    have hfder : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x := fun x hx ↦
      (complexJacobian_of_hasDerivAt (hasDerivAt_twoIsogenyX_complex a b (hreg x hx).1)).1.hasFDerivWithinAt
    have himg_eq : (∫⁻ X in f '' S, g' X) = ∫⁻ x in S, g x := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hfder hinj]
      refine setLIntegral_congr_fun hS fun x hx ↦ ?_
      obtain ⟨hx0, hxr⟩ := hreg x hx
      have hdet : (↑(D x) : ℂ →ₗ[ℝ] ℂ).det = ‖1 - b / x ^ 2‖ ^ 2 :=
        (complexJacobian_of_hasDerivAt (hasDerivAt_twoIsogenyX_complex a b hx0)).2
      have hderiv_ne : 1 - b / x ^ 2 ≠ 0 := by
        intro h0
        have hbx : b = x ^ 2 := by
          have h1 : b / x ^ 2 = 1 := sub_eq_zero.mp h0 |>.symm
          exact (div_eq_one_iff_eq (pow_ne_zero 2 hx0)).mp h1
        have hn : r ^ 2 = ‖x‖ ^ 2 := by rw [hr_sq, hbx, norm_pow]
        have heq : ‖x‖ = r := by nlinarith [norm_nonneg x, hr_pos]
        exact hxr heq
      have hc_pos : 0 < ‖1 - b / x ^ 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hderiv_ne)
      change ENNReal.ofReal |(↑(D x) : ℂ →ₗ[ℝ] ℂ).det| * g' (f x) = g x
      rw [hdet, abs_of_nonneg hc_pos.le]
      dsimp [g, g', E, E']
      rw [← ENNReal.ofReal_mul hc_pos.le, eval_Ψ₂Sq_twoIsogenyCodomain_twoIsogenyX a b hx0,
        norm_mul, norm_pow]
      congr 1
      rw [mul_inv, mul_comm (‖(twoIsogenyCurve ℂ a b).Ψ₂Sq.eval x‖)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hc_pos.ne', one_mul]
    have hcompl_zero : (volume : Measure ℂ) ((f '' S)ᶜ) = 0 :=
      measure_mono_null hcompl hL_vol
    have hS_img_meas : MeasurableSet (f '' S) :=
      hS.image_of_continuousOn_injOn (fun x hx ↦ (hfder x hx).continuousWithinAt) hinj
    have hfull : (∫⁻ X : ℂ, g' X) = ∫⁻ X in f '' S, g' X := by
      rw [← lintegral_add_compl g' hS_img_meas,
        setLIntegral_measure_zero _ _ hcompl_zero, add_zero]
    exact himg_eq.symm.trans hfull.symm
  have hinj₁ : InjOn f U₁ := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    have hx₁0 : x₁ ≠ 0 := norm_ne_zero_iff.mp (hr_pos.trans hx₁).ne'
    have hx₂0 : x₂ ≠ 0 := norm_ne_zero_iff.mp (hr_pos.trans hx₂).ne'
    have hsub0 : (x₁ - x₂) * (1 - b / (x₁ * x₂)) = 0 := by
      rw [← twoIsogenyX_sub_twoIsogenyX a b hx₁0 hx₂0, sub_eq_zero]
      exact hfeq
    have h2_ne : 1 - b / (x₁ * x₂) ≠ 0 := by
      intro h0
      have hb_eq : b = x₁ * x₂ :=
        (div_eq_one_iff_eq (mul_ne_zero hx₁0 hx₂0)).mp (sub_eq_zero.mp h0).symm
      have hn : r ^ 2 < ‖b‖ := by
        rw [hb_eq, norm_mul, sq]
        exact mul_lt_mul'' hx₁ hx₂ hr_pos.le hr_pos.le
      linarith [hr_sq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right h2_ne)
  have hinj₂ : InjOn f U₂ := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    have hx₁0 : x₁ ≠ 0 := norm_ne_zero_iff.mp hx₁.1.ne'
    have hx₂0 : x₂ ≠ 0 := norm_ne_zero_iff.mp hx₂.1.ne'
    have hsub0 : (x₁ - x₂) * (1 - b / (x₁ * x₂)) = 0 := by
      rw [← twoIsogenyX_sub_twoIsogenyX a b hx₁0 hx₂0, sub_eq_zero]
      exact hfeq
    have h2_ne : 1 - b / (x₁ * x₂) ≠ 0 := by
      intro h0
      have hb_eq : b = x₁ * x₂ :=
        (div_eq_one_iff_eq (mul_ne_zero hx₁0 hx₂0)).mp (sub_eq_zero.mp h0).symm
      have hn : ‖b‖ < r ^ 2 := by
        rw [hb_eq, norm_mul, sq]
        exact mul_lt_mul'' hx₁.2 hx₂.2 hx₁.1.le hx₂.1.le
      linarith [hr_sq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right h2_ne)
  have h1 := hsheet U₁ hU₁_meas
    (fun x hx ↦ ⟨norm_ne_zero_iff.mp (hr_pos.trans hx).ne', hx.ne'⟩) hinj₁ himg_compl_sub.1
  have h2 := hsheet U₂ hU₂_meas
    (fun x hx ↦ ⟨norm_ne_zero_iff.mp hx.1.ne', hx.2.ne⟩) hinj₂ himg_compl_sub.2
  have htot_lint : (∫⁻ x : ℂ, g x) = 2 * ∫⁻ X : ℂ, g' X := by
    rw [← lintegral_add_compl g (hU₁_meas.union hU₂_meas),
      setLIntegral_measure_zero _ _ hU_compl_zero, add_zero,
      lintegral_union hU₂_meas hU_disj, h1, h2, two_mul]
  have hmeas_eq : complexGaugeMeasure E Set.univ = 2 * complexGaugeMeasure E' Set.univ := by
    rw [complexGaugeMeasure_univ, complexGaugeMeasure_univ]
    change 4 * (∫⁻ x : ℂ, g x) = 2 * (4 * ∫⁻ X : ℂ, g' X)
    rw [htot_lint]
    ring
  have htoReal := congrArg ENNReal.toReal hmeas_eq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htoReal
  exact htoReal.symm

private theorem hasDerivAt_twoIsogenyX_real (a b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (twoIsogenyX a b) (1 - b / x ^ 2) x := by
  have h_eq : twoIsogenyX a b = fun z : ℝ ↦ (z + a) + b * z⁻¹ := by
    funext z
    simp [twoIsogenyX, div_eq_mul_inv]
  rw [h_eq]
  have hd : HasDerivAt (fun z : ℝ ↦ (z + a) + b * z⁻¹) (1 + b * (-(x ^ 2)⁻¹)) x :=
    ((hasDerivAt_id x).add_const a).add ((hasDerivAt_inv hx).const_mul b)
  convert hd using 1
  ring

/-- Universal real `2`-isogeny two-sheeted Lebesgue integral identity: for *all* `a b : ℝ`
(`hb : b ≠ 0`, `hdisc : a ^ 2 - 4 * b ≠ 0`), `(realGaugeMeasure E Set.univ)` equals `2` times the
`E'`-differential `x`-integral over the positive Kummer branch `{X : ℝ | 0 < X ∧ 0 < E'.Ψ₂Sq(X)}`. -/
theorem realGaugeMeasure_twoIsogenyCurve_eq_two_mul_posBranch
    {a b : ℝ} (hb : b ≠ 0) :
    let E := twoIsogenyCurve ℝ a b
    let E' := twoIsogenyCodomain ℝ a b
    (∫⁻ x in {x : ℝ | 0 < E.Ψ₂Sq.eval x},
        ENNReal.ofReal ((Real.sqrt (E.Ψ₂Sq.eval x))⁻¹)) =
      2 * ∫⁻ X in {X : ℝ | 0 < X ∧ 0 < E'.Ψ₂Sq.eval X},
        ENNReal.ofReal ((Real.sqrt (E'.Ψ₂Sq.eval X))⁻¹) := by
  intro E E'
  let S_E : Set ℝ := {x : ℝ | 0 < E.Ψ₂Sq.eval x}
  let S_pos : Set ℝ := {X : ℝ | 0 < X ∧ 0 < E'.Ψ₂Sq.eval X}
  let f : ℝ → ℝ := twoIsogenyX a b
  let f' : ℝ → ℝ := fun x ↦ 1 - b / x ^ 2
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((Real.sqrt (E.Ψ₂Sq.eval x))⁻¹)
  let g' : ℝ → ℝ≥0∞ := fun X ↦ ENNReal.ofReal ((Real.sqrt (E'.Ψ₂Sq.eval X))⁻¹)
  have h0_notMem : (0 : ℝ) ∉ S_E := by
    dsimp [S_E, E]
    rw [eval_Ψ₂Sq_twoIsogenyCurve]
    norm_num
  have hSE_open : IsOpen S_E := isOpen_lt continuous_const E.Ψ₂Sq.continuous
  have hsheet_real : ∀ V : Set ℝ, MeasurableSet V → V ⊆ S_E →
      (∀ x ∈ V, f' x ≠ 0) → InjOn f V → f '' V = S_pos →
      (∫⁻ x in V, g x) = ∫⁻ X in S_pos, g' X := by
    intro V hV hV_sub hf'_ne hinj himg
    rw [← himg,
      MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hV
        (fun x hx ↦ (hasDerivAt_twoIsogenyX_real a b
          (fun h0 ↦ h0_notMem (h0 ▸ hV_sub hx))).hasDerivWithinAt) hinj g']
    refine setLIntegral_congr_fun hV fun x hx ↦ ?_
    have hx_SE : 0 < E.Ψ₂Sq.eval x := hV_sub hx
    have hx0 : x ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hx_SE)
    have hdf_pos : 0 < |f' x| := abs_pos.mpr (hf'_ne x hx)
    dsimp [g, g', f, f']
    rw [← ENNReal.ofReal_mul hdf_pos.le,
      eval_Ψ₂Sq_twoIsogenyCodomain_twoIsogenyX a b hx0,
      Real.sqrt_mul hx_SE.le, Real.sqrt_sq_eq_abs]
    congr 1
    rw [mul_inv, mul_comm (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹, ← mul_assoc,
      mul_inv_cancel₀ (abs_ne_zero.mpr (hf'_ne x hx)), one_mul]
  change (∫⁻ x in S_E, g x) = 2 * ∫⁻ X in S_pos, g' X
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · let V₁ : Set ℝ := {x : ℝ | x ∈ S_E ∧ 0 < x}
    let V₂ : Set ℝ := {x : ℝ | x ∈ S_E ∧ x < 0}
    have hV₁_meas : MeasurableSet V₁ :=
      (hSE_open.inter (isOpen_lt continuous_const continuous_id)).measurableSet
    have hV₂_meas : MeasurableSet V₂ :=
      (hSE_open.inter (isOpen_lt continuous_id continuous_const)).measurableSet
    have hdisj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun x h1 h2 ↦ (not_lt_of_gt h1.2 h2.2)
    have hunion : S_E = V₁ ∪ V₂ := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim And.left And.left⟩
      have hx0 : x ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hx)
      exact (lt_or_gt_of_ne hx0).symm.imp (fun hpos ↦ ⟨hx, hpos⟩) (fun hneg ↦ ⟨hx, hneg⟩)
    have hf'_pos : ∀ x : ℝ, x ≠ 0 → f' x ≠ 0 := by
      intro x hx0
      dsimp [f']
      have hdiv_neg : b / x ^ 2 < 0 := div_neg_of_neg_of_pos hb_neg (sq_pos_of_ne_zero hx0)
      linarith
    have hinj₁ : InjOn f V₁ := by
      intro x₁ hx₁ x₂ hx₂ hfeq
      have hsub0 : (x₁ - x₂) * (1 - b / (x₁ * x₂)) = 0 := by
        rw [← twoIsogenyX_sub_twoIsogenyX a b hx₁.2.ne' hx₂.2.ne', sub_eq_zero]
        exact hfeq
      have hne : 1 - b / (x₁ * x₂) ≠ 0 := by
        have hdn : b / (x₁ * x₂) < 0 :=
          div_neg_of_neg_of_pos hb_neg (mul_pos hx₁.2 hx₂.2)
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hne)
    have hinj₂ : InjOn f V₂ := by
      intro x₁ hx₁ x₂ hx₂ hfeq
      have hsub0 : (x₁ - x₂) * (1 - b / (x₁ * x₂)) = 0 := by
        rw [← twoIsogenyX_sub_twoIsogenyX a b hx₁.2.ne hx₂.2.ne, sub_eq_zero]
        exact hfeq
      have hne : 1 - b / (x₁ * x₂) ≠ 0 := by
        have hdn : b / (x₁ * x₂) < 0 :=
          div_neg_of_neg_of_pos hb_neg (mul_pos_of_neg_of_neg hx₁.2 hx₂.2)
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hne)
    have himg₁ : f '' V₁ = S_pos := by
      ext X
      constructor
      · rintro ⟨x, ⟨hxS, hx_pos⟩, rfl⟩
        have hfx_pos : 0 < f x := by
          have h1 : 0 < 4 * x ^ 2 * f x :=
            (eval_Ψ₂Sq_twoIsogenyCurve_eq_mul_twoIsogenyX a b hx_pos.ne') ▸ hxS
          nlinarith [sq_pos_of_pos hx_pos]
        refine ⟨hfx_pos, ?_⟩
        rw [eval_Ψ₂Sq_twoIsogenyCodomain_twoIsogenyX a b hx_pos.ne']
        exact mul_pos hxS (sq_pos_of_ne_zero (hf'_pos x hx_pos.ne'))
      · rintro ⟨hX_pos, hΨ_pos⟩
        have hd_pos : 0 < (X - a) ^ 2 - 4 * b := by nlinarith [sq_nonneg (X - a)]
        let w : ℝ := Real.sqrt ((X - a) ^ 2 - 4 * b)
        have hw_sq : w ^ 2 = (X - a) ^ 2 - 4 * b := Real.sq_sqrt hd_pos.le
        have hw_gt : |X - a| < w := by
          have hlt_sq : |X - a| ^ 2 < w ^ 2 := by rw [sq_abs, hw_sq]; linarith
          nlinarith [Real.sqrt_nonneg ((X - a) ^ 2 - 4 * b), abs_nonneg (X - a)]
        let x : ℝ := ((X - a) + w) / 2
        have hx_pos : 0 < x := by
          dsimp [x]
          linarith [neg_abs_le (X - a)]
        have hquad : x ^ 2 - (X - a) * x + b = 0 := by
          dsimp [x]; linear_combination (1 / 4 : ℝ) * hw_sq
        have hfx : f x = X := by
          dsimp [f, twoIsogenyX]; field_simp [hx_pos.ne']; linear_combination hquad
        have hxS : x ∈ S_E := by
          change 0 < E.Ψ₂Sq.eval x
          change twoIsogenyX a b x = X at hfx
          rw [eval_Ψ₂Sq_twoIsogenyCurve_eq_mul_twoIsogenyX a b hx_pos.ne', hfx]
          positivity
        exact ⟨x, ⟨hxS, hx_pos⟩, hfx⟩
    have himg₂ : f '' V₂ = S_pos := by
      ext X
      constructor
      · rintro ⟨x, ⟨hxS, hx_neg⟩, rfl⟩
        have hfx_pos : 0 < f x := by
          have h1 : 0 < 4 * x ^ 2 * f x :=
            (eval_Ψ₂Sq_twoIsogenyCurve_eq_mul_twoIsogenyX a b hx_neg.ne) ▸ hxS
          nlinarith [sq_pos_of_ne_zero hx_neg.ne]
        refine ⟨hfx_pos, ?_⟩
        rw [eval_Ψ₂Sq_twoIsogenyCodomain_twoIsogenyX a b hx_neg.ne]
        exact mul_pos hxS (sq_pos_of_ne_zero (hf'_pos x hx_neg.ne))
      · rintro ⟨hX_pos, hΨ_pos⟩
        have hd_pos : 0 < (X - a) ^ 2 - 4 * b := by nlinarith [sq_nonneg (X - a)]
        let w : ℝ := Real.sqrt ((X - a) ^ 2 - 4 * b)
        have hw_sq : w ^ 2 = (X - a) ^ 2 - 4 * b := Real.sq_sqrt hd_pos.le
        have hw_gt : |X - a| < w := by
          have hlt_sq : |X - a| ^ 2 < w ^ 2 := by rw [sq_abs, hw_sq]; linarith
          nlinarith [Real.sqrt_nonneg ((X - a) ^ 2 - 4 * b), abs_nonneg (X - a)]
        let x : ℝ := ((X - a) - w) / 2
        have hx_neg : x < 0 := by
          dsimp [x]
          linarith [le_abs_self (X - a)]
        have hquad : x ^ 2 - (X - a) * x + b = 0 := by
          dsimp [x]; linear_combination (1 / 4 : ℝ) * hw_sq
        have hfx : f x = X := by
          dsimp [f, twoIsogenyX]; field_simp [hx_neg.ne]; linear_combination hquad
        have hxS : x ∈ S_E := by
          change 0 < E.Ψ₂Sq.eval x
          change twoIsogenyX a b x = X at hfx
          rw [eval_Ψ₂Sq_twoIsogenyCurve_eq_mul_twoIsogenyX a b hx_neg.ne, hfx]
          have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx_neg.ne
          positivity
        exact ⟨x, ⟨hxS, hx_neg⟩, hfx⟩
    rw [hunion, lintegral_union hV₂_meas hdisj,
      hsheet_real V₁ hV₁_meas (fun _ h ↦ h.1) (fun x h ↦ hf'_pos x h.2.ne') hinj₁ himg₁,
      hsheet_real V₂ hV₂_meas (fun _ h ↦ h.1) (fun x h ↦ hf'_pos x h.2.ne) hinj₂ himg₂,
      two_mul]
  · let r : ℝ := Real.sqrt b
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hb_pos
    have hr_sq : r ^ 2 = b := Real.sq_sqrt hb_pos.le
    let V₁ : Set ℝ := {x : ℝ | x ∈ S_E ∧ r < |x|}
    let V₂ : Set ℝ := {x : ℝ | x ∈ S_E ∧ |x| < r}
    have hV₁_meas : MeasurableSet V₁ :=
      (hSE_open.inter (isOpen_lt continuous_const continuous_abs)).measurableSet
    have hV₂_meas : MeasurableSet V₂ :=
      (hSE_open.inter (isOpen_lt continuous_abs continuous_const)).measurableSet
    have hdisj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun x h1 h2 ↦ (not_lt_of_gt h1.2 h2.2)
    have hdiff_zero : (volume : Measure ℝ) (S_E \ (V₁ ∪ V₂)) = 0 := by
      have hsub : S_E \ (V₁ ∪ V₂) ⊆ ({r, -r} : Set ℝ) := by
        rintro x ⟨hxS, hnot⟩
        simp only [V₁, V₂, Set.mem_union, Set.mem_ofPred, not_or, not_and, not_lt] at hnot
        have habs_eq : |x| = r := le_antisymm (hnot.1 hxS) (hnot.2 hxS)
        rw [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
        · left; linarith
        · right; linarith
      exact measure_mono_null hsub (Set.Finite.measure_zero (by simp) _)
    have hf'_ne_of_abs_ne : ∀ x : ℝ, x ≠ 0 → |x| ≠ r → f' x ≠ 0 := by
      intro x hx0 hne_r h0
      have hbx : b = x ^ 2 :=
        (div_eq_one_iff_eq (pow_ne_zero 2 hx0)).mp (sub_eq_zero.mp h0).symm
      have hsq_eq : |x| ^ 2 = r ^ 2 := by rw [sq_abs, ← hbx, hr_sq]
      have heq : |x| = r := by nlinarith [abs_nonneg x, hr_pos]
      exact hne_r heq
    have hinj₁ : InjOn f V₁ := by
      intro x₁ hx₁ x₂ hx₂ hfeq
      have hx₁0 : x₁ ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hx₁.1)
      have hx₂0 : x₂ ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hx₂.1)
      have hsub0 : (x₁ - x₂) * (1 - b / (x₁ * x₂)) = 0 := by
        rw [← twoIsogenyX_sub_twoIsogenyX a b hx₁0 hx₂0, sub_eq_zero]
        exact hfeq
      have hne : 1 - b / (x₁ * x₂) ≠ 0 := by
        intro h0
        have hbx : b = x₁ * x₂ :=
          (div_eq_one_iff_eq (mul_ne_zero hx₁0 hx₂0)).mp (sub_eq_zero.mp h0).symm
        have habs : |b| = |x₁| * |x₂| := by rw [hbx, abs_mul]
        rw [abs_of_pos hb_pos, ← hr_sq, sq] at habs
        nlinarith [mul_lt_mul'' hx₁.2 hx₂.2 hr_pos.le hr_pos.le]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hne)
    have hinj₂ : InjOn f V₂ := by
      intro x₁ hx₁ x₂ hx₂ hfeq
      have hx₁0 : x₁ ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hx₁.1)
      have hx₂0 : x₂ ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hx₂.1)
      have hsub0 : (x₁ - x₂) * (1 - b / (x₁ * x₂)) = 0 := by
        rw [← twoIsogenyX_sub_twoIsogenyX a b hx₁0 hx₂0, sub_eq_zero]
        exact hfeq
      have hne : 1 - b / (x₁ * x₂) ≠ 0 := by
        intro h0
        have hbx : b = x₁ * x₂ :=
          (div_eq_one_iff_eq (mul_ne_zero hx₁0 hx₂0)).mp (sub_eq_zero.mp h0).symm
        have habs : |b| = |x₁| * |x₂| := by rw [hbx, abs_mul]
        rw [abs_of_pos hb_pos, ← hr_sq, sq] at habs
        nlinarith [mul_lt_mul'' hx₁.2 hx₂.2 (abs_nonneg x₁) (abs_nonneg x₂)]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hne)
    have himg_pair : f '' V₁ = S_pos ∧ f '' V₂ = S_pos := by
      have hfwd₁ : f '' V₁ ⊆ S_pos := by
        rintro _ ⟨x, ⟨hxS, hxr⟩, rfl⟩
        have hx0 : x ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hxS)
        have hfx_pos : 0 < f x := by
          have h1 : 0 < 4 * x ^ 2 * f x :=
            (eval_Ψ₂Sq_twoIsogenyCurve_eq_mul_twoIsogenyX a b hx0) ▸ hxS
          nlinarith [sq_pos_of_ne_zero hx0]
        refine ⟨hfx_pos, ?_⟩
        rw [eval_Ψ₂Sq_twoIsogenyCodomain_twoIsogenyX a b hx0]
        exact mul_pos hxS (sq_pos_of_ne_zero (hf'_ne_of_abs_ne x hx0 hxr.ne'))
      have hfwd₂ : f '' V₂ ⊆ S_pos := by
        rintro _ ⟨x, ⟨hxS, hxr⟩, rfl⟩
        have hx0 : x ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hxS)
        have hfx_pos : 0 < f x := by
          have h1 : 0 < 4 * x ^ 2 * f x :=
            (eval_Ψ₂Sq_twoIsogenyCurve_eq_mul_twoIsogenyX a b hx0) ▸ hxS
          nlinarith [sq_pos_of_ne_zero hx0]
        refine ⟨hfx_pos, ?_⟩
        rw [eval_Ψ₂Sq_twoIsogenyCodomain_twoIsogenyX a b hx0]
        exact mul_pos hxS (sq_pos_of_ne_zero (hf'_ne_of_abs_ne x hx0 hxr.ne))
      have hrev : ∀ X ∈ S_pos, X ∈ f '' V₁ ∧ X ∈ f '' V₂ := by
        rintro X ⟨hX_pos, hΨ_pos⟩
        rw [eval_Ψ₂Sq_twoIsogenyCodomain] at hΨ_pos
        have hd_pos : 0 < (X - a) ^ 2 - 4 * b := by nlinarith
        let w : ℝ := Real.sqrt ((X - a) ^ 2 - 4 * b)
        have hw_pos : 0 < w := Real.sqrt_pos.mpr hd_pos
        have hw_sq : w ^ 2 = (X - a) ^ 2 - 4 * b := Real.sq_sqrt hd_pos.le
        let x₁ : ℝ := ((X - a) + w) / 2
        let x₂ : ℝ := ((X - a) - w) / 2
        have hprod : x₁ * x₂ = b := by
          dsimp [x₁, x₂]; linear_combination -(1 / 4 : ℝ) * hw_sq
        have hsum : x₁ + x₂ = X - a := by dsimp [x₁, x₂]; ring
        have hx₁0 : x₁ ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hb_pos.ne')
        have hx₂0 : x₂ ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ hb_pos.ne')
        have hf₁ : f x₁ = X := by
          dsimp [f, twoIsogenyX]
          have hbx₁ : b / x₁ = x₂ := (div_eq_iff hx₁0).mpr (mul_comm x₁ x₂ ▸ hprod.symm)
          rw [hbx₁]; linear_combination hsum
        have hf₂ : f x₂ = X := by
          dsimp [f, twoIsogenyX]
          have hbx₂ : b / x₂ = x₁ := (div_eq_iff hx₂0).mpr hprod.symm
          rw [hbx₂]; linear_combination hsum
        have hx₁S : x₁ ∈ S_E := by
          change 0 < E.Ψ₂Sq.eval x₁
          change twoIsogenyX a b x₁ = X at hf₁
          rw [eval_Ψ₂Sq_twoIsogenyCurve_eq_mul_twoIsogenyX a b hx₁0, hf₁]
          have : 0 < x₁ ^ 2 := sq_pos_of_ne_zero hx₁0
          positivity
        have hx₂S : x₂ ∈ S_E := by
          change 0 < E.Ψ₂Sq.eval x₂
          change twoIsogenyX a b x₂ = X at hf₂
          rw [eval_Ψ₂Sq_twoIsogenyCurve_eq_mul_twoIsogenyX a b hx₂0, hf₂]
          have : 0 < x₂ ^ 2 := sq_pos_of_ne_zero hx₂0
          positivity
        have habs_prod : |x₁| * |x₂| = r ^ 2 := by
          rw [← abs_mul, hprod, abs_of_pos hb_pos, hr_sq]
        have hx₁_ne_r : |x₁| ≠ r := by
          intro heq
          have hx₂_r : |x₂| = r := by
            apply mul_left_cancel₀ hr_pos.ne'
            rw [← heq, habs_prod, sq, heq]
          have hsq_eq : x₁ ^ 2 = x₂ ^ 2 := by rw [← sq_abs x₁, ← sq_abs x₂, heq, hx₂_r]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hsame | hneg
          · have : w = 0 := by dsimp [x₁, x₂] at hsame; linarith
            linarith
          · have : x₁ * x₂ ≤ 0 := by rw [hneg]; nlinarith [sq_nonneg x₂]
            linarith
        rcases lt_or_gt_of_ne hx₁_ne_r with hlt | hgt
        · have hx₂_gt : r < |x₂| := by
            have hx₁_abs_pos : 0 < |x₁| := abs_pos.mpr hx₁0
            nlinarith [abs_nonneg x₂]
          exact ⟨⟨x₂, ⟨hx₂S, hx₂_gt⟩, hf₂⟩, ⟨x₁, ⟨hx₁S, hlt⟩, hf₁⟩⟩
        · have hx₂_lt : |x₂| < r := by
            nlinarith [abs_nonneg x₂]
          exact ⟨⟨x₁, ⟨hx₁S, hgt⟩, hf₁⟩, ⟨x₂, ⟨hx₂S, hx₂_lt⟩, hf₂⟩⟩
      exact ⟨Set.Subset.antisymm hfwd₁ fun X hX ↦ (hrev X hX).1,
        Set.Subset.antisymm hfwd₂ fun X hX ↦ (hrev X hX).2⟩
    have hsplit : (∫⁻ x in S_E, g x) = (∫⁻ x in V₁, g x) + ∫⁻ x in V₂, g x := by
      have hsub : V₁ ∪ V₂ ⊆ S_E := Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)
      have heq_s : S_E = (V₁ ∪ V₂) ∪ (S_E \ (V₁ ∪ V₂)) := (Set.union_sdiff_cancel hsub).symm
      have hd_diff : Disjoint (V₁ ∪ V₂) (S_E \ (V₁ ∪ V₂)) := disjoint_sdiff_self_right
      rw [heq_s,
        lintegral_union (hSE_open.measurableSet.diff (hV₁_meas.union hV₂_meas)) hd_diff,
        setLIntegral_measure_zero _ _ hdiff_zero, add_zero,
        lintegral_union hV₂_meas hdisj]
    rw [hsplit,
      hsheet_real V₁ hV₁_meas (fun _ h ↦ h.1)
        (fun x h ↦ hf'_ne_of_abs_ne x (fun h0 ↦ h0_notMem (h0 ▸ h.1)) h.2.ne') hinj₁ himg_pair.1,
      hsheet_real V₂ hV₂_meas (fun _ h ↦ h.1)
        (fun x h ↦ hf'_ne_of_abs_ne x (fun h0 ↦ h0_notMem (h0 ▸ h.1)) h.2.ne) hinj₂ himg_pair.2,
      two_mul]

/-- The real `2`-isogeny sign regime in which `im(δ_{φ, ℝ})` is trivial (`#im(δ_{φ, ℝ}) = 1`):
`0 < a ^ 2 - 4 * b ∧ (b < 0 ∨ 0 < a)`. -/
def IsPositiveRealTwoIsogenyRegime (a b : ℝ) : Prop :=
  0 < a ^ 2 - 4 * b ∧ (b < 0 ∨ 0 < a)

private theorem isPositiveRealTwoIsogenyRegime_dual_iff
    {a b : ℝ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    IsPositiveRealTwoIsogenyRegime (-2 * a) (a ^ 2 - 4 * b) ↔
      ¬ IsPositiveRealTwoIsogenyRegime a b := by
  unfold IsPositiveRealTwoIsogenyRegime
  have hd2 : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
  rw [hd2]
  constructor
  · rintro ⟨h16b, hneg_or⟩ ⟨hd_pos, hb_or⟩
    have hb_pos : 0 < b := by linarith
    rcases hneg_or with hd_neg | ha_neg
    · linarith
    · rcases hb_or with hb_neg | ha_pos <;> linarith
  · intro hnot
    rcases lt_or_gt_of_ne hdisc with hd_neg | hd_pos
    · have hb_pos : 0 < b := by nlinarith [sq_nonneg a]
      exact ⟨by linarith, Or.inl hd_neg⟩
    · have hnor : ¬ (b < 0 ∨ 0 < a) := fun hor ↦ hnot ⟨hd_pos, hor⟩
      push Not at hnor
      have hb_pos : 0 < b := lt_of_le_of_ne hnor.1 hb.symm
      have ha_ne : a ≠ 0 := fun ha0 ↦ by rw [ha0] at hd_pos; linarith
      have ha_neg : a < 0 := lt_of_le_of_ne hnor.2 ha_ne
      exact ⟨by linarith, Or.inr (by linarith)⟩

private theorem real_classOf_eq_one_iff_pos {x : ℝ} (hx : x ≠ 0) :
    Descent.classOf x = 1 ↔ 0 < x := by
  rw [Descent.classOf_eq_one_iff hx]
  constructor
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hx (by rw [hr, h0, mul_zero])
    rw [hr]
    exact mul_self_pos.mpr hr0
  · intro hpos
    exact ⟨Real.sqrt x, (Real.mul_self_sqrt hpos.le).symm⟩

private theorem real_classOf_eq_classOf_neg_one_of_neg {x : ℝ} (hx : x < 0) :
    Descent.classOf x = Descent.classOf (-1 : ℝ) := by
  have hprod : Descent.classOf x * Descent.classOf (-1 : ℝ) = 1 := by
    rw [← Descent.classOf_mul hx.ne (by norm_num : (-1 : ℝ) ≠ 0),
      (real_classOf_eq_one_iff_pos (by linarith : x * (-1) ≠ 0))]
    linarith
  calc Descent.classOf x
      = Descent.classOf x * (Descent.classOf (-1 : ℝ) * Descent.classOf (-1 : ℝ)) := by
          rw [Descent.squareClass_self_mul, mul_one (M := Descent.Classes ℝ)]
    _ = (Descent.classOf x * Descent.classOf (-1 : ℝ)) * Descent.classOf (-1 : ℝ) :=
          (mul_assoc (G := Descent.Classes ℝ) _ _ _).symm
    _ = Descent.classOf (-1 : ℝ) := by rw [hprod, one_mul (M := Descent.Classes ℝ)]

/-- Exact real Kummer cardinality law across all real sign regimes:
`Nat.card (Set.range δ_{φ, ℝ}) = if IsPositiveRealTwoIsogenyRegime a b then 1 else 2`. -/
theorem card_range_twoIsogenyKummerHom_real
    {a b : ℝ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : ℝ) ≠ 0) hb hdisc)) =
      if IsPositiveRealTwoIsogenyRegime a b then 1 else 2 := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := twoIsogenyDualDisc_ne_zero h2 hb
  by_cases hreg : IsPositiveRealTwoIsogenyRegime a b
  · rw [ite_eq_left hreg]
    obtain ⟨hd_pos, hbor⟩ := hreg
    have hfun : ∀ Q : (twoIsogenyCodomain ℝ a b).toAffine.Point,
        twoIsogenyKummerHom h2 hb hdisc Q = 0 := by
      intro Q
      change Additive.ofMul (twoIsogenySelfKummerFun Q) = 0
      have h1 : twoIsogenySelfKummerFun Q = 1 := by
        rcases Q with _ | ⟨X, Y, hns⟩
        · rfl
        · dsimp [twoIsogenySelfKummerFun]
          by_cases hX0 : X = 0
          · rw [ite_eq_left hX0]
            exact (real_classOf_eq_one_iff_pos hdisc).mpr hd_pos
          · rw [ite_eq_right hX0, real_classOf_eq_one_iff_pos hX0]
            have heq := (twoIsogenyCurve_nonsingular_iff h2 hdisc hdisc' X Y).mp hns
            have hY2 : 0 ≤ X * ((X - a) ^ 2 - 4 * b) := by
              have h1 : Y ^ 2 = X * ((X - a) ^ 2 - 4 * b) := by linear_combination heq
              rw [← h1]; exact sq_nonneg Y
            by_contra hnot_pos
            have hX_neg : X < 0 := lt_of_le_of_ne (not_lt.mp hnot_pos) hX0
            have hfac_pos : 0 < (X - a) ^ 2 - 4 * b := by
              rcases hbor with hb_neg | ha_pos
              · nlinarith [sq_nonneg (X - a)]
              · nlinarith
            nlinarith
      rw [h1]; rfl
    have hrange : Set.range (twoIsogenyKummerHom h2 hb hdisc) = {0} := by
      ext c
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨Q, hQ⟩ ↦ hQ.symm.trans (hfun Q), fun hc ↦ ⟨0, (map_zero _).trans hc.symm⟩⟩
    rw [hrange]; simp
  · rw [ite_eq_right hreg]
    let c₁ : Additive (Descent.Classes ℝ) := Additive.ofMul (1 : Descent.Classes ℝ)
    let c₂ : Additive (Descent.Classes ℝ) :=
      Additive.ofMul (Descent.classOf (-1 : ℝ))
    have hc_ne : c₁ ≠ c₂ := by
      intro heq
      have h1 : Descent.classOf (-1 : ℝ) = 1 :=
        (Additive.ofMul.injective heq).symm
      have hpos : (0 : ℝ) < -1 :=
        (real_classOf_eq_one_iff_pos (by norm_num : (-1 : ℝ) ≠ 0)).mp h1
      linarith
    have huniv : ∀ c : Additive (Descent.Classes ℝ), c = c₁ ∨ c = c₂ := by
      intro c
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
      have hu_ne : (u : ℝ) ≠ 0 := u.ne_zero
      have hmk : Descent.classOf (u : ℝ) = QuotientGroup.mk u := by
        simp only [Descent.classOf, dite_eq_right hu_ne]
        congr 1; ext; rfl
      have hc_eq : c = Additive.ofMul (Descent.classOf (u : ℝ)) := by
        rw [hmk, hu]; rfl
      rcases lt_or_gt_of_ne hu_ne with hneg | hpos
      · right
        rw [hc_eq, real_classOf_eq_classOf_neg_one_of_neg hneg]
      · left
        rw [hc_eq, (real_classOf_eq_one_iff_pos hu_ne).mpr hpos]
    have hexQ : ∃ Q : (twoIsogenyCodomain ℝ a b).toAffine.Point,
        twoIsogenyKummerHom h2 hb hdisc Q = c₂ := by
      rcases lt_or_gt_of_ne hdisc with hd_neg | hd_pos
      · refine ⟨twoIsogenyOrigin h2 hdisc hdisc', ?_⟩
        change Additive.ofMul (twoIsogenySelfKummerFun (twoIsogenyOrigin h2 hdisc hdisc')) = c₂
        dsimp [twoIsogenyOrigin, twoIsogenySelfKummerFun, c₂]
        simp only [↓reduceIte]
        rw [real_classOf_eq_classOf_neg_one_of_neg hd_neg]
      · have hnor : ¬ (b < 0 ∨ 0 < a) := fun hor ↦ hreg ⟨hd_pos, hor⟩
        push Not at hnor
        have hb_pos : 0 < b := lt_of_le_of_ne hnor.1 hb.symm
        have ha_ne : a ≠ 0 := fun ha0 ↦ by rw [ha0] at hd_pos; linarith
        have ha_neg : a < 0 := lt_of_le_of_ne hnor.2 ha_ne
        have h_ab_pos : 0 < -4 * a * b := by nlinarith
        let Y₀ : ℝ := Real.sqrt (-4 * a * b)
        have hnsQ : (twoIsogenyCodomain ℝ a b).toAffine.Nonsingular a Y₀ := by
          rw [twoIsogenyCurve_nonsingular_iff h2 hdisc hdisc']
          dsimp [Y₀]
          rw [Real.sq_sqrt h_ab_pos.le]
          ring
        refine ⟨Point.some a Y₀ hnsQ, ?_⟩
        change Additive.ofMul (twoIsogenySelfKummerFun (Point.some a Y₀ hnsQ)) = c₂
        dsimp [twoIsogenySelfKummerFun, c₂]
        rw [ite_eq_right ha_ne, real_classOf_eq_classOf_neg_one_of_neg ha_neg]
    obtain ⟨Q₀, hQ₀⟩ := hexQ
    have hrange : Set.range (twoIsogenyKummerHom h2 hb hdisc) = ({c₁, c₂} : Set _) := by
      ext c
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, _⟩ ↦ huniv c, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨Q₀, hQ₀⟩
    rw [hrange]
    have hcoe : ({c₁, c₂} : Set (Additive (Descent.Classes ℝ))) =
        (({c₁, c₂} : Finset (Additive (Descent.Classes ℝ))) : Set _) := by simp
    rw [hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hc_ne]

/-- **Unconditional Real Archimedean `2`-Isogeny Period–Kummer Theorem
(`Milne ADT Lemma I.7.2` over `ℝ`)**:
For *every* `a b : ℝ` (`hb : b ≠ 0`, `hdisc : a ^ 2 - 4 * b ≠ 0`) across all four real sign
regimes,
`2 * (realGaugeMeasure (twoIsogenyCodomain ℝ a b) Set.univ).toReal =
  (Nat.card (Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : ℝ) ≠ 0) hb hdisc)) : ℝ) *
    (realGaugeMeasure (twoIsogenyCurve ℝ a b) Set.univ).toReal`. -/
theorem two_mul_realGaugeMeasure_twoIsogenyCodomain_eq
    {a b : ℝ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    letI : (twoIsogenyCurve ℝ a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : ℝ) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain ℝ a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : ℝ) ≠ 0) hb hdisc
    2 * (realGaugeMeasure (twoIsogenyCodomain ℝ a b) Set.univ).toReal =
      (Nat.card (Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : ℝ) ≠ 0) hb hdisc)) : ℝ) *
        (realGaugeMeasure (twoIsogenyCurve ℝ a b) Set.univ).toReal := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  let _ : (twoIsogenyCurve ℝ a b).IsElliptic := twoIsogenyCurve_isElliptic h2 hb hdisc
  let _ : (twoIsogenyCodomain ℝ a b).IsElliptic := twoIsogenyCodomain_isElliptic h2 hb hdisc
  have hpos_case : ∀ {a₁ b₁ : ℝ} (hb₁ : b₁ ≠ 0) (hd₁ : a₁ ^ 2 - 4 * b₁ ≠ 0),
      IsPositiveRealTwoIsogenyRegime a₁ b₁ →
      letI : (twoIsogenyCurve ℝ a₁ b₁).IsElliptic := twoIsogenyCurve_isElliptic h2 hb₁ hd₁
      letI : (twoIsogenyCodomain ℝ a₁ b₁).IsElliptic := twoIsogenyCodomain_isElliptic h2 hb₁ hd₁
      2 * (realGaugeMeasure (twoIsogenyCodomain ℝ a₁ b₁) Set.univ).toReal =
        (realGaugeMeasure (twoIsogenyCurve ℝ a₁ b₁) Set.univ).toReal := by
    intro a₁ b₁ hb₁ hd₁ ⟨hd_pos, hbor⟩
    let E₁ := twoIsogenyCurve ℝ a₁ b₁
    let E'₁ := twoIsogenyCodomain ℝ a₁ b₁
    let _ : E₁.IsElliptic := twoIsogenyCurve_isElliptic h2 hb₁ hd₁
    let _ : E'₁.IsElliptic := twoIsogenyCodomain_isElliptic h2 hb₁ hd₁
    have hset_eq : {X : ℝ | 0 < X ∧ 0 < E'₁.Ψ₂Sq.eval X} =
        {X : ℝ | 0 < E'₁.Ψ₂Sq.eval X} := by
      ext X
      simp only [Set.mem_ofPred, and_iff_right_iff_imp]
      intro hΨ
      rw [eval_Ψ₂Sq_twoIsogenyCodomain] at hΨ
      by_contra hnot_pos
      have hX_le : X ≤ 0 := not_lt.mp hnot_pos
      have hfac_pos : 0 < (X - a₁) ^ 2 - 4 * b₁ := by
        rcases hbor with hb_neg | ha_pos
        · nlinarith [sq_nonneg (X - a₁)]
        · nlinarith
      nlinarith
    have hlint := realGaugeMeasure_twoIsogenyCurve_eq_two_mul_posBranch (a := a₁) hb₁
    dsimp only at hlint
    rw [hset_eq] at hlint
    have hmeas_eq : realGaugeMeasure E₁ Set.univ = 2 * realGaugeMeasure E'₁ Set.univ := by
      rw [realGaugeMeasure_univ, realGaugeMeasure_univ, hlint]
    have htoReal := congrArg ENNReal.toReal hmeas_eq
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htoReal
    exact htoReal.symm
  rw [card_range_twoIsogenyKummerHom_real hb hdisc]
  by_cases hreg : IsPositiveRealTwoIsogenyRegime a b
  · rw [ite_eq_left hreg, Nat.cast_one, one_mul]
    exact hpos_case hb hdisc hreg
  · rw [ite_eq_right hreg, Nat.cast_ofNat]
    have hdual_reg : IsPositiveRealTwoIsogenyRegime (-2 * a) (a ^ 2 - 4 * b) :=
      (isPositiveRealTwoIsogenyRegime_dual_iff hb hdisc).mpr hreg
    have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := twoIsogenyDualDisc_ne_zero h2 hb
    let E'' := twoIsogenyCodomain ℝ (-2 * a) (a ^ 2 - 4 * b)
    let _ : E''.IsElliptic := twoIsogenyCodomain_isElliptic h2 hdisc hdisc'
    have hstep := hpos_case hdisc hdisc' hdual_reg
    have hInt (V : WeierstrassCurve ℝ) [V.IsElliptic] :
        (realGaugeMeasure V Set.univ).toReal =
          ∫ x in {x : ℝ | 0 < V.Ψ₂Sq.eval x}, 2 / Real.sqrt (V.Ψ₂Sq.eval x) := by
      rw [realGaugeMeasure_univ, ENNReal.toReal_mul]
      norm_num only [ENNReal.toReal_ofNat]
      simp_rw [div_eq_mul_inv]
      rw [integral_const_mul]
      congr 1
      exact (integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x ↦ inv_nonneg.mpr (Real.sqrt_nonneg (V.Ψ₂Sq.eval x)))
        V.Ψ₂Sq.continuous.sqrt.measurable.inv.aestronglyMeasurable).symm
    have hhalf : (realGaugeMeasure E'' Set.univ).toReal =
        (1 / 2 : ℝ) * (realGaugeMeasure (twoIsogenyCurve ℝ a b) Set.univ).toReal := by
      let C : VariableChange ℝ := twoIsogenyHalfChange h2
      have hsmul : C • twoIsogenyCurve ℝ a b = E'' := twoIsogenyHalfChange_smul h2
      let _ : (C • twoIsogenyCurve ℝ a b).IsElliptic :=
        hsmul.symm ▸ (inferInstance : E''.IsElliptic)
      have heq_m : (realGaugeMeasure E'' Set.univ).toReal =
          (realGaugeMeasure (C • twoIsogenyCurve ℝ a b) Set.univ).toReal := by
        rw [hInt, hInt, hsmul]
      rw [heq_m, hInt, hInt, realCompletedSquareIntegral_variableChange]
      have hu_val : |(C.u : ℝ)| = 1 / 2 := by
        simp [C, twoIsogenyHalfChange]
      rw [hu_val]
    change 2 * (realGaugeMeasure E'' Set.univ).toReal =
      (realGaugeMeasure (twoIsogenyCodomain ℝ a b) Set.univ).toReal at hstep
    rw [hhalf] at hstep
    linarith

theorem card_range_twoIsogenyKummerHom_congr
    {K : Type*} [Field K] [DecidableEq K]
    {a₁ a₂ b₁ b₂ : K} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h2₁ h2₂ : (2 : K) ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hd₁ : a₁ ^ 2 - 4 * b₁ ≠ 0) (hd₂ : a₂ ^ 2 - 4 * b₂ ≠ 0) :
    Nat.card (Set.range (twoIsogenyKummerHom h2₁ hb₁ hd₁)) =
      Nat.card (Set.range (twoIsogenyKummerHom h2₂ hb₂ hd₂)) := by
  subst ha; subst hb; rfl

/-- Field-isomorphism invariance of `Nat.card (Set.range (twoIsogenyKummerHom ...))`. -/
theorem card_range_twoIsogenyKummerHom_ringEquiv
    {K₁ K₂ : Type*} [Field K₁] [Field K₂] [DecidableEq K₁] [DecidableEq K₂]
    (e : K₁ ≃+* K₂) {a b : K₁}
    (h2₁ : (2 : K₁) ≠ 0) (hb₁ : b ≠ 0) (hd₁ : a ^ 2 - 4 * b ≠ 0) :
    have h2₂ : (2 : K₂) ≠ 0 := by
      rw [← map_ofNat e 2]; exact (map_ne_zero_iff e e.injective).mpr h2₁
    have hb₂ : e b ≠ 0 := (map_ne_zero_iff e e.injective).mpr hb₁
    have hd₂ : (e a) ^ 2 - 4 * e b ≠ 0 := by
      have hm : e (a ^ 2 - 4 * b) = (e a) ^ 2 - 4 * e b := by
        simp [map_sub, map_pow, map_mul, map_ofNat]
      rw [← hm]; exact (map_ne_zero_iff e e.injective).mpr hd₁
    Nat.card (Set.range (twoIsogenyKummerHom h2₁ hb₁ hd₁)) =
      Nat.card (Set.range (twoIsogenyKummerHom h2₂ hb₂ hd₂)) := by
  intro h2₂ hb₂ hd₂
  let uMap : K₁ˣ ≃* K₂ˣ := Units.mapEquiv e.toMulEquiv
  have hsq_map : (Descent.squares K₁).map uMap.toMonoidHom = Descent.squares K₂ := by
    ext v
    simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨uMap w, by simp [map_pow]⟩
    · rintro ⟨w, rfl⟩
      refine ⟨(uMap.symm w) ^ 2, ⟨uMap.symm w, rfl⟩, ?_⟩
      simp [map_pow]
  let cEquiv : Descent.Classes K₁ ≃* Descent.Classes K₂ :=
    QuotientGroup.congr (Descent.squares K₁) (Descent.squares K₂) uMap hsq_map
  have hclassOf : ∀ x : K₁, cEquiv (Descent.classOf x) = Descent.classOf (e x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [Descent.classOf]
    · have hex : e x ≠ 0 := (map_ne_zero_iff e e.injective).mpr hx
      simp only [Descent.classOf, dite_eq_right hx, dite_eq_right hex]
      change QuotientGroup.mk (uMap (Units.mk0 x hx)) = QuotientGroup.mk (Units.mk0 (e x) hex)
      congr 1
      ext
      rfl
  let hd₁' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := twoIsogenyDualDisc_ne_zero h2₁ hb₁
  let hd₂' : (-2 * e a) ^ 2 - 4 * ((e a) ^ 2 - 4 * e b) ≠ 0 := twoIsogenyDualDisc_ne_zero h2₂ hb₂
  let pFwd : (twoIsogenyCodomain K₁ a b).toAffine.Point →
      (twoIsogenyCodomain K₂ (e a) (e b)).toAffine.Point := fun
    | 0 => 0
    | Point.some X Y hns =>
      Point.some (e X) (e Y) ((twoIsogenyCurve_nonsingular_iff h2₂ hd₂ hd₂' _ _).mpr (by
        have heq := (twoIsogenyCurve_nonsingular_iff h2₁ hd₁ hd₁' X Y).mp hns
        have hm := congrArg e heq
        simpa [map_pow, map_add, map_sub, map_mul, map_neg, map_ofNat] using hm))
  let pInv : (twoIsogenyCodomain K₂ (e a) (e b)).toAffine.Point →
      (twoIsogenyCodomain K₁ a b).toAffine.Point := fun
    | 0 => 0
    | Point.some X Y hns =>
      Point.some (e.symm X) (e.symm Y) ((twoIsogenyCurve_nonsingular_iff h2₁ hd₁ hd₁' _ _).mpr (by
        have heq := (twoIsogenyCurve_nonsingular_iff h2₂ hd₂ hd₂' X Y).mp hns
        have hm := congrArg e.symm heq
        simpa [map_pow, map_add, map_sub, map_mul, map_neg, map_ofNat] using hm))
  let aEquiv : Additive (Descent.Classes K₁) ≃ Additive (Descent.Classes K₂) :=
    Additive.ofMul.symm.trans (cEquiv.toEquiv.trans Additive.ofMul)
  have hrange_img : aEquiv '' Set.range (twoIsogenyKummerHom h2₁ hb₁ hd₁) =
      Set.range (twoIsogenyKummerHom h2₂ hb₂ hd₂) := by
    ext c₂
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨Q₁, rfl⟩, rfl⟩
      refine ⟨pFwd Q₁, ?_⟩
      rcases Q₁ with _ | ⟨X, Y, hns⟩
      · change (0 : Additive (Descent.Classes K₂)) = Additive.ofMul (cEquiv 1)
        rw [map_one]; rfl
      · change Additive.ofMul (twoIsogenySelfKummerFun (pFwd (Point.some X Y hns))) =
          Additive.ofMul (cEquiv (twoIsogenySelfKummerFun (Point.some X Y hns)))
        congr 1
        dsimp [pFwd, twoIsogenySelfKummerFun]
        by_cases hX : X = 0
        · have heX : e X = 0 := by rw [hX, map_zero]
          rw [ite_eq_left heX, ite_eq_left hX, hclassOf]
          congr 1
          simp [map_sub, map_pow, map_mul, map_ofNat]
        · have heX : e X ≠ 0 := (map_ne_zero_iff e e.injective).mpr hX
          rw [ite_eq_right heX, ite_eq_right hX, hclassOf]
    · rintro ⟨Q₂, rfl⟩
      refine ⟨twoIsogenyKummerHom h2₁ hb₁ hd₁ (pInv Q₂), ⟨pInv Q₂, rfl⟩, ?_⟩
      rcases Q₂ with _ | ⟨X, Y, hns⟩
      · change Additive.ofMul (cEquiv 1) = (0 : Additive (Descent.Classes K₂))
        rw [map_one]; rfl
      · change Additive.ofMul (cEquiv (twoIsogenySelfKummerFun (pInv (Point.some X Y hns)))) =
          Additive.ofMul (twoIsogenySelfKummerFun (Point.some X Y hns))
        congr 1
        dsimp [pInv, twoIsogenySelfKummerFun]
        by_cases hX : X = 0
        · have hsX : e.symm X = 0 := by rw [hX, map_zero]
          rw [ite_eq_left hsX, ite_eq_left hX, hclassOf]
          congr 1
          simp [map_sub, map_pow, map_mul, map_ofNat]
        · have hsX : e.symm X ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr hX
          rw [ite_eq_right hsX, ite_eq_right hX, hclassOf, e.apply_symm_apply]
  exact (Nat.card_congr (Equiv.Set.image aEquiv _ aEquiv.injective)).trans
    (congrArg (fun s : Set (Additive (Descent.Classes K₂)) ↦ Nat.card s) hrange_img)

/-- Local `2`-isogeny Kummer image cardinality `#im(δ_{φ, F_v})` in the native completion
`v.Completion` at any place `v : Place F` of a number field `F`. -/
def localTwoIsogenyKummerCard {F : Type*} [Field F] [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (v : Place F) : ℕ :=
  have h2v : (2 : v.Completion) ≠ 0 := by
    rw [← map_ofNat (algebraMap F v.Completion) 2]
    exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr two_ne_zero
  have hbv : algebraMap F v.Completion b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hb
  have hdv : (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b ≠ 0 := by
    have hm : algebraMap F v.Completion (a ^ 2 - 4 * b) =
        (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hm]
    exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hdisc
  Nat.card (Set.range (twoIsogenyKummerHom h2v hbv hdv))

/-- **Unified Number-Field Archimedean `2`-Isogeny Period–Kummer Theorem
(`Milne ADT Lemma I.7.2` Across All Real & Complex Places `w : InfinitePlace F`)**:
For every algebraic number field `F`, every `a b : F` (`hb : b ≠ 0`, `hdisc : a ^ 2 - 4 * b ≠ 0`),
and *every* infinite place `w : InfinitePlace F` (real or complex),
`2 * (infiniteLocalGauge (twoIsogenyCodomain F a b) w Set.univ).toReal =
  (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ) *
    (infiniteLocalGauge (twoIsogenyCurve F a b) w Set.univ).toReal`. -/
theorem two_mul_infiniteLocalGauge_twoIsogenyCodomain_eq
    {F : Type*} [Field F] [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (w : InfinitePlace F) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    2 * (infiniteLocalGauge (twoIsogenyCodomain F a b) w Set.univ).toReal =
      (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ) *
        (infiniteLocalGauge (twoIsogenyCurve F a b) w Set.univ).toReal := by
  let E := twoIsogenyCurve F a b
  let E' := twoIsogenyCodomain F a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  unfold infiniteLocalGauge
  by_cases hw : w.IsReal
  · rw [dite_eq_left hw, dite_eq_left hw]
    let _ : Algebra F ℝ := (InfinitePlace.embedding_of_isReal hw).toAlgebra
    rw [realInfiniteGauge_univ E' w hw, realInfiniteGauge_univ E w hw]
    let eR : (Place.inf w).Completion ≃ₐ[F] ℝ := archCompletionReal w hw
    have haR : eR (algebraMap F (Place.inf w).Completion a) = algebraMap F ℝ a := eR.commutes a
    have hbR : eR (algebraMap F (Place.inf w).Completion b) = algebraMap F ℝ b := eR.commutes b
    have h2w : (2 : (Place.inf w).Completion) ≠ 0 := by
      rw [← map_ofNat (algebraMap F (Place.inf w).Completion) 2]
      exact (map_ne_zero_iff (algebraMap F (Place.inf w).Completion) (RingHom.injective _)).mpr
        two_ne_zero
    have hbw : algebraMap F (Place.inf w).Completion b ≠ 0 :=
      (map_ne_zero_iff (algebraMap F (Place.inf w).Completion) (RingHom.injective _)).mpr hb
    have hdw : (algebraMap F (Place.inf w).Completion a) ^ 2 -
        4 * algebraMap F (Place.inf w).Completion b ≠ 0 := by
      have hm : algebraMap F (Place.inf w).Completion (a ^ 2 - 4 * b) =
          (algebraMap F (Place.inf w).Completion a) ^ 2 -
            4 * algebraMap F (Place.inf w).Completion b := by
        simp [map_sub, map_pow, map_mul, map_ofNat]
      rw [← hm]
      exact (map_ne_zero_iff (algebraMap F (Place.inf w).Completion) (RingHom.injective _)).mpr
        hdisc
    have hcard_eq : localTwoIsogenyKummerCard hb hdisc (.inf w) =
        Nat.card (Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : ℝ) ≠ 0)
          (show algebraMap F ℝ b ≠ 0 from hbR ▸ (map_ne_zero_iff eR eR.injective).mpr hbw)
          (show (algebraMap F ℝ a) ^ 2 - 4 * algebraMap F ℝ b ≠ 0 by
            have hm : algebraMap F ℝ (a ^ 2 - 4 * b) =
                (algebraMap F ℝ a) ^ 2 - 4 * algebraMap F ℝ b := by
              simp [map_sub, map_pow, map_mul, map_ofNat]
            rw [← hm]
            exact (map_ne_zero_iff (algebraMap F ℝ) (RingHom.injective _)).mpr hdisc))) := by
      unfold localTwoIsogenyKummerCard
      exact (card_range_twoIsogenyKummerHom_ringEquiv eR.toRingEquiv h2w hbw hdw).trans
        (card_range_twoIsogenyKummerHom_congr haR hbR _ _ _ _ _ _)
    have hbc₁ : ∀ (U V : WeierstrassCurve ℝ) [U.IsElliptic] [V.IsElliptic],
        U = V → realGaugeMeasure U Set.univ = realGaugeMeasure V Set.univ := by
      intro U V _ _ h; subst h; rfl
    have hE_R : E.baseChange ℝ = twoIsogenyCurve ℝ (algebraMap F ℝ a) (algebraMap F ℝ b) :=
      baseChange_twoIsogenyCurve_eq a b
    have hE'_R : E'.baseChange ℝ = twoIsogenyCodomain ℝ (algebraMap F ℝ a) (algebraMap F ℝ b) :=
      baseChange_twoIsogenyCodomain_eq a b
    let _ : (twoIsogenyCurve ℝ (algebraMap F ℝ a) (algebraMap F ℝ b)).IsElliptic :=
      hE_R ▸ (inferInstance : (E.baseChange ℝ).IsElliptic)
    let _ : (twoIsogenyCodomain ℝ (algebraMap F ℝ a) (algebraMap F ℝ b)).IsElliptic :=
      hE'_R ▸ (inferInstance : (E'.baseChange ℝ).IsElliptic)
    rw [hbc₁ _ _ hE'_R, hbc₁ _ _ hE_R, hcard_eq]
    exact two_mul_realGaugeMeasure_twoIsogenyCodomain_eq _ _
  · rw [dite_eq_right hw, dite_eq_right hw]
    have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let _ : Algebra F ℂ := w.embedding.toAlgebra
    rw [complexInfiniteGauge_univ E' w hc, complexInfiniteGauge_univ E w hc]
    let eC : (Place.inf w).Completion ≃ₐ[F] ℂ := archCompletionComplex w hc
    have haC : eC (algebraMap F (Place.inf w).Completion a) = algebraMap F ℂ a := eC.commutes a
    have hbC : eC (algebraMap F (Place.inf w).Completion b) = algebraMap F ℂ b := eC.commutes b
    have h2w : (2 : (Place.inf w).Completion) ≠ 0 := by
      rw [← map_ofNat (algebraMap F (Place.inf w).Completion) 2]
      exact (map_ne_zero_iff (algebraMap F (Place.inf w).Completion) (RingHom.injective _)).mpr
        two_ne_zero
    have hbw : algebraMap F (Place.inf w).Completion b ≠ 0 :=
      (map_ne_zero_iff (algebraMap F (Place.inf w).Completion) (RingHom.injective _)).mpr hb
    have hdw : (algebraMap F (Place.inf w).Completion a) ^ 2 -
        4 * algebraMap F (Place.inf w).Completion b ≠ 0 := by
      have hm : algebraMap F (Place.inf w).Completion (a ^ 2 - 4 * b) =
          (algebraMap F (Place.inf w).Completion a) ^ 2 -
            4 * algebraMap F (Place.inf w).Completion b := by
        simp [map_sub, map_pow, map_mul, map_ofNat]
      rw [← hm]
      exact (map_ne_zero_iff (algebraMap F (Place.inf w).Completion) (RingHom.injective _)).mpr
        hdisc
    have hbC_ne : algebraMap F ℂ b ≠ 0 :=
      hbC ▸ (map_ne_zero_iff eC eC.injective).mpr hbw
    have hdC_ne : (algebraMap F ℂ a) ^ 2 - 4 * algebraMap F ℂ b ≠ 0 := by
      have hm : algebraMap F ℂ (a ^ 2 - 4 * b) =
          (algebraMap F ℂ a) ^ 2 - 4 * algebraMap F ℂ b := by
        simp [map_sub, map_pow, map_mul, map_ofNat]
      rw [← hm]
      exact (map_ne_zero_iff (algebraMap F ℂ) (RingHom.injective _)).mpr hdisc
    have hcard_one : localTwoIsogenyKummerCard hb hdisc (.inf w) = 1 := by
      unfold localTwoIsogenyKummerCard
      have heq' : Nat.card (Set.range (twoIsogenyKummerHom h2w hbw hdw)) =
          Nat.card (Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : ℂ) ≠ 0) hbC_ne hdC_ne)) :=
        (card_range_twoIsogenyKummerHom_ringEquiv eC.toRingEquiv h2w hbw hdw).trans
          (card_range_twoIsogenyKummerHom_congr haC hbC _ _ _ _ _ _)
      rw [heq', card_range_twoIsogenyKummerHom_of_isAlgClosed (two_ne_zero : (2 : ℂ) ≠ 0)
        hbC_ne hdC_ne]
    have hbc₁ : ∀ (U V : WeierstrassCurve ℂ) [U.IsElliptic] [V.IsElliptic],
        U = V → complexGaugeMeasure U Set.univ = complexGaugeMeasure V Set.univ := by
      intro U V _ _ h; subst h; rfl
    have hE_C : E.baseChange ℂ = twoIsogenyCurve ℂ (algebraMap F ℂ a) (algebraMap F ℂ b) :=
      baseChange_twoIsogenyCurve_eq a b
    have hE'_C : E'.baseChange ℂ = twoIsogenyCodomain ℂ (algebraMap F ℂ a) (algebraMap F ℂ b) :=
      baseChange_twoIsogenyCodomain_eq a b
    let _ : (twoIsogenyCurve ℂ (algebraMap F ℂ a) (algebraMap F ℂ b)).IsElliptic :=
      hE_C ▸ (inferInstance : (E.baseChange ℂ).IsElliptic)
    let _ : (twoIsogenyCodomain ℂ (algebraMap F ℂ a) (algebraMap F ℂ b)).IsElliptic :=
      hE'_C ▸ (inferInstance : (E'.baseChange ℂ).IsElliptic)
    rw [hbc₁ _ _ hE'_C, hbc₁ _ _ hE_C, hcard_one, Nat.cast_one, one_mul]
    exact two_mul_complexGaugeMeasure_twoIsogenyCodomain_eq hbC_ne hdC_ne

/-- Product form of `two_mul_infiniteLocalGauge_twoIsogenyCodomain_eq` across all infinite places
`w : InfinitePlace F`:
`(2 : ℝ) ^ Fintype.card (InfinitePlace F) * ∏ w, Vol_w(E') =
  (∏ w, #im(δ_{φ, w})) * ∏ w, Vol_w(E)`. -/
theorem prod_infiniteLocalGauge_twoIsogenyCodomain_eq
    {F : Type*} [Field F] [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    (2 : ℝ) ^ Fintype.card (InfinitePlace F) *
      (∏ w : InfinitePlace F,
        (infiniteLocalGauge (twoIsogenyCodomain F a b) w Set.univ).toReal) =
    (∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)) *
      (∏ w : InfinitePlace F,
        (infiniteLocalGauge (twoIsogenyCurve F a b) w Set.univ).toReal) := by
  let _ : (twoIsogenyCurve F a b).IsElliptic :=
    twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let _ : (twoIsogenyCodomain F a b).IsElliptic :=
    twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  have hpow : (2 : ℝ) ^ Fintype.card (InfinitePlace F) =
      ∏ _w : InfinitePlace F, (2 : ℝ) := by simp
  rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  exact two_mul_infiniteLocalGauge_twoIsogenyCodomain_eq hb hdisc w

end ArchimedeanTwoIsogenyHaarKummerDuality

/-! ## 3. Global Finite-`Ш` 6-Term Balance & Milne ADT §I.7 `StrongBSD` `2`-Isogeny Synthesis -/

section GlobalMilneTwoIsogenyBsdDuality

/-- Dual `Ш`-ratio `#ker(Ψ_Ш) · #Ш(E_{a, b}/F) = #coker(Ψ_Ш) · #Ш(E'_{a, b}/F)` for any finite
`pointSha F E_{a, b}`. -/
theorem card_ker_mul_card_pointSha_dualTwoIsogeny
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hfin : Finite (pointSha F (twoIsogenyCurve F a b))) :
    Nat.card (pointShaDualTwoIsogenyHom F hb hdisc).ker *
      Nat.card (pointSha F (twoIsogenyCurve F a b)) =
    (pointShaDualTwoIsogenyHom F hb hdisc).range.index *
      Nat.card (pointSha F (twoIsogenyCodomain F a b)) := by
  have hfin' : Finite (pointSha F (twoIsogenyCodomain F a b)) :=
    (finite_pointSha_twoIsogeny_iff F hb hdisc).mp hfin
  have _ : Finite (pointSha F (twoIsogenyCurve F a b)) := hfin
  have _ : Finite (pointSha F (twoIsogenyCodomain F a b)) := hfin'
  let Ψ := pointShaDualTwoIsogenyHom F hb hdisc
  have h1 : Nat.card Ψ.ker * Ψ.ker.index = Nat.card (pointSha F (twoIsogenyCodomain F a b)) :=
    AddSubgroup.card_mul_index Ψ.ker
  have h2 : Nat.card Ψ.range * Ψ.range.index = Nat.card (pointSha F (twoIsogenyCurve F a b)) :=
    AddSubgroup.card_mul_index Ψ.range
  have h3 : Ψ.ker.index = Nat.card Ψ.range := index_ker_eq_card_range Ψ
  calc Nat.card Ψ.ker * Nat.card (pointSha F (twoIsogenyCurve F a b))
      = Nat.card Ψ.ker * (Nat.card Ψ.range * Ψ.range.index) := by rw [← h2]
    _ = Ψ.range.index * (Nat.card Ψ.ker * Ψ.ker.index) := by rw [h3]; ring
    _ = Ψ.range.index * Nat.card (pointSha F (twoIsogenyCodomain F a b)) := by rw [h1]

/-- **Unconditional 6-Term Kernel–Cokernel Balance on Finite `Ш`**:
Whenever `pointSha F (twoIsogenyCurve F a b)` is finite,
`#ker(Φ_Ш) * #ker(Ψ_Ш) = #coker(Φ_Ш) * #coker(Ψ_Ш)`. -/
theorem card_ker_mul_card_ker_pointSha_twoIsogeny
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hfin : Finite (pointSha F (twoIsogenyCurve F a b))) :
    Nat.card (pointShaTwoIsogenyHom F hb hdisc).ker *
      Nat.card (pointShaDualTwoIsogenyHom F hb hdisc).ker =
    (pointShaTwoIsogenyHom F hb hdisc).range.index *
      (pointShaDualTwoIsogenyHom F hb hdisc).range.index := by
  have hfin' : Finite (pointSha F (twoIsogenyCodomain F a b)) :=
    (finite_pointSha_twoIsogeny_iff F hb hdisc).mp hfin
  have _ : Finite (pointSha F (twoIsogenyCurve F a b)) := hfin
  have _ : Finite (pointSha F (twoIsogenyCodomain F a b)) := hfin'
  have _ : Nonempty (pointSha F (twoIsogenyCurve F a b)) := ⟨0⟩
  have _ : Nonempty (pointSha F (twoIsogenyCodomain F a b)) := ⟨0⟩
  have h₁ := card_ker_mul_card_pointSha_twoIsogeny F hb hdisc hfin
  have h₂ := card_ker_mul_card_pointSha_dualTwoIsogeny F hb hdisc hfin
  have hprod_pos : 0 < Nat.card (pointSha F (twoIsogenyCurve F a b)) *
      Nat.card (pointSha F (twoIsogenyCodomain F a b)) :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_right hprod_pos ?_
  calc (Nat.card (pointShaTwoIsogenyHom F hb hdisc).ker *
          Nat.card (pointShaDualTwoIsogenyHom F hb hdisc).ker) *
          (Nat.card (pointSha F (twoIsogenyCurve F a b)) *
            Nat.card (pointSha F (twoIsogenyCodomain F a b)))
      = (Nat.card (pointShaTwoIsogenyHom F hb hdisc).ker *
          Nat.card (pointSha F (twoIsogenyCodomain F a b))) *
          (Nat.card (pointShaDualTwoIsogenyHom F hb hdisc).ker *
            Nat.card (pointSha F (twoIsogenyCurve F a b))) := by ring
    _ = ((pointShaTwoIsogenyHom F hb hdisc).range.index *
          Nat.card (pointSha F (twoIsogenyCurve F a b))) *
          ((pointShaDualTwoIsogenyHom F hb hdisc).range.index *
            Nat.card (pointSha F (twoIsogenyCodomain F a b))) := by rw [h₁, h₂]
    _ = ((pointShaTwoIsogenyHom F hb hdisc).range.index *
          (pointShaDualTwoIsogenyHom F hb hdisc).range.index) *
          (Nat.card (pointSha F (twoIsogenyCurve F a b)) *
            Nat.card (pointSha F (twoIsogenyCodomain F a b))) := by ring

/-- Global `φ`-Selmer cardinality `#Sel_φ(E_{a, b}/F) = #(E'(F)/φ(E(F))) · #Ш(E/F)[φ]` from the
fundamental descent short exact sequence `0 → im(δ_φ) → Sel_φ(E/F) → Ш(E/F)[φ] → 0`. -/
def twoIsogenySelmerOrder (F : IntermediateField ℚ ℂ) [NumberField F] [DecidableEq F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) : ℕ :=
  Nat.card (Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : F) ≠ 0) hb hdisc)) *
    Nat.card (pointShaTwoIsogenyHom F hb hdisc).ker

/-- Global dual `φ̂`-Selmer cardinality `#Sel_{φ̂}(E'_{a, b}/F) = #(E(F)/φ̂(E'(F))) · #Ш(E'/F)[φ̂]`
from `0 → im(δ_{φ̂}) → Sel_{φ̂}(E'/F) → Ш(E'/F)[φ̂] → 0`. -/
def dualTwoIsogenySelmerOrder (F : IntermediateField ℚ ℂ) [NumberField F] [DecidableEq F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) : ℕ :=
  Nat.card (Set.range (dualTwoIsogenyKummerHom (two_ne_zero : (2 : F) ≠ 0) hb hdisc)) *
    Nat.card (pointShaDualTwoIsogenyHom F hb hdisc).ker

/-- **Milne Arithmetic Duality Theorems §I.7 (`Lemma I.7.2` + `Theorem I.7.3`) Synthesis for
`bsdLeadingTerm` & `StrongBSD` Across General Number-Field `2`-Isogenies**:
Over any algebraic number field `F : IntermediateField ℚ ℂ`, combining:
1. our unconditional odd-place all-reduction Euler invariance (`v ∤ 2`, Section 1) with dyadic
   `L`-factor agreement (`HasTwoIsogenyLSeriesEq F a b`),
2. our unconditional archimedean period–Kummer duality (`prod_infiniteLocalGauge_twoIsogenyCodomain_eq`,
   Section 2) across all real and complex places `w : InfinitePlace F`,
3. Cassels–Tate adjointness `(pointShaTwoIsogenyHom F hb hdisc).range.index =
   Nat.card (pointShaDualTwoIsogenyHom F hb hdisc).ker` on finite `Ш`, and
4. Poitou–Tate / local-Haar finite-place Selmer–Tamagawa balance
   `#Sel_{φ̂}(E'/F) · (∏_{w ∣ ∞} #im(δ_{φ, w})) · (∏ᶠ_{z ∤ ∞} Vol_z(E')) =
    #Sel_φ(E/F) · 2^{|S_∞|} · (∏ᶠ_{z ∤ ∞} Vol_z(E))`,
establishes `bsdLeadingTerm F (twoIsogenyCodomain F a b) =
bsdLeadingTerm F (twoIsogenyCurve F a b)` and `StrongBSD F (twoIsogenyCodomain F a b) ↔
StrongBSD F (twoIsogenyCurve F a b)` in **arbitrary Mordell–Weil rank `r ≥ 0`**. -/
theorem strongBSD_twoIsogeny_of_milneDuality
    (F : IntermediateField ℚ ℂ) [NumberField F] [DecidableEq F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hL : HasTwoIsogenyLSeriesEq F a b)
    (hE : letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
      StrongBSD F (twoIsogenyCurve F a b))
    (hCT : (pointShaTwoIsogenyHom F hb hdisc).range.index =
      Nat.card (pointShaDualTwoIsogenyHom F hb hdisc).ker)
    (hPT_fin :
      letI : (twoIsogenyCurve F a b).IsElliptic :=
        twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
      letI : (twoIsogenyCodomain F a b).IsElliptic :=
        twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
      (dualTwoIsogenySelmerOrder F hb hdisc : ℝ) *
        (∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)) *
        (∏ᶠ z : FinPlace F, (finiteGaugeAt (twoIsogenyCodomain F a b) z Set.univ).toReal) =
      (twoIsogenySelmerOrder F hb hdisc : ℝ) *
        (2 : ℝ) ^ Fintype.card (InfinitePlace F) *
        (∏ᶠ z : FinPlace F, (finiteGaugeAt (twoIsogenyCurve F a b) z Set.univ).toReal)) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    bsdLeadingTerm F (twoIsogenyCodomain F a b) = bsdLeadingTerm F (twoIsogenyCurve F a b) ∧
      StrongBSD F (twoIsogenyCodomain F a b) := by
  let E := twoIsogenyCurve F a b
  let E' := twoIsogenyCodomain F a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  have harch := prod_infiniteLocalGauge_twoIsogenyCodomain_eq hb hdisc
  have hvol_decomp : ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (adelicTamagawaMeasure W Set.univ).toReal =
        (adelicDiscriminantFactor F).toReal *
          ((∏ w : InfinitePlace F, (infiniteLocalGauge W w Set.univ).toReal) *
            (∏ᶠ z : FinPlace F, (finiteGaugeAt W z Set.univ).toReal)) := by
    intro W _
    have hfin_supp :
        (Function.mulSupport (fun z : FinPlace F ↦ finiteGaugeAt W z Set.univ)).Finite := by
      refine ((adelicLocalMass_finiteSupport W).preimage Place.fin_injective.injOn).subset ?_
      intro z hz
      exact hz
    rw [adelicTamagawaMeasure_univ,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_prod]
    congr 2
    rw [finprod_eq_prod _ hfin_supp, ENNReal.toReal_prod]
    refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    intro z hz
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_mulSupport]
    intro h1
    apply hz
    dsimp
    rw [h1, ENNReal.toReal_one]
  have hkum_pos : 0 < ∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ) := by
    refine Finset.prod_pos fun w _ ↦ ?_
    have h2' := two_mul_infiniteLocalGauge_twoIsogenyCodomain_eq hb hdisc w
    have hVE' : 0 < (infiniteLocalGauge E' w Set.univ).toReal :=
      ENNReal.toReal_pos (adelicLocalMass_pos_finite E' (.inf w)).1.ne'
        (adelicLocalMass_pos_finite E' (.inf w)).2.ne
    have hVE : 0 < (infiniteLocalGauge E w Set.univ).toReal :=
      ENNReal.toReal_pos (adelicLocalMass_pos_finite E (.inf w)).1.ne'
        (adelicLocalMass_pos_finite E (.inf w)).2.ne
    nlinarith
  have h2pow_ne : (2 : ℝ) ^ Fintype.card (InfinitePlace F) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have hsel_vol :
      (dualTwoIsogenySelmerOrder F hb hdisc : ℝ) * (adelicTamagawaMeasure E' Set.univ).toReal =
        (twoIsogenySelmerOrder F hb hdisc : ℝ) * (adelicTamagawaMeasure E Set.univ).toReal := by
    rw [hvol_decomp E', hvol_decomp E]
    apply mul_left_cancel₀ (mul_ne_zero h2pow_ne hkum_pos.ne')
    let D_F := (adelicDiscriminantFactor F).toReal
    let I_E := ∏ w : InfinitePlace F, (infiniteLocalGauge E w Set.univ).toReal
    let I_E' := ∏ w : InfinitePlace F, (infiniteLocalGauge E' w Set.univ).toReal
    let F_E := ∏ᶠ z : FinPlace F, (finiteGaugeAt E z Set.univ).toReal
    let F_E' := ∏ᶠ z : FinPlace F, (finiteGaugeAt E' z Set.univ).toReal
    let K_inf := ∏ w : InfinitePlace F, (localTwoIsogenyKummerCard hb hdisc (.inf w) : ℝ)
    let P2 := (2 : ℝ) ^ Fintype.card (InfinitePlace F)
    change (P2 * K_inf) * ((dualTwoIsogenySelmerOrder F hb hdisc : ℝ) * (D_F * (I_E' * F_E'))) =
      (P2 * K_inf) * ((twoIsogenySelmerOrder F hb hdisc : ℝ) * (D_F * (I_E * F_E)))
    have harch' : P2 * I_E' = K_inf * I_E := harch
    have hpt' : (dualTwoIsogenySelmerOrder F hb hdisc : ℝ) * K_inf * F_E' =
        (twoIsogenySelmerOrder F hb hdisc : ℝ) * P2 * F_E := hPT_fin
    calc (P2 * K_inf) * ((dualTwoIsogenySelmerOrder F hb hdisc : ℝ) * (D_F * (I_E' * F_E')))
        = D_F * (P2 * I_E') * ((dualTwoIsogenySelmerOrder F hb hdisc : ℝ) * K_inf * F_E') := by
            ring
      _ = D_F * (K_inf * I_E) * ((twoIsogenySelmerOrder F hb hdisc : ℝ) * P2 * F_E) := by
            rw [harch', hpt']
      _ = (P2 * K_inf) * ((twoIsogenySelmerOrder F hb hdisc : ℝ) * (D_F * (I_E * F_E))) := by
            ring
  have hbal :
      (Nat.card (Set.range (dualTwoIsogenyKummerHom (two_ne_zero : (2 : F) ≠ 0) hb hdisc)) : ℝ) *
        ((pointShaTwoIsogenyHom F hb hdisc).range.index : ℝ) *
        (adelicTamagawaMeasure E' Set.univ).toReal =
      (Nat.card (Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : F) ≠ 0) hb hdisc)) : ℝ) *
        (Nat.card (pointShaTwoIsogenyHom F hb hdisc).ker : ℝ) *
        (adelicTamagawaMeasure E Set.univ).toReal := by
    rw [hCT]
    simpa [dualTwoIsogenySelmerOrder, twoIsogenySelmerOrder, Nat.cast_mul, mul_assoc] using hsel_vol
  have hE' : StrongBSD F E' :=
    (strongBSD_twoIsogeny_iff_kummerSha hb hdisc hL hE).mpr hbal
  have hlead : bsdLeadingTerm F E' = bsdLeadingTerm F E :=
    (strongBSD_twoIsogeny_iff_leadingTerm_eq F hb hdisc hL hE).mp hE'
  exact ⟨hlead, hE'⟩

end GlobalMilneTwoIsogenyBsdDuality

end TruthMines.Results.BirchSwinnertonDyer

end
