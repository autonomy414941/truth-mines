module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
public import TruthMines.Core.NumberTheory.Arith.Place.Below
public import TruthMines.Core.NumberTheory.Arith.Prime.Summable
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.RationalEulerCoefficients
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.HasseBound
import TruthMines.Core.Algebra.Polynomial.ConjugateQuadraticRoots

/-!
# Number-Field Hasse–Weil `L`-Series: Hasse Coefficient Bounds, `{3 / 2 < s.re}` Analyticity, Convergent Euler Product, and Non-Vanishing

Establishes the unconditional local and global Hasse–Weil `L`-series theory for arbitrary
Weierstrass curves `W : WeierstrassCurve K` over an arbitrary number field `K`:

1. **Adic-Completion Residue Fields & Northcott**: canonical ring isomorphism
   `(A ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)` over any Dedekind
   domain `A`, residue cardinality `Nat.card (ResidueField (p.adicCompletionIntegers K)) = p.asIdeal.absNorm`,
   and the `Northcott` finiteness property across `HeightOneSpectrum (𝓞 K)`.
2. **Local DVR Euler Power-Series Bounds & Hasse-Disk Convergence**: uniform coefficient bound
   `|((W_loc.localPowerSeries R).coeff k : ℝ)| ≤ (k + 1) * (√q)^k` from `hasse_bound_finiteField`
   across good, multiplicative, and additive reduction, and absolute convergence to
   `(eval z ((W_loc.localPolynomial R).map (Int.castRingHom ℂ)))⁻¹ ≠ 0` on `‖z‖ < (√q)⁻¹`.
3. **General Number-Field `WeierstrassCurve.LFunction` Bounds**: multiplicativity, prime-power
   place-product extraction over `pPlaces K ℓ`, uniform Deligne/Hasse bound
   `|(W.LFunction n : ℝ)| ≤ ((ArithmeticFunction.zeta ^ (2 * Module.finrank ℚ K)) n : ℝ) * √n`,
   and the rational `[ℚ : ℚ] = 1` specialization `|(W.LFunction n : ℝ)| ≤ n.divisors.card * √n`.
4. **`{3 / 2 < s.re}` Convergence, Analyticity, Euler Product, and Non-Vanishing**:
   `LSeriesSummable`, `LSeries.abscissaOfAbsConv ≤ 3 / 2`, `AnalyticOnNhd` on `{3 / 2 < s.re}`,
   `Summable (fun v ↦ ‖numberFieldEulerFactor W s v - 1‖)`, `HasProd (numberFieldEulerFactor W s) (W.LSeries s)`,
   and `W.LSeries s ≠ 0` across the Hasse half-plane `{3 / 2 < s.re}`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open Filter Topology Polynomial NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
open scoped Classical BigOperators LSeries.notation

/-! ## Section 1: Adic-Completion Residue Fields and Northcott Finiteness -/

section AdicCompletionResidue

/-- Canonical ring isomorphism `(A ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)`
at any height-one prime `v` of a Dedekind domain `A` with fraction field `K`. -/
def adicCompletionResidueFieldEquiv
    (A : Type*) [CommRing A] [IsDedekindDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) :
    (A ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let φ : A →+* IsLocalRing.ResidueField R_v :=
    (IsLocalRing.residue R_v).comp (algebraMap A R_v)
  have hker : RingHom.ker φ = v.asIdeal := by
    ext a
    rw [RingHom.mem_ker]
    change IsLocalRing.residue R_v (algebraMap A R_v a) = 0 ↔ a ∈ v.asIdeal
    rw [residue_eq_zero_iff]
    refine (Valuation.mem_maximalIdeal_iff _ _).trans ?_
    change Valued.v ((algebraMap A K a : K) : K_v) < 1 ↔ a ∈ v.asIdeal
    rw [v.valuedAdicCompletion_eq_valuation' (algebraMap A K a), v.valuation_lt_one_iff_mem a]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hnhds : {z : K_v | Valued.v (z - (x : K_v)) < 1} ∈ 𝓝 (x : K_v) := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun z hz ↦ ?_⟩
      exact (Valuation.restrict_lt_one_iff _).mp hz
    obtain ⟨k, hk⟩ := (v.denseRange_algebraMap K).mem_nhds hnhds
    change Valued.v ((k : K_v) - (x : K_v)) < 1 at hk
    have hk_le : v.valuation K k ≤ 1 := by
      rw [← v.valuedAdicCompletion_eq_valuation' k]
      have hsum : (k : K_v) = ((k : K_v) - (x : K_v)) + (x : K_v) := by ring
      rw [hsum]
      exact (Valuation.map_add _ _ _).trans (max_le hk.le x.2)
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hk_le (1 : (ℤᵐ⁰)ˣ)
    have ha_compl : Valued.v (((algebraMap A K a : K) : K_v) - (k : K_v)) < 1 := by
      have hcoe : ((algebraMap A K a : K) : K_v) - (k : K_v) =
          ((algebraMap A K a - k : K) : K_v) := by
        change algebraMap K K_v (algebraMap A K a) - algebraMap K K_v k =
          algebraMap K K_v (algebraMap A K a - k)
        exact (map_sub (algebraMap K K_v) (algebraMap A K a) k).symm
      rw [hcoe, v.valuedAdicCompletion_eq_valuation']
      simpa using ha
    have hdiff_lt : Valued.v (((algebraMap A R_v a - x : R_v) : K_v)) < 1 := by
      have hsplit : ((algebraMap A R_v a - x : R_v) : K_v) =
          (((algebraMap A K a : K) : K_v) - (k : K_v)) + ((k : K_v) - (x : K_v)) := by
        change ((algebraMap A K a : K) : K_v) - (x : K_v) = _
        ring
      rw [hsplit]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt ha_compl hk)
    have hmem : algebraMap A R_v a - x ∈ IsLocalRing.maximalIdeal R_v :=
      (Valuation.mem_maximalIdeal_iff _ _).mpr hdiff_lt
    refine ⟨a, ?_⟩
    change IsLocalRing.residue R_v (algebraMap A R_v a) = IsLocalRing.residue R_v x
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

@[simp]
theorem adicCompletionResidueFieldEquiv_mk
    (A : Type*) [CommRing A] [IsDedekindDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) (a : A) :
    adicCompletionResidueFieldEquiv A K v (Ideal.Quotient.mk v.asIdeal a) =
      IsLocalRing.residue (v.adicCompletionIntegers K)
        (algebraMap A (v.adicCompletionIntegers K) a) := by
  unfold adicCompletionResidueFieldEquiv
  rfl

instance instFiniteResidueFieldAdicCompletionIntegers
    {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) := by
  have : Finite (𝓞 K ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ p.asIdeal)
    (adicCompletionResidueFieldEquiv (𝓞 K) K p).toEquiv

/-- The cardinality of the residue field of `p.adicCompletionIntegers K` equals `p.asIdeal.absNorm`. -/
theorem card_residueField_adicCompletionIntegers_eq_absNorm
    {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = p.asIdeal.absNorm := by
  rw [Nat.card_congr (adicCompletionResidueFieldEquiv (𝓞 K) K p).symm.toEquiv]
  rfl

/-- `Northcott` property for residue-field cardinalities across `p : HeightOneSpectrum (𝓞 K)`. -/
theorem northcott_card_residueField_adicCompletionIntegers
    (K : Type*) [Field K] [NumberField K] :
    Northcott (fun p : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))) where
  finite_le B := by
    have : Infinite (𝓞 K) := Module.Free.infinite ℤ (𝓞 K)
    simpa only [card_residueField_adicCompletionIntegers_eq_absNorm] using
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) B

end AdicCompletionResidue

/-! ## Section 2: Local DVR Euler Power-Series Bounds and Hasse-Disk Convergence -/

section LocalEulerBounds

/-- The constant coefficient of `(W_loc.localPolynomial R : PowerSeries ℤ)` is `1`. -/
theorem constantCoeff_localPolynomial
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W_loc.localPolynomial R : PowerSeries ℤ) = 1 := by
  rw [Polynomial.constantCoeff_coe]
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

/-- **Uniform Hasse Bound on Local Euler Power-Series Coefficients**:
Over any discrete valuation ring `R` with finite residue field of cardinality
`q = Nat.card (IsLocalRing.ResidueField R)`, every Weierstrass curve `W_loc : WeierstrassCurve K`
over the fraction field `K` satisfies
`|((W_loc.localPowerSeries R).coeff k : ℝ)| ≤ (k + 1) * (Real.sqrt q) ^ k` for all `k : ℕ`. -/
theorem abs_localPowerSeries_coeff_le
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) (k : ℕ) :
    |((W_loc.localPowerSeries R).coeff k : ℝ)| ≤
      ((k : ℝ) + 1) * (Real.sqrt (Nat.card (IsLocalRing.ResidueField R) : ℝ)) ^ k := by
  let _ : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  let q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq_gt : 1 < q := by
    dsimp [q]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hq_gt.le)
  have hone_le_rhs : (1 : ℝ) ≤ ((k : ℝ) + 1) * (Real.sqrt (q : ℝ)) ^ k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpow1 : (1 : ℝ) ≤ (Real.sqrt (q : ℝ)) ^ k := one_le_pow₀ hsqrt_ge_one
    nlinarith
  let f : PowerSeries ℤ := W_loc.localPowerSeries R
  have hf0 : f.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact dvr_constantCoeff_localPowerSeries R W_loc
  have hmul : f * (W_loc.localPolynomial R : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (W_loc.localPolynomial R : PowerSeries ℤ) 1
      (by simpa using constantCoeff_localPolynomial R W_loc)
  let W' : WeierstrassCurve K := W_loc.minimal R
  by_cases hgood : W'.HasGoodReduction R
  · have _ : (W'.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (R := R) (W := W')).mp hgood
    let a : ℤ := (q : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have hhasse_int : a ^ 2 ≤ 4 * (q : ℤ) := hasse_bound_finiteField (W'.reduction R)
    have hhasse_real : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast hhasse_int
    have hpoly : W_loc.localPolynomial R =
        1 - C a * Polynomial.X + C (q : ℤ) * Polynomial.X ^ 2 := by
      unfold WeierstrassCurve.localPolynomial
      exact ite_eq_left hgood
    have hP_coe : (W_loc.localPolynomial R : PowerSeries ℤ) =
        1 - PowerSeries.X * PowerSeries.C a +
          PowerSeries.X ^ 2 * PowerSeries.C (q : ℤ) := by
      rw [hpoly]
      push_cast
      ring
    have hrel : f - (f * PowerSeries.X) * PowerSeries.C a +
        (f * PowerSeries.X ^ 2) * PowerSeries.C (q : ℤ) = 1 := by
      calc f - (f * PowerSeries.X) * PowerSeries.C a +
              (f * PowerSeries.X ^ 2) * PowerSeries.C (q : ℤ)
          = f * (1 - PowerSeries.X * PowerSeries.C a +
              PowerSeries.X ^ 2 * PowerSeries.C (q : ℤ)) := by ring
        _ = f * (W_loc.localPolynomial R : PowerSeries ℤ) := by rw [← hP_coe]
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
    have hf_rec : ∀ m : ℕ, f.coeff (m + 2) = a * f.coeff (m + 1) - (q : ℤ) * f.coeff m := by
      intro m
      have hcm := congrArg (PowerSeries.coeff (m + 2)) hrel
      simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
        ite_eq_right (by omega : m + 2 ≠ 0)] at hcm
      have hx1 : PowerSeries.coeff (m + 2) (f * PowerSeries.X) = f.coeff (m + 1) := by simp
      have hx2 : PowerSeries.coeff (m + 2) (f * PowerSeries.X ^ 2) = f.coeff m := by simp
      rw [hx1, hx2] at hcm
      linarith
    obtain ⟨α,β,hs,hp,hβ_conj,hnorm_α,hnorm_β⟩ :=
      TruthMines.Core.Algebra.Polynomial.exists_conjugate_quadratic_roots
        (a : ℝ) (q : ℝ) hhasse_real
    have hα_add_β : α+β=(a : ℂ) := by exact_mod_cast hs
    have hα_mul_β : α*β=(q : ℂ) := by exact_mod_cast hp
    let S : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j)
    have hS_zero : S 0 = 1 := by simp [S]
    have hS_one : S 1 = (a : ℂ) := by
      simp only [S, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, pow_zero, one_mul, Nat.sub_self, pow_one, mul_one]
      rw [add_comm, hα_add_β]
    have hS_step : ∀ m : ℕ, S (m + 1) = β ^ (m + 1) + α * S m := by
      intro m
      dsimp [S]
      rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]
    have hS_rec : ∀ m : ℕ, S (m + 2) = (a : ℂ) * S (m + 1) - (q : ℂ) * S m := by
      intro m
      rw [← hα_add_β, ← hα_mul_β]
      have h1 := hS_step (m + 1)
      have h2 := hS_step m
      calc S (m + 2) = β ^ (m + 2) + α * S (m + 1) := h1
        _ = β * (S (m + 1) - α * S m) + α * S (m + 1) := by
            have hβ_sub : S (m + 1) - α * S m = β ^ (m + 1) := sub_eq_of_eq_add h2
            rw [hβ_sub, pow_succ']
        _ = (α + β) * S (m + 1) - (α * β) * S m := by ring
    have hc_eq_S : ∀ m : ℕ, ((f.coeff m : ℤ) : ℂ) = S m ∧
        ((f.coeff (m + 1) : ℤ) : ℂ) = S (m + 1) := by
      intro m
      induction m with
      | zero => exact ⟨by simp [hf0, hS_zero], by simp [hf1, hS_one]⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [hf_rec n]; push_cast; rw [ih.1, ih.2, hS_rec n]
    have hck : ((f.coeff k : ℤ) : ℂ) = S k := (hc_eq_S k).1
    have hnorm_eq : |((f.coeff k : ℤ) : ℝ)| = ‖S k‖ := by
      rw [← hck, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    calc ‖S k‖ = ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖ := rfl
      _ ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (k + 1), (Real.sqrt (q : ℝ)) ^ k := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow, hnorm_α, hnorm_β, ← pow_add,
            Nat.add_sub_of_le hj_le]
      _ = ((k : ℝ) + 1) * (Real.sqrt (q : ℝ)) ^ k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; rfl
  · suffices h1 : |((f.coeff k : ℤ) : ℝ)| ≤ 1 from h1.trans hone_le_rhs
    by_cases hsplit : W'.HasSplitMultiplicativeReduction R
    · have hpoly : W_loc.localPolynomial R = 1 - Polynomial.X := by
        unfold WeierstrassCurve.localPolynomial
        rw [ite_eq_right hgood, ite_eq_left hsplit]
      have hrel : f - f * PowerSeries.X = 1 := by
        have hP : (W_loc.localPolynomial R : PowerSeries ℤ) = 1 - PowerSeries.X := by
          rw [hpoly]; push_cast; rfl
        calc f - f * PowerSeries.X = f * (1 - PowerSeries.X) := by ring
          _ = 1 := hP ▸ hmul
      have hall : ∀ m : ℕ, f.coeff m = 1 := by
        intro m
        induction m with
        | zero => exact hf0
        | succ n ih =>
          have hc := congrArg (PowerSeries.coeff (n + 1)) hrel
          simp only [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)] at hc
          have hx : PowerSeries.coeff (n + 1) (f * PowerSeries.X) = f.coeff n := by simp
          rw [hx, ih] at hc; linarith
      simp [hall k]
    · by_cases hmult : W'.HasMultiplicativeReduction R
      · have hpoly : W_loc.localPolynomial R = 1 + Polynomial.X := by
          unfold WeierstrassCurve.localPolynomial
          rw [ite_eq_right hgood, ite_eq_right hsplit, ite_eq_left hmult]
        have hrel : f + f * PowerSeries.X = 1 := by
          have hP : (W_loc.localPolynomial R : PowerSeries ℤ) = 1 + PowerSeries.X := by
            rw [hpoly]; push_cast; rfl
          calc f + f * PowerSeries.X = f * (1 + PowerSeries.X) := by ring
            _ = 1 := hP ▸ hmul
        have hall : ∀ m : ℕ, |((f.coeff m : ℤ) : ℝ)| = 1 := by
          intro m
          induction m with
          | zero => simp [hf0]
          | succ n ih =>
            have hc := congrArg (PowerSeries.coeff (n + 1)) hrel
            simp only [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)] at hc
            have hx : PowerSeries.coeff (n + 1) (f * PowerSeries.X) = f.coeff n := by simp
            rw [hx] at hc
            have hneg : f.coeff (n + 1) = -f.coeff n := by linarith
            rw [hneg, Int.cast_neg, abs_neg, ih]
        exact (hall k).le
      · have hpoly : W_loc.localPolynomial R = 1 := by
          unfold WeierstrassCurve.localPolynomial
          rw [ite_eq_right hgood, ite_eq_right hsplit, ite_eq_right hmult]
        have hf_eq_one : f = 1 := by
          have hP : (W_loc.localPolynomial R : PowerSeries ℤ) = 1 := by
            rw [hpoly]; push_cast; rfl
          simpa [hP] using hmul
        rw [hf_eq_one, PowerSeries.coeff_one]
        split_ifs <;> norm_num

/-- Every `W_loc.localPolynomial R` has the quadratic form `1 + C c₁ * X + C c₂ * X ^ 2`. -/
private theorem exists_localPolynomial_eq_quadratic
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) :
    ∃ c₁ c₂ : ℤ, W_loc.localPolynomial R =
      1 + C c₁ * Polynomial.X + C c₂ * Polynomial.X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · refine ⟨-((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
      (Nat.card ((W_loc.minimal R).reduction R).toAffine.Point : ℤ)),
      (Nat.card (IsLocalRing.ResidueField R) : ℤ), ?_⟩
    simp only [map_neg]
    ring
  · exact ⟨-1, 0, by simp; ring⟩
  · exact ⟨1, 0, by simp⟩
  · exact ⟨0, 0, by simp⟩

/-- Absolute summability of `fun k ↦ ((W_loc.localPowerSeries R).coeff k : ℂ) * z ^ k` on the
Hasse disk `‖z‖ < (Real.sqrt q)⁻¹`. -/
theorem summable_localPowerSeries_eval
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) {z : ℂ}
    (hz : ‖z‖ < (Real.sqrt (Nat.card (IsLocalRing.ResidueField R) : ℝ))⁻¹) :
    Summable (fun k : ℕ ↦ (((W_loc.localPowerSeries R).coeff k : ℤ) : ℂ) * z ^ k) := by
  let _ : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  let q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := by
    apply Real.sqrt_pos.mpr
    have : 1 < q := by dsimp [q]; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    exact_mod_cast lt_trans Nat.zero_lt_one this
  let r : ℝ := Real.sqrt (q : ℝ) * ‖z‖
  have hr_nonneg : 0 ≤ r := mul_nonneg hq_pos.le (norm_nonneg z)
  have hr_lt_one : r < 1 := by
    dsimp [r]
    calc Real.sqrt (q : ℝ) * ‖z‖ < Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ))⁻¹ :=
          mul_lt_mul_of_pos_left hz hq_pos
      _ = 1 := mul_inv_cancel₀ hq_pos.ne'
  have hmaj : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) := by
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (by rwa [Real.norm_of_nonneg hr_nonneg])
    have h2 : Summable (fun k : ℕ ↦ (1 : ℝ) * r ^ k) := by
      simpa using summable_geometric_of_lt_one hr_nonneg hr_lt_one
    simpa only [add_mul, one_mul] using h1.add h2
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  calc |(((W_loc.localPowerSeries R).coeff k : ℤ) : ℝ)| * ‖z‖ ^ k
      ≤ (((k : ℝ) + 1) * (Real.sqrt (q : ℝ)) ^ k) * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right (abs_localPowerSeries_coeff_le R W_loc k)
          (pow_nonneg (norm_nonneg z) k)
    _ = ((k : ℝ) + 1) * r ^ k := by dsimp [r]; rw [mul_pow]; ring

/-- On the Hasse disk `‖z‖ < (Real.sqrt q)⁻¹`, the power series of `W_loc.localPowerSeries R`
is the multiplicative inverse of `eval z ((W_loc.localPolynomial R).map (Int.castRingHom ℂ))`. -/
theorem tsum_localPowerSeries_mul_localPolynomial_eval
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) {z : ℂ}
    (hz : ‖z‖ < (Real.sqrt (Nat.card (IsLocalRing.ResidueField R) : ℝ))⁻¹) :
    (∑' k : ℕ, (((W_loc.localPowerSeries R).coeff k : ℤ) : ℂ) * z ^ k) *
      Polynomial.eval z ((W_loc.localPolynomial R).map (Int.castRingHom ℂ)) = 1 := by
  let f : PowerSeries ℤ := W_loc.localPowerSeries R
  let P : ℤ[X] := W_loc.localPolynomial R
  obtain ⟨c₁, c₂, hP_eq⟩ : ∃ c₁ c₂ : ℤ, P = 1 + C c₁ * Polynomial.X + C c₂ * Polynomial.X ^ 2 :=
    exists_localPolynomial_eq_quadratic R W_loc
  have hP_eval : Polynomial.eval z (P.map (Int.castRingHom ℂ)) =
      1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 := by
    rw [hP_eq]; simp
  have hmul : f * (P : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul (P : PowerSeries ℤ) 1
      (by simpa [P] using constantCoeff_localPolynomial R W_loc)
  have hP_ps : (P : PowerSeries ℤ) =
      1 + PowerSeries.X * PowerSeries.C c₁ + PowerSeries.X ^ 2 * PowerSeries.C c₂ := by
    rw [hP_eq]; push_cast; ring
  have hrel : f + (f * PowerSeries.X) * PowerSeries.C c₁ +
      (f * PowerSeries.X ^ 2) * PowerSeries.C c₂ = 1 := by
    calc f + (f * PowerSeries.X) * PowerSeries.C c₁ +
            (f * PowerSeries.X ^ 2) * PowerSeries.C c₂
        = f * (1 + PowerSeries.X * PowerSeries.C c₁ +
            PowerSeries.X ^ 2 * PowerSeries.C c₂) := by ring
      _ = f * (P : PowerSeries ℤ) := by rw [← hP_ps]
      _ = 1 := hmul
  have hf0 : f.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact dvr_constantCoeff_localPowerSeries R W_loc
  have hf1 : f.coeff 1 + c₁ * f.coeff 0 = 0 := by
    have hc1 := congrArg (PowerSeries.coeff 1) hrel
    simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
      ite_eq_right one_ne_zero] at hc1
    have hx1 : PowerSeries.coeff 1 (f * PowerSeries.X) = f.coeff 0 := by simp
    have hx2 : PowerSeries.coeff 1 (f * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow', ite_eq_right (by decide)]
    rw [hx1, hx2, zero_mul, add_zero] at hc1
    linarith
  have hf_rec : ∀ m : ℕ, f.coeff (m + 2) + c₁ * f.coeff (m + 1) + c₂ * f.coeff m = 0 := by
    intro m
    have hcm := congrArg (PowerSeries.coeff (m + 2)) hrel
    simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
      ite_eq_right (by omega : m + 2 ≠ 0)] at hcm
    have hx1 : PowerSeries.coeff (m + 2) (f * PowerSeries.X) = f.coeff (m + 1) := by simp
    have hx2 : PowerSeries.coeff (m + 2) (f * PowerSeries.X ^ 2) = f.coeff m := by simp
    rw [hx1, hx2] at hcm
    linarith
  let term : ℕ → ℂ := fun k ↦ ((f.coeff k : ℤ) : ℂ) * z ^ k
  have hsum : Summable term := summable_localPowerSeries_eval R W_loc hz
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 2), term k) * (1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2) =
        1 + ((c₁ : ℂ) * term (N + 1) + (c₂ : ℂ) * z * term N) * z +
          (c₂ : ℂ) * term (N + 1) * z ^ 2 := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, term,
        pow_zero, pow_one, hf0, Int.cast_one, one_mul]
      have hf1C : ((f.coeff 1 : ℤ) : ℂ) + (c₁ : ℂ) = 0 := by
        have : f.coeff 1 + c₁ = 0 := by simpa [hf0] using hf1
        exact_mod_cast this
      linear_combination z * hf1C
    | succ M ih =>
      rw [show M + 1 + 2 = (M + 2) + 1 by omega, Finset.sum_range_succ, add_mul, ih]
      have hrecC : ((f.coeff (M + 2) : ℤ) : ℂ) + (c₁ : ℂ) * ((f.coeff (M + 1) : ℤ) : ℂ) +
          (c₂ : ℂ) * ((f.coeff M : ℤ) : ℂ) = 0 := by
        exact_mod_cast hf_rec M
      dsimp [term]
      rw [pow_succ z (M + 1), pow_succ z M]
      linear_combination (z ^ (M + 2)) * hrecC
  have htend_zero : Tendsto term atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have htend_lhs :
      Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.range (N + 2), term k) * (1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2))
        atTop (𝓝 ((∑' k : ℕ, term k) * (1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2))) :=
    ((hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).mul_const _)
  have htend_N1 : Tendsto (fun N : ℕ ↦ term (N + 1)) atTop (𝓝 0) :=
    htend_zero.comp (tendsto_add_atTop_nat 1)
  have htend_rhs :
      Tendsto (fun N : ℕ ↦
        1 + ((c₁ : ℂ) * term (N + 1) + (c₂ : ℂ) * z * term N) * z +
          (c₂ : ℂ) * term (N + 1) * z ^ 2)
        atTop (𝓝 1) := by
    have h0 : (1 : ℂ) = 1 + ((c₁ : ℂ) * 0 + (c₂ : ℂ) * z * 0) * z + (c₂ : ℂ) * 0 * z ^ 2 := by
      ring
    conv in (𝓝 (1 : ℂ)) => rw [h0]
    exact ((tendsto_const_nhds.add
      (((htend_N1.const_mul _).add (htend_zero.const_mul _)).mul_const z)).add
      ((htend_N1.const_mul _).mul_const (z ^ 2)))
  have heq := tendsto_nhds_unique htend_lhs (htend_rhs.congr fun N ↦ (hpart N).symm)
  dsimp [term, f, P] at heq hP_eval
  rwa [hP_eval]

/-- **Non-Vanishing of the Local Euler Polynomial on the Hasse Disk `‖z‖ < (Real.sqrt q)⁻¹`**:
Every complex root of `(W_loc.localPolynomial R).map (Int.castRingHom ℂ)` has modulus `≥ (√q)⁻¹`. -/
theorem localPolynomial_eval_ne_zero
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) {z : ℂ}
    (hz : ‖z‖ < (Real.sqrt (Nat.card (IsLocalRing.ResidueField R) : ℝ))⁻¹) :
    Polynomial.eval z ((W_loc.localPolynomial R).map (Int.castRingHom ℂ)) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (tsum_localPowerSeries_mul_localPolynomial_eval R W_loc hz)

/-- **Convergent Complex Power-Series Expansion of the Local Euler Factor**:
On `‖z‖ < (Real.sqrt q)⁻¹`, `∑_{k ≥ 0} (W_loc.localPowerSeries R).coeff k · z^k` converges to
`(eval z ((W_loc.localPolynomial R).map (Int.castRingHom ℂ)))⁻¹`. -/
theorem hasSum_localPowerSeries_eval
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) {z : ℂ}
    (hz : ‖z‖ < (Real.sqrt (Nat.card (IsLocalRing.ResidueField R) : ℝ))⁻¹) :
    HasSum (fun k : ℕ ↦ (((W_loc.localPowerSeries R).coeff k : ℤ) : ℂ) * z ^ k)
      (Polynomial.eval z ((W_loc.localPolynomial R).map (Int.castRingHom ℂ)))⁻¹ := by
  have hsum := (summable_localPowerSeries_eval R W_loc hz).hasSum
  have hmul := tsum_localPowerSeries_mul_localPolynomial_eval R W_loc hz
  have htsum : (∑' k : ℕ, (((W_loc.localPowerSeries R).coeff k : ℤ) : ℂ) * z ^ k) =
      (Polynomial.eval z ((W_loc.localPolynomial R).map (Int.castRingHom ℂ)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  rwa [← htsum]

end LocalEulerBounds

/-! ## Section 3: Number-Field `WeierstrassCurve.LFunction` Multiplicativity and Hasse Coefficient Bounds -/

section NumberFieldLFunctionBounds

/-- Multiplicativity of `W.LFunction` for every Weierstrass curve `W` over any number field `K`. -/
theorem numberField_LFunction_isMultiplicative
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    ArithmeticFunction.IsMultiplicative W.LFunction := by
  let _ : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) :=
    northcott_card_residueField_adicCompletionIntegers K
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v ↦ ?_
  unfold WeierstrassCurve.localEulerFactor
  refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _
    (dvr_constantCoeff_localPowerSeries _ _)
  let v' : FinPlace K := v
  rw [card_residueField_adicCompletionIntegers_eq_absNorm, FinPlace.absNorm_eq v']
  exact v'.resPrime.property.isPrimePow.pow v'.f_pos.ne'

@[simp]
theorem numberField_LFunction_one
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 :=
  (numberField_LFunction_isMultiplicative W).1

theorem numberField_LFunction_mul_of_coprime
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    W.LFunction (m * n) = W.LFunction m * W.LFunction n :=
  (numberField_LFunction_isMultiplicative W).2 hcop

/-- **Number-Field Prime-Power Coefficient Extraction for `WeierstrassCurve.LFunction`**:
For any number field `K`, any `W : WeierstrassCurve K`, any rational prime `ℓ`, and any `k : ℕ`,
`W.LFunction (ℓ ^ k) = (∏ v ∈ pPlaces K ℓ, (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) (ℓ ^ k)`. -/
theorem numberField_LFunction_prime_pow_eq_prod_pPlaces
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (k : ℕ) :
    W.LFunction (ℓ ^ k) =
      (∏ v ∈ pPlaces K ℓ,
        (W.baseChange (v.adicCompletion K)).localEulerFactor
          (v.adicCompletionIntegers K)) (ℓ ^ k) := by
  let q_fn : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  have _ : Northcott q_fn := northcott_card_residueField_adicCompletionIntegers K
  let ps_fn : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let ef_fn : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ :=
    fun v ↦ ArithmeticFunction.ofPowerSeries (q_fn v) (ps_fn v)
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q_fn ps_fn
    (fun v ↦ dvr_constantCoeff_localPowerSeries _ _) (ℓ ^ k)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  let P_ℓ : Finset (HeightOneSpectrum (𝓞 K)) := pPlaces K ℓ
  let T : Finset (HeightOneSpectrum (𝓞 K)) := S₀ \ P_ℓ
  let S : Finset (HeightOneSpectrum (𝓞 K)) := P_ℓ ∪ T
  have hS_ge : S₀ ≤ S := by
    intro v hv
    by_cases hP : v ∈ P_ℓ
    · exact Finset.mem_union_left _ hP
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hP⟩)
  have hPT_disj : Disjoint P_ℓ T := Finset.disjoint_sdiff
  have hprod_eq : (∏ v ∈ S, ef_fn v) (ℓ ^ k) = W.LFunction (ℓ ^ k) := hS₀ S hS_ge
  have hef_other : ∀ {v : HeightOneSpectrum (𝓞 K)}, v ∉ P_ℓ →
      ∀ {d : ℕ}, d ∣ ℓ ^ k → ef_fn v d = if d = 1 then 1 else 0 := by
    intro v hv_not d hdvd
    by_cases hd1 : d = 1
    · subst hd1
      rw [ite_eq_left rfl]
      dsimp [ef_fn]
      rw [ArithmeticFunction.ofPowerSeries_apply_one]
      exact dvr_constantCoeff_localPowerSeries _ _
    · rw [ite_eq_right hd1]
      by_cases hd0 : d = 0
      · subst hd0; simp [ef_fn]
      · let v' : FinPlace K := v
        have hv_ne : v'.resPrime.val ≠ ℓ := by
          simpa [P_ℓ, mem_pPlaces] using hv_not
        have hqv_eq : q_fn v = v'.resPrime.val ^ v'.f := by
          dsimp [q_fn]
          rw [card_residueField_adicCompletionIntegers_eq_absNorm, FinPlace.absNorm_eq v']
        have hqv_gt1 : 1 < q_fn v := by
          rw [hqv_eq]
          exact one_lt_pow₀ v'.resPrime.property.one_lt v'.f_pos.ne'
        dsimp [ef_fn]
        rw [ArithmeticFunction.ofPowerSeries_apply hqv_gt1, Function.extend_apply', Pi.zero_apply]
        rintro ⟨j, hj⟩
        by_cases hj0 : j = 0
        · subst hj0; simp at hj; exact hd1 hj.symm
        · have hr_dvd_q : v'.resPrime.val ∣ q_fn v := by
            rw [hqv_eq]; exact dvd_pow_self _ v'.f_pos.ne'
          have hq_dvd_d : q_fn v ∣ d := hj ▸ dvd_pow_self (q_fn v) hj0
          have hr_dvd_ℓ : v'.resPrime.val ∣ ℓ :=
            v'.resPrime.property.dvd_of_dvd_pow (dvd_trans hr_dvd_q (dvd_trans hq_dvd_d hdvd))
          exact hv_ne ((hℓ.out.eq_one_or_self_of_dvd _ hr_dvd_ℓ).resolve_left
            v'.resPrime.property.ne_one)
  have hfin_other : ∀ (U : Finset (HeightOneSpectrum (𝓞 K))), Disjoint P_ℓ U →
      ∀ {d : ℕ}, d ∣ ℓ ^ k → (∏ v ∈ U, ef_fn v) d = if d = 1 then 1 else 0 := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _ d _
      by_cases hd1 : d = 1
      · subst hd1; simp
      · rw [Finset.prod_empty, ite_eq_right hd1, ArithmeticFunction.one_apply_ne hd1]
    | @insert v U hv_notMem ih =>
      intro hdisj d hdvd
      have hv_notP : v ∉ P_ℓ := fun hP ↦
        Finset.disjoint_left.mp hdisj hP (Finset.mem_insert_self v U)
      have hdisj_U : Disjoint P_ℓ U :=
        hdisj.mono_right (Finset.subset_insert v U)
      rw [Finset.prod_insert hv_notMem, ArithmeticFunction.mul_apply]
      by_cases hd1 : d = 1
      · subst hd1
        rw [ite_eq_left rfl, Nat.divisorsAntidiagonal_one,
          Finset.sum_singleton, hef_other hv_notP (one_dvd _), ih hdisj_U (one_dvd _)]
        simp
      · rw [ite_eq_right hd1]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hmul_ab : ab.1 * ab.2 = d := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have ha_dvd : ab.1 ∣ ℓ ^ k := dvd_trans ⟨ab.2, hmul_ab.symm⟩ hdvd
        have hb_dvd : ab.2 ∣ ℓ ^ k := dvd_trans ⟨ab.1, by rw [mul_comm, hmul_ab]⟩ hdvd
        rw [hef_other hv_notP ha_dvd, ih hdisj_U hb_dvd]
        by_cases ha1 : ab.1 = 1
        · have hb_ne1 : ab.2 ≠ 1 := fun hb1 ↦ hd1 (by rw [← hmul_ab, ha1, hb1, one_mul])
          simp [ha1, hb_ne1]
        · simp [ha1]
  rw [← hprod_eq]
  dsimp [S]
  rw [Finset.prod_union hPT_disj, ArithmeticFunction.mul_apply]
  rw [Finset.sum_eq_single (ℓ ^ k, 1)]
  · rw [hfin_other T hPT_disj (one_dvd _), ite_eq_left rfl, mul_one]
    rfl
  · intro ab hab hne
    have hmul_ab : ab.1 * ab.2 = ℓ ^ k := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hb_dvd : ab.2 ∣ ℓ ^ k := ⟨ab.1, by rw [mul_comm, hmul_ab]⟩
    have hb_ne1 : ab.2 ≠ 1 := by
      intro hb1
      apply hne
      have ha_eq : ab.1 = ℓ ^ k := by rw [← hmul_ab, hb1, mul_one]
      exact Prod.ext ha_eq hb1
    rw [hfin_other T hPT_disj hb_dvd, ite_eq_right hb_ne1, mul_zero]
  · intro hnot
    exfalso
    exact hnot (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one (ℓ ^ k), (pow_pos hℓ.out.pos k).ne'⟩)

/-- `(ArithmeticFunction.zeta ^ 2) n = n.divisors.card` for all `n : ℕ`. -/
private theorem zeta_sq_apply (n : ℕ) :
    (ArithmeticFunction.zeta ^ 2) n = n.divisors.card := by
  rw [sq, ArithmeticFunction.mul_zeta_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · have hterm : ∀ d ∈ n.divisors, ArithmeticFunction.zeta d = 1 := fun d hd ↦
      ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne'
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]

private theorem zeta_pow_mono {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (n : ℕ) :
    (ArithmeticFunction.zeta ^ m₁) n ≤ (ArithmeticFunction.zeta ^ m₂) n := by
  have hstep : ∀ (F : ArithmeticFunction ℕ) (x : ℕ), F x ≤ (F * ArithmeticFunction.zeta) x := by
    intro F x
    by_cases hx : x = 0
    · subst hx; simp
    · rw [ArithmeticFunction.mul_zeta_apply]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self x hx)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk]
  clear hle hk
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, pow_succ]
    exact ih.trans (hstep (ArithmeticFunction.zeta ^ (m₁ + j)) n)

private theorem sqrt_pow_nat (q k : ℕ) :
    (Real.sqrt (q : ℝ)) ^ k = Real.sqrt ((q ^ k : ℕ) : ℝ) := by
  rw [Nat.cast_pow]
  induction k with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg q) t)]

/-- Uniform Hasse/Deligne bound on every finite partial Euler product
`∏ v ∈ S, (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)`
over any number field `K`. -/
theorem abs_partialEulerProduct_le_zeta_pow_mul_sqrt
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    |(((∏ v ∈ S,
        (W.baseChange (v.adicCompletion K)).localEulerFactor
          (v.adicCompletionIntegers K)) n : ℤ) : ℝ)| ≤
      (((ArithmeticFunction.zeta ^ (2 * Module.finrank ℚ K)) n : ℕ) : ℝ) *
        Real.sqrt (n : ℝ) := by
  let d : ℕ := Module.finrank ℚ K
  let ef : FinPlace K → ArithmeticFunction ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  have hef_single : ∀ (v : FinPlace K),
      (∀ u : ℕ, ef v u ≠ 0 → ∃ k : ℕ, v.resPrime.val ^ k = u) ∧
      (∀ u : ℕ, |((ef v u : ℤ) : ℝ)| ≤
        (((ArithmeticFunction.zeta ^ 2) u : ℕ) : ℝ) * Real.sqrt (u : ℝ)) := by
    intro v
    let q : ℕ := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
    have hq_eq : q = v.resPrime.val ^ v.f := by
      dsimp [q]
      rw [card_residueField_adicCompletionIntegers_eq_absNorm, FinPlace.absNorm_eq v]
    have hq_gt1 : 1 < q := by
      rw [hq_eq]
      exact one_lt_pow₀ v.resPrime.property.one_lt v.f_pos.ne'
    have hsupp : ∀ u : ℕ, ef v u ≠ 0 → ∃ m : ℕ, q ^ m = u := by
      intro u hu
      by_contra hno
      apply hu
      dsimp [ef]
      unfold WeierstrassCurve.localEulerFactor
      rw [ArithmeticFunction.ofPowerSeries_apply hq_gt1, Function.extend_apply' _ _ _ hno,
        Pi.zero_apply]
    refine ⟨fun u hu ↦ ?_, fun u ↦ ?_⟩
    · obtain ⟨m, rfl⟩ := hsupp u hu
      exact ⟨v.f * m, by rw [hq_eq, pow_mul]⟩
    · by_cases hnz : ef v u = 0
      · rw [hnz, Int.cast_zero, abs_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      · obtain ⟨m, rfl⟩ := hsupp u hnz
        dsimp [ef]
        unfold WeierstrassCurve.localEulerFactor
        rw [ArithmeticFunction.ofPowerSeries_apply_pow hq_gt1]
        have hloc := abs_localPowerSeries_coeff_le (v.adicCompletionIntegers K)
          (W.baseChange (v.adicCompletion K)) m
        change |(((W.baseChange (v.adicCompletion K)).localPowerSeries
          (v.adicCompletionIntegers K)).coeff m : ℝ)| ≤
            ((m : ℝ) + 1) * (Real.sqrt (q : ℝ)) ^ m at hloc
        rw [sqrt_pow_nat q m] at hloc
        have hdiv_ge : m + 1 ≤ (ArithmeticFunction.zeta ^ 2) (q ^ m) := by
          rw [zeta_sq_apply, hq_eq, ← pow_mul,
            Nat.divisors_prime_pow v.resPrime.property, Finset.card_map, Finset.card_range]
          have hf1 : 1 ≤ v.f := v.f_pos
          nlinarith
        refine hloc.trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv_ge) (Real.sqrt_nonneg _)
  -- Fiberwise product over a subset `T` of places above a single prime `p : Nat.Primes`.
  have hfiber : ∀ (p : Nat.Primes) (T : Finset (FinPlace K)),
      (∀ v ∈ T, v.resPrime = p) →
      (∀ u : ℕ, (∏ v ∈ T, ef v) u ≠ 0 → ∃ k : ℕ, p.val ^ k = u) ∧
      (∀ u : ℕ, |(((∏ v ∈ T, ef v) u : ℤ) : ℝ)| ≤
        (((ArithmeticFunction.zeta ^ (2 * T.card)) u : ℕ) : ℝ) * Real.sqrt (u : ℝ)) := by
    intro p T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun u hu ↦ ?_, fun u ↦ ?_⟩
      · rw [Finset.prod_empty] at hu
        have hu1 : u = 1 := by
          by_contra hne1
          exact hu (ArithmeticFunction.one_apply_ne hne1)
        exact ⟨0, by simp [hu1]⟩
      · rw [Finset.prod_empty, Finset.card_empty, mul_zero, pow_zero]
        by_cases hu1 : u = 1
        · subst hu1; simp
        · rw [ArithmeticFunction.one_apply_ne hu1, ArithmeticFunction.one_apply_ne hu1]
          simp
    | @insert v T hv_notMem ih =>
      intro hTp
      have hvp : v.resPrime = p := hTp v (Finset.mem_insert_self v T)
      obtain ⟨ih_supp, ih_bound⟩ := ih (fun w hw ↦ hTp w (Finset.mem_insert_of_mem hw))
      refine ⟨fun u hu ↦ ?_, fun u ↦ ?_⟩
      · rw [Finset.prod_insert hv_notMem, ArithmeticFunction.mul_apply] at hu
        obtain ⟨ab, hab_mem, hab_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
        obtain ⟨k₁, hk₁⟩ := (hef_single v).1 ab.1 (left_ne_zero_of_mul hab_nz)
        obtain ⟨k₂, hk₂⟩ := ih_supp ab.2 (right_ne_zero_of_mul hab_nz)
        rw [hvp] at hk₁
        refine ⟨k₁ + k₂, ?_⟩
        rw [pow_add, hk₁, hk₂, (Nat.mem_divisorsAntidiagonal.mp hab_mem).1]
      · rw [Finset.prod_insert hv_notMem, Finset.card_insert_of_notMem hv_notMem,
          ArithmeticFunction.mul_apply, Int.cast_sum]
        calc |∑ ab ∈ u.divisorsAntidiagonal,
                ((ef v ab.1 * (∏ w ∈ T, ef w) ab.2 : ℤ) : ℝ)|
            ≤ ∑ ab ∈ u.divisorsAntidiagonal,
                (|((ef v ab.1 : ℤ) : ℝ)| * |(((∏ w ∈ T, ef w) ab.2 : ℤ) : ℝ)|) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ab _ ↦ ?_)
              rw [Int.cast_mul, abs_mul]
          _ ≤ ∑ ab ∈ u.divisorsAntidiagonal,
                ((((ArithmeticFunction.zeta ^ 2) ab.1 : ℕ) : ℝ) * Real.sqrt (ab.1 : ℝ)) *
                ((((ArithmeticFunction.zeta ^ (2 * T.card)) ab.2 : ℕ) : ℝ) *
                  Real.sqrt (ab.2 : ℝ)) := by
              refine Finset.sum_le_sum fun ab _ ↦ ?_
              exact mul_le_mul ((hef_single v).2 ab.1) (ih_bound ab.2) (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
          _ = (∑ ab ∈ u.divisorsAntidiagonal,
                (((ArithmeticFunction.zeta ^ 2) ab.1 *
                  (ArithmeticFunction.zeta ^ (2 * T.card)) ab.2 : ℕ) : ℝ)) *
                Real.sqrt (u : ℝ) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ab hab ↦ ?_
              have hmul_ab : ab.1 * ab.2 = u := (Nat.mem_divisorsAntidiagonal.mp hab).1
              have hsqrt : Real.sqrt (ab.1 : ℝ) * Real.sqrt (ab.2 : ℝ) = Real.sqrt (u : ℝ) := by
                rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, hmul_ab]
              push_cast
              calc (((ArithmeticFunction.zeta ^ 2) ab.1 : ℝ) * Real.sqrt (ab.1 : ℝ)) *
                      (((ArithmeticFunction.zeta ^ (2 * T.card)) ab.2 : ℝ) * Real.sqrt (ab.2 : ℝ))
                  = (((ArithmeticFunction.zeta ^ 2) ab.1 : ℝ) *
                      ((ArithmeticFunction.zeta ^ (2 * T.card)) ab.2 : ℝ)) *
                      (Real.sqrt (ab.1 : ℝ) * Real.sqrt (ab.2 : ℝ)) := by ring
                _ = (((ArithmeticFunction.zeta ^ 2) ab.1 : ℝ) *
                      ((ArithmeticFunction.zeta ^ (2 * T.card)) ab.2 : ℝ)) *
                      Real.sqrt (u : ℝ) := by rw [hsqrt]
          _ = (((ArithmeticFunction.zeta ^ (2 * (T.card + 1))) u : ℕ) : ℝ) *
                Real.sqrt (u : ℝ) := by
              congr 1
              rw [show 2 * (T.card + 1) = 2 + 2 * T.card by ring, pow_add,
                ArithmeticFunction.mul_apply, Nat.cast_sum]
  -- Decompose `S` fiberwise over `P_S := S.image FinPlace.resPrime`.
  let S' : Finset (FinPlace K) := S
  let S_of : Nat.Primes → Finset (FinPlace K) := fun p ↦ S'.filter (fun v ↦ v.resPrime = p)
  let G_of : Nat.Primes → ArithmeticFunction ℤ := fun p ↦ ∏ v ∈ S_of p, ef v
  have hG_bound : ∀ (p : Nat.Primes),
      (∀ u : ℕ, G_of p u ≠ 0 → ∃ k : ℕ, p.val ^ k = u) ∧
      (∀ u : ℕ, |((G_of p u : ℤ) : ℝ)| ≤
        (((ArithmeticFunction.zeta ^ (2 * d)) u : ℕ) : ℝ) * Real.sqrt (u : ℝ)) := by
    intro p
    have hfib := hfiber p (S_of p) (fun v hv ↦ (Finset.mem_filter.mp hv).2)
    refine ⟨hfib.1, fun u ↦ (hfib.2 u).trans ?_⟩
    have hcard_le : (S_of p).card ≤ d := by
      have hsub : S_of p ⊆ pPlaces K p.val := by
        intro v hv
        rw [mem_pPlaces]
        exact congrArg Subtype.val (Finset.mem_filter.mp hv).2
      have _ : Fact p.val.Prime := ⟨p.property⟩
      exact (Finset.card_le_card hsub).trans (card_pPlaces_le K p.val)
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast zeta_pow_mono (Nat.mul_le_mul_left 2 hcard_le) u) (Real.sqrt_nonneg _)
  -- Induction over `P : Finset Nat.Primes` using pairwise coprime prime-power supports.
  have hmult_zeta : ArithmeticFunction.IsMultiplicative (ArithmeticFunction.zeta ^ (2 * d)) :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  have hprimes : ∀ (P : Finset Nat.Primes),
      (∀ m : ℕ, (∏ p ∈ P, G_of p) m ≠ 0 → ∀ q : Nat.Primes, q ∉ P → ¬ (q.val ∣ m)) ∧
      (∀ m : ℕ, |(((∏ p ∈ P, G_of p) m : ℤ) : ℝ)| ≤
        (((ArithmeticFunction.zeta ^ (2 * d)) m : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      refine ⟨fun m hm q _ hdiv ↦ ?_, fun m ↦ ?_⟩
      · rw [Finset.prod_empty] at hm
        have hm1 : m = 1 := by
          by_contra hne1
          exact hm (ArithmeticFunction.one_apply_ne hne1)
        rw [hm1] at hdiv
        exact q.property.not_dvd_one hdiv
      · rw [Finset.prod_empty]
        by_cases hm1 : m = 1
        · subst hm1; rw [ArithmeticFunction.one_one, hmult_zeta.1]; simp
        · rw [ArithmeticFunction.one_apply_ne hm1, Int.cast_zero, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    | @insert p P hp_notMem ih =>
      rcases ih with ⟨ih_supp, ih_bound⟩
      have hpp : p.val.Prime := p.property
      have hunique_uv : ∀ {m : ℕ} {uv₁ uv₂ : ℕ × ℕ},
          uv₁ ∈ m.divisorsAntidiagonal → uv₂ ∈ m.divisorsAntidiagonal →
          G_of p uv₁.1 * (∏ q ∈ P, G_of q) uv₁.2 ≠ 0 →
          G_of p uv₂.1 * (∏ q ∈ P, G_of q) uv₂.2 ≠ 0 → uv₁ = uv₂ := by
        intro m uv₁ uv₂ hmem1 hmem2 hnz1 hnz2
        obtain ⟨k₁, hk₁⟩ := (hG_bound p).1 uv₁.1 (left_ne_zero_of_mul hnz1)
        obtain ⟨k₂, hk₂⟩ := (hG_bound p).1 uv₂.1 (left_ne_zero_of_mul hnz2)
        have hndvd1 : ¬ (p.val ∣ uv₁.2) := ih_supp uv₁.2 (right_ne_zero_of_mul hnz1) p hp_notMem
        have hndvd2 : ¬ (p.val ∣ uv₂.2) := ih_supp uv₂.2 (right_ne_zero_of_mul hnz2) p hp_notMem
        have hmul_eq : p.val ^ k₁ * uv₁.2 = p.val ^ k₂ * uv₂.2 := by
          rw [hk₁, hk₂, (Nat.mem_divisorsAntidiagonal.mp hmem1).1,
            (Nat.mem_divisorsAntidiagonal.mp hmem2).1]
        have hk_eq : k₁ = k₂ := by
          rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
          · exfalso
            obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hlt
            have hdiv : p.val ∣ uv₁.2 := by
              have hcancel : uv₁.2 = p.val ^ (c + 1) * uv₂.2 := by
                apply mul_left_cancel₀ (pow_ne_zero k₁ hpp.ne_zero)
                calc p.val ^ k₁ * uv₁.2 = p.val ^ k₂ * uv₂.2 := hmul_eq
                  _ = p.val ^ k₁ * (p.val ^ (c + 1) * uv₂.2) := by
                      rw [hc, Nat.add_assoc, pow_add, mul_assoc]
              exact ⟨p.val ^ c * uv₂.2, by rw [hcancel, pow_succ', mul_assoc]⟩
            exact hndvd1 hdiv
          · exact heq
          · exfalso
            obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hgt
            have hdiv : p.val ∣ uv₂.2 := by
              have hcancel : uv₂.2 = p.val ^ (c + 1) * uv₁.2 := by
                apply mul_left_cancel₀ (pow_ne_zero k₂ hpp.ne_zero)
                calc p.val ^ k₂ * uv₂.2 = p.val ^ k₁ * uv₁.2 := hmul_eq.symm
                  _ = p.val ^ k₂ * (p.val ^ (c + 1) * uv₁.2) := by
                      rw [hc, Nat.add_assoc, pow_add, mul_assoc]
              exact ⟨p.val ^ c * uv₁.2, by rw [hcancel, pow_succ', mul_assoc]⟩
            exact hndvd2 hdiv
        subst hk_eq
        exact Prod.ext (hk₁.symm.trans hk₂)
          (mul_left_cancel₀ (pow_ne_zero k₁ hpp.ne_zero) hmul_eq)
      refine ⟨fun m hm q hq hdiv ↦ ?_, fun m ↦ ?_⟩
      · rw [Finset.prod_insert hp_notMem, ArithmeticFunction.mul_apply] at hm
        obtain ⟨uv, huv_mem, huv_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        obtain ⟨k, hk⟩ := (hG_bound p).1 uv.1 (left_ne_zero_of_mul huv_nz)
        have hm_eq : p.val ^ k * uv.2 = m := by
          rw [hk, (Nat.mem_divisorsAntidiagonal.mp huv_mem).1]
        rw [← hm_eq] at hdiv
        rcases q.property.dvd_mul.mp hdiv with hd1 | hd2
        · have hd_p : q.val ∣ p.val := q.property.dvd_of_dvd_pow hd1
          have heq_q : q = p := Subtype.ext
            ((Nat.dvd_prime hpp).mp hd_p |>.resolve_left q.property.ne_one)
          exact hq (heq_q ▸ Finset.mem_insert_self p P)
        · exact ih_supp uv.2 (right_ne_zero_of_mul huv_nz) q
            (fun hqP ↦ hq (Finset.mem_insert_of_mem hqP)) hd2
      · rw [Finset.prod_insert hp_notMem, ArithmeticFunction.mul_apply]
        by_cases hex : ∃ uv ∈ m.divisorsAntidiagonal,
            G_of p uv.1 * (∏ q ∈ P, G_of q) uv.2 ≠ 0
        · obtain ⟨uv, huv_mem, huv_nz⟩ := hex
          have hsum_single :
              (∑ x ∈ m.divisorsAntidiagonal, G_of p x.1 * (∏ q ∈ P, G_of q) x.2) =
                G_of p uv.1 * (∏ q ∈ P, G_of q) uv.2 := by
            refine Finset.sum_eq_single uv (fun x hx hne ↦ ?_) (fun hnot ↦ (hnot huv_mem).elim)
            by_contra hx_nz
            exact hne (hunique_uv hx huv_mem hx_nz huv_nz)
          rw [hsum_single, Int.cast_mul, abs_mul]
          obtain ⟨k, hk⟩ := (hG_bound p).1 uv.1 (left_ne_zero_of_mul huv_nz)
          have hndvd : ¬ (p.val ∣ uv.2) := ih_supp uv.2 (right_ne_zero_of_mul huv_nz) p hp_notMem
          have hcop : Nat.Coprime uv.1 uv.2 := by
            rw [← hk]
            exact (hpp.coprime_iff_not_dvd.mpr hndvd).pow_left k
          have hm_eq : uv.1 * uv.2 = m := (Nat.mem_divisorsAntidiagonal.mp huv_mem).1
          calc |((G_of p uv.1 : ℤ) : ℝ)| * |(((∏ q ∈ P, G_of q) uv.2 : ℤ) : ℝ)|
              ≤ ((((ArithmeticFunction.zeta ^ (2 * d)) uv.1 : ℕ) : ℝ) * Real.sqrt (uv.1 : ℝ)) *
                  ((((ArithmeticFunction.zeta ^ (2 * d)) uv.2 : ℕ) : ℝ) *
                    Real.sqrt (uv.2 : ℝ)) :=
                mul_le_mul ((hG_bound p).2 uv.1) (ih_bound uv.2) (abs_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
            _ = ((((ArithmeticFunction.zeta ^ (2 * d)) uv.1 *
                    (ArithmeticFunction.zeta ^ (2 * d)) uv.2 : ℕ) : ℝ)) *
                  (Real.sqrt (uv.1 : ℝ) * Real.sqrt (uv.2 : ℝ)) := by push_cast; ring
            _ = (((ArithmeticFunction.zeta ^ (2 * d)) m : ℕ) : ℝ) * Real.sqrt (m : ℝ) := by
                rw [← hmult_zeta.2 hcop, ← Real.sqrt_mul (Nat.cast_nonneg _),
                  ← Nat.cast_mul, hm_eq]
        · push Not at hex
          rw [Finset.sum_eq_zero hex, Int.cast_zero, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  let P_S : Finset Nat.Primes := S'.image FinPlace.resPrime
  have hS_biUnion : S = P_S.biUnion S_of := by
    ext v
    let v' : FinPlace K := v
    simp only [P_S, S_of, S', Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun hv ↦ ⟨FinPlace.resPrime v', ⟨v', hv, rfl⟩, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
  have hdisj : Set.PairwiseDisjoint (P_S : Set Nat.Primes) S_of := by
    intro p₁ _ p₂ _ hne
    change Disjoint (S_of p₁) (S_of p₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hprod_eq : (∏ v ∈ S, ef v) = ∏ p ∈ P_S, G_of p := by
    conv_lhs => rw [hS_biUnion]
    exact Finset.prod_biUnion hdisj
  change |(((∏ v ∈ S, ef v) n : ℤ) : ℝ)| ≤ _
  rw [hprod_eq]
  exact (hprimes P_S).2 n

/-- **General Number-Field Deligne/Hasse Coefficient Bound on `WeierstrassCurve.LFunction`**:
For every number field `K`, every `W : WeierstrassCurve K`, and every `n : ℕ`,
`|(W.LFunction n : ℝ)| ≤ ((ArithmeticFunction.zeta ^ (2 * Module.finrank ℚ K)) n : ℝ) * Real.sqrt n`. -/
theorem abs_numberField_LFunction_le_zeta_pow_mul_sqrt
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) (n : ℕ) :
    |((W.LFunction n : ℤ) : ℝ)| ≤
      (((ArithmeticFunction.zeta ^ (2 * Module.finrank ℚ K)) n : ℕ) : ℝ) *
        Real.sqrt (n : ℝ) := by
  let q_fn : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  have _ : Northcott q_fn := northcott_card_residueField_adicCompletionIntegers K
  let ps_fn : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q_fn ps_fn
    (fun v ↦ dvr_constantCoeff_localPowerSeries _ _) n
  obtain ⟨S, hS⟩ := hev.exists
  have hLF_eq : W.LFunction n =
      (∏ v ∈ S, (W.baseChange (v.adicCompletion K)).localEulerFactor
        (v.adicCompletionIntegers K)) n := hS.symm
  rw [hLF_eq]
  exact abs_partialEulerProduct_le_zeta_pow_mul_sqrt W S n

/-- **Rational Deligne/Hasse Coefficient Bound on `W.LFunction`** (`[ℚ : ℚ] = 1` specialization):
For every `W : WeierstrassCurve ℚ` and every `n : ℕ`,
`|(W.LFunction n : ℝ)| ≤ (n.divisors.card : ℝ) * Real.sqrt n`. -/
theorem abs_LFunction_le_card_divisors_mul_sqrt (W : WeierstrassCurve ℚ) (n : ℕ) :
    |((W.LFunction n : ℤ) : ℝ)| ≤ (n.divisors.card : ℝ) * Real.sqrt n := by
  simpa [Module.finrank_self ℚ, zeta_sq_apply] using
    abs_numberField_LFunction_le_zeta_pow_mul_sqrt W n

end NumberFieldLFunctionBounds

/-! ## Section 4: `{3 / 2 < s.re}` Summability, Analyticity, Euler Product, and Non-Vanishing -/

section NumberFieldLSeriesAndEulerProduct

/-- Iterated `m`-fold Dirichlet convolution of `n ↦ √n` (supported on `n ≥ 1`), giving
`((ArithmeticFunction.zeta ^ m) n : ℂ) * √n` and `LSeriesSummable` on `{3 / 2 < s.re}`. -/
private theorem lSeriesSummable_zeta_pow_mul_sqrt (m : ℕ) {s : ℂ} (hs : (3 : ℝ) / 2 < s.re) :
    LSeriesSummable
      (fun n : ℕ ↦ ((((ArithmeticFunction.zeta ^ m) n : ℝ) * Real.sqrt (n : ℝ) : ℝ) : ℂ)) s := by
  let g : ℕ → ℂ := fun n ↦ if n = 0 then 0 else ((Real.sqrt (n : ℝ) : ℝ) : ℂ)
  have hg : LSeriesSummable g s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := (3 : ℝ) / 2) hs ⟨1, fun n hn ↦ ?_⟩
    dsimp [g]
    rw [ite_eq_right hn, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul,
      show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
  induction m with
  | zero =>
    rw [pow_zero]
    refine (hasSum_single 1 fun n hn1 ↦ ?_).summable
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [LSeries.term_of_ne_zero hn0, ArithmeticFunction.one_apply_ne hn1]
      simp
  | succ t ih =>
    have hconv : LSeriesSummable
        ((fun n : ℕ ↦ ((((ArithmeticFunction.zeta ^ t) n : ℝ) * Real.sqrt (n : ℝ) : ℝ) : ℂ)) ⍟ g)
        s := ih.convolution hg
    refine hconv.congr' s ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [LSeries.convolution_def, pow_succ, ArithmeticFunction.mul_zeta_apply]
    dsimp [g]
    have hsum_eq :
        ∑ uv ∈ n.divisorsAntidiagonal,
          ((((ArithmeticFunction.zeta ^ t) uv.1 : ℝ) * Real.sqrt (uv.1 : ℝ) : ℝ) : ℂ) *
            (if uv.2 = 0 then 0 else ((Real.sqrt (uv.2 : ℝ) : ℝ) : ℂ)) =
        ∑ uv ∈ n.divisorsAntidiagonal,
          ((((ArithmeticFunction.zeta ^ t) uv.1 : ℕ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      have hmul : uv.1 * uv.2 = n := (Nat.mem_divisorsAntidiagonal.mp huv).1
      have huv2_ne : uv.2 ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hn)
      rw [ite_eq_right huv2_ne]
      have hsqrt : Real.sqrt (uv.1 : ℝ) * Real.sqrt (uv.2 : ℝ) = Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, hmul]
      push_cast [← hsqrt]
      ring
    rw [hsum_eq, ← Finset.sum_mul]
    rw [Nat.sum_divisorsAntidiagonal (fun i _ ↦ ((((ArithmeticFunction.zeta ^ t) i : ℕ) : ℂ)))]
    push_cast
    rfl

/-- **Absolute Convergence (`LSeriesSummable`) of `W.LFunction` on `{3 / 2 < s.re}`** over any
number field `K`. -/
theorem lSeriesSummable_numberField_LFunction
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {s : ℂ}
    (hs : (3 : ℝ) / 2 < s.re) :
    LSeriesSummable ((↑) ∘ W.LFunction) s := by
  have hmaj := lSeriesSummable_zeta_pow_mul_sqrt (2 * Module.finrank ℚ K) hs
  refine Summable.of_norm_bounded hmaj.norm fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
    have hnorm_lhs : ‖(((↑) ∘ W.LFunction) n : ℂ)‖ = |((W.LFunction n : ℤ) : ℝ)| := by
      change ‖((W.LFunction n : ℤ) : ℂ)‖ = _
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_lhs]
    exact abs_numberField_LFunction_le_zeta_pow_mul_sqrt W n

/-- **Hasse Abscissa Bound for `W.LFunction` Over Any Number Field `K`**:
`LSeries.abscissaOfAbsConv ((↑) ∘ W.LFunction) ≤ 3 / 2`. -/
theorem abscissaOfAbsConv_numberField_LFunction_le
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    LSeries.abscissaOfAbsConv ((↑) ∘ W.LFunction) ≤ ((3 : ℝ) / 2 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    lSeriesSummable_numberField_LFunction W (by simpa using hy)

/-- Rational specialization of `abscissaOfAbsConv_numberField_LFunction_le`. -/
theorem abscissaOfAbsConv_LFunction_le (W : WeierstrassCurve ℚ) :
    LSeries.abscissaOfAbsConv ((↑) ∘ W.LFunction) ≤ ((3 : ℝ) / 2 : ℝ) :=
  abscissaOfAbsConv_numberField_LFunction_le W

/-- **Analyticity of `W.LSeries` on `{s ∈ ℂ | 3 / 2 < s.re}` Over Any Number Field `K`**. -/
theorem analyticOnNhd_numberField_LSeries
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    AnalyticOnNhd ℂ W.LSeries {s : ℂ | (3 : ℝ) / 2 < s.re} := by
  change AnalyticOnNhd ℂ (LSeries ((↑) ∘ W.LFunction)) {s : ℂ | (3 : ℝ) / 2 < s.re}
  refine (LSeries_analyticOnNhd ((↑) ∘ W.LFunction)).mono fun s hs ↦ ?_
  exact lt_of_le_of_lt (abscissaOfAbsConv_numberField_LFunction_le W) (EReal.coe_lt_coe_iff.mpr hs)

/-- Rational specialization of `analyticOnNhd_numberField_LSeries`. -/
theorem analyticOnNhd_LSeries (W : WeierstrassCurve ℚ) :
    AnalyticOnNhd ℂ W.LSeries {s : ℂ | (3 : ℝ) / 2 < s.re} :=
  analyticOnNhd_numberField_LSeries W

/-- The complex local Euler factor `(eval ((N(v) : ℂ)^(-s)) (P_v.map (Int.castRingHom ℂ)))⁻¹`
of `W : WeierstrassCurve K` at a finite place `v : HeightOneSpectrum (𝓞 K)`. -/
def numberFieldEulerFactor
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) (s : ℂ)
    (v : HeightOneSpectrum (𝓞 K)) : ℂ :=
  (Polynomial.eval ((v.asIdeal.absNorm : ℂ) ^ (-s))
    (((W.baseChange (v.adicCompletion K)).localPolynomial
      (v.adicCompletionIntegers K)).map (Int.castRingHom ℂ)))⁻¹

private theorem two_le_absNorm_heightOneSpectrum
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    2 ≤ v.asIdeal.absNorm := by
  let v' : FinPlace K := v
  rw [FinPlace.absNorm_eq v']
  exact le_trans v'.resPrime.property.two_le (Nat.le_self_pow v'.f_pos.ne' _)

private theorem sqrt_mul_norm_absNorm_cpow_neg
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    Real.sqrt (v.asIdeal.absNorm : ℝ) * ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ =
      (v.asIdeal.absNorm : ℝ) ^ (-(s.re - (1 : ℝ) / 2)) := by
  have hq_pos : 0 < v.asIdeal.absNorm := lt_of_lt_of_le Nat.zero_lt_two
    (two_le_absNorm_heightOneSpectrum v)
  rw [Complex.norm_natCast_cpow_of_pos hq_pos, Complex.neg_re, Real.sqrt_eq_rpow,
    ← Real.rpow_add (Nat.cast_pos.mpr hq_pos)]
  congr 1
  ring

private theorem norm_absNorm_cpow_neg_lt_inv_sqrt
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) :
    ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ <
      (Real.sqrt (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) : ℝ))⁻¹ := by
  rw [card_residueField_adicCompletionIntegers_eq_absNorm]
  have hq2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast two_le_absNorm_heightOneSpectrum v
  have hq_pos : (0 : ℝ) < Real.sqrt (v.asIdeal.absNorm : ℝ) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [← mul_lt_mul_iff_right₀ hq_pos, mul_inv_cancel₀ hq_pos.ne',
    sqrt_mul_norm_absNorm_cpow_neg]
  have hexp : -(s.re - (1 : ℝ) / 2) < 0 := by linarith
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hexp

/-- A local Euler polynomial evaluated at a bounded multiplier of
the actual norm variable. With multiplier one this is the ordinary
factor; zero gives the removed local factor. -/
def scaledNumberFieldEulerFactor
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) (s : ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (u : ℂ) : ℂ :=
  (Polynomial.eval (u*(v.asIdeal.absNorm : ℂ)^(-s))
     (((W.baseChange (v.adicCompletion K)).localPolynomial
       (v.adicCompletionIntegers K)).map (Int.castRingHom ℂ)))⁻¹

@[simp] theorem scaledNumberFieldEulerFactor_one
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) (s : ℂ)
    (v : HeightOneSpectrum (𝓞 K)) :
    scaledNumberFieldEulerFactor W s v 1=numberFieldEulerFactor W s v := by
  simp [scaledNumberFieldEulerFactor,numberFieldEulerFactor]

/-- On the Hasse half-plane, even a bounded complex local multiplier
cannot cause a zero inverse-polynomial factor. -/
theorem scaledNumberFieldEulerFactor_ne_zero
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {s : ℂ}
    (hs : (1 : ℝ)/2<s.re) (v : HeightOneSpectrum (𝓞 K)) (u : ℂ) (hu : ‖u‖≤1) :
    scaledNumberFieldEulerFactor W s v u ≠ 0 := by
  apply inv_ne_zero
  apply localPolynomial_eval_ne_zero (v.adicCompletionIntegers K)
    (W.baseChange (v.adicCompletion K))
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu)
    (norm_absNorm_cpow_neg_lt_inv_sqrt v hs)

/-- Every local Euler factor `numberFieldEulerFactor W s v` is nonzero on `{1 / 2 < s.re}`. -/
theorem numberFieldEulerFactor_ne_zero
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) (v : HeightOneSpectrum (𝓞 K)) :
    numberFieldEulerFactor W s v ≠ 0 := by
  simpa using scaledNumberFieldEulerFactor_ne_zero W hs v 1 (by simp)

/-- The Hasse estimate has a uniform constant for all places,
bounded complex multipliers, and points of the convergence half-plane.
This supplies normal convergence of the scaled Euler products. -/
theorem exists_norm_scaledNumberFieldEulerFactor_bound
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    ∃ C : ℝ, 0≤C ∧ ∀ (s : ℂ), (3:ℝ)/2<s.re →
      ∀ (v : HeightOneSpectrum (𝓞 K)) (u : ℂ), ‖u‖≤1 →
        ‖scaledNumberFieldEulerFactor W s v u - 1‖ ≤
          C * (v.asIdeal.absNorm : ℝ)^(-(s.re-(1:ℝ)/2)) := by
  have hhalf_sum : Summable (fun m : ℕ ↦ ((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m) := by
    have h1 : Summable (fun m : ℕ ↦ (m : ℝ) * ((1 : ℝ) / 2) ^ m) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖((1 : ℝ) / 2)‖ < 1)
    have h2 : Summable (fun m : ℕ ↦ (2 : ℝ) * ((1 : ℝ) / 2) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    simpa only [add_mul] using h1.add h2
  let C : ℝ := ∑' m : ℕ, ((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m
  refine ⟨C,tsum_nonneg fun _=>by positivity,?_⟩
  intro s hs v u hu
  let R_v := v.adicCompletionIntegers K
  let W_v := W.baseChange (v.adicCompletion K)
  let f_v : PowerSeries ℤ := W_v.localPowerSeries R_v
  let z_v : ℂ := u * (v.asIdeal.absNorm : ℂ) ^ (-s)
  let r_v : ℝ := Real.sqrt (v.asIdeal.absNorm : ℝ) * ‖z_v‖
  have hz_bound : ‖z_v‖≤‖(v.asIdeal.absNorm : ℂ)^(-s)‖ := by
    dsimp [z_v]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu)
  have hr_le : r_v ≤ (v.asIdeal.absNorm : ℝ) ^ (-(s.re - (1 : ℝ) / 2)) := by
    calc r_v ≤ Real.sqrt (v.asIdeal.absNorm : ℝ) * ‖(v.asIdeal.absNorm : ℂ)^(-s)‖ :=
        mul_le_mul_of_nonneg_left hz_bound (Real.sqrt_nonneg _)
      _ = _ := sqrt_mul_norm_absNorm_cpow_neg v s
  have hr_nonneg : 0 ≤ r_v := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hr_le_half : r_v ≤ (1 : ℝ) / 2 := by
    apply hr_le.trans
    have hq2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast two_le_absNorm_heightOneSpectrum v
    have hle1 : (v.asIdeal.absNorm : ℝ) ^ (-(s.re - (1 : ℝ) / 2)) ≤
        (v.asIdeal.absNorm : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hle2 : (v.asIdeal.absNorm : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      exact inv_anti₀ (by norm_num) hq2
    exact hle1.trans (hle2.trans (by norm_num))
  have hhas := hasSum_localPowerSeries_eval R_v W_v (lt_of_le_of_lt hz_bound (norm_absNorm_cpow_neg_lt_inv_sqrt (s := s) v (by linarith)))
  change HasSum (fun k : ℕ ↦ ((f_v.coeff k : ℤ) : ℂ) * z_v ^ k)
    (scaledNumberFieldEulerFactor W s v (u)) at hhas
  have hshift : HasSum (fun m : ℕ ↦ ((f_v.coeff (m + 1) : ℤ) : ℂ) * z_v ^ (m + 1))
      (scaledNumberFieldEulerFactor W s v (u) - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hhas
    have hc0 : f_v.constantCoeff = 1 := dvr_constantCoeff_localPowerSeries R_v W_v
    simpa [Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff, hc0] using h1
  have hsum_norm : Summable (fun m : ℕ ↦ ‖((f_v.coeff (m + 1) : ℤ) : ℂ) * z_v ^ (m + 1)‖) :=
    hshift.summable.norm
  have hterm_le : ∀ m : ℕ,
      ‖((f_v.coeff (m + 1) : ℤ) : ℂ) * z_v ^ (m + 1)‖ ≤
        r_v * (((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m) := by
    intro m
    rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have hloc := abs_localPowerSeries_coeff_le R_v W_v (m + 1)
    rw [card_residueField_adicCompletionIntegers_eq_absNorm] at hloc
    calc |((f_v.coeff (m + 1) : ℤ) : ℝ)| * ‖z_v‖ ^ (m + 1)
        ≤ (((m + 1 : ℕ) : ℝ) + 1) * (Real.sqrt (v.asIdeal.absNorm : ℝ)) ^ (m + 1) *
            ‖z_v‖ ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hloc (pow_nonneg (norm_nonneg z_v) _)
      _ = r_v * (((m : ℝ) + 2) * r_v ^ m) := by
          dsimp [r_v]
          rw [mul_assoc, ← mul_pow, pow_succ']
          push_cast; ring
      _ ≤ r_v * (((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m) := by
          refine mul_le_mul_of_nonneg_left ?_ hr_nonneg
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nonneg hr_le_half m) (by positivity)
  rw [← hshift.tsum_eq]
  calc ‖∑' m : ℕ, ((f_v.coeff (m + 1) : ℤ) : ℂ) * z_v ^ (m + 1)‖
      ≤ ∑' m : ℕ, ‖((f_v.coeff (m + 1) : ℤ) : ℂ) * z_v ^ (m + 1)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, r_v * (((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m) :=
        Summable.tsum_le_tsum hterm_le hsum_norm (hhalf_sum.mul_left r_v)
    _ = r_v * C := by rw [tsum_mul_left]
    _ ≤ C * (v.asIdeal.absNorm : ℝ) ^ (-(s.re - (1 : ℝ) / 2)) := by
        rw [mul_comm r_v C]
        exact mul_le_mul_of_nonneg_left hr_le (tsum_nonneg fun _ => by positivity)

/-- On the Hasse convergence half-plane, the scaled Euler-factor
deviations are summable across all finite places. -/
theorem summable_norm_scaledNumberFieldEulerFactor_sub_one
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {s : ℂ}
    (hs : (3 : ℝ) / 2 < s.re)
    (u : HeightOneSpectrum (𝓞 K) → ℂ) (hu : ∀ v, ‖u v‖≤1) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ‖scaledNumberFieldEulerFactor W s v (u v) - 1‖) := by
  obtain ⟨C,_,hC⟩ := exists_norm_scaledNumberFieldEulerFactor_bound W
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun v=>hC s hs v (u v) (hu v)) ?_
  exact (FinPlace.summable_absNorm K (by linarith : (1:ℝ)<s.re-(1:ℝ)/2)).mul_left C

/-- The ordinary Euler bound is the multiplier-one case. -/
theorem summable_norm_numberFieldEulerFactor_sub_one
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {s : ℂ}
    (hs : (3 : ℝ) / 2 < s.re) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ‖numberFieldEulerFactor W s v - 1‖) := by
  simpa using summable_norm_scaledNumberFieldEulerFactor_sub_one W hs (fun _=>1) (by simp)

/-- `numberFieldEulerFactor W s` is unconditionally `Multipliable` on `{3 / 2 < s.re}`. -/
theorem multipliable_numberFieldEulerFactor
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {s : ℂ}
    (hs : (3 : ℝ) / 2 < s.re) :
    Multipliable (numberFieldEulerFactor W s) := by
  have h := multipliable_one_add_of_summable (summable_norm_numberFieldEulerFactor_sub_one W hs)
  simpa only [add_sub_cancel] using h

private theorem lSeriesHasSum_localEulerFactor
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {s : ℂ}
    (hs : (3 : ℝ) / 2 < s.re) (v : HeightOneSpectrum (𝓞 K)) :
    LSeriesHasSum
      (↗(((W.baseChange (v.adicCompletion K)).localEulerFactor
        (v.adicCompletionIntegers K) : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
      s (numberFieldEulerFactor W s v) := by
  let R_v := v.adicCompletionIntegers K
  let W_v := W.baseChange (v.adicCompletion K)
  let q : ℕ := Nat.card (IsLocalRing.ResidueField R_v)
  have hq_eq : q = v.asIdeal.absNorm := card_residueField_adicCompletionIntegers_eq_absNorm v
  have hq_gt1 : 1 < q := by
    rw [hq_eq]
    exact lt_of_lt_of_le Nat.one_lt_two (two_le_absNorm_heightOneSpectrum v)
  have hinj : Function.Injective (fun k : ℕ ↦ q ^ k) := Nat.pow_right_injective hq_gt1
  have hpow_has := hasSum_localPowerSeries_eval R_v W_v (norm_absNorm_cpow_neg_lt_inv_sqrt (s := s) v (by linarith))
  change LSeriesHasSum _ s _
  unfold LSeriesHasSum
  rw [← hinj.hasSum_iff]
  · refine hpow_has.congr_fun fun k ↦ ?_
    have hqk_ne : q ^ k ≠ 0 := pow_ne_zero k (by omega)
    rw [Function.comp_apply, LSeries.term_of_ne_zero hqk_ne]
    unfold WeierstrassCurve.localEulerFactor
    change (((ArithmeticFunction.ofPowerSeries q (W_v.localPowerSeries R_v)) (q ^ k) : ℤ) : ℂ) /
        (((q ^ k : ℕ) : ℂ) ^ s) = _
    rw [ArithmeticFunction.ofPowerSeries_apply_pow hq_gt1, div_eq_mul_inv, ← Complex.cpow_neg]
    congr 1
    rw [hq_eq, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  · intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [LSeries.term_of_ne_zero hn0, ArithmeticFunction.intCoe_apply]
      unfold WeierstrassCurve.localEulerFactor
      have hno : ¬ ∃ k : ℕ, q ^ k = n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk⟩
      change (((ArithmeticFunction.ofPowerSeries q (W_v.localPowerSeries R_v)) n : ℤ) : ℂ) /
          ((n : ℂ) ^ s) = 0
      rw [ArithmeticFunction.ofPowerSeries_apply hq_gt1, Function.extend_apply' _ _ _ hno,
        Pi.zero_apply, Int.cast_zero, zero_div]

private theorem lSeries_partialEulerProduct_eq_prod
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {s : ℂ}
    (hs : (3 : ℝ) / 2 < s.re) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    LSeries
      (↗(((∏ v ∈ S, (W.baseChange (v.adicCompletion K)).localEulerFactor
        (v.adicCompletionIntegers K)) : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) s =
      ∏ v ∈ S, numberFieldEulerFactor W s v := by
  suffices h : LSeriesHasSum
      (↗(((∏ v ∈ S, (W.baseChange (v.adicCompletion K)).localEulerFactor
        (v.adicCompletionIntegers K)) : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
      s (∏ v ∈ S, numberFieldEulerFactor W s v) from h.LSeries_eq
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ArithmeticFunction.intCoe_one, LSeriesHasSum]
    have h1 : LSeries.term (↗(1 : ArithmeticFunction ℂ)) s 1 = 1 := by
      rw [LSeries.term_of_ne_zero one_ne_zero, ArithmeticFunction.one_one, Nat.cast_one,
        Complex.one_cpow, div_one]
    rw [← h1]
    refine hasSum_single 1 fun n hn1 ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [LSeries.term_of_ne_zero hn0, ArithmeticFunction.one_apply_ne hn1, zero_div]
  | @insert v S hv_notMem ih =>
    rw [Finset.prod_insert hv_notMem, Finset.prod_insert hv_notMem,
      ArithmeticFunction.intCoe_mul]
    exact ArithmeticFunction.LSeriesHasSum_mul (lSeriesHasSum_localEulerFactor W hs v) ih

/-- **Convergent Global Euler Product Identity for `WeierstrassCurve.LSeries` on `{3 / 2 < s.re}`**:
Over every number field `K`, the infinite product of `numberFieldEulerFactor W s v` across all
`v : HeightOneSpectrum (𝓞 K)` converges unconditionally to `W.LSeries s`. -/
theorem hasProd_numberFieldEulerFactor_LSeries
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {s : ℂ}
    (hs : (3 : ℝ) / 2 < s.re) :
    HasProd (numberFieldEulerFactor W s) (W.LSeries s) := by
  let ef : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  let F : Finset (HeightOneSpectrum (𝓞 K)) → ℕ → ℂ :=
    fun S n ↦ LSeries.term (↗((∏ v ∈ S, ef v : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) s n
  let g : ℕ → ℂ := LSeries.term ((↑) ∘ W.LFunction) s
  let bound : ℕ → ℝ := fun n ↦
    ‖LSeries.term (fun m : ℕ ↦
      ((((ArithmeticFunction.zeta ^ (2 * Module.finrank ℚ K)) m : ℝ) *
        Real.sqrt (m : ℝ) : ℝ) : ℂ)) s n‖
  have hbound_sum : Summable bound :=
    (lSeriesSummable_zeta_pow_mul_sqrt (2 * Module.finrank ℚ K) hs).norm
  have hF_le : ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ), ‖F S n‖ ≤ bound n := by
    intro S n
    dsimp [F, bound]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      rw [Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
      have hlhs : ‖(((∏ v ∈ S, ef v) n : ℤ) : ℂ)‖ = |(((∏ v ∈ S, ef v) n : ℤ) : ℝ)| := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      change ‖(((∏ v ∈ S, ef v) n : ℤ) : ℂ)‖ ≤ _
      rw [hlhs]
      exact abs_partialEulerProduct_le_zeta_pow_mul_sqrt W S n
  have hpt : ∀ n : ℕ, Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦ F S n) atTop (𝓝 (g n)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [F, g, LSeries.term_zero]
      exact tendsto_const_nhds
    · let q_fn : HeightOneSpectrum (𝓞 K) → ℕ :=
        fun v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
      have _ : Northcott q_fn := northcott_card_residueField_adicCompletionIntegers K
      let ps_fn : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ :=
        fun v ↦ (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
      have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q_fn ps_fn
        (fun v ↦ dvr_constantCoeff_localPowerSeries _ _) n
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with S hS
      dsimp [F, g]
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      have hLF_eq : W.LFunction n = (∏ v ∈ S, ef v) n := hS.symm
      change ((W.LFunction n : ℤ) : ℂ) / (n : ℂ) ^ s =
        (((∏ v ∈ S, ef v) n : ℤ) : ℂ) / (n : ℂ) ^ s
      rw [hLF_eq]
  have htend_tsum :
      Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦ ∑' n : ℕ, F S n) atTop
        (𝓝 (∑' n : ℕ, g n)) :=
    tendsto_tsum_of_dominated_convergence hbound_sum hpt (Eventually.of_forall hF_le)
  have htend_prod :
      Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦ ∏ v ∈ S, numberFieldEulerFactor W s v)
        atTop (𝓝 (W.LSeries s)) := by
    refine htend_tsum.congr fun S ↦ ?_
    exact lSeries_partialEulerProduct_eq_prod W hs S
  exact htend_prod

/-- On `{3 / 2 < s.re}`, `W.LSeries s` equals the topological Euler product
`∏' v : HeightOneSpectrum (𝓞 K), numberFieldEulerFactor W s v`. -/
theorem weierstrassLSeries_eq_tprod_numberFieldEulerFactor
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {s : ℂ}
    (hs : (3 : ℝ) / 2 < s.re) :
    W.LSeries s = ∏' v : HeightOneSpectrum (𝓞 K), numberFieldEulerFactor W s v :=
  (hasProd_numberFieldEulerFactor_LSeries W hs).tprod_eq.symm

/-- **Unconditional Non-Vanishing of `WeierstrassCurve.LSeries` on `{3 / 2 < s.re}`**:
For every number field `K`, every Weierstrass curve `W : WeierstrassCurve K`, and every `s : ℂ`
with `3 / 2 < s.re`, `W.LSeries s ≠ 0`. -/
theorem weierstrassLSeries_ne_zero
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {s : ℂ}
    (hs : (3 : ℝ) / 2 < s.re) :
    W.LSeries s ≠ 0 := by
  rw [weierstrassLSeries_eq_tprod_numberFieldEulerFactor W hs]
  have hne := tprod_one_add_ne_zero_of_summable
    (f := fun v : HeightOneSpectrum (𝓞 K) ↦ numberFieldEulerFactor W s v - 1)
    (fun v ↦ by simpa only [add_sub_cancel] using numberFieldEulerFactor_ne_zero (s := s) W (by linarith) v)
    (summable_norm_numberFieldEulerFactor_sub_one W hs)
  simpa only [add_sub_cancel] using hne

end NumberFieldLSeriesAndEulerProduct

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

end
