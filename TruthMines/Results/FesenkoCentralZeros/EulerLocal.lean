module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries

/-!
# Two-sided Euler bounds at a single finite place
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open NumberField IsDedekindDomain
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open Polynomial TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

private theorem eval_estimate (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (z : ℂ) (q : ℝ)
    (eq : (Nat.card (IsLocalRing.ResidueField R) : ℝ) = q)
    (hq : 2 ≤ q) (hz : ‖z‖ ≤ 1 / 4) :
    ‖eval z ((W.localPolynomial R).map (Int.castRingHom ℂ)) - 1‖ ≤
      7 / 4 * (q * ‖z‖) := by
  let V := W.minimal R
  have hsmall : ‖z‖ ≤ 7 / 4 * (q * ‖z‖) := by nlinarith [norm_nonneg z]
  by_cases hg : V.HasGoodReduction R
  · have _ : (V.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (R := R) (W := V)).mp hg
    let a : ℤ := (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
      (Nat.card (V.reduction R).toAffine.Point : ℤ)
    have ha : (a : ℝ)^2 ≤ 4 * q := by
      rw [← eq]
      have h : a^2 ≤ 4 * (Nat.card (IsLocalRing.ResidueField R) : ℤ) :=
        hasse_bound_finiteField (V.reduction R)
      exact_mod_cast h
    have ha' : ‖(a : ℂ)‖ ≤ 3 / 2 * q := by
      rw [Complex.norm_intCast]
      nlinarith [sq_abs (a : ℝ)]
    have hpoly : W.localPolynomial R =
        1 - C a * X + C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X^2 := by
      unfold WeierstrassCurve.localPolynomial
      exact ite_eq_left hg
    rw [hpoly]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      map_C, map_X, Polynomial.map_pow, Int.coe_castRingHom, eval_add, eval_sub, eval_one,
      eval_mul, eval_C, eval_X, eval_pow, Int.cast_natCast, sub_add_eq_add_sub]
    rw [show ∀ t u : ℂ, 1 + u - t - 1 = -(t : ℂ) + u by intros; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, eq]
    have h₁ := mul_le_mul_of_nonneg_right ha' (norm_nonneg z)
    have h₂ := mul_le_mul_of_nonneg_left hz (show 0 ≤ q * ‖z‖ by positivity)
    linarith
  · unfold WeierstrassCurve.localPolynomial
    rw [ite_eq_right hg]
    split_ifs <;> simp [hsmall, show 0 ≤ 7 / 4 * (q * ‖z‖) by positivity]

/-- The telescope factor at a rational prime or a composite index. -/
def stepFactor (p : ℕ) : ℝ := (1 - 1 / (p : ℝ)^2)⁻¹

theorem one_le_step (p : ℕ) (hp : 2 ≤ p) : 1 ≤ stepFactor p := by
  have h : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have hx : 1 / (p : ℝ)^2 < 1 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  exact (one_le_inv₀ (by linarith)).mpr (by linarith [show 0 ≤ 1 / (p : ℝ)^2 by positivity])

private theorem sandwich (p : ℕ) (hp : 2 ≤ p) (w : ℂ)
    (hw : ‖w - 1‖ ≤ 7 / 4 * (1 / (p : ℝ)^2)) :
    ‖w⁻¹‖ ≤ stepFactor p ^ 2 ∧ 1 ≤ ‖w⁻¹‖ * stepFactor p ^ 2 := by
  have h : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  let x := 1 / (p : ℝ)^2
  have hx : x ≤ 1 / 4 := by
    dsimp [x]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hx' : 0 ≤ x := by dsimp [x]; positivity
  have hb := abs_le.mp ((abs_norm_sub_norm_le w 1).trans hw)
  rw [norm_one] at hb
  change - (7 / 4 * x) ≤ ‖w‖ - 1 ∧ _ ≤ 7 / 4 * x at hb
  have hlow : (1 - x)^2 ≤ ‖w‖ := by nlinarith
  have ht : 0 < (1 - x)^2 := by nlinarith
  have hw' := ht.trans_le hlow
  rw [norm_inv, stepFactor, inv_pow]
  refine ⟨inv_anti₀ ht hlow, ?_⟩
  · change 1 ≤ ‖w‖⁻¹ * ((1 - x)^2)⁻¹
    rw [← mul_inv, one_le_inv₀ (by positivity)]
    calc ‖w‖ * (1 - x)^2 ≤ (1 + 7 / 4 * x) * (1 - 7 / 4 * x) :=
          mul_le_mul (by linarith) (by nlinarith) ht.le (by positivity)
      _ ≤ 1 := by nlinarith

variable {K : Type*} [Field K] [NumberField K]

theorem place_bounds (W : WeierstrassCurve K) (s : ℂ) (hs : 3 ≤ s.re) (v : FinPlace K) :
    ‖numberFieldEulerFactor W s v‖ ≤ stepFactor v.resPrime.val ^ 2 ∧
    1 ≤ ‖numberFieldEulerFactor W s v‖ * stepFactor v.resPrime.val ^ 2 := by
  let p := v.resPrime.val
  let q := v.asIdeal.absNorm
  have hp : 2 ≤ p := v.resPrime.property.two_le
  have hpq : p ≤ q := by
    unfold q
    rw [FinPlace.absNorm_eq v]
    exact Nat.le_self_pow v.f_pos.ne' _
  have hq : 2 ≤ (q : ℝ) := by exact_mod_cast hp.trans hpq
  let z := (q : ℂ)^(-s)
  have hz : ‖z‖ ≤ 1 / (q : ℝ)^3 := by
    unfold z
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re, Real.rpow_neg (by positivity),
      one_div]
    apply (inv_anti₀ (by positivity))
    exact (Real.rpow_natCast (q : ℝ) 3).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hs))
  have hz' : ‖z‖ ≤ 1 / 4 := hz.trans (one_div_le_one_div_of_le (by norm_num)
    (by nlinarith [pow_le_pow_left₀ (by norm_num) hq 3]))
  refine sandwich p hp _ ((eval_estimate (v.adicCompletionIntegers K)
    (W.baseChange (v.adicCompletion K)) z q
    (by rw [card_residueField_adicCompletionIntegers_eq_absNorm]) hq hz').trans ?_)
  gcongr
  calc (q : ℝ) * ‖z‖ ≤ q * (1 / (q : ℝ)^3) := by gcongr
    _ = 1 / (q : ℝ)^2 := by field_simp
    _ ≤ 1 / (p : ℝ)^2 := by gcongr

end TruthMines.Results.FesenkoCentralZeros
