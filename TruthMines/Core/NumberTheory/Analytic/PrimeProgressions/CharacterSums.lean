module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.LogDerivBound
import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.SmoothedPerron
import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.CharacterSumsCommon

/-!
# Primes in arithmetic progressions with a square-root error term

For a Dirichlet character `χ` modulo `N` and `x ≥ 1`, the sum of `χ(n) Λ(n)` over `n ≤ x` is `x` for
trivial `χ` and `0` otherwise, up to `130000 √x (1 + log (N x))⁴`
(`norm_sum_character_mul_vonMangoldt_sub_le`). Averaging over `χ` gives the same bound for primes in
a residue class coprime to `N` (`abs_sum_residueClass_sub_le`). Both bounds are uniform in `N`.

The proof applies the smoothed Perron estimate to `-L' / L` on the line
`Re s = 1 / 2 + 1 / (2 (1 + log (N x)))`, and then removes the smoothing, which acts on an interval
of length `√x`. The input is that Dirichlet `L`-functions have no zeros with `Re s > 1 / 2`, which
comes from Core's critical-line theorem. The explicit formula would give the exponent `2` in place
of `4`; the applications here do not need it.

## References

* H. Davenport, *Multiplicative Number Theory*, §§19, 20.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Finset DirichletCharacter
open scoped Classical

/-- **Prime sums twisted by a Dirichlet character, with a square-root error term.** Uniformly in the
modulus `N`, the character `χ` and `x ≥ 1`,
`∑_{n ≤ x} χ(n) Λ(n) = x + O(√x (1 + log (N x))⁴)` for trivial `χ` and
`∑_{n ≤ x} χ(n) Λ(n) = O(√x (1 + log (N x))⁴)` otherwise. The exponent `4` is not optimal: the
explicit formula gives `2`. -/
theorem norm_sum_character_mul_vonMangoldt_sub_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) -
        (if χ = 1 then (x : ℂ) else 0)‖ ≤
      130000 * √x * (1 + Real.log (N * x)) ^ 4 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hx0 : 0 < x := by linarith
  set ℓ : ℝ := 1 + Real.log (N * x) with hℓ
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hℓe : ℓ = 1 + Real.log N + Real.log x := by
    rw [hℓ, Real.log_mul (by positivity) hx0.ne']; ring
  have hℓ1 : 1 ≤ ℓ := by linarith
  set h : ℝ := √x with hhdef
  have hh1 : 1 ≤ h := Real.one_le_sqrt.mpr hx
  have hhx : h ≤ x := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hhh : h * h = x := Real.mul_self_sqrt hx0.le
  set δ : ℝ := 1 / (2 * ℓ) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδdef]; exact one_div_le_one_div_of_le two_pos (by linarith)
  let a : ℕ → ℂ := fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
  let ε : ℂ := if χ = 1 then 1 else 0
  have ha0 : a 0 = 0 := by simp [a]
  have hsum : LSeriesSummable a 2 := LSeriesSummable_twist_vonMangoldt χ (by norm_num)
  have hdiff :
      DifferentiableOn ℂ (fun s => -logDeriv (poleFreeLFunction χ) s) {s | 1 / 2 < s.re} := by
    have h1 := (differentiable_poleFreeLFunction χ).differentiableOn (s := {s | 1 / 2 < s.re})
    exact ((h1.deriv (isOpen_lt continuous_const continuous_re)).div h1
      fun s hs => poleFreeLFunction_ne_zero χ hs).neg
  have hmain := norm_tsum_smoothed_sub_le (a := a) (D := fun s => -logDeriv (poleFreeLFunction χ) s)
    (ε := ε) (A := 60 / δ ^ 2) (B := 1 + Real.log N) ha0 hsum
    (fun s hs => lseries_twist_eq χ (by linarith)) hdiff
    hx hh1 hhx hδ hδ1 (by positivity) (by positivity) fun s hs1 hs2 => by
      rw [norm_neg, div_mul_eq_mul_div]
      exact norm_logDeriv_poleFreeLFunction_le χ hδ hs1 hs2
  have hlog2x : Real.log (x + h) ≤ ℓ := by
    have h1 : Real.log (x + h) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul two_ne_zero hx0.ne'] at h1
    linarith [Real.log_two_lt_d9]
  -- the size of the main error term
  have hpow : (2 * x) ^ (1 / 2 + δ) * (4 * x) ^ (2 * δ) ≤ 12 * h := by
    have h1 : (2 * x) ^ (1 / 2 + δ) = √2 * h * Real.exp (Real.log (2 * x) * δ) := by
      rw [Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two,
        Real.rpow_def_of_pos (by positivity)]
    have h2 : (4 * x) ^ (2 * δ) = Real.exp (Real.log (4 * x) * (2 * δ)) :=
      Real.rpow_def_of_pos (by positivity) _
    have h3 : Real.log (2 * x) * δ + Real.log (4 * x) * (2 * δ) ≤ 2 := by
      have hl2 := Real.log_two_lt_d9
      have hl4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [Real.log_mul two_ne_zero hx0.ne', Real.log_mul four_ne_zero hx0.ne', hl4, hδdef]
      field_simp
      nlinarith
    have h4 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h5 : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    calc _ = √2 * h * Real.exp (Real.log (2 * x) * δ + Real.log (4 * x) * (2 * δ)) := by
          rw [h1, h2, Real.exp_add]; ring
      _ ≤ 3 / 2 * h * 8 := by
          gcongr
          exact (Real.exp_le_exp.mpr h3).trans h5
      _ = 12 * h := by ring
  have hmain' : 3 * h * (2 * x) ^ (1 / 2 + δ) * (4 * x) ^ (2 * δ) *
      (60 / δ ^ 2 * (1 + Real.log N + 3 / δ)) / δ ≤ h * (120960 * h * ℓ ^ 4) := by
    have h1 : 60 / δ ^ 2 * (1 + Real.log N + 3 / δ) / δ ≤ 3360 * ℓ ^ 4 := by
      have : 60 / δ ^ 2 * (1 + Real.log N + 3 / δ) / δ =
          480 * ℓ ^ 3 * (1 + Real.log N + 6 * ℓ) := by
        rw [hδdef]; field_simp; ring
      rw [this]
      calc _ ≤ 480 * ℓ ^ 3 * (7 * ℓ) := by gcongr; linarith
        _ = _ := by ring
    calc _ = 3 * h * ((2 * x) ^ (1 / 2 + δ) * (4 * x) ^ (2 * δ)) *
          (60 / δ ^ 2 * (1 + Real.log N + 3 / δ) / δ) := by ring
      _ ≤ 3 * h * (12 * h) * (3360 * ℓ ^ 4) := by gcongr
      _ = _ := by ring
  have hcombined := norm_character_sum_sub_le_of_smoothed_bound χ hx hh1 (hmain.trans hmain')
  calc _ ≤ 120960 * h * ℓ^4 + (h+1)*Real.log (x+h)+h := hcombined
    _ ≤ 120960 * h * ℓ^4 + 2*h*ℓ + h := by
      have hrem : (h+1)*Real.log (x+h) ≤ 2*h*ℓ :=
        mul_le_mul (by linarith) hlog2x (Real.log_nonneg (by linarith)) (by linarith)
      simpa only [add_assoc] using (add_le_add (le_refl (120960*h*ℓ^4)) (add_le_add hrem (le_refl h)))
    _ ≤ 130000 * h * ℓ^4 := by
      have h4 : ℓ ≤ ℓ^4 := le_self_pow₀ hℓ1 (by norm_num)
      have h5 : 1 ≤ ℓ^4 := one_le_pow₀ hℓ1
      nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ h by linarith),
        mul_le_mul_of_nonneg_left h5 (show 0 ≤ h by linarith)]

/-- **The prime number theorem in arithmetic progressions with a square-root error term.** Uniformly
in the modulus `N ≥ 1`, the class `a` coprime to `N` and `x ≥ 1`,
`∑_{n ≤ x, n ≡ a (N)} Λ(n) = x / φ(N) + O(√x (1 + log (N x))⁴)`.
The sum is written with Mathlib's `ArithmeticFunction.vonMangoldt.residueClass`. -/
theorem abs_sum_residueClass_sub_le {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) {x : ℝ}
    (hx : 1 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n - x / N.totient| ≤
      130000 * √x * (1 + Real.log (N * x)) ^ 4 := by
  exact abs_sum_residueClass_sub_le_of_character_bound ha (fun χ => norm_sum_character_mul_vonMangoldt_sub_le χ hx)

end TruthMines.Core.NumberTheory.Analytic
