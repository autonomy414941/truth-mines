module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.LogDerivBound
import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.SmoothedPerron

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

/-- `∑ χ(n) Λ(n) n⁻ˢ` for `Re s > 1` in terms of the pole-free `L`-function. -/
private theorem lseries_twist_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -logDeriv (poleFreeLFunction χ) s + (if χ = 1 then 1 else 0) * (1 / (s - 1)) := by
  have h := LSeries_twist_vonMangoldt_eq χ hs
  rw [← deriv_LFunction_eq_deriv_LSeries χ hs, ← LFunction_eq_LSeries χ hs] at h
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hs2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hL : LFunction χ s ≠ 0 := LFunction_ne_zero_of_one_le_re χ (.inr hs1) hs.le
  change LSeries ((fun n : ℕ => χ n) * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s = _
  rw [h, logDeriv_apply]
  by_cases hχ : χ = 1
  · subst hχ
    simp only [poleFreeLFunction, ite_true]
    rw [deriv_LFunctionTrivChar₁_apply_of_ne_one N hs1, LFunctionTrivChar₁,
      Function.update_of_ne hs1]
    change -deriv (LFunctionTrivChar N) s / LFunctionTrivChar N s = _
    have hL' : LFunctionTrivChar N s ≠ 0 := hL
    field_simp
    ring
  · simp only [poleFreeLFunction, hχ, ite_false]
    ring

/-- Removing the smoothing weights: `n ↦ (x + h - n)₊ - (x - n)₊` equals `h` for `n ≤ x`, lies in
`[0, h]` for `x < n ≤ x + h` and vanishes afterwards. -/
private theorem norm_tsum_step_sub_le {a : ℕ → ℂ} (ha0 : a 0 = 0) {x h : ℝ} (hx : 1 ≤ x)
    (hh : 0 < h)
    (ha : ∀ n : ℕ, (n : ℝ) ≤ x + h → ‖a n‖ ≤ Real.log (x + h)) :
    ‖∑' n : ℕ, a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) -
        h * ∑ n ∈ Ioc 0 ⌊x⌋₊, a n‖ ≤ h * ((h + 1) * Real.log (x + h)) := by
  have hxh : 0 ≤ x + h := by linarith
  have hlog : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  have hw0 (n : ℕ) (hn : n ∈ Ioc 0 ⌊x⌋₊) : max (x + h - n) 0 - max (x - n) 0 = h := by
    have : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hn).2
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  have htsum : ∑' n : ℕ, a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) =
      ∑ n ∈ Ioc 0 ⌊x + h⌋₊, a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) := by
    refine tsum_eq_sum fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [ha0, zero_mul]
    · have : x + h < n := by
        by_contra hle
        exact hn (mem_Ioc.mpr ⟨hn0, Nat.le_floor (not_lt.mp hle)⟩)
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      simp
  have hsplit : Ioc 0 ⌊x + h⌋₊ = Ioc 0 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊x + h⌋₊ :=
    (Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hfl).symm
  rw [htsum, hsplit, sum_union (Ioc_disjoint_Ioc_of_le le_rfl), mul_sum,
    sum_congr rfl fun n hn => by rw [hw0 n hn, mul_comm], add_sub_cancel_left]
  have hcard : (#(Ioc ⌊x⌋₊ ⌊x + h⌋₊) : ℝ) ≤ h + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub hfl]
    linarith [Nat.floor_le hxh, Nat.lt_floor_add_one x]
  calc _ ≤ ∑ _n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, Real.log (x + h) * h := by
        refine norm_sum_le_of_le _ fun n hn => ?_
        have h1 : (n : ℝ) ≤ x + h := (Nat.le_floor_iff hxh).mp (mem_Ioc.mp hn).2
        have h2 : x < n := (Nat.floor_lt (by linarith)).mp (mem_Ioc.mp hn).1
        rw [norm_mul, norm_real, max_eq_left (by linarith), max_eq_right (by linarith), sub_zero,
          Real.norm_of_nonneg (by linarith)]
        exact mul_le_mul (ha n h1) (by linarith) (by linarith) hlog
    _ = #(Ioc ⌊x⌋₊ ⌊x + h⌋₊) * (Real.log (x + h) * h) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (h + 1) * (Real.log (x + h) * h) := by gcongr
    _ = _ := by ring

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
  have hε : ‖ε‖ ≤ 1 := by simp only [ε]; split_ifs <;> simp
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
  have hstep := norm_tsum_step_sub_le (a := a) ha0 hx (by linarith : 0 < h) fun n hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [ha0, norm_zero]; exact Real.log_nonneg (by linarith)
    · simp only [a]
      rw [norm_mul, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc _ ≤ 1 * ArithmeticFunction.vonMangoldt n :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ Real.log n := by rw [one_mul]; exact ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (x + h) := Real.log_le_log (by exact_mod_cast hn0) hn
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
  have hpole : ‖ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ) - h * (ε * x)‖ ≤ h * h := by
    have h1 : ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ) - h * (ε * x) =
        ε * ((h * (h / 2 - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ h)]
    have h2 : |h / 2 - 1| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ 1 * (h * h) := by gcongr
      _ = _ := one_mul _
  have hεx : (if χ = 1 then (x : ℂ) else 0) = ε * x := by simp only [ε]; split_ifs <;> simp
  rw [hεx]
  have hfinal : h * ‖∑ n ∈ Ioc 0 ⌊x⌋₊, a n - ε * x‖ ≤ h * (130000 * h * ℓ ^ 4) := by
    have h1 : (h : ℂ) * (∑ n ∈ Ioc 0 ⌊x⌋₊, a n - ε * x) =
        (∑' n : ℕ, a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) -
          ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ)) -
        (∑' n : ℕ, a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) -
          h * ∑ n ∈ Ioc 0 ⌊x⌋₊, a n) +
        (ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ) - h * (ε * x)) := by ring
    have h2 : h * ‖∑ n ∈ Ioc 0 ⌊x⌋₊, a n - ε * x‖ =
        ‖(h : ℂ) * (∑ n ∈ Ioc 0 ⌊x⌋₊, a n - ε * x)‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    have h3 : (h + 1) * Real.log (x + h) ≤ 2 * h * ℓ :=
      mul_le_mul (by linarith) hlog2x (Real.log_nonneg (by linarith)) (by linarith)
    have h4 : ℓ ≤ ℓ ^ 4 := le_self_pow₀ hℓ1 (by norm_num)
    have h5 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
    rw [h2, h1]
    calc _ ≤ h * (120960 * h * ℓ ^ 4) + h * (2 * h * ℓ) + h * h :=
          (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (hmain.trans hmain') (hstep.trans (by gcongr)))) hpole)
      _ ≤ h * (120960 * h * ℓ ^ 4) + h * (2 * h * ℓ ^ 4) + h * (h * ℓ ^ 4) := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) h5
      _ ≤ h * (130000 * h * ℓ ^ 4) := by
          have : 0 ≤ h * (h * ℓ ^ 4) := by positivity
          nlinarith
  exact le_of_mul_le_mul_left hfinal (by linarith)

/-- `∑_{n ≤ x, n ≡ a (N)} Λ(n)` is an average of twisted prime sums. -/
private theorem sum_residueClass_eq {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) (x : ℝ) :
    ((∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n : ℝ) : ℂ) =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
        χ a⁻¹ * ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
  rw [ofReal_sum]
  simp only [ArithmeticFunction.vonMangoldt.residueClass_apply ha, ← mul_sum]
  rw [sum_comm]
  simp only [mul_sum, mul_assoc]

/-- **The prime number theorem in arithmetic progressions with a square-root error term.** Uniformly
in the modulus `N ≥ 1`, the class `a` coprime to `N` and `x ≥ 1`,
`∑_{n ≤ x, n ≡ a (N)} Λ(n) = x / φ(N) + O(√x (1 + log (N x))⁴)`.
The sum is written with Mathlib's `ArithmeticFunction.vonMangoldt.residueClass`. -/
theorem abs_sum_residueClass_sub_le {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) {x : ℝ}
    (hx : 1 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n - x / N.totient| ≤
      130000 * √x * (1 + Real.log (N * x)) ^ 4 := by
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  have hφ' : (N.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have ha' : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a, (ZMod.inv_mul_of_unit a ha).symm⟩
  set E : ℝ := 130000 * √x * (1 + Real.log (N * x)) ^ 4
  have h1 : ((∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n -
      x / N.totient : ℝ) : ℂ) = (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, χ a⁻¹ *
        (∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (x : ℂ) else 0)) := by
    simp only [mul_sub, sum_sub_distrib]
    rw [ofReal_sub, sum_residueClass_eq ha]
    congr 1
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, MulChar.one_apply ha', one_mul]
    push_cast
    field_simp
  rw [← Real.norm_eq_abs, ← norm_real, h1, norm_mul, norm_inv, norm_natCast,
    inv_mul_le_iff₀ hφ]
  calc _ ≤ ∑ _χ : DirichletCharacter ℂ N, E := by
        refine norm_sum_le_of_le _ fun χ _ => ?_
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
        exact norm_sum_character_mul_vonMangoldt_sub_le χ hx
    _ = N.totient * E := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

end TruthMines.Core.NumberTheory.Analytic
