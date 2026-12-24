module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth
import Mathlib.NumberTheory.Chebyshev

/-! # Common character-sum identities and smoothing removal

These analytic and finite-sum identities do not use any zero-free theorem.
Both the critical-line and classical finite-height progression arguments use them.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Finset DirichletCharacter
open scoped Classical

/-- `∑ χ(n) Λ(n) n⁻ˢ` for `Re s > 1` in terms of the pole-free `L`-function. -/
theorem lseries_twist_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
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
theorem norm_tsum_step_sub_le {a : ℕ → ℂ} (ha0 : a 0 = 0) {x h : ℝ} (hx : 1 ≤ x)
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

/-- `∑_{n ≤ x, n ≡ a (N)} Λ(n)` is an average of twisted prime sums. -/
private theorem sum_residueClass_eq {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) (x : ℝ) :
    ((∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n : ℝ) : ℂ) =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
        χ a⁻¹ * ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
  rw [ofReal_sum]
  simp only [ArithmeticFunction.vonMangoldt.residueClass_apply ha, ← mul_sum]
  rw [sum_comm]
  simp only [mul_sum, mul_assoc]

/-- Character orthogonality bounds the error in a unit residue class by the average
of the actual character errors, without imposing a uniform bound on the characters. -/
theorem abs_sum_residueClass_sub_le_average {N : ℕ} [NeZero N]
    {a : ZMod N} (ha : IsUnit a) (x : ℝ) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n - x / N.totient| ≤
      (N.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (x : ℂ) else 0)‖ := by
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  have hφ' : (N.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have ha' : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a, (ZMod.inv_mul_of_unit a ha).symm⟩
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
  rw [← Real.norm_eq_abs, ← norm_real, h1, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun χ _ => ?_) (by positivity)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

/-- A uniform character-sum bound transfers with the same error to each
unit residue class, by native character orthogonality. -/
theorem abs_sum_residueClass_sub_le_of_character_bound {N : ℕ} [NeZero N]
    {a : ZMod N} (ha : IsUnit a) {x E : ℝ}
    (hbound : ∀ χ : DirichletCharacter ℂ N,
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (x:ℂ) else 0)‖ ≤ E) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n - x / N.totient| ≤ E := by
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  refine (abs_sum_residueClass_sub_le_average ha x).trans ?_
  rw [inv_mul_le_iff₀ hφ]
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ N, E := sum_le_sum fun χ _ => hbound χ
    _ = N.totient * E := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

/-- A smoothed von Mangoldt bound transfers to the actual twisted prime
sum, with the explicit loss from removing the smoothing and subtracting
the principal pole contribution. No zero-location input is required. -/
theorem norm_character_sum_sub_le_of_smoothed_bound {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {x h E : ℝ} (hx : 1 ≤ x) (hh1 : 1 ≤ h)
    (hmain : ‖∑' n : ℕ, (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        ((max (x+h-n) 0 - max (x-n) 0 : ℝ):ℂ) -
      (if χ=1 then 1 else 0) * (((x+h-1)^2-(x-1)^2)/2:ℝ)‖ ≤ h*E) :
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) -
      (if χ=1 then (x:ℂ) else 0)‖ ≤ E+(h+1)*Real.log (x+h)+h := by
  let a : ℕ → ℂ := fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
  let ε : ℂ := if χ=1 then 1 else 0
  have hε : ‖ε‖ ≤ 1 := by simp only [ε]; split_ifs <;> simp
  have ha0 : a 0 = 0 := by simp [a]
  have hstep := norm_tsum_step_sub_le (a := a) ha0 hx (by linarith : 0 < h) fun n hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [ha0, norm_zero]; exact Real.log_nonneg (by linarith)
    · simp only [a]
      rw [norm_mul, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc _ ≤ 1 * ArithmeticFunction.vonMangoldt n :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ Real.log n := by rw [one_mul]; exact ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (x + h) := Real.log_le_log (by exact_mod_cast hn0) hn
  have hpole : ‖ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ) - h * (ε * x)‖ ≤ h * h := by
    have h1 : ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ) - h * (ε * x) =
        ε * ((h * (h / 2 - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ h)]
    have h2 : |h / 2 - 1| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ 1 * (h * h) := by gcongr
      _ = _ := one_mul _
  have hεx : (if χ = 1 then (x : ℂ) else 0) = ε * x := by simp only [ε]; split_ifs <;> simp
  rw [hεx]
  have hfinal : h * ‖∑ n ∈ Ioc 0 ⌊x⌋₊, a n - ε * x‖ ≤ h * (E+(h+1)*Real.log (x+h)+h) := by
    have h1 : (h : ℂ) * (∑ n ∈ Ioc 0 ⌊x⌋₊, a n - ε * x) =
        (∑' n : ℕ, a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) -
          ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ)) -
        (∑' n : ℕ, a n * ((max (x + h - n) 0 - max (x - n) 0 : ℝ) : ℂ) -
          h * ∑ n ∈ Ioc 0 ⌊x⌋₊, a n) +
        (ε * (((x + h - 1) ^ 2 - (x - 1) ^ 2) / 2 : ℝ) - h * (ε * x)) := by ring
    have h2 : h * ‖∑ n ∈ Ioc 0 ⌊x⌋₊, a n - ε * x‖ =
        ‖(h : ℂ) * (∑ n ∈ Ioc 0 ⌊x⌋₊, a n - ε * x)‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    rw [h2,h1]
    calc _ ≤ h*E+h*((h+1)*Real.log (x+h))+h*h :=
          (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add hmain hstep)) hpole)
      _ = _ := by ring
  exact le_of_mul_le_mul_left hfinal (by linarith)

end TruthMines.Core.NumberTheory.Analytic
