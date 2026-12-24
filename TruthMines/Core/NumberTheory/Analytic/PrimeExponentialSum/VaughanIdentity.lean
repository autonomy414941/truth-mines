module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Vaughan's identity

For cutoffs `U` and `V`, split `Λ = Λ_{≤ U} + Λ_{> U}` and `μ = μ_{≤ V} + μ_{> V}`. Vaughan's
identity is

`Λ = Λ_{≤ U} + μ_{≤ V} * log - μ_{≤ V} * Λ_{≤ U} * ζ + μ_{> V} * Λ_{> U} * ζ`

in the ring of arithmetic functions with Dirichlet convolution (`vaughan_identity`). Summed against
an arbitrary function `f`, it splits `∑_{n ≤ N} Λ(n) f(n)` into an initial segment, two linear
("type I") sums and one bilinear ("type II") sum (`sum_vonMangoldt_mul_eq`).

## References

* R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*, C. R. Acad. Sci. Paris 285
  (1977).
* H. Davenport, *Multiplicative Number Theory*, §24.
* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, Proposition 13.4.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TruthMines.Core.NumberTheory.Analytic

section Truncation

variable {R : Type*} [AddMonoid R]

/-- The part of an arithmetic function supported on `n ≤ U`. -/
def lowPart (U : ℕ) (f : ArithmeticFunction R) : ArithmeticFunction R :=
  ⟨fun n ↦ if n ≤ U then f n else 0, by simp⟩

/-- The part of an arithmetic function supported on `n > U`. -/
def highPart (U : ℕ) (f : ArithmeticFunction R) : ArithmeticFunction R :=
  ⟨fun n ↦ if U < n then f n else 0, by simp⟩

theorem lowPart_apply (U : ℕ) (f : ArithmeticFunction R) (n : ℕ) :
    lowPart U f n = if n ≤ U then f n else 0 := rfl

theorem highPart_apply (U : ℕ) (f : ArithmeticFunction R) (n : ℕ) :
    highPart U f n = if U < n then f n else 0 := rfl

theorem lowPart_add_highPart (U : ℕ) (f : ArithmeticFunction R) :
    lowPart U f + highPart U f = f := by
  ext n
  rw [ArithmeticFunction.add_apply, lowPart_apply, highPart_apply]
  by_cases h : n ≤ U
  · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right h, ite_eq_left (by omega), zero_add]

end Truncation

/-- **Vaughan's identity** in the ring of arithmetic functions. -/
theorem vaughan_identity (U V : ℕ) :
    Λ = lowPart U Λ + lowPart V (μ : ArithmeticFunction ℝ) * log
      - lowPart V (μ : ArithmeticFunction ℝ) * lowPart U Λ * (ζ : ArithmeticFunction ℝ)
      + highPart V (μ : ArithmeticFunction ℝ) * highPart U Λ * (ζ : ArithmeticFunction ℝ) := by
  have h1 := lowPart_add_highPart V (μ : ArithmeticFunction ℝ)
  have h2 := lowPart_add_highPart U Λ
  have h3 : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  have h4 : Λ * (ζ : ArithmeticFunction ℝ) = log := vonMangoldt_mul_zeta
  have h5 : highPart V (μ : ArithmeticFunction ℝ) =
      (μ : ArithmeticFunction ℝ) - lowPart V (μ : ArithmeticFunction ℝ) := by
    rw [eq_sub_iff_add_eq, add_comm, h1]
  have h6 : highPart U Λ = Λ - lowPart U Λ := by
    rw [eq_sub_iff_add_eq, add_comm, h2]
  rw [h5, h6, ← h4]
  linear_combination (lowPart U Λ - Λ) * h3

/-- Summation of a Dirichlet convolution against an arbitrary function. -/
theorem sum_Ioc_convolution_mul (g h : ArithmeticFunction ℝ) (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((g * h) n : ℂ) * f n =
      ∑ d ∈ Ioc 0 N, (g d : ℂ) * ∑ m ∈ Ioc 0 (N / d), (h m : ℂ) * f (d * m) := by
  have h1 : ∀ n ∈ Ioc 0 N, ((g * h) n : ℂ) * f n =
      ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N, if x.1 * x.2 = n then
        (g x.1 : ℂ) * ((h x.2 : ℂ) * f (x.1 * x.2)) else 0 := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mul_apply, Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.1.ne' hn.2, Complex.ofReal_sum,
      sum_mul, sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [hx]; push_cast; ring
    · rfl
  rw [sum_congr rfl h1, sum_comm, sum_product]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [mem_Ioc] at hd
  have h2 : Ioc 0 (N / d) = (Ioc 0 N).filter fun m ↦ d * m ≤ N := by
    ext m
    simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hd.1, mul_comm m d]
    refine ⟨fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    exact (Nat.le_mul_of_pos_left m hd.1).trans h.2
  rw [h2, mul_sum, sum_filter]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_Ioc] at hm
  rw [sum_ite_eq]
  have h3 : 0 < d * m := Nat.mul_pos hd.1 hm.1
  simp only [mem_Ioc, h3, true_and]

/-- The type I coefficients `c(k) = ∑_{d l = k, d ≤ V, l ≤ U} μ(d) Λ(l)` in Vaughan's identity. -/
noncomputable def vaughanLinearCoeff (U V : ℕ) : ArithmeticFunction ℝ :=
  lowPart V (μ : ArithmeticFunction ℝ) * lowPart U Λ

/-- The type II coefficients `b(k) = ∑_{d ∣ k, d > V} μ(d)` in Vaughan's identity. -/
noncomputable def vaughanBilinearCoeff (V : ℕ) : ArithmeticFunction ℝ :=
  highPart V (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)

private lemma abs_moebius_real_le_one (n : ℕ) : |((μ : ArithmeticFunction ℝ) n)| ≤ 1 := by
  rw [intCoe_apply, ← Int.cast_abs]
  exact_mod_cast abs_moebius_le_one

/-- The type I coefficients satisfy `|c(k)| ≤ log k`. -/
theorem abs_vaughanLinearCoeff_le (U V k : ℕ) :
    |vaughanLinearCoeff U V k| ≤ Real.log k := by
  rw [vaughanLinearCoeff, mul_apply, ← vonMangoldt_sum,
    ← Nat.sum_divisorsAntidiagonal' (f := fun _ l ↦ Λ l)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, lowPart_apply, lowPart_apply]
  have h1 := abs_moebius_real_le_one x.1
  have h2 : 0 ≤ Λ x.2 := vonMangoldt_nonneg
  split_ifs
  · rw [abs_of_nonneg h2]
    exact mul_le_of_le_one_left h2 h1
  all_goals simp [h2]

/-- The type I coefficients vanish beyond `U V`. -/
theorem vaughanLinearCoeff_eq_zero {U V k : ℕ} (hk : U * V < k) :
    vaughanLinearCoeff U V k = 0 := by
  rw [vaughanLinearCoeff, mul_apply]
  refine sum_eq_zero fun x hx ↦ ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  rw [lowPart_apply, lowPart_apply]
  split_ifs with h1 h2
  · have := Nat.mul_le_mul h1 h2
    rw [hx.1, mul_comm] at this
    omega
  all_goals simp

/-- The type II coefficients are bounded by the divisor function. -/
theorem abs_vaughanBilinearCoeff_le (V k : ℕ) :
    |vaughanBilinearCoeff V k| ≤ (#k.divisors : ℝ) := by
  rw [vaughanBilinearCoeff, coe_mul_zeta_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_one, ← sum_const]
  refine sum_le_sum fun d _ ↦ ?_
  rw [highPart_apply]
  split_ifs
  · exact abs_moebius_real_le_one d
  · simp

/-- The type II coefficients vanish up to `V`. -/
theorem vaughanBilinearCoeff_eq_zero {V k : ℕ} (hk : k ≤ V) : vaughanBilinearCoeff V k = 0 := by
  rw [vaughanBilinearCoeff, coe_mul_zeta_apply]
  refine sum_eq_zero fun d hd ↦ ?_
  have := Nat.divisor_le hd
  rw [highPart_apply, ite_eq_right (by omega)]

/-- **Vaughan's identity, summed form.** For every `f`, the sum `∑_{n ≤ N} Λ(n) f(n)` is an initial
segment plus two type I sums plus one type II sum. -/
theorem sum_vonMangoldt_mul_eq (U V N : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Ioc 0 N, (Λ n : ℂ) * f n =
      ∑ n ∈ Ioc 0 N with n ≤ U, (Λ n : ℂ) * f n
      + ∑ d ∈ Ioc 0 N with d ≤ V, (μ d : ℂ) * ∑ m ∈ Ioc 0 (N / d), (Real.log m : ℂ) * f (d * m)
      - ∑ k ∈ Ioc 0 N with k ≤ U * V,
          (vaughanLinearCoeff U V k : ℂ) * ∑ m ∈ Ioc 0 (N / k), f (k * m)
      + ∑ m ∈ Ioc 0 N with U < m, (Λ m : ℂ) *
          ∑ k ∈ Ioc 0 (N / m) with V < k, (vaughanBilinearCoeff V k : ℂ) * f (m * k) := by
  have h0 : ∀ n, Λ n = lowPart U Λ n + (lowPart V (μ : ArithmeticFunction ℝ) * log) n
      - (vaughanLinearCoeff U V * (ζ : ArithmeticFunction ℝ)) n
      + (highPart U Λ * vaughanBilinearCoeff V) n := by
    intro n
    have h := congrArg (fun g : ArithmeticFunction ℝ ↦ g n) (vaughan_identity U V)
    have h' : highPart U Λ * vaughanBilinearCoeff V =
        highPart V (μ : ArithmeticFunction ℝ) * highPart U Λ * (ζ : ArithmeticFunction ℝ) := by
      rw [vaughanBilinearCoeff]; ring
    rw [h', vaughanLinearCoeff]
    simpa only [ArithmeticFunction.add_apply, sub_eq_add_neg, ArithmeticFunction.neg_apply] using h
  have h1 : ∑ n ∈ Ioc 0 N, (Λ n : ℂ) * f n =
      ∑ n ∈ Ioc 0 N, (lowPart U Λ n : ℂ) * f n
      + ∑ n ∈ Ioc 0 N, ((lowPart V (μ : ArithmeticFunction ℝ) * log) n : ℂ) * f n
      - ∑ n ∈ Ioc 0 N, ((vaughanLinearCoeff U V * (ζ : ArithmeticFunction ℝ)) n : ℂ) * f n
      + ∑ n ∈ Ioc 0 N, ((highPart U Λ * vaughanBilinearCoeff V) n : ℂ) * f n := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [h0 n]
    push_cast
    ring
  rw [h1, sum_Ioc_convolution_mul, sum_Ioc_convolution_mul, sum_Ioc_convolution_mul]
  congr 1
  · congr 1
    · congr 1
      · rw [sum_filter]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [lowPart_apply]
        split_ifs <;> simp
      · rw [sum_filter]
        refine sum_congr rfl fun d _ ↦ ?_
        rw [lowPart_apply, intCoe_apply]
        split_ifs <;> simp [log_apply]
    · rw [sum_filter]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · congr 1
        refine sum_congr rfl fun m hm ↦ ?_
        rw [mem_Ioc] at hm
        rw [natCoe_apply, zeta_apply_ne (by omega)]
        simp
      · rw [vaughanLinearCoeff_eq_zero (by omega)]
        simp
  · rw [sum_filter]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [highPart_apply]
    split_ifs with hm
    · congr 1
      rw [sum_filter]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · rw [vaughanBilinearCoeff_eq_zero (by omega)]
        simp
    · simp

end TruthMines.Core.NumberTheory.Analytic
