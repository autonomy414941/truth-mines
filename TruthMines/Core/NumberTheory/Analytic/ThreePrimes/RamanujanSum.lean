module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum

/-!
# Ramanujan sums

`c_q(n)` is the sum of the `n`-th powers of the primitive `q`-th roots of unity.

* `sum_divisors_ramanujanSum`: `∑_{d ∣ q} c_d(n)` is `q` if `q ∣ n` and `0` otherwise.
* `ramanujanSum_eq_divisorCoeff_mul_moebius`: Möbius inversion of the previous identity, which
  writes `c_q(n)` as the Dirichlet convolution of `q ↦ q 1_{q ∣ n}` with the Möbius function
  (Kluyver's formula). So `c_q(n)` is real and multiplicative in `q`
  (`isMultiplicative_divisorCoeff_mul_moebius`).
* `ramanujanSum_of_coprime`: `c_q(n) = μ(q)` for `n` coprime to `q`.

## References

* S. Ramanujan, *On certain trigonometrical sums and their applications in the theory of numbers*,
  Trans. Cambridge Philos. Soc. 22 (1918).
* G. H. Hardy, E. M. Wright, *An Introduction to the Theory of Numbers*, §16.6.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TruthMines.Core.NumberTheory.Analytic

/-- **Ramanujan's sum** `c_q(n)`: the sum of the `n`-th powers of the primitive `q`-th roots of
unity. -/
noncomputable def ramanujanSum (q n : ℕ) : ℂ := ∑ z ∈ primitiveRoots q ℂ, z ^ n

/-- The trivial bound `|c_q(n)| ≤ φ(q)`. -/
theorem norm_ramanujanSum_le (q n : ℕ) : ‖ramanujanSum q n‖ ≤ q.totient := by
  rw [← Complex.card_primitiveRoots]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [sum_congr rfl fun z hz ↦ ?_, sum_const, nsmul_eq_mul, mul_one]
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hz
  rw [norm_pow, (isPrimitiveRoot_of_mem_primitiveRoots hz).norm'_eq_one hq, one_pow]

/-- The sum of the `n`-th powers of all `q`-th roots of unity. -/
theorem sum_divisors_ramanujanSum {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ d ∈ q.divisors, ramanujanSum d n = if q ∣ n then (q : ℂ) else 0 := by
  have h1 : ∑ d ∈ q.divisors, ramanujanSum d n =
      ∑ z ∈ Polynomial.nthRootsFinset q (1 : ℂ), z ^ n := by
    rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots, sum_biUnion]
    · rfl
    · intro a _ b _ hab
      exact IsPrimitiveRoot.disjoint hab
  have hη := Complex.isPrimitiveRoot_exp q hq.ne'
  set η := Complex.exp (2 * Real.pi * Complex.I / q)
  rw [h1]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [sum_congr rfl fun z hz ↦ ?_, sum_const, hη.card_nthRootsFinset, nsmul_eq_mul, mul_one]
    rw [pow_mul, (Polynomial.mem_nthRootsFinset hq 1).1 hz, one_pow]
  · have hη1 : η ^ n ≠ 1 := fun h2 ↦ h ((hη.pow_eq_one_iff_dvd n).1 h2)
    have hη0 : η ≠ 0 := hη.ne_zero hq.ne'
    have h3 : η ^ n * ∑ z ∈ Polynomial.nthRootsFinset q (1 : ℂ), z ^ n =
        ∑ z ∈ Polynomial.nthRootsFinset q (1 : ℂ), z ^ n := by
      rw [mul_sum]
      refine sum_bij' (fun z _ ↦ η * z) (fun z _ ↦ η⁻¹ * z) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
        (fun z _ ↦ by simp [hη0]) (fun z _ ↦ by simp [hη0]) fun z _ ↦ by rw [mul_pow]
      · rw [Polynomial.mem_nthRootsFinset hq] at hz ⊢
        rw [mul_pow, hz, hη.pow_eq_one, one_mul]
      · rw [Polynomial.mem_nthRootsFinset hq] at hz ⊢
        rw [mul_pow, hz, inv_pow, hη.pow_eq_one, inv_one, one_mul]
    by_contra h0
    exact hη1 (mul_right_cancel₀ h0 (h3.trans (one_mul _).symm))

/-- The arithmetic function `q ↦ q 1_{q ∣ n}`. -/
def divisorCoeff (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q ↦ if q ∣ n then (q : ℝ) else 0, by simp⟩

theorem divisorCoeff_apply (n q : ℕ) : divisorCoeff n q = if q ∣ n then (q : ℝ) else 0 := rfl

theorem isMultiplicative_divisorCoeff (n : ℕ) : (divisorCoeff n).IsMultiplicative := by
  refine ⟨by simp [divisorCoeff_apply], fun {a b} hab ↦ ?_⟩
  simp only [divisorCoeff_apply]
  by_cases ha : a ∣ n
  · by_cases hb : b ∣ n
    · simp [ha, hb, hab.mul_dvd_of_dvd_of_dvd ha hb]
    · rw [ite_eq_right fun h : a * b ∣ n ↦ hb (dvd_of_mul_left_dvd h), ite_eq_right hb, mul_zero]
  · rw [ite_eq_right fun h : a * b ∣ n ↦ ha (dvd_of_mul_right_dvd h), ite_eq_right ha, zero_mul]

/-- **Kluyver's formula**: `c_q(n) = ∑_{d ∣ q, d ∣ n} d μ(q / d)`, as a Dirichlet convolution. In
particular `c_q(n)` is real. -/
theorem ramanujanSum_eq_divisorCoeff_mul_moebius (q n : ℕ) :
    ramanujanSum q n = ((divisorCoeff n * (μ : ArithmeticFunction ℝ)) q : ℝ) := by
  let c : ArithmeticFunction ℂ := ⟨fun q ↦ ramanujanSum q n, by simp [ramanujanSum]⟩
  let g : ArithmeticFunction ℂ := ⟨fun q ↦ ((divisorCoeff n q : ℝ) : ℂ), by simp⟩
  have h1 : c * (ζ : ArithmeticFunction ℂ) = g := by
    ext q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    rw [coe_mul_zeta_apply]
    change ∑ d ∈ q.divisors, ramanujanSum d n = ((divisorCoeff n q : ℝ) : ℂ)
    rw [sum_divisors_ramanujanSum hq, divisorCoeff_apply]
    split_ifs <;> simp
  have h2 : c = g * (μ : ArithmeticFunction ℂ) := by
    rw [← h1, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
  have h3 : ramanujanSum q n = (g * (μ : ArithmeticFunction ℂ)) q := by
    rw [← h2]
    rfl
  rw [h3, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  push_cast
  refine sum_congr rfl fun x _ ↦ ?_
  simp [g, intCoe_apply]

theorem isMultiplicative_divisorCoeff_mul_moebius (n : ℕ) :
    (divisorCoeff n * (μ : ArithmeticFunction ℝ)).IsMultiplicative :=
  (isMultiplicative_divisorCoeff n).mul isMultiplicative_moebius.intCast

/-- `c_q(n) = μ(q)` for `n` coprime to `q`. -/
theorem ramanujanSum_of_coprime {q n : ℕ} (h : n.Coprime q) : ramanujanSum q n = (μ q : ℂ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [ramanujanSum]
  rw [ramanujanSum_eq_divisorCoeff_mul_moebius, ArithmeticFunction.mul_apply,
    sum_eq_single_of_mem (1, q) (by simp [hq.ne'])]
  · simp [divisorCoeff_apply, intCoe_apply]
  · rintro ⟨a, b⟩ hab hne
    rw [Nat.mem_divisorsAntidiagonal] at hab
    have ha : ¬ a ∣ n := fun han ↦ by
      have h1 : a = 1 := Nat.eq_one_of_dvd_coprimes h han ⟨b, hab.1.symm⟩
      subst h1
      exact hne (by simpa using hab.1)
    simp [divisorCoeff_apply, ha]

/-- `c_p(n)` for a prime `p` is `p - 1` if `p ∣ n` and `-1` otherwise. -/
theorem divisorCoeff_mul_moebius_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (divisorCoeff n * (μ : ArithmeticFunction ℝ)) p = (if p ∣ n then (p : ℝ) else 0) - 1 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    fun a b ↦ divisorCoeff n a * (μ : ArithmeticFunction ℝ) b, hp.sum_divisors]
  simp [divisorCoeff_apply, intCoe_apply, moebius_apply_prime hp, Nat.div_self hp.pos,
    sub_eq_add_neg]

end TruthMines.Core.NumberTheory.Analytic
