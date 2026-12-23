module

public import TruthMines.Core.NumberTheory.Arith.Local.CycloBasis
public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TruthMines.Core.NumberTheory.Arith.Local.Basic

/-!
# The normalized trace on the cyclotomic tower is bounded

Let `L` be an algebraic, ultrametric extension of `ℚ_p`. The normalized trace `L → ℚ_p` is
`[F : ℚ_p]⁻¹ Tr` on a finite subextension `F`, and it is not continuous in general. On `ℚ_p(ζ)`,
where `ζ` is a root of unity of order `p ^ (n + 1)`, it satisfies `|tr y| ≤ p |y|`, with a
constant independent of `n` (`norm_normalizedTrace_le`).

Indeed `y` is a combination of the powers `ζ ^ i` with `i < φ(p ^ (n + 1))` whose coefficients
have norm at most `p |y|` (`IsPrimitiveRoot.ultra_norm_coeff_lt`), and the normalized trace of a
`p`-power root of unity is `1`, `-1 / (p - 1)` or `0`.

## Reference

* J. Tate, *p-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), 158–183, §3.1.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Polynomial IntermediateField Algebra
open scoped TruthMines.Core.NumberTheory.Arith.Local

variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]

/-- The norm of a nonzero element of `ℚ_p` is a power of `p`. -/
theorem exists_norm_eq_zpow (x : ℚ_[p]) (hx : x ≠ 0) : ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m :=
  ⟨_, Padic.norm_eq_zpow_neg_valuation hx⟩

variable [IsUltrametricDist L] [Algebra.IsAlgebraic ℚ_[p] L]

/-- The normalized trace to `ℚ_p` of a `p`-power root of unity is a `p`-adic integer. -/
theorem norm_normalizedTrace_le_one {ζ : L} {n : ℕ} (hζ : ζ ^ p ^ n = 1) :
    ‖normalizedTrace ℚ_[p] L ζ‖ ≤ 1 := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.1).1 (orderOf_dvd_of_pow_eq_one hζ)
  have h : IsPrimitiveRoot ζ (p ^ k) := hk ▸ IsPrimitiveRoot.orderOf ζ
  rcases k with - | k
  · have h1 : ζ = algebraMap ℚ_[p] L 1 := by simpa using h
    rw [h1, normalizedTrace_algebraMap_apply_eq_self, norm_one]
  rcases k with - | k
  · rw [normalizedTrace_minpoly, h.ultra_minpoly Padic.norm_p exists_norm_eq_zpow,
      natDegree_cyclotomic, smul_eq_mul, norm_mul, norm_inv]
    have h1 : ‖((p ^ (0 + 1)).totient : ℚ_[p])‖ = 1 := by
      rw [zero_add, pow_one, Nat.totient_prime hp.1, Padic.norm_natCast_eq_one_iff]
      exact (Nat.coprime_self_sub_right hp.1.one_le).2 (Nat.coprime_one_right p)
    rw [h1, inv_one, one_mul, norm_neg, nextCoeff]
    split_ifs
    · rw [norm_zero]
      exact zero_le_one
    · have h2 : (cyclotomic (p ^ (0 + 1)) ℚ_[p]).coeff
          ((cyclotomic (p ^ (0 + 1)) ℚ_[p]).natDegree - 1) =
          (((cyclotomic (p ^ (0 + 1)) ℤ).coeff
            ((cyclotomic (p ^ (0 + 1)) ℚ_[p]).natDegree - 1) : ℤ) : ℚ_[p]) := by
        rw [← map_cyclotomic_int, coeff_map, eq_intCast]
      rw [h2]
      exact Padic.norm_int_le_one _
  · have hint : IsIntegral ℚ_[p] ζ := Algebra.IsIntegral.isIntegral ζ
    have : FiniteDimensional ℚ_[p] ℚ_[p]⟮ζ⟯ := adjoin.finiteDimensional hint
    have hgen : IsPrimitiveRoot (AdjoinSimple.gen ℚ_[p] ζ) (p ^ (k + 1 + 1)) :=
      IsPrimitiveRoot.of_map_of_injective (f := algebraMap ℚ_[p]⟮ζ⟯ L) h
        (algebraMap ℚ_[p]⟮ζ⟯ L).injective
    rw [normalizedTrace_def, hgen.ultra_trace Padic.norm_p exists_norm_eq_zpow k.succ_pos,
      smul_zero, norm_zero]
    exact zero_le_one

/-- On `ℚ_p(ζ)`, `ζ` a primitive `p ^ (n + 1)`-th root of unity, the normalized trace to `ℚ_p` is
bounded independently of `n`. -/
theorem norm_normalizedTrace_le {ζ : L} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) {y : L}
    (hy : y ∈ ℚ_[p]⟮ζ⟯) : ‖normalizedTrace ℚ_[p] L y‖ ≤ p * ‖y‖ := by
  obtain ⟨f, hf, rfl⟩ := h.ultra_exists_aeval Padic.norm_p exists_norm_eq_zpow y hy
  conv_lhs => rw [aeval_eq_sum_range, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [map_smul, smul_eq_mul, norm_mul]
  have h1 : ‖normalizedTrace ℚ_[p] L (ζ ^ i)‖ ≤ 1 :=
    norm_normalizedTrace_le_one (n := n + 1) (by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one,
      one_pow])
  refine (mul_le_of_le_one_right (norm_nonneg _) h1).trans ?_
  rcases eq_or_ne (f.coeff i) 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  · rw [mul_comm]
    exact (h.ultra_norm_coeff_lt Padic.norm_p exists_norm_eq_zpow f hf i h0).le

end TruthMines.Core.NumberTheory.PadicHodge
