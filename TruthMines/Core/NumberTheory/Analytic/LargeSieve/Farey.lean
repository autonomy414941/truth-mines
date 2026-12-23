module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Additive

/-!
# The large sieve at Farey fractions

The reduced fractions `b / q` with `q ≤ Q` are pairwise at distance at least `Q⁻²` modulo one, so
the additive large sieve gives
`∑_{q ≤ Q} ∑_{b mod q, (b, q) = 1} |∑_{M < n ≤ M + N} a n e(b n / q)|² ≤ (N - 1 + Q²) ∑ |a n|²`.
The spacing `Q⁻²` is the usual simple choice and is not the best possible for `Q ≥ 2`, so the term
`Q²` is not claimed to be optimal.

## References

* H. Davenport, *Multiplicative Number Theory*, §27.
* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, Theorem 7.11.
-/

@[expose] public section

open Finset

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

/-- Distinct Farey fractions of level `Q` are `Q⁻²`-separated on the circle. -/
private lemma farey_separation {Q q r a b : ℕ} (hq : q ≤ Q) (hr : r ≤ Q) (ha : a < q) (hb : b < r)
    (haq : a.Coprime q) (hbr : b.Coprime r) (hne : ¬ (q = r ∧ a = b)) :
    ((Q : ℝ) ^ 2)⁻¹ ≤ ‖((a / q - b / r : ℝ) : UnitAddCircle)‖ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le b).trans_lt hb
  rw [UnitAddCircle.norm_eq]
  set k := round (a / q - b / r : ℝ) with hk
  have hnum : (a / q - b / r - k : ℝ) = ((a * r - b * q - k * (q * r) : ℤ) : ℝ) / (q * r) := by
    push_cast
    field_simp
  have hne0 : (a * r - b * q - k * (q * r) : ℤ) ≠ 0 := by
    intro h0
    have h1 : (q : ℤ) ∣ r := by
      have : (q : ℤ) ∣ a * r := ⟨b + k * r, by linarith⟩
      exact (Int.isCoprime_iff_gcd_eq_one.2
        (by simpa [Nat.coprime_comm] using haq)).dvd_of_dvd_mul_left this
    have h2 : (r : ℤ) ∣ q := by
      have : (r : ℤ) ∣ b * q := ⟨a - k * q, by linarith⟩
      exact (Int.isCoprime_iff_gcd_eq_one.2
        (by simpa [Nat.coprime_comm] using hbr)).dvd_of_dvd_mul_left this
    have h3 : q = r := Nat.dvd_antisymm (by exact_mod_cast h1) (by exact_mod_cast h2)
    subst h3
    have hq0' : (q : ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
    have h4 : (a : ℤ) - b = q * k := by
      apply mul_right_cancel₀ hq0'
      linarith
    have h5 : (a : ℤ) - b = 0 :=
      Int.eq_zero_of_abs_lt_dvd ⟨k, h4⟩ (by rw [abs_lt]; constructor <;> omega)
    exact hne ⟨rfl, by omega⟩
  rw [hnum, abs_div, abs_of_pos (mul_pos hq0 hr0), ← one_div]
  have h6 : (1 : ℝ) ≤ |((a * r - b * q - k * (q * r) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne0
  have hqQ : (q : ℝ) ≤ Q := by exact_mod_cast hq
  have hrQ : (r : ℝ) ≤ Q := by exact_mod_cast hr
  gcongr
  rw [sq]
  gcongr

/-- Exponential sums over the units modulo `q` are exponential sums over reduced fractions. -/
theorem sum_units_eq_sum_coprime {q : ℕ} [NeZero q] (S : Finset ℤ) (c : ℤ → ℂ) :
    ∑ a : (ZMod q)ˣ, ‖∑ n ∈ S, c n * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))‖ ^ 2 =
      ∑ b ∈ range q with b.Coprime q,
        ‖∑ n ∈ S, c n * fourier n ((b / q : ℝ) : UnitAddCircle)‖ ^ 2 := by
  refine sum_nbij (fun a => (a : ZMod q).val) (fun a _ => ?_) (fun a _ b _ hab => ?_)
    (fun b hb => ?_) fun a _ => ?_
  · rw [mem_filter, mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime a⟩
  · exact Units.ext (ZMod.val_injective q hab)
  · rw [mem_coe, mem_filter, mem_range] at hb
    exact ⟨ZMod.unitOfCoprime b hb.2, by simp, by
      simp [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt hb.1]⟩
  · congr 2
    refine sum_congr rfl fun n _ => ?_
    congr 1
    have h : (n : ZMod q) * (a : ZMod q) = ((n * (a : ZMod q).val : ℤ) : ZMod q) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h, ZMod.stdAddChar_coe, fourier_coe_apply]
    congr 1
    push_cast
    ring

/-- **The large sieve at Farey fractions** of level `Q`, with the constant `N - 1 + Q²`. -/
theorem farey_large_sieve (Q : ℕ) (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ b ∈ range q with b.Coprime q,
        ‖∑ n ∈ Ioc M (M + N), a n * fourier n ((b / q : ℝ) : UnitAddCircle)‖ ^ 2 ≤
      (N - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  obtain rfl | hQ := Q.eq_zero_or_pos
  · obtain _ | N := N
    · simp
    · simp only [CharP.cast_eq_zero, Nat.cast_add, Nat.cast_one]
      rw [Icc_eq_empty (by simp), sum_empty]
      have : (0 : ℝ) ≤ N + 1 - 1 + 0 ^ 2 := by simp
      positivity
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  rw [sum_sigma']
  have := additive_large_sieve ((Icc 1 Q).sigma fun q => (range q).filter fun b => b.Coprime q)
    (fun p => ((p.2 / p.1 : ℝ) : UnitAddCircle)) (δ := ((Q : ℝ) ^ 2)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hQ1)) (by
      rintro ⟨q, b⟩ hqb ⟨r, c⟩ hrc hne
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc, mem_filter, mem_range] at hqb hrc
      refine (farey_separation hqb.1.2 hrc.1.2 hqb.2.1 hrc.2.1 hqb.2.2 hrc.2.2 ?_).trans_eq ?_
      · rintro ⟨rfl, rfl⟩
        exact hne rfl
      · rw [AddCircle.coe_sub]) M N a
  rwa [inv_inv] at this

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
