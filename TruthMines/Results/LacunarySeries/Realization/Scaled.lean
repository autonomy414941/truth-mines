module

public import TruthMines.Results.LacunarySeries.Realization.Form

/-!
# Encoding the slope in an exponent

The partial sums and the slopes are nonnegative rationals with
denominators dividing powers of the base. Clearing the denominator
with a sufficiently large shift gives two exponents separated by
that shift, encoding the slope as the larger exponent times a digit.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Nonnegative rationals whose denominator divides a power of `b`. -/
def scaled (b : ℕ) : Subsemiring ℝ where
  carrier := {x | ∃ d m : ℕ, (b : ℝ) ^ d * x = m}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨d,m,hm⟩ ⟨e,n,hn⟩
    refine ⟨d+e,m*b^e+n*b^d,?_⟩
    push_cast
    rw [← hm, ← hn, pow_add]
    ring
  mul_mem' := by
    rintro x y ⟨d,m,hm⟩ ⟨e,n,hn⟩
    refine ⟨d+e,m*n,?_⟩
    push_cast
    rw [← hm, ← hn, pow_add]
    ring

variable {b : ℕ}

theorem scaled_digit (hb : 1 < b) (n : ℕ) : (b : ℝ)⁻¹ ^ n ∈ scaled b := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  exact ⟨n, 1, by rw [inv_pow,mul_inv_cancel₀ (by positivity),Nat.cast_one]⟩

theorem scaled_slope (c : Finset ι → ℕ) {x : ι → ℝ} (hx : ∀ i, x i ∈ scaled b)
    (i : ι) : slope c i x ∈ scaled b := by
  apply (scaled b).sum_mem
  intro s _
  split
  · exact (scaled b).mul_mem ⟨0, c s, by simp⟩ ((scaled b).prod_mem fun j _ => hx j)
  · exact (scaled b).zero_mem

/-- Clear all denominators, with an arbitrarily large separation and
an arbitrarily large first exponent. -/
theorem encode (hb : 1 < b) {x : ℝ} (hx : x ∈ scaled b) (h1 : 1 ≤ x)
    (B : ℕ) : ∃ k N M : ℕ, B ≤ k ∧ k ≤ N ∧ M = N + k ∧ b^k ≤ M ∧ (M : ℝ) = b^k * x := by
  obtain ⟨d,m,hm⟩ := hx
  let k := B + d
  let M := b^B * m
  have hM : (M : ℝ) = (b : ℝ)^k * x := by
    simp only [M,k,Nat.cast_mul,Nat.cast_pow,pow_add,← hm,mul_assoc]
  have hpow : b^k ≤ M := by
    have hh : (b : ℝ)^k ≤ M := by rw [hM]; exact le_mul_of_one_le_right (by positivity) h1
    exact_mod_cast hh
  have h2 : 2*k ≤ M := (Nat.mul_le_mul_right k hb).trans ((Nat.mul_le_pow hb.ne' k).trans hpow)
  exact ⟨k,M-k,M,Nat.le_add_right _ _,by omega,by omega,hpow,hM⟩

end TruthMines.LacunarySeries.Realization
