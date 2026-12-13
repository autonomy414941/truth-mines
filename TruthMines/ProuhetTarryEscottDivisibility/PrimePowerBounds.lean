module

public import TruthMines.ProuhetTarryEscottDivisibility.SmallPrimes

/-!
# Uniform degree thresholds for the ideal Prouhet–Tarry–Escott constant

For k+1 entries, the quotient of the constant by k! is divisible by p^t
once k reaches the threshold below. In fact the two lists match, with
multiplicity, modulo p^t. This works over the integers and over ℤ_[p].
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscottDivisibility

open Finset Polynomial Core.IdealPte

/-- Sufficient degree for a further factor p^t after taking out the factorial.
The positive levels for p ≥ 5 cost exactly φ(p^t). -/
def threshold (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => if p = 2 then (if s = 0 then 2 else 5 * 2^(s-1))
           else if p = 3 then 3^(s+1)
           else p^s * (p-1)

variable {p t k : ℕ}

namespace Padic

open Core.MixedDifferences

private lemma balanced_mod_two {x y : Fin (k+1) → ℤ_[2]} {c : ℤ_[2]}
    (he : monicTuplePoly x - monicTuplePoly y = C c) (hk : 2 ≤ k) :
    ∀ r, residueCount x 2 1 r = residueCount y 2 1 r := by
  intro r
  have hb : ∀ j ≤ 0, ∀ r, residueCount x 2 j r = residueCount y 2 j r := by
    simp [residueCount]
  obtain ⟨A, B, z, hz, hsize, _, ha, hy, hout⟩ :=
    normalized_pair (PadicInt.toZModPow 2) reduction he hb r
  suffices A.mult 0 = B.mult 0 by simpa [ha, hy] using this
  refine A.equal_mult_two B hsize hz ?_ (fun _ => hout rfl (by omega))
  let N := 2 + (denominator (2^0) 2).factorization 2
  have hs : 1 ≤ N := by unfold N; omega
  have hr := (pow_dvd_pow (2 : ℤ_[2]) hs).trans (repr_spec N r)
  have hg := dvd_repr_gap (N := N) (T := 2) he (hb 0 le_rfl) (by omega) hk le_rfl _
    (prime_power_difference Nat.prime_two 0 2 _ (hit_periodic _ (reprAt N r)))
  rw [gap_hit, ← count_repr x r _ hr hs, ← count_repr y r _ hr hs] at hg
  simpa [ha, hy] using hg

variable [Fact p.Prime] {x y : Fin (k+1) → ℤ_[p]} {c : ℤ_[p]}

/-- Equality of the two multisets modulo p^t, for all primes and levels. -/
theorem balanced_threshold (he : monicTuplePoly x - monicTuplePoly y = C c)
    (ht : threshold p t ≤ k) : ∀ r, residueCount x p t r = residueCount y p t r := by
  cases t with
  | zero => simp [residueCount]
  | succ s =>
    by_cases h₂ : p = 2
    · subst p
      cases s with
      | zero => exact balanced_mod_two he (by simpa [threshold] using ht)
      | succ s => exact balanced_two he (by simpa [threshold] using ht)
    by_cases h₃ : p = 3
    · subst p
      exact balanced_three he (by simpa [threshold] using ht)
    have hp : 5 ≤ p := by
      have := (Fact.out : p.Prime).two_le
      have h₄ : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) Fact.out
      omega
    exact balanced_totient (m := 1) he (by simpa) (by simpa [threshold, h₂, h₃] using ht)

/-- Uniform lower bound over the p-adic integers. -/
theorem threshold_factorial (he : monicTuplePoly x - monicTuplePoly y = C c)
    (ht : threshold p t ≤ k) : (p : ℤ_[p])^t * k.factorial ∣ c :=
  factorial_mul_dvd he (balanced_threshold he ht)

end Padic

variable {a b : Fin (k+1) → ℤ}

/-- The two residue multisets modulo p^t coincide at the stated threshold. -/
theorem Moments.balanced_threshold (hm : Moments a b) (hp : p.Prime)
    (ht : threshold p t ≤ k) : Balanced a b (p^t) := by
  let : Fact p.Prime := ⟨hp⟩
  let σ := Int.castRingHom ℤ_[p]
  have he : monicTuplePoly (σ ∘ a) - monicTuplePoly (σ ∘ b) =
      C (σ ((-1 : ℤ)^(k+1) * constant a b)) := by
    simpa only [monicTuplePoly, Polynomial.map_sub, Polynomial.map_prod, map_X, map_C,
      Function.comp_apply] using congrArg (Polynomial.map σ) hm.product_identity
  have hc (u : Fin (k+1) → ℤ) (r : ℤ) :
      residueCount (σ ∘ u) p t (σ r) = residueCount u p t r := by
    unfold residueCount
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply, σ, Int.coe_castRingHom,
      ← Int.cast_sub, PadicInt.pow_p_dvd_int_iff]
  apply int_balanced_of_counts hp
  intro r
  rw [← hc a, ← hc b]
  exact Padic.balanced_threshold he ht _

/-- Uniform divisor of the difference of products for integer lists with
matching positive moments through k. -/
theorem Moments.threshold_factorial (hm : Moments a b) (hp : p.Prime)
    (ht : threshold p t ≤ k) : (p : ℤ)^t * k.factorial ∣ constant a b := by
  simpa using hm.factorial_mul_dvd (hm.balanced_threshold hp ht) (pow_pos hp.pos _)

end TruthMines.ProuhetTarryEscottDivisibility
