module

public import TruthMines.ProuhetTarryEscottDivisibility.PowerSums
public import TruthMines.Core.Algebra.MixedDifferences

/-!
# Mixed differences and divisibility

If the lists agree modulo q, the functional on test functions annihilates
q-periodic functions as well as the given monomials. It therefore annihilates
the kernel of the mixed difference with one step q and the other steps 1.
Surjectivity on integer-valued functions allows the same argument modulo any m.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscottDivisibility

open Finset Function

export TruthMines.Core.MixedDifferences (mixed mixed_eq mixed_monomial)

variable {n q k : ℕ} {a b : Fin n → ℤ}

/-- Agreement on every test function of period q. -/
def Balanced (a b : Fin n → ℤ) (q : ℕ) : Prop :=
  ∀ f : ℤ → ℤ, Periodic f (q : ℤ) → gap a b f = 0

private lemma period_one {f : ℤ → ℤ} (h : Periodic f 1) (x : ℤ) : f x = f 0 := by
  simpa using h.int_mul x 0

lemma balanced_one (a b : Fin n → ℤ) : Balanced a b 1 := by
  intro f hf
  have he : f = fun _ => f 0 := funext (period_one (by simpa using hf))
  rw [he]
  simp [gap]

/-- View the test-function gap as a linear functional. -/
def gapLinear (a b : Fin n → ℤ) : (ℤ → ℤ) →ₗ[ℤ] ℤ where
  toFun := gap a b
  map_add' f g := by
    simp only [gap, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' c f := by
    simp [gap, mul_sum, mul_sub]

/-- Transfer a pointwise divisibility through the moment and residue constraints. -/
theorem Moments.dvd_gap (hm : Moments a b) (hb : Balanced a b q)
    (hq : 0 < q) (hk : k < n) (f : ℤ → ℤ) (m : ℤ)
    (hf : ∀ x, m ∣ mixed q k f x) : m ∣ gap a b f := by
  exact Core.MixedDifferences.dvd_of_mixed (gapLinear a b) hb
    (fun j _ hj => hm.vanish (hj.trans_lt hk)) hq f m hf

/-- A full period of matched residue counts contributes a factor q in addition
to the factorial divisor. -/
theorem Moments.factorial_mul_dvd {a b : Fin (k+1) → ℤ} (hm : Moments a b)
    (hb : Balanced a b q) (hq : 0 < q) :
    (q : ℤ) * k.factorial ∣ constant a b := by
  have h := hm.dvd_gap hb hq (Nat.lt_succ_self k) (fun t => t ^ (k+1))
    ((q : ℤ) * (k+1).factorial) (fun x => dvd_of_eq (mixed_monomial q k x).symm)
  rw [hm.next_gap (Nat.succ_pos k), Nat.factorial_succ, Nat.cast_mul] at h
  have hi : (↑(k+1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  apply (mul_dvd_mul_iff_left hi).mp
  have hm' := dvd_mul_of_dvd_right h ((-1 : ℤ) ^ (k+1+1))
  rw [← mul_assoc ((-1 : ℤ) ^ (k+1+1)), ← mul_assoc ((-1 : ℤ) ^ (k+1+1)),
    ← pow_add, Even.neg_one_pow ⟨k+1+1, rfl⟩, one_mul] at hm'
  rwa [mul_left_comm] at hm'

end TruthMines.ProuhetTarryEscottDivisibility
