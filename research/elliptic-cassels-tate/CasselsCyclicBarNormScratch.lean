import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Semiconj.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

set_option autoImplicit false

namespace CasselsCyclicBarNormScratch

theorem sum_shift_period {M : Type} [AddCommGroup M] (a : ℕ → M) (f : ℕ)
    (h : a f = a 0) :
    (∑ j ∈ Finset.range f, a (j+1)) = ∑ j ∈ Finset.range f, a j := by
  apply add_right_cancel (b := a 0)
  rw [← Finset.sum_range_succ', ← h, Finset.sum_range_succ]

/-- Summing a periodic list on an index-multiple repeats its original sum. -/
theorem sum_repeated {M : Type} [AddCommMonoid M] (a : ℕ → M) (f d : ℕ) :
    (∑ j ∈ Finset.range (f*d), a (j % f)) = d • ∑ j ∈ Finset.range f, a (j % f) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,succ_nsmul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_right f d),zero_add,Nat.mod_mod]

theorem pow_reduce_index {G : Type} [Group G] (g : G) {f : ℕ}
    (hf : g^f = 1) (j : ℕ) : g^(j % f) = g^j := by
  calc
    g^(j%f) = g^(j%f) * (g^f)^(j/f) := by rw [hf,one_pow,mul_one]
    _ = g^(j%f + f*(j/f)) := by rw [← pow_mul,← pow_add]
    _ = g^j := by rw [Nat.mod_add_div]

section Cyclic

variable {G M : Type} [Group G] [AddCommGroup M]
variable (ρ : G → M →+ M) (g : G) {f : ℕ} (hf : g^f = 1)

include hf in
theorem bar_cocycle_fixed (c : G → G → M)
    (hd : ∀ s t u : G, ρ s (c t u) - c (s*t) u + c s (t*u) - c s t = 0) :
    ρ g (∑ j ∈ Finset.range f, c (g^j) g) = ∑ j ∈ Finset.range f, c (g^j) g := by
  have h (j : ℕ) : ρ g (c (g^j) g) - c (g^(j+1)) g +
      c g (g^(j+1)) - c g (g^j) = 0 := by
    rw [pow_succ' g j]
    have hcomm : g * g^j = g^j * g := (Commute.refl g).pow_right j
    nth_rw 2 [hcomm]
    exact hd g (g^j) g
  have hsum : (∑ j ∈ Finset.range f,
      (ρ g (c (g^j) g) - c (g^(j+1)) g + c g (g^(j+1)) - c g (g^j))) = 0 :=
    Finset.sum_eq_zero (fun j _ => h j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hsum
  rw [sum_shift_period (fun j => c (g^j) g) f (by rw [hf,pow_zero]),
    sum_shift_period (fun j => c g (g^j)) f (by rw [hf,pow_zero])] at hsum
  rw [map_sum]
  exact sub_eq_zero.mp (by simpa only [add_sub_cancel_right] using hsum)

include hf in
theorem bar_coboundary_norm (a : G → M) :
    (∑ j ∈ Finset.range f, (ρ (g^j) (a g) - a (g^(j+1)) + a (g^j))) =
      ∑ j ∈ Finset.range f, ρ (g^j) (a g) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_shift_period (fun j => a (g^j)) f (by rw [hf,pow_zero]),sub_add_cancel]

end Cyclic

/-- The normalized valuation of the Frobenius bar expression is invariant
under inflation along a multiple-degree tower of unramified quotients
once the coefficient inclusion preserves the normalized valuation. -/
theorem cyclic_bar_valuation_inflation {G H : Type} [Group G] [Group H]
    (q : H →* G) (g : H) (f d : ℕ) (hf0 : f ≠ 0) (hd0 : d ≠ 0)
    (hg : (q g)^f = 1) (ordc : G → G → ℤ) :
    ((∑ j ∈ Finset.range (f*d), ordc (q (g^j)) (q g) : ℤ) : ℚ) / ((f*d : ℕ) : ℚ) =
      ((∑ j ∈ Finset.range f, ordc ((q g)^j) (q g) : ℤ) : ℚ) / (f : ℚ) := by
  simp only [map_pow]
  let a (j : ℕ) := ordc ((q g)^j) (q g)
  have h (j : ℕ) : a (j % f) = a j := by simp only [a,pow_reduce_index (q g) hg j]
  have he : (∑ j ∈ Finset.range (f*d), a j) = d • ∑ j ∈ Finset.range f, a j := by
    simpa only [h] using sum_repeated a f d
  change ((∑ j ∈ Finset.range (f*d), a j : ℤ) : ℚ) / _ =
    ((∑ j ∈ Finset.range f, a j : ℤ) : ℚ) / _
  rw [he,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  have hf : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hf0
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd0
  field_simp

#print axioms bar_cocycle_fixed
#print axioms bar_coboundary_norm
#print axioms cyclic_bar_valuation_inflation

end CasselsCyclicBarNormScratch
