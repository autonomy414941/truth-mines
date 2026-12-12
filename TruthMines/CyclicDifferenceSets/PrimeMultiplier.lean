import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Prime-order multiplier

For a difference set of prime order `n = k - l`, with `l < n`, the classical multiplier
argument is particularly short. Compute the mixed difference counts in the group
algebra of characteristic `n`, then use their average to detect a translate.
-/

namespace TruthMines.CyclicDifferenceSets

open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {D : Finset G} {k l n : ℕ}

/-- The number of ordered pairs `(x,y)` of elements of `D` with `f x - y = t`.
For each first entry there is just one possible second entry, `f x - t`. -/
def mixed (D : Finset G) (f : G → G) (t : G) : ℕ :=
  (D.filter fun x => f x - t ∈ D).card

/-- A `k`-set with every nonzero difference occurring exactly `l` times. -/
structure IsDifferenceSet (D : Finset G) (k l : ℕ) : Prop where
  card : D.card = k
  diff : ∀ t : G, t ≠ 0 → mixed D id t = l

theorem IsDifferenceSet.count (hd : IsDifferenceSet D k l) (t : G) :
    mixed D id t = if t = 0 then k else l := by
  by_cases ht : t = 0
  · simp [ht, mixed, hd.card]
  · simp [ht, hd.diff t ht]

private lemma total [Fintype G] (D : Finset G) (f : G → G) :
    ∑ t, mixed D f t = D.card ^ 2 := by
  simp only [mixed, card_filter]
  rw [sum_comm]
  have h (x : G) : (∑ t : G, if f x - t ∈ D then 1 else 0 : ℕ) = D.card := by
    refine ((Equiv.subLeft (f x)).sum_comp (fun y => if y ∈ D then 1 else 0)).trans ?_
    simp
  simp only [h, sum_const, smul_eq_mul, sq]

open AddMonoidAlgebra

private lemma coefficient (n : ℕ) (D : Finset G) (f : G → G) (t : G) :
    ((∑ x ∈ D, single (f x) (1 : ZMod n)) *
      ∑ y ∈ D, single (-y) (1 : ZMod n)).coeff t = (mixed D f t : ZMod n) := by
  have swap (x y : G) : (f x + -y = t) ↔ f x - t = y := by
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm t]
  simp only [mixed, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    sum_mul, mul_sum, single_mul_single, one_mul, coeff_sum, Finsupp.finsetSum_apply,
    coeff_single, Finsupp.single_apply, swap]
  rw [sum_comm]
  simp only [sum_ite_eq]

private lemma mixed_mod [Fact n.Prime] (hd : IsDifferenceSet D k l)
    (hk : k = n + l) (t : G) :
    (mixed D (fun x => n • x) t : ZMod n) = (l : ZMod n) := by
  let : CharP (AddMonoidAlgebra (ZMod n) G) n :=
    ⟨fun m => by simp [AddMonoidAlgebra.natCast_def, CharP.cast_eq_zero_iff (ZMod n) n]⟩
  let A := ∑ x ∈ D, single x (1 : ZMod n)
  let B := ∑ y ∈ D, single (-y) (1 : ZMod n)
  have hc (j : ℕ) (u : G) : (A ^ (j+1) * B).coeff u = (l : ZMod n) ^ (j+1) := by
    induction j generalizing u with
    | zero =>
      rw [pow_one, pow_one]
      change ((∑ x ∈ D, single (id x) (1 : ZMod n)) * B).coeff u = _
      unfold B
      rw [coefficient, hd.count]
      split <;> simp [hk]
    | succ j ih =>
      rw [pow_succ' A, mul_assoc]
      have step (X : AddMonoidAlgebra (ZMod n) G) :
          (A * X).coeff u = ∑ x ∈ D, X.coeff (-x + u) := by
        simp [A, sum_mul, coeff_sum, Finsupp.finsetSum_apply]
      simp only [step, ih, sum_const, nsmul_eq_mul, hd.card, hk, Nat.cast_add, ZMod.natCast_self,
        zero_add]
      rw [pow_succ' _ (j+1)]
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.Prime.pos Fact.out)
  have he := hc (n-1) t
  rw [hn, ZMod.pow_card] at he
  unfold A B at he
  rw [sum_pow_char n] at he
  simpa only [single_pow, one_pow, coefficient] using he

/-- The first multiplier argument for prime order, in any finite abelian group. -/
theorem IsDifferenceSet.prime_multiplier [Fintype G] (hd : IsDifferenceSet D k l)
    [Fact n.Prime] (hk : k = n + l) (hl : l < n) :
    ∃ t : G, ∀ x ∈ D, n • x - t ∈ D := by
  have h : ∃ t : G, l < mixed D (fun x => n • x) t := by
    by_contra! h
    have le : ∑ t, mixed D (fun x => n • x) t < ∑ t, mixed D id t := by
      apply sum_lt_sum
      · intro t _
        rw [hd.count]
        split <;> specialize h t <;> omega
      · refine ⟨0, mem_univ _, ?_⟩
        simp only [hd.count, ↓reduceIte]
        specialize h 0
        omega
    rw [total, total] at le
    exact (lt_irrefl _ le)
  obtain ⟨t, ht⟩ := h
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mp (mixed_mod hd hk t)
  change mixed D (fun x => n • x) t % n = l % n at hc
  rw [Nat.mod_eq_of_lt hl] at hc
  have hn : n ≤ mixed D (fun x => n • x) t := by
    by_contra! hh
    rw [Nat.mod_eq_of_lt hh] at hc
    omega
  have hm := Nat.mod_add_div (mixed D (fun x => n • x) t) n
  have hpos := Nat.div_pos hn (Nat.Prime.pos (Fact.out : n.Prime))
  have hb := Nat.le_mul_of_pos_right n hpos
  refine ⟨t, card_filter_eq_iff.mp (le_antisymm (card_filter_le _ _) ?_)⟩
  change D.card ≤ mixed D (fun x => n • x) t
  rw [hd.card]
  omega

end TruthMines.CyclicDifferenceSets
