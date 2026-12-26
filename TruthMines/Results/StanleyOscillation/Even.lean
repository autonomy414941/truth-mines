module

public import TruthMines.Results.StanleyOscillation.Origin

/-!
# The competing planes at even powers

At anchor exponents k+1 and 3k-1, all four coordinate axes in the
two blocks are standard. Far enough out on either plane, increasing
any coordinate outside it by one enters the ideal.
-/

@[expose] public section

namespace TruthMines.Results.StanleyOscillation

open Core.Combinatorics V

private def atSlice (k a a' b b' : ℕ) := vec (k+1) (3*k-1) a a' b b' 0 0 0

variable {k : ℕ}

private theorem force_first (hk : k%2 = 0) (hn : 0 < k) {a a' : ℕ} (h : a+a' = 2*k) :
    Forced (ordinary ideal k)ᶜ first (atSlice k a a' 0 0) := by
  constructor
  · rw [standard_iff]
    right
    simp [extra,side,sideA,sideB,atSlice,vec,A,B,C]
    omega
  intro i hi
  rw [Set.mem_compl_iff, not_not, power_iff]
  cases i <;> simp [first] at hi
  all_goals simp [Row,Quota,A,B,C,inc,atSlice,vec]; omega

private theorem force_second (hk : k%2 = 0) (hn : 0 < k) {b b' : ℕ} (h : b+b' = 2*k) :
    Forced (ordinary ideal k)ᶜ second (atSlice k 0 0 b b') := by
  constructor
  · rw [standard_iff]
    right
    simp [extra,side,sideA,sideB,atSlice,vec,A,B,C]
    omega
  intro i hi
  rw [Set.mem_compl_iff, not_not, power_iff]
  cases i <;> simp [second] at hi
  all_goals simp [Row,Quota,A,B,C,inc,atSlice,vec]; omega

theorem even_upper (hk : k%2 = 0) (hn : 0 < k) (P) (hp : Decomposes (ordinary ideal k)ᶜ P) :
    ∃ s ∈ P, s.free.card < 2 := by
  by_contra! h
  let o := atSlice k 0 0 0 0
  obtain ⟨s,hs,hs',es⟩ := reserve (o := o) (T := first) hp h (by decide)
    (force_first hk hn (Nat.add_zero _)) (force_first hk hn (Nat.zero_add _))
    (by intro i hi; cases i <;> first | rfl | exact False.elim (hi (by decide)))
    (by intro i; cases i <;> simp [o,atSlice,vec])
  obtain ⟨t,ht,ht',et⟩ := reserve (o := o) (T := second) hp h (by decide)
    (force_second hk hn (Nat.add_zero _)) (force_second hk hn (Nat.zero_add _))
    (by intro i hi; cases i <;> first | rfl | exact False.elim (hi (by decide)))
    (by intro i; cases i <;> simp [o,atSlice,vec])
  have he := (hp.2 o (hp.1 _ hs _ hs')).unique ⟨hs,hs'⟩ ⟨ht,ht'⟩
  subst t
  exact (by decide : first ≠ second) (es.symm.trans et)

end TruthMines.Results.StanleyOscillation
