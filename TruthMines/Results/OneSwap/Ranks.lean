module

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.FinsetOps

/-!
# Rank inequalities for three marked estimates

Select three occurrences of pairwise distinct values, in the slot or in
the four private states. A selected private state that has already
returned needs no further tracking. Track the ranks of the remaining
selected ("marked") states and of all unmarked states. There are always
two unmarked ranks, including the slot if it is unmarked.

The cases below distinguish how many marks still need to return and
whether there is a mark in the slot. The inequalities exclude the
possibility that all three marks have returned.
-/

@[expose] public section

namespace TruthMines.Results.OneSwap

abbrev Ranks := Multiset ℕ

namespace Ranks

/-- At least two of the three ranks are at most b. -/
def Median (x y z b : ℕ) : Prop :=
  (x ≤ b ∨ y ≤ b) ∧ (x ≤ b ∨ z ≤ b) ∧ (y ≤ b ∨ z ≤ b)

/-- With three private marks, the median is at most both r and s+1,
and the maximum is at most the larger of those two bounds. -/
def Three (s r x y z : ℕ) : Prop :=
  Median x y z (min r (s+1)) ∧ x ≤ max r (s+1) ∧ y ≤ max r (s+1) ∧ z ≤ max r (s+1)

/-- The slot is marked. Only the lower unmarked rank r can take the mark. -/
def Third (s r t x y : ℕ) : Prop :=
  r ≤ s ∧ s < t ∧ x ≤ t ∧ y ≤ t ∧ (x ≤ r+1 ∨ y ≤ r+1) ∧
    (s = r ∨ (x ≤ r ∧ y ≤ r))

def Two (s r x y : ℕ) : Prop :=
  (min x y < r ∧ (min x y ≤ s ∨ x = y)) ∨ (x = y ∧ x = r ∧ x < s)

def Second (s r t x : ℕ) : Prop :=
  r ≤ s ∧ s < t ∧ (x < r ∨ (s = r ∧ x ≤ r+1 ∧ r+1 < t))

/-- The arguments are the slot's mark and rank, the private marked ranks
still running, and the private unmarked ranks. In the blocked case the
slot cannot return its mark to either unmarked process. -/
inductive Good : Bool → ℕ → Ranks → Ranks → Prop
  | three {s r x y z} (h : Three s r x y z) :
      Good false s (x ::ₘ y ::ₘ {z}) {r}
  | third {s r t x y} (h : Third s r t x y) :
      Good true s (x ::ₘ {y}) (r ::ₘ {t})
  | two {s r x y} (h : Two s r x y) :
      Good false s (x ::ₘ {y}) {r}
  | second {s r t x} (h : Second s r t x) :
      Good true s {x} (r ::ₘ {t})
  | one {s r x} (h : x ≤ s ∧ x < r) :
      Good false s {x} {r}
  | blocked {s r t a} (h : s < r ∧ s < t) :
      Good true s a (r ::ₘ {t})

variable {s r t u x y z : ℕ} {a b : Ranks}

theorem Good.nonempty (h : Good false s a b) : a ≠ 0 := by
  cases h <;> simp

theorem single (h : u ::ₘ a = {x}) : u = x ∧ a = 0 := by
  have e : u = x := by simpa [h] using (Multiset.mem_cons_self u a)
  subst u
  exact ⟨rfl, (Multiset.cons_inj_right x).mp h⟩

theorem pair (h : u ::ₘ a = x ::ₘ {y}) :
    (u = x ∧ a = {y}) ∨ (u = y ∧ a = {x}) := by
  rcases Multiset.cons_eq_cons.mp h with e|⟨_,b,ha,hb⟩
  · exact .inl e
  obtain ⟨rfl,rfl⟩ := single hb.symm
  exact .inr ⟨rfl,ha⟩

theorem triple (h : u ::ₘ a = x ::ₘ y ::ₘ {z}) :
    (u = x ∧ a = y ::ₘ {z}) ∨ (u = y ∧ a = x ::ₘ {z}) ∨ (u = z ∧ a = x ::ₘ {y}) := by
  rcases Multiset.cons_eq_cons.mp h with e|⟨_,b,ha,hb⟩
  · exact .inl e
  rcases pair hb.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,ha⟩)
  exact .inr (.inr ⟨rfl,ha⟩)

theorem Three.second (h : Three s r x y z) : Three s r y x z := by
  unfold Three Median at *
  tauto

theorem Three.last (h : Three s r x y z) : Three s r z x y := by
  unfold Three Median at *
  tauto

theorem Third.flip (h : Third s r t x y) : Third s r t y x := by
  unfold Third at *
  tauto

theorem Two.flip (h : Two s r x y) : Two s r y x := by
  unfold Two at *
  omega

end Ranks
end TruthMines.Results.OneSwap
