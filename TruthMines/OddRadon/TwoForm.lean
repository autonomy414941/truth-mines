module

public import TruthMines.OddRadon.OneForm

/-!
# Vanishing in exterior degree two

A transposition of coordinates that carry the same entry acts by a
reflection. Its edge is in the radical of any invariant two-form.
The quotient by all these edges has rank at most one.
-/

@[expose] public section

namespace TruthMines.OddRadon

noncomputable section

namespace Node

open Finset

variable {I P : Type*} [DecidableEq I] [AddCommGroup P]

structure TwoForm (s : Finset I) (P : Type*) [AddCommGroup P] where
  val : I → I → I → I → P
  chain : ∀ i j a b c, val i j a b + val i j b c = val i j a c
  alt : ∀ i j, val i j i j = 0
  skew : ∀ i j a b, val i j a b = -val a b i j
  perm : ∀ (σ : Equiv.Perm I), s.map σ.toEmbedding = s → ∀ i j a b,
    val (σ i) (σ j) (σ a) (σ b) = val i j a b

namespace TwoForm

variable {s : Finset I} (f : TwoForm s P)

omit [DecidableEq I] in
theorem same (i j a : I) : f.val i j a a = 0 := by
  apply add_left_cancel (a := f.val i j a a)
  rw [f.chain,add_zero]

omit [DecidableEq I] in
theorem flip (i j a b : I) : f.val i j a b = - f.val i j b a :=
  eq_neg_of_add_eq_zero_left ((f.chain i j a b a).trans (f.same i j a))

theorem reflection (i j a : I) : f.val i j a (Equiv.swap i j a) = 0 := by
  by_cases ha : a = i
  · rw [ha,Equiv.swap_apply_left,f.alt]
  by_cases hb : a = j
  · rw [hb,Equiv.swap_apply_right,f.flip,f.alt,neg_zero]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, f.same]

theorem fixed (i j a b : I) :
    f.val i j (Equiv.swap i j a) (Equiv.swap i j b) = f.val i j a b := by
  have h := f.chain i j a (Equiv.swap i j a) (Equiv.swap i j b)
  rw [f.reflection,zero_add,← f.chain i j a b _, f.reflection, add_zero] at h
  exact h

variable [IsAddTorsionFree P]

theorem in_radical {i j : I} (h : i ∈ s ↔ j ∈ s) (a b : I) :
    f.val i j a b = 0 := by
  have he := f.perm _ (stabilized h) i j a b
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, f.skew j i,
    f.flip _ _ j i, neg_neg, f.skew _ _ i j, f.fixed] at he
  exact neg_eq_self.mp he

theorem other {a b : I} (h : a ∈ s ↔ b ∈ s) (i j : I) :
    f.val i j a b = 0 := by rw [f.skew, f.in_radical h, neg_zero]

theorem parallel {i j a b : I} (ha : a ∈ s ↔ i ∈ s) (hb : b ∈ s ↔ j ∈ s) :
    f.val i j a b = 0 := by
  rw [← f.chain i j a i b, ← f.chain i j i j b, f.alt, f.other ha, f.other hb.symm,
    zero_add, zero_add]

theorem zero (i j a b : I) : f.val i j a b = 0 := by
  by_cases h : i ∈ s ↔ j ∈ s
  · exact f.in_radical h _ _
  by_cases h' : a ∈ s ↔ b ∈ s
  · exact f.other h' _ _
  by_cases ha : a ∈ s ↔ i ∈ s
  · exact f.parallel ha (by grind)
  rw [f.flip, f.parallel (by grind) (by grind), neg_zero]

end TwoForm

end Node

end

end TruthMines.OddRadon
