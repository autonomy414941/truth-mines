/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Tails

/-!
# Getting room to interchange two staircase exponents

Along a chosen axis at most the two other tail counts can come from
non-axial tensor letters. The omitted count where all three indices
are first gives the starting position of a ray.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open Finset

@[expose] public def axis (i a : B) : Cell := fun j => if j = i then a else 0

public lemma axis_self (i a : B) : axis i a i = a := by simp [axis]

public lemma axis_zero (i : B) : axis i 0 = 0 := by ext; simp [axis]

public lemma axis_injective (i : B) : Function.Injective (axis i) := by
  intro a b h
  simpa only [axis_self] using congrFun h i

namespace Table

variable (t : Table)

private lemma cover (s : Finset B) (d : Cell) (f : Cell → ℕ)
    (hf : ∀ c, f c ≤ t.tri c)
    (hs : ∀ c, f c ≠ 0 → (∀ j ∈ s, c j = 0) → c = d) :
    ∑ c, f c ≤ t.tri d + ∑ i ∈ s, t.off i := by
  simp_rw [off_sum]
  conv_rhs =>
    rhs
    rw [sum_comm]
  conv_rhs =>
    lhs
    rw [← Fintype.sum_ite_eq' d t.tri]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c _
  by_cases hc : f c = 0
  · rw [hc]
    exact Nat.zero_le _
  by_cases he : c = d
  · rw [ite_eq_left he]
    exact (hf c).trans (Nat.le_add_right _ _)
  have hn := mt (hs c hc) he
  push Not at hn
  obtain ⟨i,hi,hne⟩ := hn
  apply (hf c).trans
  apply Nat.le_add_left_of_le
  simpa only [ite_eq_right hne] using single_le_sum
    (f := fun j => if c j = 0 then 0 else t.tri c) (fun _ _ => Nat.zero_le _) hi

public lemma outside_origin : t.n ≤ t.tri 0 + ∑ i, t.off i := by
  apply t.cover univ 0 t.tri (fun _ => le_rfl)
  exact fun c _ h => funext fun j => h j (mem_univ _)

public lemma outside_axis (i a : B) :
    t.margin i a ≤ t.tri (axis i a) + ∑ j ∈ univ.erase i, t.off j := by
  unfold margin
  apply t.cover
  · intro c
    split <;> omega
  intro c hc h
  funext j
  by_cases hj : j = i
  · subst j
    rw [axis_self]
    split at hc
    · assumption
    · contradiction
  · simp [axis,hj,h j (mem_erase.mpr ⟨hj,mem_univ _⟩)]

end Table

namespace Raw

variable (r : Raw)

public lemma outside_le (h : r.lower) : r.1.n ≤ r.1.tri 0 + r.total := by
  exact r.1.outside_origin.trans (Nat.add_le_add_left (sum_le_sum fun i _ => r.off_le h i) _)

public lemma room_bound (h : r.lower) (i a : B) :
    r.1.count i a ≤ r.1.tri (axis i a) + r.room i := by
  have ha := (r.1.outside_axis i a).trans
    (Nat.add_le_add_left (sum_le_sum fun j _ => r.off_le h j) _)
  have hs := r.1.single_le i a
  have hw := r.1.wedge_le i a
  unfold Table.count room other
  omega

public lemma free_shift (h : r.ordered) (i : B) (hi : r.room i < r.u i)
    (a : B) (ha : a ≤ 1) :
    2 ≤ r.1.tri (axis i a) + descentExponents (r.2 i a) := by
  have hh : r.wt i 1 ≤ r.wt i a := (h i).antitone ha
  have hb := r.room_bound (r.lower_of_ordered h) i a
  unfold u at hi
  unfold wt at hh hi
  omega

end Raw

end TruthMines.Results.TripleProductBasic
