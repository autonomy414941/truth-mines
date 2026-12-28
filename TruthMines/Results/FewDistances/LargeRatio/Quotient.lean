module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic

@[expose] public section

namespace TruthMines.FewDistances.LargeRatio
namespace SWQuotient

/-- Below short-to-long ratio 1/2, distance at most r is a genuine
equivalence relation. Indeed a third length cannot be hidden in the
triangle inequality estimate. -/
def shortClassSetoid
    {I E : Type*} [MetricSpace E] (P : I → E) (r : ℝ) (rp : 0<r) (small : r<1/2)
    (two : ∀ i j,i≠j → dist (P i) (P j)=r ∨ dist (P i) (P j)=1) : Setoid I where
  r i j := dist (P i) (P j)≤r
  iseqv := by
    constructor
    · intro i
      rw [dist_self]
      exact rp.le
    · intro i j L
      rwa [dist_comm]
    · intro i j k L M
      by_cases e : i=k
      · subst k
        rw [dist_self]
        exact rp.le
      rcases two i k e with S|S
      · exact S.le
      · have H := dist_triangle (P i) (P j) (P k)
        linarith

theorem short_class_distance_split
    {I E : Type*} [MetricSpace E] (P : I → E) (r : ℝ) (rp : 0<r) (small : r<1/2)
    (two : ∀ i j,i≠j → dist (P i) (P j)=r ∨ dist (P i) (P j)=1) :
    let S := shortClassSetoid P r rp small two
    (∀ i j, (Quotient.mk S i : Quotient S)=Quotient.mk S j → i≠j → dist (P i) (P j)=r) ∧
    (∀ i j, (Quotient.mk S i : Quotient S)≠Quotient.mk S j → dist (P i) (P j)=1) := by
  dsimp
  constructor
  · intro i j eq ne
    have H := Quotient.exact eq
    change dist (P i) (P j)≤r at H
    rcases two i j ne with L|L
    · exact L
    · linarith
  · intro i j neq
    have ne : i≠j := fun e=>neq (congrArg _ e)
    rcases two i j ne with L|L
    · exfalso
      apply neq
      exact Quotient.sound L.le
    · exact L

end SWQuotient
end TruthMines.FewDistances.LargeRatio
