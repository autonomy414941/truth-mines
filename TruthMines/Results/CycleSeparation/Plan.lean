module

public import TruthMines.Results.CycleSeparation.Hub

/-!
# Assigning the exchanges

The center triples form a transversal. A projection of the high
alphabet still distinguishes them and is unchanged by all shifts.
This keeps exchanges for distinct centers apart. For a fixed center,
use a different nonzero shift for every pair of a strip and a block.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

structure Plan (G I : Type) [AddCommGroup G] where
  char : ∀ a : G, a + a = 0
  base : G → Word G
  total : ∀ b, tot (base b) = 0
  unique : ∀ i, Function.Injective fun b => base b i
  step : Job I → G
  nz : ∀ j, step j ≠ 0
  inj : Function.Injective step
  mark : G → G
  unchanged : ∀ x j, mark (x + step j) = mark x
  recover : ∀ b c, (∀ i, mark (base b i) = mark (base c i)) → b = c

namespace Plan

variable {G I : Type} [AddCommGroup G] (a : Plan G I) (d : Design)

def middle (b : G) (j : Job I) := (d.strip j.1).mid (a.base b) (a.step j)
def finalBlock (b : G) (j : Job I) := (d.strip j.1).last (a.base b) (a.step j)

theorem mtot (b : G) (j : Job I) : tot (a.middle d b j) = a.step j :=
  Strip.mid_sum _ _ _ (a.total b)

theorem ftot (b : G) (j : Job I) : tot (a.finalBlock d b j) = 0 :=
  Strip.last_sum _ _ _ (a.total b) (a.char _)

private theorem mark_shift (p : Word G) (k i : D) (j : Job I) :
    a.mark (shift p k (a.step j) i) = a.mark (p i) := by
  by_cases h : i = k <;> simp [shift,h,a.unchanged]

private theorem mark_mid (b : G) (j : Job I) (i : D) :
    a.mark (a.middle d b j i) = a.mark (a.base b i) := a.mark_shift _ _ _ _

private theorem mark_end (b : G) (j : Job I) (i : D) :
    a.mark (a.finalBlock d b j i) = a.mark (a.base b i) :=
  (a.mark_shift _ _ _ _).trans (a.mark_mid d b j i)

theorem mid_eq {b c : G} {j k : Job I} (e : a.middle d b j = a.middle d c k) :
    b = c ∧ j = k := by
  refine ⟨a.recover b c ?_, a.inj (by rw [← a.mtot d b j, e, a.mtot])⟩
  intro i
  rw [← a.mark_mid d b j, e, a.mark_mid]

private theorem first (b : G) (j : Job I) :
    a.finalBlock d b j ((d.strip j.1).order 0) =
      a.base b ((d.strip j.1).order 0) + a.step j := by
  simp [finalBlock,Strip.last,Strip.mid,shift]

private theorem end_cases (b : G) (j : Job I) (i : D) :
    a.finalBlock d b j i = a.base b i ∨ a.finalBlock d b j i = a.base b i + a.step j := by
  obtain ⟨i,rfl⟩ := (d.strip j.1).order.surjective i
  fin_cases i <;> simp [finalBlock,Strip.last,Strip.mid,shift]

theorem end_eq {b c : G} {j k : Job I} (e : a.finalBlock d b j = a.finalBlock d c k) :
    b = c ∧ j = k := by
  have bc : b = c := by
    apply a.recover
    intro i
    rw [← a.mark_end d b j, e, a.mark_end]
  subst c
  have h := a.first d b j
  rw [e] at h
  rcases a.end_cases d b k ((d.strip j.1).order 0) with p|p
  · rw [p] at h
    exact (a.nz j (by simpa using h.symm)).elim
  · exact ⟨rfl,a.inj (add_left_cancel (h.symm.trans p))⟩

theorem end_ne (b c : G) (j : Job I) : a.finalBlock d b j ≠ a.base c := by
  intro e
  have bc : b = c := by
    apply a.recover
    intro i
    rw [← a.mark_end d b j,e]
  subst c
  have h := a.first d b j
  rw [e] at h
  exact a.nz j (by simpa using h.symm)

end Plan

end TruthMines.Results.CycleSeparation
