module

public import TruthMines.Results.MetricVoting.Four.Frames
import Mathlib.Tactic.FinCases

/-!
# Four-name relabelings

Every assignment of singleton or three-level rows is a map f on the names.
The diagonal f(i)=i codes a singleton. Simultaneous relabeling amounts to
conjugation. There are 18 types with at least one off-diagonal entry.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four.Packed

def orders : List Rank :=
  [
    ![0,1,2,3], ![0,1,3,2], ![0,2,1,3], ![0,2,3,1], ![0,3,1,2], ![0,3,2,1], ![1,0,2,3],
    ![1,0,3,2], ![1,2,0,3], ![1,2,3,0], ![1,3,0,2], ![1,3,2,0], ![2,0,1,3], ![2,0,3,1],
    ![2,1,0,3], ![2,1,3,0], ![2,3,0,1], ![2,3,1,0], ![3,0,1,2], ![3,0,2,1], ![3,1,0,2],
    ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]]

def shapes : List (C → C) :=
  [
    ![0,0,0,0], ![0,0,0,1], ![0,0,0,3], ![0,0,1,1], ![0,0,1,2], ![0,0,1,3], ![0,0,2,2],
    ![0,0,2,3], ![0,0,3,2], ![0,1,3,2], ![0,2,1,1], ![0,2,3,1], ![1,0,0,0], ![1,0,0,1],
    ![1,0,0,2], ![1,0,3,2], ![1,2,0,0], ![1,2,3,0]]

private def permutations : List (C → C) :=
  [
    ![0,1,2,3], ![0,1,3,2], ![0,2,1,3], ![0,2,3,1], ![0,3,1,2], ![0,3,2,1], ![1,0,2,3],
    ![1,0,3,2], ![1,2,0,3], ![1,2,3,0], ![1,3,0,2], ![1,3,2,0], ![2,0,1,3], ![2,0,3,1],
    ![2,1,0,3], ![2,1,3,0], ![2,3,0,1], ![2,3,1,0], ![3,0,1,2], ![3,0,2,1], ![3,1,0,2],
    ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]]

private theorem cover : ∀ a b c d : C, Function.Injective (![a,b,c,d] : C → C) →
    (![a.val,b.val,c.val,d.val] : Rank) ∈ orders := by
  simp only [Function.Injective]
  decide +kernel

theorem mem_orders {r : Rank} (hr : Ordered r) : r ∈ orders := by
  let v (i : C) : C := ⟨r i,hr.2 i⟩
  have he : (![v 0,v 1,v 2,v 3] : C → C) = v := by
    funext j
    fin_cases j <;> rfl
  have ht : (![(v 0).val,(v 1).val,(v 2).val,(v 3).val] : Rank) = r := by
    funext j
    fin_cases j <;> rfl
  rw [← ht]
  apply cover
  rw [he]
  exact fun _ _ h => hr.1 (congrArg Fin.val h)

private theorem permutations_inj : ∀ e ∈ permutations, Function.Injective e := by
  simp only [Function.Injective]
  decide +kernel

/-- A relabeling index for each map in lexicographic order, to avoid a search
inside the kernel. The reordering itself is checked in every case below. -/
private def index : C → C → C → C → ℕ :=
  ![
    ![![![0, 0, 2, 0], ![1, 0, 0, 0], ![1, 1, 0, 0], ![4, 1, 0, 1]],
      ![![3, 2, 3, 2], ![4, 9, 9, 8], ![4, 10, 16, 0], ![5, 11, 0, 22]],
      ![![3, 2, 2, 2], ![4, 0, 2, 4], ![5, 15, 15, 14], ![5, 0, 3, 23]],
      ![![5, 2, 3, 3], ![4, 1, 1, 21], ![4, 2, 17, 20], ![4, 4, 5, 21]]],
    ![![![0, 0, 0, 18], ![1, 6, 6, 20], ![12, 14, 16, 16], ![1, 7, 0, 22]],
      ![![6, 7, 6, 6], ![6, 6, 8, 6], ![7, 7, 6, 6], ![7, 10, 6, 7]],
      ![![0, 8, 12, 18], ![8, 8, 8, 21], ![14, 14, 15, 14], ![0, 9, 17, 23]],
      ![![1, 10, 1, 20], ![10, 10, 11, 20], ![12, 15, 17, 20], ![18, 10, 23, 21]]],
    ![![![2, 2, 2, 19], ![2, 6, 14, 19], ![12, 12, 13, 12], ![3, 3, 16, 22]],
      ![![6, 10, 8, 10], ![8, 9, 8, 8], ![13, 11, 13, 12], ![6, 11, 9, 22]],
      ![![3, 12, 12, 22], ![14, 9, 14, 23], ![12, 14, 12, 12], ![16, 17, 16, 22]],
      ![![3, 2, 13, 20], ![2, 11, 15, 21], ![13, 12, 16, 13], ![19, 21, 16, 23]]],
    ![![![4, 4, 5, 18], ![4, 7, 5, 18], ![13, 13, 16, 18], ![4, 20, 22, 19]],
      ![![7, 10, 7, 19], ![8, 11, 9, 9], ![8, 10, 16, 18], ![10, 10, 11, 19]],
      ![![5, 4, 13, 19], ![4, 9, 15, 18], ![14, 15, 17, 15], ![19, 21, 17, 22]],
      ![![5, 20, 22, 18], ![18, 11, 23, 20], ![16, 17, 16, 18], ![18, 20, 22, 18]]]]

private theorem orbits : ∀ a b c d : C, let f : C → C := ![a,b,c,d]
    let e := permutations.getD (index a b c d) id
    (∃ i, f i ≠ i) → e ∈ permutations ∧ ∃ g ∈ shapes, ∀ i, f (e i) = e (g i) := by
  decide +kernel

theorem classify (f : C → C) (hf : ∃ i, f i ≠ i) :
    ∃ (e : Equiv.Perm C) (g : C → C), g ∈ shapes ∧ ∀ i, f (e i) = e (g i) := by
  have he : (![f 0,f 1,f 2,f 3] : C → C) = f := by funext i; fin_cases i <;> rfl
  have hor := orbits (f 0) (f 1) (f 2) (f 3)
  dsimp only at hor
  rw [he] at hor
  obtain ⟨he,g,hg,hh⟩ := hor hf
  have hi := permutations_inj _ he
  exact ⟨Equiv.ofBijective _ ⟨hi,Finite.surjective_of_injective hi⟩,g,hg,hh⟩

end TruthMines.MetricVoting.Four.Packed
