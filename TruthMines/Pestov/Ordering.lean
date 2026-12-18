module

public import TruthMines.Pestov.Tree

/-! # Independent orderings of the children

A bit x(n,k) labels the left child (n,2k) of (n+1,k). The right
child receives the other bit. The group acts on the right by
pulling the labels back. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Pestov

abbrev Orders := Vertex → Bool

def label (x : Orders) (n k : ℕ) : Bool :=
  if k % 2 = 0 then x (n,k/2) else !x (n,k/2)

def child (x : Orders) (n j : ℕ) (b : Bool) : ℕ :=
  if b = x (n,j) then 2*j else 2*j+1

@[simp] theorem label_left (x : Orders) (n j : ℕ) : label x n (2*j) = x (n,j) := by
  simp [label]

@[simp] theorem label_right (x : Orders) (n j : ℕ) : label x n (2*j+1) = !x (n,j) := by
  rw [label, ite_eq_right (by omega), show (2*j+1)/2 = j by omega]

@[simp] theorem child_parent (x : Orders) (n j : ℕ) (b : Bool) :
    child x n j b / 2 = j := by unfold child; split <;> omega

@[simp] theorem label_child (x : Orders) (n j : ℕ) (b : Bool) :
    label x n (child x n j b) = b := by
  rw [child]
  split
  · simp [*]
  · rw [label_right]
    cases he : x (n,j) <;> cases b <;> simp_all

@[simp] theorem child_label (x : Orders) (n k : ℕ) :
    child x n (k/2) (label x n k) = k := by
  rw [child, label]
  split
  · simp only [↓reduceIte]
    omega
  · rw [ite_eq_right (by simp)]
    omega

theorem label_unique {x : Orders} {n i j : ℕ} (h : i / 2 = j / 2)
    (he : label x n i = label x n j) : i = j := by
  simpa only [child_label] using congrArg₂ (child x n) h he

theorem siblings (g : Tree) (n j : ℕ) (x : Orders) :
    label x n (coord g (n,2*j+1)) = !label x n (coord g (n,2*j)) := by
  have hh : label x n (coord g (n,2*j+1)) ≠ label x n (coord g (n,2*j)) := by
    intro he
    have hc := label_unique (i := coord g (n,2*j+1)) (j := coord g (n,2*j))
      (by rw [parent, parent, show (2*j+1)/2 = (2*j)/2 by omega]) he
    exact (by omega : 2*j+1 ≠ 2*j) (coord_inj g n hc)
  revert hh
  cases label x n (coord g (n,2*j+1)) <;> cases label x n (coord g (n,2*j)) <;> decide

def pull (x : Orders) (g : Tree) : Orders :=
  fun v => label x v.1 (coord g (v.1,2*v.2))

theorem label_pull (x : Orders) (g : Tree) (n k : ℕ) :
    label (pull x g) n k = label x n (coord g (n,k)) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2*j ∨ k = 2*j+1 := ⟨k/2, by omega⟩
  · exact label_left _ _ _
  · rw [label_right, siblings]
    rfl

theorem pull_one (x : Orders) : pull x 1 = x := by
  funext v
  exact label_left _ _ _

theorem pull_mul (x : Orders) (g h : Tree) : pull x (g*h) = pull (pull x g) h := by
  funext v
  exact (label_pull x g v.1 (coord h (v.1,2*v.2))).symm


theorem label_continuous (n k : ℕ) : Continuous fun x => label x n k := by
  unfold label
  by_cases h : k % 2 = 0
  · simpa only [h, ↓reduceIte] using continuous_apply (A := fun _ : Vertex => Bool) (n,k/2)
  · simp only [h, ↓reduceIte]
    exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply _)

theorem pull_continuous : Continuous fun p : Orders × Tree => pull p.1 p.2 := by
  apply continuous_pi
  rintro ⟨n,k⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc : Continuous fun q : Orders × Tree => coord q.2 (n,2*k) :=
    (continuous_coord _).comp continuous_snd
  apply ((label_continuous n (coord p.2 (n,2*k))).comp
    (continuous_fst (Y := Tree))).continuousAt.congr_of_eventuallyEq
  filter_upwards [locally_eq hc p] with q hq
  change label q.1 n (coord q.2 (n,2*k)) = label q.1 n (coord p.2 (n,2*k))
  rw [hq]

end TruthMines.Pestov
