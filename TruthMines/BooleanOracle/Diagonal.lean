-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Stage
public import Mathlib.Data.Nat.Pairing

/-!
# A single oracle for countably many outer machines

The final table is obtained by reading each address at the stage whose index
is its height. Every stage commits a longer prefix. All later answers,
including nested queries used at earlier stages, are then forced. Repeating
each observer infinitely often gives failures on arbitrarily long inputs.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle
open Filter Switch
noncomputable section

variable {P : Library} {A B : Table} {i j n : ℕ}

def Valid (P : Library) (A : Table) : Prop := ∀ t, Prefix P t A

lemma Missing.unique {i j : Row n} (hi : Missing A n i) (hj : Missing A n j) : i = j := by
  by_contra h
  exact (hi i).mp ((hj i).mpr h) rfl

open Classical in
/-- The first bit of the unique missing row, with value false at zero. -/
def target (A : Table) (n : ℕ) : Bool :=
  decide (1 ≤ n ∧ ∃ i : Row n, Missing A n i ∧ i.1 = true)

lemma target_eq {i : Row n} (hi : Missing A n i) (hn : 1 ≤ n) :
    target A n = i.1 := by
  apply Bool.eq_iff_iff.mpr
  classical
  rw [target,decide_eq_true_eq]
  constructor
  · rintro ⟨_,j,hj,he⟩
    rw [hi.unique hj,he]
  · exact fun h ↦ ⟨hn,i,hi,h⟩

lemma target_agree {m : ℕ} (h : Agree m A B) (hn : 2*n+1 ≤ m) :
    target A n = target B n := by
  classical
  have he (i : Row n) : Missing A n i ↔ Missing B n i :=
    ⟨h.missing hn,h.symm.missing hn⟩
  simp only [target,he]

def error (P : Library) (M : Observer) (A : Table) (n : ℕ) : ℝ :=
  |M.read n (P.see A) - yes (target A n)|

lemma error_agree (P : Library) (M : Observer) {m : ℕ} (h : Agree m A B)
    (hn : M.clock n ≤ m) : error P M A n = error P M B n := by
  unfold error
  rw [target_agree h ((M.covers n).trans hn),
    M.bounded n _ _ (P.see_eq (h.down hn))]

structure Node (P : Library) where
  bound : ℕ
  value : Table
  legal : Prefix P bound value

def bottom (P : Library) : Node P := ⟨0,fun _ ↦ false,.zero _ _⟩

/-- One extension fixes a new error while retaining the entire old prefix. -/
structure Follows (M : Observer) (δ : ℝ) (X Y : Node P) : Prop where
  rise : X.bound < Y.bound
  keeps : Agree X.bound X.value Y.value
  fails : ∃ n, X.bound < n ∧ M.clock n ≤ Y.bound ∧ δ < error P M Y.value n

lemma next_exists (M : Observer) (X : Node P) :
    ∃ Y : Node P, Follows M (5/12) X Y := by
  obtain ⟨n,hn,B,hb,he,i,hi,hf⟩ := (M.extension X.legal).exists
  have h1 := M.covers n
  refine ⟨⟨M.clock n,B,hb⟩,by dsimp; omega,he,n,hn,le_rfl,?_⟩
  change 5/12 < error P M B n
  rw [error,target_eq hi (by omega)]
  exact hf

def schedule (M : ℕ → Observer) (s : ℕ) := M (Nat.unpair s).1

structure Chain (P : Library) (M : ℕ → Observer) (δ : ℝ) where
  node : ℕ → Node P
  next : ∀ i, Follows (schedule M i) δ (node i) (node (i+1))

namespace Chain
variable {M : ℕ → Observer} {δ : ℝ} (C : Chain P M δ)

lemma past (i : ℕ) : i ≤ (C.node i).bound := by
  induction i with
  | zero => omega
  | succ i ih => have h := (C.next i).rise; omega

lemma preserves (h : i ≤ j) :
    (C.node i).bound ≤ (C.node j).bound ∧
    Agree (C.node i).bound (C.node i).value (C.node j).value := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl,.refl _ _⟩
  | succ j _ ih =>
    have he := C.next j
    exact ⟨ih.1.trans he.rise.le,ih.2.trans (he.keeps.down ih.1)⟩

def result : Table := fun a ↦ (C.node (height a.1)).value a

theorem fixed (i : ℕ) : Agree (C.node i).bound (C.node i).value C.result := by
  intro a ha
  rcases le_total i (height a.1) with h|h
  · exact (C.preserves h).2 a ha
  · exact ((C.preserves h).2 a (C.past _)).symm

theorem valid : Valid P C.result := fun t ↦
  ((C.fixed t).prefix (C.node t).legal).down (C.past t)

theorem defeats (i m : ℕ) : ∃ n, m < n ∧ δ < error P (M i) C.result n := by
  let j := Nat.pair i m
  have hm : m ≤ (C.node j).bound := (Nat.right_le_pair i m).trans (C.past j)
  have hs : schedule M j = M i := by simp [schedule,j]
  have hf := (C.next j).fails
  rw [hs] at hf
  obtain ⟨n,hn,ht,he⟩ := hf
  refine ⟨n,lt_of_le_of_lt hm hn,?_⟩
  rw [← error_agree P (M i) (C.fixed (j+1)) ht]
  exact he

end Chain

def chooseChain (P : Library) (M : ℕ → Observer) : Chain P M (5/12) where
  node := Nat.rec (motive := fun _ ↦ Node P) (bottom P)
    (fun i X ↦ (next_exists (schedule M i) X).choose)
  next i := (next_exists (schedule M i) _).choose_spec

/-- No Fourier, approximation, size, or extension hypotheses remain. Both
the two-slot code and every chosen failure occur in this same final oracle. -/
theorem diagonal (P : Library) (M : ℕ → Observer) :
    ∃ A, Valid P A ∧ ∀ i m, ∃ n, m < n ∧ 5/12 < error P (M i) A n :=
  ⟨(chooseChain P M).result,(chooseChain P M).valid,(chooseChain P M).defeats⟩

end
end TruthMines.BooleanOracle.Oracle
