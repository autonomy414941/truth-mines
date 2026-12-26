module

public import TruthMines.Results.AlphabetReduction.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two shifted matchings disagree on a bit at a falling transition. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {N : ℕ}

/-- Pointwise orthogonality of the two diagonal accepting projectors. -/
theorem incompatible (q : Query N) (z : Word N) : ¬(Pass q false z ∧ Pass q true z) := by
  rintro ⟨h,k⟩
  have he (i : Fin N) : q.flag i.castSucc = q.flag i.succ := by
    have u := h i
    have v := k i
    simp only [Bool.false_eq_true, ↓reduceIte] at u v
    cases ha : q.active i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at u v
    · exact u.trans v.symm
    · have hv := u.symm.trans v
      cases q.sign i <;> simp_all
  have hall : ∀ i, q.flag i = true := Fin.induction q.start fun i ih => (he i).symm.trans ih
  exact Bool.false_ne_true (q.stop.symm.trans (hall _))

/-- The prefix subtree with the first k bits specified by p. -/
def fibre (p : Word N) (k : ℕ) : Finset (Word N) :=
  univ.filter fun z => ∀ j : Fin N, j.val < k → z j = p j

theorem in_fibre (p z : Word N) (k : ℕ) :
    z ∈ fibre p k ↔ ∀ j : Fin N, j.val < k → z j = p j := by
  simp [fibre]

theorem fibre_zero (p : Word N) : fibre p 0 = univ := by
  ext
  simp [in_fibre]

def branch (p : Word N) (i : Fin N) (c : Bool) : Finset (Word N) :=
  (fibre p i.val).filter fun z => z i = c

theorem in_branch (p z : Word N) (i : Fin N) (c : Bool) :
    z ∈ branch p i c ↔ z ∈ fibre p i.val ∧ z i = c := mem_filter

theorem branch_step (p : Word N) (i : Fin N) (c : Bool) :
    branch p i c = fibre (Function.update p i c) (i.val+1) := by
  ext z
  rw [in_branch, in_fibre, in_fibre]
  constructor
  · rintro ⟨hp, he⟩ j hj
    by_cases e : j = i
    · simpa [e] using he
    rw [Function.update_of_ne e]
    exact hp j (by omega)
  intro h
  refine ⟨fun j hj => ?_, ?_⟩
  · have h' := h j (by omega)
    rwa [Function.update_of_ne (show j ≠ i by omega)] at h'
  simpa using h i (Nat.lt_succ_self _)

theorem branch_union (p : Word N) (i : Fin N) :
    branch p i false ∪ branch p i true = fibre p i.val := by
  ext z
  simp only [mem_union, in_branch]
  cases z i <;> simp

theorem branch_disjoint (p : Word N) (i : Fin N) :
    Disjoint (branch p i false) (branch p i true) := by
  rw [disjoint_left]
  intro z hl hr
  exact Bool.false_ne_true (((in_branch _ _ _ _).mp hl).2.symm.trans
    ((in_branch _ _ _ _).mp hr).2)

private theorem change_child (p : Word N) (i : Fin N) (c d : Bool) (z : Word N)
    (hz : z ∈ branch p i c) : Function.update z i d ∈ branch p i d := by
  rw [in_branch, in_fibre] at hz ⊢
  refine ⟨fun j hj => ?_, Function.update_self ..⟩
  rw [Function.update_of_ne (show j ≠ i by omega)]
  exact hz.1 j hj

theorem twice_card (p : Word N) (i : Fin N) (c : Bool) :
    (fibre p i.val).card = 2 * (branch p i c).card := by
  have h (b : Bool) : (branch p i b).card = (branch p i c).card := by
    refine card_bij' (fun z _ => Function.update z i c) (fun z _ => Function.update z i b)
      (change_child p i b c) (change_child p i c b) ?_ ?_
    · intro z hz
      have h := ((in_branch _ _ _ _).mp hz).2
      simp [← h]
    · intro z hz
      have h := ((in_branch _ _ _ _).mp hz).2
      simp [← h]
  have h' := card_union_of_disjoint (branch_disjoint p i)
  rw [branch_union, h false, h true, ← two_mul] at h'
  exact h'

theorem card_fibre (p : Word N) (k : ℕ) (hk : k ≤ N) :
    (fibre p k).card = 2 ^ (N-k) := by
  induction k generalizing p with
  | zero => simp [fibre_zero, Word]
  | succ k ih =>
    let i : Fin N := ⟨k,hk⟩
    have h := twice_card p i (p i)
    rw [branch_step, Function.update_eq_self] at h
    change (fibre p k).card = 2 * (fibre p (k+1)).card at h
    rw [ih p (by omega), show N-k = N-(k+1)+1 by omega, pow_succ] at h
    omega

theorem card_branch (p : Word N) (i : Fin N) (c : Bool) :
    (branch p i c).card = 2 ^ (N-(i.val+1)) := by
  rw [branch_step]
  exact card_fibre _ _ i.isLt

/-- Both witnesses use the same query. The child used at layer b has
value a xor b at the disputed site. -/
def stepQuery (p : Word N) (i : Fin N) (a : Bool) : Query N where
  active j := decide (j.val ≤ i.val)
  flag j := decide (j.val ≤ i.val)
  sign j := !(if j = i then a else p j)
  start := by simp
  stop := by simp [Nat.not_le.mpr i.isLt]

theorem step_pass (p : Word N) (i : Fin N) (a b : Bool) (z : Word N)
    (hz : z ∈ branch p i (xor a b)) : Pass (stepQuery p i a) b z := by
  rw [in_branch, in_fibre] at hz
  intro j
  rcases lt_trichotomy j i with h | h | h
  · have h₁ : j.val < i.val := h
    cases b <;> simp [stepQuery, h.ne, h.le, h₁.le, h₁, hz.1 j h₁]
  · subst j
    cases a <;> cases b <;> simp [stepQuery, hz.2]
  · have h₁ : i.val < j.val := h
    cases b <;> simp [stepQuery, not_le.mpr h, Nat.not_le.mpr h₁, not_lt.mpr h₁.le]

end TruthMines.Results.AlphabetReduction
