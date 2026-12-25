-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Sums
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Uniform samples from isolated cells

For each bit position use two independent bits. The result for an input is
the parity of the selected entries. Switching a single entry proves both
balance and the exact two-input count. Longer tests require success in
all rows of an initial segment.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical Finset

namespace Sampling

variable {m k : ℕ}

abbrev Word (m : ℕ) := Fin m → Prop
abbrev Coins (m : ℕ) := Word m × Word m

def value (x : Word m) (r : Coins m) (i : Fin m) : Prop :=
  if x i then r.1 i else r.2 i

def parity (w : Word m) : Prop :=
  run False (fun i b => b ↔ ¬w i)

def toss (x : Word m) (r : Coins m) := parity (value x r)

def changeBit (i : Fin m) (w : Word m) : Word m :=
  fun j => if j = i then ¬w j else w j

def turn (x : Word m) (i : Fin m) (r : Coins m) : Coins m :=
  if x i then (changeBit i r.1,r.2) else (r.1,changeBit i r.2)

theorem twice (i : Fin m) (w : Word m) : changeBit i (changeBit i w) = w := by
  funext j
  by_cases g : j = i <;> simp [changeBit,g]

theorem turn_inv (x : Word m) (i : Fin m) : Function.Involutive (turn x i) := by
  intro r
  by_cases e : x i <;> simp [turn,e,twice]

theorem turn_same (x : Word m) (i : Fin m) (r : Coins m) :
    value x (turn x i r) = changeBit i (value x r) := by
  funext j
  by_cases z : j = i
  · subst j
    by_cases e : x i <;> simp [value,turn,changeBit,e]
  · by_cases e : x i <;> simp [value,turn,changeBit,e,z]

theorem turn_other {x y : Word m} {i : Fin m} (e : x i ≠ y i) (r : Coins m) :
    value y (turn x i r) = value y r := by
  funext j
  by_cases z : j = i
  · subst j
    by_cases a : x i <;> by_cases b : y i <;> simp_all [value,turn]
  · by_cases a : x i <;> simp [value,turn,changeBit,a,z]

private def par (w : Word m) (k : ℕ) := drive False (fun i b => b ↔ ¬w i) k

private theorem par_step (w : Word m) (j : Fin m) :
    par w (j.val+1) ↔ (par w j.val ↔ ¬w j) := by
  unfold par
  rw [drive,dite_eq_left j.isLt]

private theorem flipR (a b : Prop) : (a ↔ ¬b) ↔ ¬(a ↔ ¬¬b) := by tauto

private theorem flipL (a b : Prop) : (¬a ↔ ¬b) ↔ ¬(a ↔ ¬b) := by tauto

theorem parity_change (i : Fin m) (w : Word m) :
    parity w ↔ ¬parity (changeBit i w) := by
  have h (k) (hk : k ≤ m) :
      (k ≤ i.val → (par w k ↔ par (changeBit i w) k)) ∧
      (i.val < k → (par w k ↔ ¬par (changeBit i w) k)) := by
    induction k with
    | zero => exact ⟨fun _ => Iff.rfl,fun h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      have p := ih (Nat.le_of_succ_le hk)
      let j : Fin m := ⟨k,hk⟩
      have l : par w (k+1) ↔ (par w k ↔ ¬w j) := par_step w j
      have r : par (changeBit i w) (k+1) ↔
          (par (changeBit i w) k ↔ ¬changeBit i w j) := par_step _ j
      rw [l,r]
      by_cases e : j = i
      · have a : k = i.val := congrArg Fin.val e
        rw [e,show changeBit i w i = ¬w i by simp [changeBit],p.1 a.le]
        exact ⟨fun z => False.elim (by omega),fun _ => flipR _ _⟩
      · have a : k ≠ i.val := fun g => e (Fin.ext g)
        rw [show changeBit i w j = w j by simp [changeBit,e]]
        constructor
        · intro g
          rw [p.1 (by omega)]
        · intro g
          rw [p.2 (by omega)]
          exact flipL _ _
  exact (h m le_rfl).2 i.isLt

theorem toss_half (hm : 0 < m) (x : Word m) :
    2*Count (toss x) = Fintype.card (Coins m) := by
  let i : Fin m := ⟨0,hm⟩
  have h := Count.half (s := fun _ => True) (t := toss x) _ (turn_inv x i)
    (fun _ => Iff.rfl) (fun r => by
      unfold toss
      rw [turn_same]
      exact parity_change i (value x r))
  simpa only [true_and,Count.total] using h

theorem toss_pair {x y : Word m} (hne : x ≠ y) :
    4*Count (fun r => toss x r ∧ toss y r) = Fintype.card (Coins m) := by
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by
    by_contra! h
    exact hne (funext h).symm
  have h := Count.half (s := toss x) (t := toss y) _ (turn_inv y i)
    (fun r => by unfold toss; rw [turn_other hi]) (fun r => by
      unfold toss
      rw [turn_same]
      exact parity_change i (value y r))
  rw [show (4 : ℕ) = 2 * 2 from rfl,mul_assoc,h]
  exact toss_half (Nat.zero_le i.val |>.trans_lt i.isLt) x

def pass (x : Word m) (i : Fin k) (r : Fin k → Coins m) :=
  ∀ j : Fin k, ¬i.val < j.val → toss x (r j)

theorem pass_single (hm : 0 < m) (i : Fin k) (x : Word m) :
    2^(i.val+1)*Count (pass x i) = Fintype.card (Fin k → Coins m) := by
  have a := Count.rows (Iic i) _ (toss_half hm x)
  rw [Fin.card_Iic] at a
  refine Eq.trans ?_ a
  apply congrArg (fun z : ℕ => 2^(i.val+1) * z)
  exact Count.same (fun _ => by simp only [pass,mem_Iic,Fin.le_def,not_lt])

theorem pass_pair (i : Fin k) {x y : Word m} (h : x ≠ y) :
    (2^(i.val+1))^2 * Count (fun r => pass x i r ∧ pass y i r) =
      Fintype.card (Fin k → Coins m) := by
  have a := Count.rows (Iic i) _ (toss_pair h)
  rw [Fin.card_Iic] at a
  rw [← pow_mul,mul_comm (i.val+1) 2,pow_mul]
  refine Eq.trans ?_ a
  apply congrArg (fun z : ℕ => 4^(i.val+1) * z)
  apply Count.same
  intro u
  simp only [pass,mem_Iic,Fin.le_def,not_lt]
  exact ⟨fun ⟨g,f⟩ j hj => ⟨g j hj,f j hj⟩,
    fun z => ⟨fun j hj => (z j hj).1,fun j hj => (z j hj).2⟩⟩

end Sampling

end
end TruthMines.Results.OneQuery
