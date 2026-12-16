import TruthMines.CernyCubicResetBound.AutomataAndCorank
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Permuting ternary positions

A rotates d coordinates. B adds one in coordinate zero. Every position
can be brought to zero, and every word acts by a permutation whose
order divides 3d.
-/

open Function TruthMines.CernyCubicResetBound

namespace TruthMines.OddPeriodReset

abbrev Posn (d : ℕ) := ZMod d → ZMod 3

def rotate {d : ℕ} (x : Posn d) : Posn d := fun i => x (i+1)

def unitVec (d : ℕ) : Posn d := fun i => if i = 0 then 1 else 0

def slots (d : ℕ) : Automaton (Posn d) Bool :=
  ⟨fun x b => if b then x+unitVec d else rotate x⟩

variable {d : ℕ}

lemma rotate_inj : Injective (rotate (d := d)) := by
  intro x y he
  funext i
  simpa [rotate] using congrFun he (i-1)

@[simp] lemma rotate_zero : rotate (0 : Posn d) = 0 := rfl

lemma slots_inj (w : List Bool) : Injective (fun x => (slots d).eval x w) := by
  induction w with
  | nil => exact injective_id
  | cons b w ih =>
    intro x y he
    change (slots d).eval ((slots d).step x b) w = (slots d).eval ((slots d).step y b) w at he
    have hh := ih he
    cases b
    · exact rotate_inj hh
    exact add_right_cancel (show x+unitVec d = y+unitVec d from hh)

private lemma difference (w : List Bool) (x y : Posn d) (i : ZMod d) :
    (slots d).eval x w i - (slots d).eval y w i =
      x (i+w.count false)-y (i+w.count false) := by
  induction w generalizing x y with
  | nil => simp
  | cons b w ih =>
    rw [Automaton.eval_cons,Automaton.eval_cons,ih]
    cases b
    · simp [slots,rotate,add_assoc]
    simp [slots]

lemma slots_power (w : List Bool) (x : Posn d) :
    (fun z => (slots d).eval z w)^[3*d] x = x := by
  let f (z : Posn d) := (slots d).eval z w
  have hd (m : ℕ) (x y : Posn d) (i : ZMod d) :
      f^[m] x i - f^[m] y i =
        x (i+m*(w.count false : ZMod d))-y (i+m*(w.count false : ZMod d)) := by
    induction m generalizing x y with
    | zero => simp
    | succ m ih =>
      rw [iterate_succ_apply,iterate_succ_apply,ih]
      unfold f
      rw [difference]
      congr 2 <;> push_cast <;> ring
  have ht (x : Posn d) : f^[d] x = x + f^[d] 0 := by
    funext i
    exact sub_eq_iff_eq_add.mp (by simpa using hd d x 0 i)
  change f^[3*d] x = x
  rw [Nat.mul_comm,iterate_mul]
  change f^[d] (f^[d] (f^[d] x)) = x
  rw [ht,ht (f^[d] x),ht x]
  funext i
  simp only [Pi.add_apply]
  have hzero : (3 : ZMod 3) = 0 := by decide
  calc
    _ = x i + 3 * f^[d] 0 i := by ring
    _ = x i := by rw [hzero,zero_mul,add_zero]

variable [NeZero d]

lemma positions_card (d : ℕ) [NeZero d] : Fintype.card (Posn d) = 3^d := by
  simp [Posn,ZMod.card]

omit [NeZero d] in
private lemma clear_first (x : Posn d) :
    ∃ w, (slots d).eval x w 0 = 0 ∧ ∀ i ≠ 0, (slots d).eval x w i = x i := by
  have h : x 0 = 0 ∨ x 0 + 1 = 0 ∨ x 0 + 1 + 1 = 0 := by
    exact (by decide : ∀ a : ZMod 3, a=0 ∨ a+1=0 ∨ a+1+1=0) _
  rcases h with h|h|h
  · exact ⟨[],h,fun _ _ => rfl⟩
  · exact ⟨[true],by simpa [slots,unitVec] using h,fun i hi => by simp [slots,unitVec,hi]⟩
  exact ⟨[true,true],by simpa [slots,unitVec] using h,fun i hi => by simp [slots,unitVec,hi]⟩

lemma to_zero (x : Posn d) : ∃ w, (slots d).eval x w = 0 := by
  have clear (k : ℕ) (hk : k ≤ d) :
      ∃ w, ∀ j : ℕ, j < k → (slots d).eval x w (j-(k:ZMod d)) = 0 := by
    induction k with
    | zero => exact ⟨[],fun j hj => by omega⟩
    | succ k ih =>
      obtain ⟨w,hw⟩ := ih (by omega)
      obtain ⟨v,hv,he⟩ := clear_first ((slots d).eval x w)
      refine ⟨w++v++[false],?_⟩
      intro j hj
      rw [Automaton.eval_append,Automaton.eval_append,Automaton.eval_singleton]
      change (slots d).eval _ v ((j:ZMod d)-↑(k+1:ℕ)+1) = 0
      rw [Nat.cast_add,Nat.cast_one,show (j:ZMod d)-(k+1)+1 = j-(k:ZMod d) by ring]
      by_cases hjk : j = k
      · rw [hjk,sub_self,hv]
      have hne : (j:ZMod d)-k ≠ 0 := by
        intro hz
        have hval := congrArg ZMod.val (sub_eq_zero.mp hz)
        rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hval
        omega
      rw [he _ hne,hw j (by omega)]
  obtain ⟨w,hw⟩ := clear d le_rfl
  exact ⟨w,funext (fun i => by simpa using hw i.val (ZMod.val_lt i))⟩

end TruthMines.OddPeriodReset
