-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Tags
public import TruthMines.BooleanOracle.Wires

/-!
# A complete inner language with explicit extra query forms

In addition to any supplied family of positive tests, allow slot occupancy
and a raw row test. On malformed descriptions the length guard prevents
access beyond the input length. The tags alone do not assume any structural
conditions on the oracle.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle
open Switch
noncomputable section

def unary (x : Key) : Prop := 1 ≤ x.1 ∧ ∀ j, x.2 j = true

instance (x : Key) : Decidable (unary x) := by unfold unary; infer_instance

lemma unary_ones {n : ℕ} (hn : 1 ≤ n) : unary (ones n) := ⟨hn,fun _ ↦ rfl⟩

def resize (y : Key) (m : ℕ) : Cube (Fin m) :=
  fun i ↦ if h : i.val < y.1 then y.2 ⟨i.val,h⟩ else false

@[simp] lemma resize_self (y : Key) : resize y y.1 = y.2 := by
  funext i
  simp [resize, i.isLt]

def mark (b : Room) (A : Table) : Bool :=
  decide (∃ l : Fin (capacity b), A (b,l.val) = true)

lemma mark_iff {A : Table} {b : Room} :
    mark b A = true ↔ ∃ l, l < capacity b ∧ A (b,l) = true := by
  rw [mark,decide_eq_true_eq]
  exact ⟨fun ⟨l,h⟩ ↦ ⟨l,l.isLt,h⟩,fun ⟨l,hl,h⟩ ↦ ⟨⟨l,hl⟩,h⟩⟩

lemma mark_positive (b : Room) : PositiveQuery 1 (mark b) := by
  intro A ha
  obtain ⟨l,hl,h⟩ := mark_iff.mp ha
  refine ⟨{(b,l)},by simp,fun B hB ↦ ha.trans (Eq.symm ?_)⟩
  exact mark_iff.mpr ⟨l,hl,(hB _ (by simp)).symm.trans h⟩

lemma mark_dep {A B : Table} {t : ℕ} (h : Agree t A B) {b : Room} (hb : height b ≤ t) :
    mark b A = mark b B := by
  apply Bool.eq_iff_iff.mpr
  simp only [mark_iff,h (b,_) hb]

/-- The negative answers for a given b should select the missing row if
its first bit is b. Off the nonempty unary inputs, only b=false and the
empty suffix have negative answer. -/
def askRow (b : Bool) (x y : Key) (A : Table) : Bool :=
  if unary x then
    if y.1 = x.1-1 then mark (raw x.1 (b,resize y (x.1-1))) A else true
  else b || decide (y.1 ≠ 0)

namespace Request

def eval (P : Library) : Request → Table → Bool
  | .empty => fun _ ↦ false
  | .base z => P.check z
  | .cell z b => mark (slot z b)
  | .row b x y => askRow b x y

lemma positive (P : Library) (z : Request) : PositiveQuery z.need (z.eval P) := by
  cases z with
  | empty => exact (full_const (b := false) _ (fun _ ↦ rfl)).pos
  | base z => exact P.positive z
  | cell z b => exact (mark_positive _).up (Nat.succ_le_of_lt (lt_of_le_of_lt
      (Nat.zero_le _) (pad_gt z.1)))
  | row b x y =>
    by_cases hx : unary x
    · by_cases hy : y.1 = x.1-1
      · have he : eval P (.row b x y) = mark (raw x.1 (b,resize y (x.1-1))) := by
          funext A; simp [eval,askRow,hx,hy]
        rw [he]
        exact (mark_positive _).up (Nat.succ_pos _)
      · exact (full_const (b := true) _ (fun _ ↦ by simp [eval,askRow,hx,hy])).pos
    · exact (full_const (b := b || decide (y.1 ≠ 0)) _ (fun _ ↦ by simp [eval,askRow,hx])).pos

lemma dep (P : Library) (z : Request) {A B : Table} (h : Agree z.need A B) :
    z.eval P A = z.eval P B := by
  cases z with
  | empty => rfl
  | base a => exact P.check_dep a _ _ h
  | cell z b => exact mark_dep h le_rfl
  | row b x y =>
    have he := mark_dep h (b := raw x.1 (b,resize y (x.1-1))) le_rfl
    simp only [eval,askRow,he]

end Request

def inner (P : Library) (z : Key) : Table → Bool :=
  if (Request.parse z).need ≤ z.1 then (Request.parse z).eval P else fun _ ↦ false

lemma inner_at (P : Library) (u : Request) : inner P u.encode = u.eval P := by
  simp [inner,u.enough]

lemma inner_short (P : Library) (z : Key) : PositiveQuery z.1 (inner P z) := by
  unfold inner
  split
  · rename_i h
    exact ((Request.parse z).positive P).up h
  · exact (full_const (b := false) _ (fun _ ↦ rfl)).pos

lemma inner_dep (P : Library) (z : Key) (A B : Table) (h : Agree z.1 A B) :
    inner P z A = inner P z B := by
  unfold inner
  split
  · rename_i hz; exact (Request.parse z).dep P (h.down hz)
  · rfl

end
end TruthMines.BooleanOracle.Oracle
