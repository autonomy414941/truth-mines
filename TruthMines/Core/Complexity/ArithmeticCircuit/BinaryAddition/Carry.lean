module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Target

/-!
# The carry of supplied binary data as an ordered prefix product

Two bits encode a group of digits: the value it generates at a zero
incoming carry and whether it propagates an incoming one. XOR is used
for the composition: on actual generate/propagate pairs the alternatives
are disjoint. The very first incoming carry is the known constant zero.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.BinaryAddition

structure GP where
  g : Bool
  p : Bool
  deriving DecidableEq

def GP.join (a b : GP) : GP :=
  ⟨b.g ^^ (b.p && a.g), a.p && b.p⟩

def GP.unit : GP := ⟨false,true⟩

theorem GP.assoc (a b c : GP) : (a.join b).join c=a.join (b.join c) := by
  rcases a with ⟨ag,ap⟩; rcases b with ⟨bg,bp⟩; rcases c with ⟨cg,cp⟩
  cases ag <;> cases ap <;> cases bg <;> cases bp <;> cases cg <;> cases cp <;> rfl

@[simp] theorem GP.unit_left (p : GP) : GP.unit.join p=p := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl
@[simp] theorem GP.unit_right (p : GP) : p.join GP.unit=p := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl

/-- The supplied first digit has its propagate coordinate zeroed at
compile time; its unmodified XOR is retained separately for sum bit zero. -/
def digit {n : ℕ} (x y : BitVec n) (i : Fin n) : GP :=
  ⟨x.getLsbD i.val && y.getLsbD i.val,
   if i.val=0 then false else x.getLsbD i.val ^^ y.getLsbD i.val⟩

def group {n : ℕ} (x y : BitVec n) : List (Fin n) → GP
  | [] => GP.unit
  | i::is => (digit x y i).join (group x y is)

@[simp] theorem group_single {n} (x y : BitVec n) (i : Fin n) :
    group x y [i]=digit x y i := by simp [group]

theorem group_append {n} (x y : BitVec n) (xs ys : List (Fin n)) :
    group x y (xs++ys)=(group x y xs).join (group x y ys) := by
  induction xs with
  | nil => simp [group]
  | cons v xs ih => simp [group,ih,GP.assoc]

theorem zero_propagate {n} (hn : 0<n) (x y : BitVec n) (xs : List (Fin n))
    (hz : (⟨0,hn⟩ : Fin n)∈xs) : (group x y xs).p=false := by
  induction xs with
  | nil => simp at hz
  | cons i xs ih =>
    rcases List.mem_cons.mp hz with h | h
    · subst i; simp [group,digit,GP.join]
    · simp [group,GP.join,ih h]

theorem native_step (x y c : Bool) :
    Bool.atLeastTwo x y c=((x&&y) ^^ ((x^^y)&&c)) := by
  cases x <;> cases y <;> cases c <;> rfl

/-- Lower digits come first; this is the standard numerical carry of the
two given words, not a symbolic condition on unspecified inputs. -/
theorem group_prefix {n} (x y : BitVec n) (k : ℕ) (hk : k≤n) :
    (group x y ((List.finRange n).take k)).g=BitVec.carry k x y false := by
  induction k with
  | zero => simp [group,GP.unit]
  | succ k ih =>
    have h : k<n := by omega
    rw [List.take_succ_eq_append_getElem (show k<(List.finRange n).length by simpa using h),
      group_append,group_single,BitVec.carry_succ,native_step]
    simp only [List.getElem_finRange,GP.join,digit,ih (by omega)]
    by_cases e : k=0
    · subst k; simp
    · simp [e]

theorem native_sum {n} (x y : BitVec n) (i : Fin n) :
    ((x.getLsbD i.val ^^ y.getLsbD i.val) ^^ BitVec.carry i.val x y false) =
      (x+y).getLsbD i.val := by
  rw [BitVec.getLsbD_add i.isLt,Bool.xor_assoc]

end TruthMines.Core.Complexity.DivisionFree.BinaryAddition
