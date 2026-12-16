import TruthMines.AffinePartitionHardness.SparseEmitter

set_option autoImplicit false

namespace AffinePartitionSparse

def linearValue (a : Nat → Nat) (d : Nat) (p : Nat → Bool) : Nat :=
  evaluate a (support p d)

def xorFold : List Nat → Nat
  | [] => 0
  | x :: xs => x ^^^ xorFold xs

theorem eval_append (a : Nat → Nat) (xs ys : List Nat) :
    evaluate a (xs ++ ys) = evaluate a xs ^^^ evaluate a ys := by
  induction xs with
  | nil => simp [evaluate]
  | cons x xs ih => simp [evaluate,ih,Nat.xor_assoc]

theorem linearValue_succ (a : Nat → Nat) (d : Nat) (p : Nat → Bool) :
    linearValue a (d+1) p =
      linearValue a d p ^^^ (if p d then a d else 0) := by
  unfold linearValue
  rw [support_succ,eval_append]
  cases p d <;> simp [evaluate]

theorem linearValue_xor (a : Nat → Nat) (d : Nat) (p q : Nat → Bool) :
    linearValue a d (fun i => Bool.xor (p i) (q i)) =
      linearValue a d p ^^^ linearValue a d q := by
  induction d with
  | zero => simp [linearValue,support,evaluate]
  | succ d ih =>
    rw [linearValue_succ,linearValue_succ,linearValue_succ,ih]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_xor]
    cases p d <;> cases q d <;>
      simp <;> cases (a d).testBit j <;>
      cases (linearValue a d p).testBit j <;>
      cases (linearValue a d q).testBit j <;> rfl

theorem linearValue_zero (a : Nat → Nat) (d : Nat) :
    linearValue a d (fun _ => false) = 0 := by
  have h : support (fun _ => false) d = [] :=
    (support_empty_iff _ _).mpr (fun _ _ => rfl)
  simp [linearValue,h,evaluate]

theorem linearValue_tuple {α : Type} (a : Nat → Nat) (d : Nat)
    (touch : Nat → α → Bool) (ts : List α) :
    linearValue a d (fun i => parityAt touch i ts) =
      xorFold (ts.map (fun x => linearValue a d (fun i => touch i x))) := by
  induction ts with
  | nil => simpa only [parityAt,List.map_nil,xorFold] using linearValue_zero a d
  | cons x ts ih =>
    simp only [parityAt,List.map_cons,xorFold,linearValue_xor,ih]

theorem linearValue_bound (a : Nat → Nat) (d t : Nat) (p : Nat → Bool)
    (h : ∀ i, a i < 2^t) : linearValue a d p < 2^t := by
  induction d with
  | zero => simpa [linearValue,support,evaluate] using Nat.two_pow_pos t
  | succ d ih =>
    rw [linearValue_succ]
    cases hp : p d
    · simpa [hp] using ih
    · simp only [ite_true]
      exact Nat.xor_lt_two_pow ih (h d)

theorem bounded_bits_zero_iff {x t : Nat} (h : x < 2^t) :
    (∀ i < t, x.testBit i = false) ↔ x = 0 := by
  constructor
  · intro hx
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.zero_testBit]
    by_cases hi : i < t
    · exact hx i hi
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))
  · rintro rfl i _
    simp

#print axioms linearValue_tuple
#print axioms bounded_bits_zero_iff
end AffinePartitionSparse
