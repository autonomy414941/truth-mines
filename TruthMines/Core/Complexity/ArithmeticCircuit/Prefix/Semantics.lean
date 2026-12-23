module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BrentProgram
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Ordered word semantics for shared prefix-product circuits

A product circuit is an existing arithmetic gate array using multiplication
only, with actual input or prior-gate wires. Reading a gate as *ordered*
concatenation checks correctness even for noncommutative data. Its evaluation
on a commutative ring also agrees with the original polynomial semantics.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Prefix
open Brent

variable {K V : Type*} {m : ℕ}

def ProductOnly : {m : ℕ} → CircuitDag K V m → Prop
  | 0, .nil => True
  | _+1, .snoc d op _ _ => ProductOnly d ∧ op=.mul

/-- The standard prefix-circuit convention regards a binary gate as
concatenation in the free semigroup. The empty word assigned to a scalar
is irrelevant for the scalar-free circuits in the result. -/
def words : {m : ℕ} → CircuitDag K V m → Fin m → List V
  | 0, .nil, i => i.elim0
  | _+1, .snoc d _ a b, i => Fin.lastCases
      (Sum.elim (fun x => [x]) (Sum.elim (fun _ => []) (words d)) a ++
       Sum.elim (fun x => [x]) (Sum.elim (fun _ => []) (words d)) b)
      (words d) i

def word (d : CircuitDag K V m) : WireRef K V m → List V :=
  Sum.elim (fun x => [x]) (Sum.elim (fun _ => []) (words d))

@[simp] theorem word_weaken (d : CircuitDag K V m) (op : GateOp) (a b w : WireRef K V m) :
    word (.snoc d op a b) w.weaken = word d w := by
  rcases w with v | (s | i) <;> simp [WireRef.weaken,word,words]

@[simp] theorem word_last (d : CircuitDag K V m) (op : GateOp) (a b : WireRef K V m) :
    word (.snoc d op a b) (.inr (.inr (Fin.last m))) = word d a ++ word d b := by
  simp [word,words]

/-- On this gate graph no word can be longer than the binary growth allowed
by its actual wire arrival. Applied just to the final prefix, this certifies
its exact physical depth rather than merely an assigned schedule with idle ticks. -/
theorem word_length (d : CircuitDag K V m) (w : WireRef K V m) :
    (word d w).length ≤ 2^(arrival d w) := by
  induction d with
  | nil =>
    rcases w with v | (s | i)
    · exact le_rfl
    · exact Nat.zero_le _
    · exact i.elim0
  | @snoc n d op a b ih =>
    rcases w with v | (s | i)
    · exact le_rfl
    · exact Nat.zero_le _
    · induction i using Fin.lastCases with
      | cast i =>
        change (word (.snoc d op a b) (WireRef.weaken (.inr (.inr i)))).length ≤
          2^(arrival (.snoc d op a b) (WireRef.weaken (.inr (.inr i))))
        simpa only [word_weaken,arrival_weaken] using ih (.inr (.inr i))
      | last =>
        rw [word_last,arrival_last,List.length_append,pow_succ]
        have ha := (ih a).trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left (arrival d a) (arrival d b)))
        have hb := (ih b).trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right (arrival d a) (arrival d b)))
        omega

/-- The ordered-word correctness certificate specializes to the existing
multivariate-polynomial evaluation for every coefficient ring. -/
theorem word_to_polynomial [CommRing K] (d : CircuitDag K V m)
    (h : ProductOnly d) (s : atomicGates d) (w : WireRef K V m) (hw : atomOrGate w) :
    evalWire d w = ((word d w).map (MvPolynomial.X : V → MvPolynomial V K)).prod := by
  induction d with
  | nil =>
    rcases w with v | (s | i)
    · simp [word]
    · exact False.elim hw
    · exact i.elim0
  | @snoc n d op a b ih =>
    rcases h with ⟨h,rfl⟩
    rcases s with ⟨s,ha,hb⟩
    rcases w with v | (c | i)
    · simp [word]
    · exact False.elim hw
    · induction i using Fin.lastCases with
      | cast i =>
        change evalWire (.snoc d .mul a b) (WireRef.weaken (.inr (.inr i))) =
          ((word (.snoc d .mul a b) (WireRef.weaken (.inr (.inr i)))).map _).prod
        simpa only [evalWire_weaken,word_weaken] using ih h s (.inr (.inr i)) trivial
      | last => simp [GateOp.applyPoly,ih h s a ha,ih h s b hb]

/-- Section 2 of Ladner--Fischer (1980) on the actual scalar-free shared
gate array. Universal ordered words retain every input, not just aggregate
Boolean truth values. A processor schedule is not used to inflate depth. -/
def ParallelPrefixEvaluation (K : Type*) [CommRing K] : Prop :=
  ∀ (n : ℕ), 0<n → ∃ c : MultiCircuit K (Fin n) (Fin n),
    ProductOnly c.dag ∧ atomicGates c.dag ∧ (∀ i, atomOrGate (c.outs i)) ∧
    (∀ i, word c.dag (c.outs i) = (List.finRange n).take (i.val+1)) ∧
    c.size < 4*n ∧ horizon c.dag = Nat.clog 2 n

end TruthMines.Core.Complexity.DivisionFree.Prefix
