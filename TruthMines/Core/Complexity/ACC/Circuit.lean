module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic

/-!
# Unbounded fan-in Boolean circuits with modular counting gates (`AC⁰[m]`)

The standard non-uniform circuit model behind the classes `AC⁰` and `AC⁰[m]`: a finite,
topologically ordered gate DAG on `n` Boolean inputs whose gates are `NOT`, unbounded fan-in
`AND` and `OR`, and unbounded fan-in modular counting gates `MOD_m^A`, which accept when the number
of true input wires, reduced modulo `m`, lies in an arbitrary accepting set `A ⊆ ℤ/m`.  Both usual
conventions for `MOD_m` (`A = {0}` and `A = (ℤ/m) ∖ {0}`) are instances.

The DAG follows the layout of `TruthMines.Core.Complexity.DivisionFree.CircuitDag`: gate `s` reads
input variables and the outputs of the gates before it, different gates may reuse a wire, and a
wire may enter a gate several times.

* `Gate`, `Dag`, `Circuit`: gates, gate DAGs and single-output circuits;
* `Circuit.eval`: the Boolean function computed by a circuit;
* `Circuit.size`: the number of gates;
* `Circuit.andOrCount`: the number of `AND` and `OR` gates, the size measure of Smolensky's
  theorem;
* `Circuit.depth`: the largest number of `AND`/`OR`/`MOD` gates on a path from an input to the
  output (negations are free);
* `Dag.fanIn`: the largest fan-in of a gate.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.ACC

/-- Wire available before gate `s` on `n` inputs: an input variable or an earlier gate. -/
abbrev Wire (n s : ℕ) : Type := Fin n ⊕ Fin s

/-- A gate reading wires available before gate `s`.  `MOD` gates count true input wires modulo `m`
and accept on the set `A`. -/
inductive Gate (m n s : ℕ) : Type
  | not (w : Wire n s)
  | and (k : ℕ) (ws : Fin k → Wire n s)
  | or (k : ℕ) (ws : Fin k → Wire n s)
  | mod (A : Finset (ZMod m)) (k : ℕ) (ws : Fin k → Wire n s)

/-- Topologically ordered DAG of `s` gates on `n` inputs. -/
inductive Dag (m n : ℕ) : ℕ → Type
  | nil : Dag m n 0
  | snoc {s : ℕ} (prev : Dag m n s) (g : Gate m n s) : Dag m n (s + 1)

variable {m n : ℕ}

namespace Gate

variable {s : ℕ}

/-- Boolean value of a gate from the Boolean values of the wires before it. -/
def eval : Gate m n s → (Wire n s → Bool) → Bool
  | .not w, v => !v w
  | .and _ ws, v => decide (∀ j, v (ws j) = true)
  | .or _ ws, v => decide (∃ j, v (ws j) = true)
  | .mod A _ ws, v => decide (((Finset.univ.filter fun j => v (ws j) = true).card : ZMod m) ∈ A)

/-- Depth of a gate from the depths of the wires before it; negations are free. -/
def depth : Gate m n s → (Wire n s → ℕ) → ℕ
  | .not w, v => v w
  | .and _ ws, v => (Finset.univ.sup fun j => v (ws j)) + 1
  | .or _ ws, v => (Finset.univ.sup fun j => v (ws j)) + 1
  | .mod _ _ ws, v => (Finset.univ.sup fun j => v (ws j)) + 1

/-- Number of wires entering a gate, with multiplicity. -/
def fanIn : Gate m n s → ℕ
  | .not _ => 1
  | .and k _ => k
  | .or k _ => k
  | .mod _ k _ => k

/-- `1` for an `AND` or `OR` gate and `0` for a `NOT` or `MOD` gate. -/
def andOr : Gate m n s → ℕ
  | .not _ => 0
  | .and _ _ => 1
  | .or _ _ => 1
  | .mod _ _ _ => 0

lemma andOr_le_one (g : Gate m n s) : g.andOr ≤ 1 := by
  cases g <;> simp [andOr]

end Gate

namespace Dag

/-- Bottom-up evaluation of a gate DAG in any value type: `inp` gives the values of the input
variables and `step` the value of a gate from the values of the wires before it. -/
def run {α : Type*} (inp : Fin n → α) (step : (s : ℕ) → Gate m n s → (Wire n s → α) → α) :
    {s : ℕ} → Dag m n s → Fin s → α
  | 0, .nil, i => i.elim0
  | _ + 1, .snoc prev g, i =>
      Fin.lastCases (step _ g (Sum.elim inp (run inp step prev))) (run inp step prev) i

@[simp]
lemma run_snoc_last {α : Type*} (inp : Fin n → α)
    (step : (s : ℕ) → Gate m n s → (Wire n s → α) → α) {s : ℕ} (d : Dag m n s) (g : Gate m n s) :
    run inp step (.snoc d g) (Fin.last s) = step s g (Sum.elim inp (run inp step d)) := by
  simp [run]

@[simp]
lemma run_snoc_castSucc {α : Type*} (inp : Fin n → α)
    (step : (s : ℕ) → Gate m n s → (Wire n s → α) → α) {s : ℕ} (d : Dag m n s) (g : Gate m n s)
    (i : Fin s) : run inp step (.snoc d g) i.castSucc = run inp step d i := by
  simp [run]

/-- Boolean values of all gates on input `x`. -/
def eval {s : ℕ} (d : Dag m n s) (x : Fin n → Bool) : Fin s → Bool :=
  d.run x fun _ g v => g.eval v

/-- Depths of all gates. -/
def depth {s : ℕ} (d : Dag m n s) : Fin s → ℕ :=
  d.run (fun _ => 0) fun _ g v => g.depth v

/-- Largest fan-in of a gate. -/
def fanIn : {s : ℕ} → Dag m n s → ℕ
  | 0, .nil => 0
  | _ + 1, .snoc prev g => max prev.fanIn g.fanIn

/-- Number of `AND` and `OR` gates. -/
def andOrCount : {s : ℕ} → Dag m n s → ℕ
  | 0, .nil => 0
  | _ + 1, .snoc prev g => prev.andOrCount + g.andOr

lemma andOrCount_le {s : ℕ} (d : Dag m n s) : d.andOrCount ≤ s := by
  induction d with
  | nil => exact le_rfl
  | snoc prev g ih => exact Nat.add_le_add ih g.andOr_le_one

end Dag

/-- A single-output `AC⁰[m]`-type circuit on `n` inputs. -/
structure Circuit (m n : ℕ) : Type where
  /-- Number of gates. -/
  size : ℕ
  /-- The gates. -/
  dag : Dag m n size
  /-- The output wire. -/
  out : Wire n size

namespace Circuit

/-- The Boolean function computed by a circuit. -/
def eval (C : Circuit m n) (x : Fin n → Bool) : Bool :=
  Sum.elim x (C.dag.eval x) C.out

/-- Largest number of `AND`/`OR`/`MOD` gates on a path from an input to the output. -/
def depth (C : Circuit m n) : ℕ :=
  Sum.elim (fun _ => 0) C.dag.depth C.out

/-- Number of `AND` and `OR` gates. -/
def andOrCount (C : Circuit m n) : ℕ :=
  C.dag.andOrCount

lemma andOrCount_le_size (C : Circuit m n) : C.andOrCount ≤ C.size :=
  C.dag.andOrCount_le

end Circuit

end TruthMines.Core.Complexity.ACC
