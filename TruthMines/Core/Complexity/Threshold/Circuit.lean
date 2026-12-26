module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log

/-!
# Threshold circuits and the classes `TC⁰` and `NC¹`

One non-uniform circuit model serves both classes: a finite, topologically ordered gate DAG on `n`
Boolean inputs whose gates are `NOT` and unbounded fan-in threshold gates `Th_t`, which accept when
at least `t` of their input wires are true.  `AND` is `Th_k` on `k` wires, `OR` is `Th_1`,
`MAJORITY` is `Th_⌈k/2⌉`, and the Boolean constants are the threshold gates on no wires.

The DAG follows the layout of `TruthMines.Core.Complexity.ACC.Dag`: gate `s` reads input variables
and the outputs of the gates before it, different gates may reuse a wire, and a wire may enter a
gate several times.  Because a repeated wire acts as an integer weight, the size measure used for
`TC⁰` counts wires with multiplicity; otherwise one gate could carry exponentially large weights.

* `Gate`, `Dag`, `Circuit`: gates, gate DAGs and single-output circuits;
* `Circuit.eval`: the Boolean function computed by a circuit;
* `Circuit.size`, `Circuit.wires`: the number of gates and the number of wires entering gates;
* `Circuit.depth`: the largest number of threshold gates on a path from an input to the output
  (negations are free);
* `Circuit.fanIn`: the largest fan-in of a gate;
* `TC0`: languages decided by circuits of constant depth and polynomially many gates and wires;
* `NC1`: languages decided by circuits of fan-in at most two, logarithmic depth and polynomial
  size.  A threshold gate on at most two wires is a constant, the identity, `AND` or `OR`, so these
  are the usual bounded fan-in Boolean circuits.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.Threshold

/-- Wire available before gate `s` on `n` inputs: an input variable or an earlier gate. -/
abbrev Wire (n s : ℕ) : Type := Fin n ⊕ Fin s

/-- A gate reading wires available before gate `s`.  The threshold gate `thr t k ws` accepts when
at least `t` of its `k` input wires are true. -/
inductive Gate (n s : ℕ) : Type
  | not (w : Wire n s)
  | thr (t k : ℕ) (ws : Fin k → Wire n s)

/-- Topologically ordered DAG of `s` gates on `n` inputs. -/
inductive Dag (n : ℕ) : ℕ → Type
  | nil : Dag n 0
  | snoc {s : ℕ} (prev : Dag n s) (g : Gate n s) : Dag n (s + 1)

variable {n : ℕ}

namespace Gate

variable {s : ℕ}

/-- Boolean value of a gate from the Boolean values of the wires before it. -/
def eval : Gate n s → (Wire n s → Bool) → Bool
  | .not w, v => !v w
  | .thr t _ ws, v => decide (t ≤ (Finset.univ.filter fun j => v (ws j) = true).card)

/-- Depth of a gate from the depths of the wires before it; negations are free. -/
def depth : Gate n s → (Wire n s → ℕ) → ℕ
  | .not w, v => v w
  | .thr _ _ ws, v => (Finset.univ.sup fun j => v (ws j)) + 1

/-- Number of wires entering a gate, with multiplicity. -/
def fanIn : Gate n s → ℕ
  | .not _ => 1
  | .thr _ k _ => k

end Gate

namespace Dag

/-- Bottom-up evaluation of a gate DAG in any value type: `inp` gives the values of the input
variables and `step` the value of a gate from the values of the wires before it. -/
def run {α : Type*} (inp : Fin n → α) (step : (s : ℕ) → Gate n s → (Wire n s → α) → α) :
    {s : ℕ} → Dag n s → Fin s → α
  | 0, .nil, i => i.elim0
  | _ + 1, .snoc prev g, i =>
      Fin.lastCases (step _ g (Sum.elim inp (run inp step prev))) (run inp step prev) i

@[simp]
lemma run_snoc_last {α : Type*} (inp : Fin n → α)
    (step : (s : ℕ) → Gate n s → (Wire n s → α) → α) {s : ℕ} (d : Dag n s) (g : Gate n s) :
    run inp step (.snoc d g) (Fin.last s) = step s g (Sum.elim inp (run inp step d)) := by
  simp [run]

@[simp]
lemma run_snoc_castSucc {α : Type*} (inp : Fin n → α)
    (step : (s : ℕ) → Gate n s → (Wire n s → α) → α) {s : ℕ} (d : Dag n s) (g : Gate n s)
    (i : Fin s) : run inp step (.snoc d g) i.castSucc = run inp step d i := by
  simp [run]

/-- Boolean values of all gates on input `x`. -/
def eval {s : ℕ} (d : Dag n s) (x : Fin n → Bool) : Fin s → Bool :=
  d.run x fun _ g v => g.eval v

/-- Depths of all gates. -/
def depth {s : ℕ} (d : Dag n s) : Fin s → ℕ :=
  d.run (fun _ => 0) fun _ g v => g.depth v

/-- Largest fan-in of a gate. -/
def fanIn : {s : ℕ} → Dag n s → ℕ
  | 0, .nil => 0
  | _ + 1, .snoc prev g => max prev.fanIn g.fanIn

/-- Number of wires entering gates, with multiplicity. -/
def wires : {s : ℕ} → Dag n s → ℕ
  | 0, .nil => 0
  | _ + 1, .snoc prev g => prev.wires + g.fanIn

lemma fanIn_le_wires {s : ℕ} (d : Dag n s) : d.fanIn ≤ d.wires := by
  induction d with
  | nil => exact le_rfl
  | snoc prev g ih =>
    simp only [fanIn, wires]
    omega

end Dag

/-- A single-output threshold circuit on `n` inputs. -/
structure Circuit (n : ℕ) : Type where
  /-- Number of gates. -/
  size : ℕ
  /-- The gates. -/
  dag : Dag n size
  /-- The output wire. -/
  out : Wire n size

namespace Circuit

/-- The Boolean function computed by a circuit. -/
def eval (C : Circuit n) (x : Fin n → Bool) : Bool :=
  Sum.elim x (C.dag.eval x) C.out

/-- Largest number of threshold gates on a path from an input to the output. -/
def depth (C : Circuit n) : ℕ :=
  Sum.elim (fun _ => 0) C.dag.depth C.out

/-- Largest fan-in of a gate. -/
def fanIn (C : Circuit n) : ℕ :=
  C.dag.fanIn

/-- Number of wires entering gates, with multiplicity. -/
def wires (C : Circuit n) : ℕ :=
  C.dag.wires

/-- `C` decides the words of length `n` of the language `L`. -/
def Decides (C : Circuit n) (L : Set (List Bool)) : Prop :=
  ∀ x : Fin n → Bool, C.eval x = true ↔ List.ofFn x ∈ L

end Circuit

/-- Non-uniform `TC⁰`: languages decided by threshold circuits of constant depth with polynomially
many gates and wires. -/
def TC0 : Set (Set (List Bool)) :=
  {L | ∃ d c : ℕ, ∀ n : ℕ, ∃ C : Circuit n,
    C.depth ≤ d ∧ C.size + C.wires ≤ n ^ c + c ∧ C.Decides L}

/-- Non-uniform `NC¹`: languages decided by circuits of fan-in at most two, logarithmic depth and
polynomial size. -/
def NC1 : Set (Set (List Bool)) :=
  {L | ∃ c : ℕ, ∀ n : ℕ, ∃ C : Circuit n,
    C.fanIn ≤ 2 ∧ C.depth ≤ c * Nat.log 2 n + c ∧ C.size ≤ n ^ c + c ∧ C.Decides L}

end TruthMines.Core.Complexity.Threshold
