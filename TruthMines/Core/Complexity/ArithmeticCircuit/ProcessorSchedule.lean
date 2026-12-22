module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Basic

/-!
# Unit-time processor schedules for arithmetic gate DAGs

A gate takes one clock tick. A primary input or scalar is available at the start;
an internal result is available only after the producing gate's tick has elapsed.
Two gates in the same tick must have different processors. There is no charge for
reading or distributing a wire, as in Brent's arithmetic processor model.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree

variable {K V : Type*} {m p t : ℕ}

/-- First tick at which an input wire is available, given its producer start times. -/
def WireRef.readyAt (start : Fin m → ℕ) : WireRef K V m → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr i) => start i + 1

/-- Every gate starts only after its own two input wires are ready. This checks
the actual wires in the submitted topologically ordered gate array. -/
def CircuitDag.RespectsWires : {m : ℕ} → CircuitDag K V m → (Fin m → ℕ) → Prop
  | 0, .nil, _ => True
  | m + 1, .snoc prev _ l r, start =>
    let old := fun i : Fin m => start i.castSucc
    prev.RespectsWires old ∧
      l.readyAt old ≤ start (Fin.last m) ∧ r.readyAt old ≤ start (Fin.last m)

/-- The arithmetic processors used in the division-free theorem have no subtraction gate. -/
def CircuitDag.AddMulOnly : {m : ℕ} → CircuitDag K V m → Prop
  | 0, .nil => True
  | _ + 1, .snoc d op _ _ => d.AddMulOnly ∧ op ≠ .sub

/-- A real assignment of every gate to a tick and processor: respecting precedence,
within `ticks` ticks, and never assigning two gates to the same hardware slot. -/
structure CircuitDag.ProcessorSchedule (d : CircuitDag K V m) (processors ticks : ℕ) where
  start : Fin m → ℕ
  processor : Fin m → Fin processors
  respects : d.RespectsWires start
  inBounds : ∀ i, start i < ticks
  exclusive : Function.Injective fun i => (start i, processor i)

end TruthMines.Core.Complexity.DivisionFree
