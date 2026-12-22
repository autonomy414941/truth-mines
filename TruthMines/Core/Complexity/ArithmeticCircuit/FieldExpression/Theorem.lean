module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Compile

/-!
# Finite-processor evaluation of field expressions on their original domain

Brent (J. ACM 21, 1974), §4 Corollary 1. The choice of the two-port shared
straight-line program is independent of the field values and the processor
count. On the original guard domain its last readout is valid: exactly one
division is charged except for a single input, which needs no operation.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

open FirstOrder

private theorem occurrences_restrict {V : Type*} [DecidableEq V] (t : Term V) :
    occurrences (t.restrictVar id) = occurrences t := by
  unfold occurrences
  apply FirstOrder.Language.Term.realize_restrictVar
  intro i; rfl

/-- Brent's 1974 Corollary 1. All internal arithmetic is on this actual
division-free gate array, and the last division is charged in both the
processor schedule and the work count. -/
theorem finiteProcessorRationalEvaluation (K V : Type*) [Field K] [DecidableEq V] :
    FiniteProcessorRationalEvaluation K V := by
  intro t
  let x := t.restrictVar id
  obtain ⟨P⟩ := compile_value x (CircuitDag.nil : CircuitDag K t.varFinset 0)
  let c : MultiCircuit K t.varFinset Bool := ⟨P.ext.size,P.ext.dag,fun b => (P.get (if b then 1 else 0)).wire⟩
  have hocc : occurrences x = occurrences t := occurrences_restrict t
  have hc : (c.eval false,c.eval true) = coordinates K t := Prod.ext (P.value 0) (P.value 1)
  have hs : c.size ≤ valueWork (occurrences t) := by simpa [c,← hocc] using P.cost
  have ht : horizon c.dag ≤ valueTicks (occurrences t) := by simpa [c,horizon,← hocc] using P.span
  have hwt := total_work (occurrences_pos t)
  refine ⟨c,hc,P.ext.permitted trivial,P.ext.safe trivial,
    (fun b => (P.get (if b then 1 else 0)).simple),by omega,?_⟩
  exact schedule_and_readout c.dag (occurrences_pos t) hs (starts c.dag) (valid_starts c.dag)
    (fun i => (starts_lt_horizon c.dag i).trans_le ht)

/-- One program computes every supplied value in the original partial
semantics within the same time and work. Its outputs are formal polynomials
in precisely the source variable names, including for repeated occurrences. -/
theorem evaluate_supplied {K V : Type*} [Field K] [DecidableEq K] [DecidableEq V] (t : Term V) :
    ∃ c : MultiCircuit K t.varFinset Bool,
      (c.eval false,c.eval true)=coordinates K t ∧ c.dag.AddMulOnly ∧
      simpleGates c.dag ∧ (∀ b, simpleWire (c.outs b)) ∧
      (∀ (v : V → K) (z : K), t.realize (fun i => some (v i))=some z →
        let ev := MvPolynomial.eval (fun i : t.varFinset => v i)
        ev (c.eval true) ≠ 0 ∧ (if occurrences t=1 then ev (c.eval false)
          else ev (c.eval false) / ev (c.eval true)) = z) ∧
      c.size+readoutTicks (occurrences t) ≤ 10*(occurrences t-1) ∧
      ∀ p : ℕ, 0<p → ∃ u : ℕ, Nonempty (c.dag.ProcessorSchedule p u) ∧
        ((u+readoutTicks (occurrences t):ℕ):ℝ) ≤
          4*Real.logb 2 (occurrences t:ℝ)+10*((occurrences t-1:ℕ):ℝ)/(p:ℝ) := by
  obtain ⟨c,hc,ops,safe,ports,w,times⟩ := finiteProcessorRationalEvaluation K V t
  exact ⟨c,hc,ops,safe,ports,fun v _ hz => evaluate_ports t c hc v hz,w,times⟩

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
