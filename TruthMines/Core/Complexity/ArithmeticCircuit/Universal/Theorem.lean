module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Universal.Complete

/-!
# The degree-controlled universal circuit theorem

The universal polynomial may be chosen once for the prescribed variable,
size, and degree budgets. All target circuits are represented by scalar
specialization of this one actual finite circuit. The explicit parameter and
gate counts are polynomial in these three budgets.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Universal

open MvPolynomial

universe u v

/-- Bürgisser–Raz universal circuit theorem, in the bounded-degree formulation
of Forbes–Shpilka–Volk (2018), Theorem 3.1 (the algebraic specialization and
size/degree bounds, not its uniform construction-time assertion). The separate degree conditions
concern the two variable blocks of the same formal polynomial. -/
theorem boundedDegreeUniversal (K : Type u) [Field K] (V : Type v) [Fintype V]
    (s d : ℕ) :
    let n := Fintype.card V
    let t := n + (s + 1)
    ∃ (P : Type v) (_ : Fintype P) (U : ArithmeticCircuit K (V ⊕ P)),
      Fintype.card P = t + (t*n + (d+1)*(t*((d+1)*(t*t)))) ∧
      U.size ≤ d * ((t*(d+1)) * (2*n + 4*((d+1)*(t*t)))) + (d+1) ∧
      U.eval.weightedTotalDegree (Sum.elim (fun _ => 1) (fun _ => 0)) ≤ d ∧
      U.eval.weightedTotalDegree (Sum.elim (fun _ => 0) (fun _ => 1)) ≤ max 1 (2*d-1) ∧
      ∀ (C₀ : ArithmeticCircuit K V), C₀.size ≤ s → C₀.eval.totalDegree ≤ d →
        ∃ a : P → K, MvPolynomial.aeval (Sum.elim X (fun p => MvPolynomial.C (a p)))
          U.eval = C₀.eval := by
  intro n t
  let J := GateSlots V s
  let P := Parameters V J d
  let U := circuit K V J d (outputSlot V s)
  refine ⟨P, inferInstance, U, ?_, ?_, ?_, ?_, fun C₀ hs hd => ?_⟩
  · simp [P, J, n, t, Parameters, GateSlots, Fintype.card_sum, Fintype.card_prod]
  · simpa [U, J, n, t, Slots, Terms, GateSlots, Fintype.card_sum, Fintype.card_prod]
      using circuit_size K V J d (outputSlot V s)
  · exact circuit_inputDegree K V J d (outputSlot V s)
  · exact circuit_parameterDegree K V J d (outputSlot V s)
  · exact ⟨parametersOf C₀ hs d, specializes C₀ hs hd⟩

end TruthMines.Core.Complexity.DivisionFree.Universal
