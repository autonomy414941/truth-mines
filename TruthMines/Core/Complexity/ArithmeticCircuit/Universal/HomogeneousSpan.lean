module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Positive homogeneous slices of an arithmetic circuit

The exact graded multiplication rule and a span invariant for the genuine
division-free gate DAG. The invariant eliminates all same-degree linear
propagation, including multiplication by the constant slice of a wire.
This is the normalization underlying universal bounded-degree circuits.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Universal

open MvPolynomial
open scoped BigOperators Classical

variable {K V : Type*} [CommRing K]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Multiplication of homogeneous slices is the native graded-ring convolution. -/
private theorem component_mul (j : ℕ) (p q : MvPolynomial V K) :
    homogeneousComponent j (p * q) =
      ∑ ab ∈ Finset.antidiagonal j,
        homogeneousComponent ab.1 p * homogeneousComponent ab.2 q := by
  let A := MvPolynomial.homogeneousSubmodule V K
  have h (f : MvPolynomial V K) (i : ℕ) :
      (DirectSum.decompose A f i : MvPolynomial V K) = homogeneousComponent i f :=
    MvPolynomial.decomposition.decompose'_apply f i
  rw [← h, DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  simp_rw [h]

/-- Any positive-degree slice is in a submodule containing the variable slices
and all products of strictly positive complementary slices of the input and
gate wires. No degree bound on intermediate gates is required. -/
theorem component_mem (j : ℕ) (hj : 0 < j)
    (W : Submodule K (MvPolynomial V K)) {m : ℕ} (D : CircuitDag K V m)
    (hv : ∀ x : V, homogeneousComponent j (X x) ∈ W)
    (hp : ∀ (a b : ℕ), 0 < a → 0 < b → a + b = j →
      ∀ u v : WireRef K V m,
        homogeneousComponent a (evalWire D u) *
          homogeneousComponent b (evalWire D v) ∈ W) :
    ∀ w : WireRef K V m, homogeneousComponent j (evalWire D w) ∈ W := by
  induction D with
  | nil =>
      intro w
      rcases w with x | (c | i)
      · simpa using hv x
      · rw [evalWire_const, homogeneousComponent_of_mem (isHomogeneous_C V c)]
        simp [hj.ne', W.zero_mem]
      · exact i.elim0
  | @snoc m D op lhs rhs ih =>
      have pp : ∀ a b : ℕ, 0 < a → 0 < b → a + b = j →
          ∀ u v : WireRef K V m,
            homogeneousComponent a (evalWire D u) *
              homogeneousComponent b (evalWire D v) ∈ W := by
        intro a b ha hb hab u v
        simpa using hp a b ha hb hab u.weaken v.weaken
      have old := ih pp
      have last : homogeneousComponent j
          (op.applyPoly (evalWire D lhs) (evalWire D rhs)) ∈ W := by
        cases op with
        | add => simpa [GateOp.applyPoly] using W.add_mem (old lhs) (old rhs)
        | sub => simpa [GateOp.applyPoly] using W.sub_mem (old lhs) (old rhs)
        | mul =>
            rw [GateOp.applyPoly, component_mul]
            apply W.sum_mem
            intro ab hab
            have hs := Finset.mem_antidiagonal.mp hab
            by_cases ha : ab.1 = 0
            · have hb : ab.2 = j := by omega
              rw [ha, hb, homogeneousComponent_zero, ← smul_eq_C_mul]
              exact W.smul_mem _ (old rhs)
            by_cases hb : ab.2 = 0
            · have ha' : ab.1 = j := by omega
              rw [ha', hb, homogeneousComponent_zero, mul_comm, ← smul_eq_C_mul]
              exact W.smul_mem _ (old lhs)
            · exact pp _ _ (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hs lhs rhs
      intro w
      rcases w with x | (c | i)
      · simpa using hv x
      · rw [evalWire_const, homogeneousComponent_of_mem (isHomogeneous_C V c)]
        simp [hj.ne', W.zero_mem]
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using last
        · change homogeneousComponent j
              (evalWire (.snoc D op lhs rhs) (WireRef.weaken (.inr (.inr i)))) ∈ W
          rw [evalWire_weaken]
          exact old (.inr (.inr i))

end TruthMines.Core.Complexity.DivisionFree.Universal
