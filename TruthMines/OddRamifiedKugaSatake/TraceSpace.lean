module

public import TruthMines.OddRamifiedKugaSatake.RealField
public import TruthMines.OddRamifiedKugaSatake.RealMultiplication
public import TruthMines.OddRamifiedKugaSatake.Weights

/-!
# The trace and the twisted trace in arbitrary rank

The two identities for the norm and the polar pairing follow directly
from the trace on the real quadratic field. The construction will be
used both on the rank-six subspace and on the ambient space.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open scoped QuadraticAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
  [IsScalarTower ℚ (E ℚ) V]

/-- Real multiplication, retained as a rational endomorphism. -/
def act (V : Type*) [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
    [IsScalarTower ℚ (E ℚ) V] : Module.End ℚ V :=
  Algebra.lsmul ℚ ℚ V (root ℚ)

theorem act_apply (v : V) : act V v = root ℚ • v := rfl

@[simp] theorem act_twice (v : V) : act V (act V v) = (2 : ℚ) • v := by
  rw [act_apply, act_apply, smul_smul, ← sq, root_sq]
  simp [two_smul]

/-- Rational polarization by the field trace. -/
def original (Q : QuadraticForm (E ℚ) V) : QuadraticForm ℚ V :=
  QuadraticAlgebra.trace.compQuadraticMap' Q

/-- Rational polarization after the real multiplication twist. -/
def changed (Q : QuadraticForm (E ℚ) V) : QuadraticForm ℚ V :=
  QuadraticAlgebra.trace.compQuadraticMap' (eta ℚ • Q)

theorem original_value (Q : QuadraticForm (E ℚ) V) (x : V) :
    original Q x = QuadraticAlgebra.trace (Q x) := rfl

theorem changed_value (Q : QuadraticForm (E ℚ) V) (x : V) :
    changed Q x = QuadraticAlgebra.trace (eta ℚ * Q x) := rfl

theorem changed_act (Q : QuadraticForm (E ℚ) V) (x : V) :
    changed Q (act V x) = 2 * changed Q x := by
  rw [act_apply, changed_value, changed_value, QuadraticMap.map_smul, ← sq, root_sq,
    smul_eq_mul, mul_left_comm, two_mul, map_add, two_mul]

theorem changed_cross (Q : QuadraticForm (E ℚ) V) (x : V) :
    QuadraticMap.polar (changed Q) x (act V x) = 4 * (original Q x - changed Q x) := by
  rw [QuadraticMap.polar, changed_act, act_apply,
    show x + root ℚ • x = (1 + root ℚ) • x by rw [add_smul, one_smul],
    changed_value, QuadraticMap.map_smul, smul_eq_mul, original_value, changed_value]
  simp [QuadraticAlgebra.trace_def, eta, root]
  ring

theorem original_ternary (u : ℚ) : original (ternary u) = transfer u := rfl

theorem changed_ternary (u : ℚ) : changed (ternary u) = twist u := rfl

end KS

end TruthMines.OddRamifiedKugaSatake
