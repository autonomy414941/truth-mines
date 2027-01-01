module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.GaugeProlongation
public import TruthMines.Core.Algebra.CentralSimple.InnerAutomorphism
public import Mathlib.Algebra.Lie.OfAssociative

/-! # Adjoint action from the existing algebra-unit conjugation

The native algebra automorphism homomorphism of Core induces the
adjoint action on the commutator Lie algebra. No conjugation laws
are reconstructed here.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open TruthMines.Core.Algebra.CentralSimple

attribute [local instance 100] LieRing.ofAssociativeRing

variable (A : Type*) [Ring A] [Algebra ℝ A]

/-- The actual adjoint representation of the unit group, obtained
by restricting the existing conjugation algebra automorphisms to
linear Lie algebra automorphisms. -/
def unitGaugeAdjoint : GaugeAdjoint Aˣ A where
  representation :=
    { toFun g := (unitConjugationHom ℝ A g).toLinearEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro g h; rw [map_mul]; rfl }
  map_bracket g a b := by
    change (unitConjugationHom ℝ A g) ⁅a,b⁆ =
      ⁅(unitConjugationHom ℝ A g) a,(unitConjugationHom ℝ A g) b⁆
    simp only [LieRing.of_associative_ring_bracket,map_sub,map_mul]

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
