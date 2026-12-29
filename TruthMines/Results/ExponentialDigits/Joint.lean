module

public import TruthMines.Results.ExponentialDigits.Disjoint
public import TruthMines.Results.MahlerPeriods.ProductDisjoint

/-!
# Lindemann–Weierstrass over Mahler values and sparse expansions

On the coefficient side one may use all bases, all algebraic evaluation
points, arbitrary subseries of Fredholm series and arbitrary expansions
within logarithmic prefix distance of linear complexity, simultaneously.
-/

public section
noncomputable section

namespace TruthMines.ExponentialDigits

open Core.NumberTheory.Transcendence MahlerPeriods

/-- Linear disjointness over the algebraic numbers of the relative
algebraic closures of the two fields inside the complex numbers. -/
theorem combined_disjoint : combinedField.acl.LinearDisjoint exponentialExtension.acl :=
  product_field.combined_disjoint

/-- Any rationally linearly independent family of algebraic numbers
has exponentials algebraically independent over the algebraic closure
of the combined field. -/
theorem lindemann_weierstrass_over_combined {I : Type} {a : I → qbar}
    (ha : LinearIndependent ℚ a) :
    AlgebraicIndependent combinedField.acl (fun i => Complex.exp (a i)) :=
  algebraicIndependent_of_disjoint combined_disjoint.symm
    (fun i => (IntermediateField.le_acl _) (exp_mem (a i))) (independent_exp ha)

end TruthMines.ExponentialDigits
