module

public import TruthMines.Core.NumberTheory.Arith.Thesis.L
public import TruthMines.Core.NumberTheory.Automorphic.Spherical

/-!
# The rank-one normalization bridge

At an unramified finite place the standard inverse Euler factor of a GL(1)
character is the completed arithmetic model's Hecke Euler denominator. This
module checks the convention without imposing any relation on higher-rank
representations or proving the Satake isomorphism.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.SatakeParameter

open NumberField
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K]

/-- The rank-one parameter in the arithmetic-Frobenius convention:
the value of an unramified Hecke character on a uniformizer. -/
def ofUnramifiedHecke (ψ : CFT.Hecke K) (v : FinPlace K)
    (h : ψ.Unramified v) : SatakeParameter 1 :=
  ⟨{Units.mk0 ((ψ.euler v : ℂ)) (by
      exact_mod_cast (ψ.euler_ne_zero.mpr h))}, by simp⟩

/-- The rank-one local factor agrees exactly with the existing Tate/Hecke convention. -/
@[simp] theorem eulerDen_ofUnramifiedHecke (ψ : CFT.Hecke K) (v : FinPlace K)
    (h : ψ.Unramified v) (s : ℂ) :
    (ofUnramifiedHecke ψ v h).eulerDen v s = ψ.eulerDen v s := by
  simp [eulerDen, eulerPolynomial, ofUnramifiedHecke, eigenvalues, CFT.Hecke.eulerDen]

end TruthMines.Core.NumberTheory.Automorphic.SatakeParameter
