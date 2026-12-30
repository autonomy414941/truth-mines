module

public import TruthMines.Results.FrobergIntegralFlags.Blocks

@[expose] public section

/-!
# Fröberg flags over every field

The three `BlockTests` premises are finite integer computations. They are
discharged independently by `certificates/froberg-integral-flags`, outside
the Lean kernel. The input flags begin with the pure powers, continue with
the listed forms, and are zero thereafter.

`Universal.specialize` uses that same flag over every field.
`Universal.finite_open` gives the generic statement for each generator count,
with a nonvanishing polynomial over ℤ taking value 1 at the supplied point.
-/

namespace TruthMines.Results.FrobergIntegralFlags

open TruthMines.Core.Algebra.ArtinianMinorEngine MvPolynomial

universe u

theorem five_variable_sextics_proof {w : Vars 5 6 → ℤ} (h : BlockTests w sextics) :
    Universal.{u} w :=
  universal_of_tests (by decide) (by decide) sextics_plan h.integral

theorem five_variable_septics_proof {w : Vars 5 7 → ℤ} (h : BlockTests w septics) :
    Universal.{u} w :=
  universal_of_tests (by decide) (by decide) septics_plan h.integral

theorem six_variable_quintics_proof {w : Vars 6 5 → ℤ} (h : BlockTests w quintics) :
    Universal.{u} w :=
  universal_of_tests (by decide) (by decide) quintics_plan h.integral

/-- The witness formulation for a fixed number of generators. The quotient
dimension here uses precisely the ideal of the given tuple. -/
theorem Universal.exists_tuple {n d : ℕ} {w : Vars n d → ℤ} (h : Universal.{u} w)
    (K : Type u) [Field K] (r : ℕ) :
    ∃ F : Fin r → MvPolynomial (Fin n) K,
      (∀ i, (F i).IsHomogeneous d) ∧
      ∀ j, hilbert F j = frobergPredictedHilbert n d r j :=
  ⟨takeForms (forms (Int.castRingHom K ∘ w)) r,
    fun i => forms_homogeneous _ i.val, h.specialize K r⟩

end TruthMines.Results.FrobergIntegralFlags
