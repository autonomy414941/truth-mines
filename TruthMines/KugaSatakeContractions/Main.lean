module

public import TruthMines.KugaSatakeContractions.AnalyticActions
public import Mathlib.Tactic.TFAE

/-!
# The isogeny orbit of the Kuga–Satake tensor

Let V and W be rational polarized structures of K3 type with no rational
(1,1) classes. Fix any two nonisotropic auxiliary vectors. We prove that
the rational Hodge morphisms V → W, viewed as pairings, are exactly the
rational span of trace pairings between the second tensor and conjugates
of the first tensor by individual holomorphic isogenies. The same space
is obtained by testing membership of the uncontracted tensor in the
simultaneous conjugation span.

The two tori can be formed with arbitrary marked rational lattices.
Each frame orients its positive plane with the line spanned by x + i y
of type (2,0). Mathlib uses the full polar form. Our normalization is
2 tr(κ_r(d,x) κ_r(d,y)) = r(d) polar_r(x,y) dim C⁺(r).
There is no assumption of a similarity or prior identification of V and W.

The closest comparison is M. Varesco, *Hodge similarities, algebraic
classes, and Kuga–Satake varieties*, Math. Z. 305 (2023), Proposition 3.1
and Section 4. The real quadratic twist question is discussed in
B. van Geemen, *Real multiplication on K3 surfaces and Kuga Satake
varieties*, Sections 7.8 and 7.10. For the corestricted algebra, see U. Schlickewei,
*The Hodge conjecture for self-products of certain K3 surfaces*, Theorem
3.3.1. Our statements concern exact tensors and complex tori.
They make no assumption or claim about cycle classes.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

open Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ W] {e : V} {d : W}

/-- The full Hom space as a space of pairings, with equivalent tests by
simultaneous conjugates of the prescribed tensor and by trace contractions.
In each generator the same isogeny and its rational inverse act at every x.
Choices of the two frames, lattices and auxiliaries are independent. -/
theorem hodge_contractions
    (hp : P.NegativeComplement) (ht : T.NegativeComplement)
    (hp' : P.Full) (ht' : T.Full)
    (M : KSTorus P) (N : KSTorus T) (he : q e ≠ 0) (hd : r d ≠ 0) (b : V → W → ℚ) :
    List.TFAE [
      ∃ f : V →ₗ[ℚ] W, HodgeMap P T f ∧ b = fun x y => QuadraticMap.polar r (f x) y,
      ∃ f : V →ₗ[ℚ] W, (fun x => Spin.kappa r d (f x)) ∈ analyticSpan M N e ∧
        b = fun x y => QuadraticMap.polar r (f x) y,
      b ∈ analyticPairings M N e d] := by
  rw [analytic_span_eq, analytic_pairings_eq]
  tfae_have 1 ↔ 2 := exists_congr fun f =>
    and_congr (characterize hp ht hp' ht' he hd f).1 Iff.rfl
  tfae_have 3 ↔ 1 := contraction_space hp ht hp' ht' he hd
  tfae_finish

end KS

end TruthMines.KugaSatakeContractions
