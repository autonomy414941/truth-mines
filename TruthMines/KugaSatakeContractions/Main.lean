module

public import TruthMines.KugaSatakeContractions.AnalyticActions

/-!
# Trace contractions of holomorphic maps between Kuga–Satake tori

Let V and W be rational polarized structures of K3 type with no rational
(1,1) classes. Fix any two nonisotropic auxiliary vectors. We prove that
the rational Hodge morphisms V → W, viewed as pairings, are exactly the
span of traces of the two prescribed Kuga–Satake tensors composed with
holomorphic group homomorphisms between their actual complex tori.

The two tori can be formed with arbitrary marked rational lattices.
The theorem uses neither a Hodge similarity hypothesis nor a prior
identification of the vector spaces. The underlying tensor identity
for a Hodge isomorphism holds even in the presence of (1,1) classes.

The closest comparison is M. Varesco, *Hodge similarities, algebraic
classes, and Kuga–Satake varieties*, Math. Z. 305 (2023), Proposition 3.1
and Section 4. The real quadratic twist question is discussed in
B. van Geemen, *Real multiplication on K3 surfaces and Kuga Satake
varieties*, Sections 7.8 and 7.10. Our statements concern exact tensors
and complex tori. They make no assumption or claim about cycle classes.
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

variable [FiniteDimensional ℚ V] {e : V} {d : W}

/-- An arbitrary Hodge isomorphism takes the prescribed tensor to a sum
of terms using only holomorphic homomorphisms on the weight-one sides.
The input in each generator is exactly x. -/
theorem isomorphism_compatibility
    (hp : P.NegativeComplement) (ht : T.NegativeComplement)
    (M : KSTorus P) (N : KSTorus T) (he : q e ≠ 0) (d : W)
    (f : V ≃ₗ[ℚ] W) (hf : HodgeMap P T f.toLinearMap) :
    (fun x => Spin.kappa r d (f x)) ∈ analyticSpan M N e := by
  rw [analytic_span_eq]
  exact through_iso f hf hp ht he d

variable [FiniteDimensional ℚ W]

/-- Every Hodge morphism between the two transcendental structures
can be recovered from the two fixed tensors using holomorphic group
homomorphisms of complex tori. Every such contraction is a Hodge
morphism under the polar pairing. -/
theorem hodge_contractions
    (hp : P.NegativeComplement) (ht : T.NegativeComplement)
    (hp' : P.Full) (ht' : T.Full)
    (M : KSTorus P) (N : KSTorus T) (he : q e ≠ 0) (hd : r d ≠ 0) (b : V → W → ℚ) :
    b ∈ analyticPairings M N e d ↔
      ∃ f : V →ₗ[ℚ] W, HodgeMap P T f ∧ b = fun x y => QuadraticMap.polar r (f x) y := by
  rw [analytic_pairings_eq]
  exact contraction_space hp ht hp' ht' he hd

/-- The criterion on the uncontracted tensor is equivalent to the
criterion on pairings and to the usual Hodge condition itself. -/
theorem hodge_iff_tensor
    (hp : P.NegativeComplement) (ht : T.NegativeComplement)
    (hp' : P.Full) (ht' : T.Full)
    (M : KSTorus P) (N : KSTorus T) (he : q e ≠ 0) (hd : r d ≠ 0) (f : V →ₗ[ℚ] W) :
    (HodgeMap P T f ↔ (fun x => Spin.kappa r d (f x)) ∈ analyticSpan M N e) ∧
    (HodgeMap P T f ↔ (fun x y => QuadraticMap.polar r (f x) y) ∈ analyticPairings M N e d) := by
  rw [analytic_span_eq, analytic_pairings_eq]
  exact characterize hp ht hp' ht' he hd f

end KS

end TruthMines.KugaSatakeContractions
