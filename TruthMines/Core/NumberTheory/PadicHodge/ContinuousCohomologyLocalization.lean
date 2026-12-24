module

public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCochainDenominator
public import TruthMines.Core.NumberTheory.PadicHodge.ShortComplexLocalization

/-!
# All-degree native continuous cohomology localization

For a compact locally compact topological group, localization of an
equivariant topological lattice map with uniform compact denominators
commutes with genuine continuous cohomology in every degree. The
cochains and differentials here are exactly Mathlib's homogeneous
complex, and the final comparison is with its native topological
homology objects, viewed as modules.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory TopRep ContRepresentation
open scoped nonZeroDivisors TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Forgetting the topology preserves native continuous homology, with
the canonical homology comparison. -/
def nativeAlgebraicContinuousHomologyEquiv {k : Type} [CommRing k] [TopologicalSpace k]
    (X : TopRep k G) (n : ℕ) :
    (continuousCohomology n X : Type) ≃ₗ[k] ((algebraicContinuousCochains X).sc n).homology :=
  (((homogeneousCochains X).sc n).mapHomologyIso
    (forget₂ (TopModuleCat k) (ModuleCat k))).symm.toLinearEquiv

variable {R F : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] [TopologicalSpace R] [TopologicalSpace F]
variable {A : TopRep R G} {B : TopRep F G}
variable (i : (A : Type) →+ B) (hc : Continuous i)
variable (he : ∀ g x, i (A.ρ g x) = B.ρ g (i x))
variable (hs : ∀ (a : R) (x : A), i (a • x) = (algebraMap R F a) • i x)

/-- In each degree take the actual native short-complex map. -/
def continuousScalarShortMap (n : ℕ) :
    (algebraicContinuousCochains A).sc n ⟶
      ((algebraicContinuousCochains B).sc n).map (ModuleCat.restrictScalars (algebraMap R F)) :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℕ) n).map
    (continuousCochainScalarMap i hc he hs)

/-- The coefficient map on a native continuous cohomology class, computed
by sending a cocycle in the canonical kernel/boundary quotient. -/
def continuousCohomologyScalarClass (n : ℕ) (x : continuousCohomology n A) :
    continuousCohomology n B :=
  (nativeAlgebraicContinuousHomologyEquiv B n).symm
    (((algebraicContinuousCochains B).sc n).moduleCatHomologyIso.toLinearEquiv.symm
      (scalarHomologyQuotientMap ((algebraicContinuousCochains A).sc n)
        ((algebraicContinuousCochains B).sc n) (continuousScalarShortMap i hc he hs n)
        (((algebraicContinuousCochains A).sc n).moduleCatHomologyIso.toLinearEquiv
          (nativeAlgebraicContinuousHomologyEquiv A n x))))

variable (hemb : Topology.IsEmbedding i)
variable [CompactSpace G] [LocallyCompactSpace G]
variable (hden : ∀ (D : Type) [TopologicalSpace D] [CompactSpace D]
    (f : D → B), Continuous f → ∃ s : R⁰, ∀ u, ∃ x : A,
      i x = (algebraMap R F (s : R)) • f u)

/-- The full-degree localization theorem for the actual continuous
cohomology objects, where the lattice satisfies the indicated compact
denominator property. -/
def continuousCohomologyLocalization (n : ℕ) :
    F ⊗[R] (continuousCohomology n A : Type) ≃ₗ[F] continuousCohomology n B :=
  ((nativeAlgebraicContinuousHomologyEquiv A n).baseChange R F _ _).trans
    ((scalarShortComplexHomologyEquiv ((algebraicContinuousCochains A).sc n)
      ((algebraicContinuousCochains B).sc n) (continuousScalarShortMap i hc he hs n)
      (homogeneousScalarMap_injective i hc hemb he n)
      (homogeneousScalarMap_injective i hc hemb he ((ComplexShape.up ℕ).next n))
      (homogeneousScalarMap_denominator i hc hemb hden he ((ComplexShape.up ℕ).prev n))
      (homogeneousScalarMap_denominator i hc hemb hden he n)).trans
      (nativeAlgebraicContinuousHomologyEquiv B n).symm)

/-- The localization isomorphism is the canonical extension of the
coefficient map on cohomology classes, not merely an abstract isomorphism. -/
theorem continuousCohomologyLocalization_tmul (n : ℕ) (a : F)
    (x : continuousCohomology n A) :
    continuousCohomologyLocalization i hc he hs hemb hden n (a ⊗ₜ x) =
      a • continuousCohomologyScalarClass i hc he hs n x := by
  simp only [continuousCohomologyLocalization, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul]
  let C := (algebraicContinuousCochains A).sc n
  let D := (algebraicContinuousCochains B).sc n
  let φ := continuousScalarShortMap i hc he hs n
  let y : C.homology := nativeAlgebraicContinuousHomologyEquiv A n x
  let e := (nativeAlgebraicContinuousHomologyEquiv B n).symm
  let q : D.homology := D.moduleCatHomologyIso.toLinearEquiv.symm
    (scalarHomologyQuotientMap C D φ (C.moduleCatHomologyIso.toLinearEquiv y))
  have h := scalarShortComplexHomologyEquiv_tmul C D φ
    (homogeneousScalarMap_injective i hc hemb he n)
    (homogeneousScalarMap_injective i hc hemb he ((ComplexShape.up ℕ).next n))
    (homogeneousScalarMap_denominator i hc hemb hden he ((ComplexShape.up ℕ).prev n))
    (homogeneousScalarMap_denominator i hc hemb hden he n) a y
  exact (congrArg (fun z : D.homology => e z) h).trans (e.map_smul a q)

end TruthMines.Core.NumberTheory.PadicHodge
