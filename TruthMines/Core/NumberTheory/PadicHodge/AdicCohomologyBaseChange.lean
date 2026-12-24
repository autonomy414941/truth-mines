module

public import TruthMines.Core.NumberTheory.PadicHodge.AdicFiniteFreeLattice
public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCohomologyLocalization
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Continuous adic cohomology commutes with rationalization

For an arbitrary finite free integral adic representation of a compact
locally compact group, with the usual topology, rationalization of its
native continuous cohomology in every degree agrees with continuous
cohomology of the rational tensor representation. No basis occurs in the
resulting map or in the statement.

Reference: Neukirch--Schmidt--Wingberg, *Cohomology of Number Fields*,
2.7.11 (the localization comparison for adic coefficients).
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic TensorProduct nonZeroDivisors
open CategoryTheory TopRep ContRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] (ℓ : ℕ) [Fact ℓ.Prime]
  (T : TopRep ℤ_[ℓ] G)
  [Module.Free ℤ_[ℓ] (T : Type)] [Module.Finite ℤ_[ℓ] (T : Type)]
  [IsModuleTopology ℤ_[ℓ] (T : Type)]

/-- An integral basis gives a continuous integral coordinate system
for the usual finite free module topology. -/
def adicFiniteFreeCoordinate :
    (T : Type) ≃L[ℤ_[ℓ]] (Module.Free.ChooseBasisIndex ℤ_[ℓ] (T : Type) → ℤ_[ℓ]) := by
  let q := (Module.Free.chooseBasis ℤ_[ℓ] (T : Type)).equivFun
  exact {q with continuous_toFun := IsModuleTopology.continuous_of_linearMap q.toLinearMap
                continuous_invFun := IsModuleTopology.continuous_of_linearMap q.symm.toLinearMap}

theorem adicFiniteFreeInclusion_isEmbedding :
    Topology.IsEmbedding (adicRationalInclusion ℓ T) :=
  adicRationalInclusion_isEmbedding ℓ T (adicFiniteFreeCoordinate ℓ T)

/-- The tensor representation of a jointly continuous integral lattice
representation remains jointly continuous. -/
theorem adicFiniteFreeRationalRep_action_continuous [TopologicalSpace G]
    (hact : Continuous (fun z : G × T => T.ρ z.1 z.2)) :
    Continuous (fun z : G × adicRationalRep ℓ T => (adicRationalRep ℓ T).ρ z.1 z.2) :=
  adicRationalRep_action_continuous ℓ T (adicFiniteFreeCoordinate ℓ T) hact

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [Module.Free ℤ_[ℓ] (T : Type)] [Module.Finite ℤ_[ℓ] (T : Type)]
  [IsModuleTopology ℤ_[ℓ] (T : Type)] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Scalar compatibility of the canonical inclusion. -/
theorem adicRationalInclusion_smul (a : ℤ_[ℓ]) (x : T) :
    adicRationalInclusion ℓ T (a • x) =
      (algebraMap ℤ_[ℓ] ℚ_[ℓ] a) • adicRationalInclusion ℓ T x := by
  rw [map_smul, algebraMap_smul]

/-- The map on native continuous cohomology induced by the actual
integral-to-rational coefficient inclusion. -/
def adicCohomologyInclusion (n : ℕ) (x : continuousCohomology n T) :
    continuousCohomology n (adicRationalRep ℓ T) :=
  continuousCohomologyScalarClass (adicRationalInclusion ℓ T).toAddMonoidHom
    (adicFiniteFreeInclusion_isEmbedding ℓ T).continuous
    (adicRationalInclusion_equivariant ℓ T) (adicRationalInclusion_smul ℓ T) n x

variable [CompactSpace G] [LocallyCompactSpace G]

/-- For every degree, the canonical map is an isomorphism from the
rationalization of integral continuous cohomology to the actual
continuous cohomology of the rational representation. -/
def adicContinuousCohomologyBaseChange (n : ℕ) :
    ℚ_[ℓ] ⊗[ℤ_[ℓ]] (continuousCohomology n T : Type) ≃ₗ[ℚ_[ℓ]]
      continuousCohomology n (adicRationalRep ℓ T) :=
  continuousCohomologyLocalization (adicRationalInclusion ℓ T).toAddMonoidHom
    (adicFiniteFreeInclusion_isEmbedding ℓ T).continuous
    (adicRationalInclusion_equivariant ℓ T) (adicRationalInclusion_smul ℓ T)
    (adicFiniteFreeInclusion_isEmbedding ℓ T)
    (fun _D _ _ f hf => adicRational_uniform_denominator ℓ T (adicFiniteFreeCoordinate ℓ T) f hf) n

/-- The comparison sends a pure tensor to the scalar multiple of the
image of its integral cohomology class. -/
theorem adicContinuousCohomologyBaseChange_tmul (n : ℕ) (a : ℚ_[ℓ])
    (x : continuousCohomology n T) :
    adicContinuousCohomologyBaseChange ℓ T n (a ⊗ₜ x) =
      a • adicCohomologyInclusion ℓ T n x := by
  exact continuousCohomologyLocalization_tmul _ _ _ _ _ _ n a x

/-- Specialization to the actual absolute Galois group of any field,
equipped with the Krull topology. -/
def absoluteAdicCohomologyBaseChange (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    (U : TopRep ℤ_[p] Gal(SeparableClosure K/K))
    [Module.Free ℤ_[p] (U : Type)] [Module.Finite ℤ_[p] (U : Type)]
    [IsModuleTopology ℤ_[p] (U : Type)] (n : ℕ) :
    ℚ_[p] ⊗[ℤ_[p]] (continuousCohomology n U : Type) ≃ₗ[ℚ_[p]]
      continuousCohomology n (adicRationalRep p U) :=
  adicContinuousCohomologyBaseChange p U n

end TruthMines.Core.NumberTheory.PadicHodge
