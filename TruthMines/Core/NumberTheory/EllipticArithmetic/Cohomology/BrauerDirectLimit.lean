/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.AbsoluteBrauer
public import Mathlib.Algebra.Colimit.Module

/-!
# Continuous cohomological Brauer groups as a directed limit

Milne, *Class Field Theory*, II Proposition 4.2 and Proposition 1.34,
specialized to the degree-two cohomology of algebraic-closure units.
The actual finite Galois intermediate fields form the directed index
set, and the transition maps are the native relative inflations. Their
direct limit is canonically the Mathlib continuous degree-two group,
with injective finite-stage maps.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped Classical

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open CategoryTheory Rep TopRep groupCohomology
open AbsoluteUnits FiniteRepresentation AbsoluteInflation StageInflationNaturality

variable (B : Type) [Field B] [CharZero B]

/-- Degree-two unit cohomology of an actual finite Galois intermediate field. -/
abbrev relativeBrauerStage (E : Stage B) : Type := ↥(H2 (finiteStageUnitRep E))

/-- Transition by the actual Galois restriction and coefficient inclusion. -/
abbrev relativeBrauerTransition (E F : Stage B) (h : E ≤ F) :
    relativeBrauerStage B E →ₗ[ℤ] relativeBrauerStage B F :=
  (relativeStageH2Inflation h).hom

instance : DirectedSystem (relativeBrauerStage B)
    (fun {E F} h => (relativeBrauerTransition B E F h : relativeBrauerStage B E → relativeBrauerStage B F)) where
  map_self := by
    intro E x
    apply stageH2Inflation_injective E
    exact stageH2Inflation_naturality (le_refl E) x
  map_map := by
    intro G F E hEF hFG x
    apply stageH2Inflation_injective G
    change stageH2Inflation G (relativeStageH2Inflation hFG (relativeStageH2Inflation hEF x)) =
      stageH2Inflation G (relativeStageH2Inflation (hEF.trans hFG) x)
    rw [stageH2Inflation_naturality, stageH2Inflation_naturality,
      stageH2Inflation_naturality]

/-- Direct limit over the finite Galois subfields of the fixed algebraic closure. -/
abbrev relativeBrauerLimit :=
  Module.DirectLimit (relativeBrauerStage B) (relativeBrauerTransition B)

/-- The unique map induced by all actual relative-to-absolute inflations. -/
def relativeBrauerLimitMap :
    relativeBrauerLimit B →+ continuousCohomology 2 (AbsoluteUnitTop B) :=
  (Module.DirectLimit.lift ℤ (Stage B) (relativeBrauerStage B) (relativeBrauerTransition B)
    (fun E => stageH2Inflation E) (fun _ _ h x => stageH2Inflation_naturality h x)).toAddMonoidHom

/-- The continuous cohomological Brauer group is the actual filtered direct
limit of the finite relative groups. This comparison is the native
inflation, not an abstract isomorphism of underlying groups. -/
def relativeBrauerLimitEquiv :
    relativeBrauerLimit B ≃+ continuousCohomology 2 (AbsoluteUnitTop B) := by
  refine AddEquiv.ofBijective (relativeBrauerLimitMap B) ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨E, a, b, ha, hb⟩ := Module.DirectLimit.exists_of₂ x y
    rw [← ha, ← hb] at h ⊢
    have hEq : stageH2Inflation E a = stageH2Inflation E b := by
      simpa [relativeBrauerLimitMap] using h
    rw [stageH2Inflation_injective E hEq]
  · intro x
    obtain ⟨E, y, hy⟩ := absoluteH2_exists_relative x
    refine ⟨Module.DirectLimit.of ℤ (Stage B) (relativeBrauerStage B)
      (relativeBrauerTransition B) E y, ?_⟩
    simpa [relativeBrauerLimitMap] using hy

/-- On every finite-stage representative, the comparison is precisely the
native cochain-induced inflation. -/
theorem relativeBrauerLimitEquiv_of (E : Stage B) (x : relativeBrauerStage B E) :
    relativeBrauerLimitEquiv B
      (Module.DirectLimit.of ℤ (Stage B) (relativeBrauerStage B)
        (relativeBrauerTransition B) E x) = stageH2Inflation E x := by
  change relativeBrauerLimitMap B _ = _
  simp [relativeBrauerLimitMap]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
