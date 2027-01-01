/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CycleEmbedding
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Length

/-! # Fundamental cycles with their scheme-theoretic multiplicities

The cycle of an arbitrary Noetherian scheme is supported on the generic points
of its irreducible components. Its coefficients are the lengths of their
actual stalks; in particular we do not silently reduce a fibre product.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry Set TopologicalSpace Order Module
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}}

/-- The local ring at a component generic point has Krull dimension zero. -/
theorem coheight_eq_zero_of_component_generic {x : X} (hx : x ∈ genericPoints X) :
    coheight x = 0 := by
  apply coheight_eq_zero.mpr
  intro y hxy
  apply Scheme.le_iff_specializes.mpr
  apply specializes_iff_closure_subset.mpr
  exact hx.2 (isIrreducible_singleton (x := y)).closure
    (Scheme.le_iff_specializes.mp hxy).closure_subset

/-- The length at a component generic point, including its full nilpotent thickness. -/
def genericMultiplicity (X : Scheme.{u}) (x : X) : ℕ :=
  (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat

theorem genericMultiplicity_cast [IsLocallyNoetherian X] {x : X} (hx : x ∈ genericPoints X) :
    (genericMultiplicity X x : ℕ∞) = Module.length (X.presheaf.stalk x) (X.presheaf.stalk x) := by
  have : Ring.KrullDimLE 0 (X.presheaf.stalk x) :=
    krullDimLE_of_coheight_le (by simpa using (coheight_eq_zero_of_component_generic hx).le)
  have : IsArtinianRing (X.presheaf.stalk x) := isArtinianRing_iff_krullDimLE_zero.mpr ‹_›
  exact ENat.natCast_toNat Module.length_ne_top

theorem genericMultiplicity_pos [IsLocallyNoetherian X] {x : X} (hx : x ∈ genericPoints X) :
    0 < genericMultiplicity X x := by
  have h := Module.length_pos (R := X.presheaf.stalk x) (M := X.presheaf.stalk x)
  rw [← genericMultiplicity_cast hx] at h
  exact_mod_cast h

/-- The genuine fundamental algebraic cycle, with the local length at every generic point. -/
def fundamentalCycle (X : Scheme.{u}) [NoetherianSpace X] [IsLocallyNoetherian X] : AlgebraicCycle X ℤ := by
  classical
  let c : X → ℤ := fun x ↦ if x ∈ genericPoints X then (genericMultiplicity X x : ℤ) else 0
  have hc : (Function.support c).Finite :=
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).subset (by
      intro x hx
      by_contra hh
      exact hx (by simp [c,hh]))
  exact (cycleFiniteEquiv X).symm (Finsupp.ofSupportFinite c hc)

theorem fundamentalCycle_apply (X : Scheme.{u}) [NoetherianSpace X] [IsLocallyNoetherian X] (x : X) :
    fundamentalCycle X x = if x ∈ genericPoints X then (genericMultiplicity X x : ℤ) else 0 := by
  classical
  rfl

theorem fundamentalCycle_support (X : Scheme.{u}) [NoetherianSpace X] [IsLocallyNoetherian X] :
    (fundamentalCycle X).support = genericPoints X := by
  classical
  ext x
  change fundamentalCycle X x ≠ 0 ↔ _
  rw [fundamentalCycle_apply]
  by_cases h : x ∈ genericPoints X
  · simp [h,(genericMultiplicity_pos h).ne']
  · simp [h]

/-- For an integral scheme the multiplicity of its unique component is one. -/
theorem genericMultiplicity_of_integral (X : Scheme.{u}) [IsIntegral X] :
    genericMultiplicity X (genericPoint X) = 1 := by
  change (Module.length X.functionField X.functionField).toNat = 1
  rw [Module.length_eq_one]
  rfl

theorem fundamentalCycle_of_integral (X : Scheme.{u}) [IsIntegral X] [NoetherianSpace X] [IsLocallyNoetherian X]
    (x : X) : fundamentalCycle X x = if x = genericPoint X then 1 else 0 := by
  classical
  rw [fundamentalCycle_apply,genericPoints_eq_singleton]
  by_cases h : x = genericPoint X
  · subst x; simp [genericMultiplicity_of_integral]
  · simp [h]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
