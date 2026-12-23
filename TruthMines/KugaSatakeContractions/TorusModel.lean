module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Morphisms
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Realizing a rational weight-one structure as an actual complex torus

Choose complex coordinates for the real scalar extension and an arbitrary
rational basis. Its integral span gives a discrete full lattice in these
coordinates. No assertion of projectivity is built into the definition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace Tori

open TruthMines.Core.Geometry.Hodge
open scoped TensorProduct Manifold ContDiff

variable {H : Type*} [AddCommGroup H] [Module ℚ H]
  {K : Type*} [AddCommGroup K] [Module ℚ K]

abbrev RealSpace (H : Type*) [AddCommGroup H] [Module ℚ H] := ℝ ⊗[ℚ] H

abbrev Coordinates (n : ℕ) := Fin n → ℂ

/-- Complex coordinates in which a given square root of minus one
acts by the standard imaginary unit. -/
structure Model (J : Module.End ℝ (RealSpace H)) where
  n : ℕ
  chart : RealSpace H ≃ₗ[ℝ] Coordinates n
  complex : ∀ v, chart (J v) = Complex.I • chart v
  basis : Module.Basis (Fin (Module.finrank ℚ H)) ℚ H

variable {J : Module.End ℝ (RealSpace H)} {J' : Module.End ℝ (RealSpace K)}

theorem model_exists [FiniteDimensional ℚ H] (J : Module.End ℝ (RealSpace H))
    (h : ∀ v, J (J v) = -v) : Nonempty (Model J) := by
  have he : J * J = -1 := LinearMap.ext h
  let A := Complex.liftAux J he
  let : FiniteDimensional ℝ (RealSpace H) :=
    Module.Finite.of_basis ((Module.finBasis ℚ H).baseChange ℝ)
  let : Module ℂ (RealSpace H) := Module.compHom (RealSpace H) A.toRingHom
  let : IsScalarTower ℝ ℂ (RealSpace H) := IsScalarTower.of_algebraMap_smul (by
    intro t x
    change A (algebraMap ℝ ℂ t) x = t • x
    rw [A.commutes]
    rfl)
  let : FiniteDimensional ℂ (RealSpace H) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let E := (Module.finBasis ℂ (RealSpace H)).equivFun
  have hi (v : RealSpace H) : Complex.I • v = J v := by
    change A Complex.I v = J v
    have hI : A Complex.I = J := by
      change algebraMap ℝ (Module.End ℝ (RealSpace H)) Complex.I.re + Complex.I.im • J = J
      simp
    rw [hI]
  refine ⟨⟨_, E.restrictScalars ℝ, ?_, Module.finBasis ℚ H⟩⟩
  intro v
  change E (J v) = Complex.I • E v
  rw [← hi, map_smul]

namespace Model

variable (M : Model J)

def realBasis : Module.Basis (Fin (Module.finrank ℚ H)) ℝ (Coordinates M.n) :=
  (M.basis.baseChange ℝ).map M.chart

theorem realBasis_apply (i : Fin (Module.finrank ℚ H)) :
    M.realBasis i = M.chart (1 ⊗ₜ[ℚ] M.basis i) := by
  rw [realBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply]

def lattice : Submodule ℤ (Coordinates M.n) := Submodule.span ℤ (Set.range M.realBasis)

instance discrete : DiscreteTopology M.lattice := by
  unfold lattice
  infer_instance

instance full : IsZLattice ℝ M.lattice :=
  ⟨ZSpan.span_top M.realBasis⟩

/-- The quotient complex manifold, using the covering atlas from Core. -/
abbrev torus := ComplexTorus M.lattice

end Model

end Tori

end TruthMines.KugaSatakeContractions
