module

public import TruthMines.KugaSatakeContractions.Marking

/-!
# The action of actual holomorphic torus homomorphisms

The lift theorem for the complex covering atlas supplies a continuous
complex-linear map of the covering spaces. Its action on the lattices
determines a unique rational map, which intertwines the complex structures.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace Tori

open TruthMines.Core.Geometry.Hodge
open scoped TensorProduct Manifold ContDiff

variable {H : Type*} [AddCommGroup H] [Module ℚ H]
  {K : Type*} [AddCommGroup K] [Module ℚ K]

variable {J : Module.End ℝ (RealSpace H)} {J' : Module.End ℝ (RealSpace K)}

namespace Model

variable (M : Model J) (N : Model J')

/-- An analytic additive map on the quotient manifolds themselves.
No rational action or prescribed linear lift is part of the data. -/
structure Hom where
  map : M.torus →+ N.torus
  analytic : let _ := torusChartedSpace M.lattice
             let _ := torusChartedSpace N.lattice
             ContMDiff 𝓘(ℂ, Coordinates M.n) 𝓘(ℂ, Coordinates N.n) ω map

variable {M N}

namespace Hom

theorem lift_exists (f : M.Hom N) :
    ∃! A : Coordinates M.n →L[ℂ] Coordinates N.n,
      (∀ x ∈ M.lattice, A x ∈ N.lattice) ∧
        ∀ x, f.map (QuotientAddGroup.mk x) = f.map 0 + QuotientAddGroup.mk (A x) :=
  torus_analytic_affine M.lattice N.lattice f.map f.analytic

def lift (f : M.Hom N) : Coordinates M.n →L[ℂ] Coordinates N.n := f.lift_exists.exists.choose

theorem lift_lattice (f : M.Hom N) (x : Coordinates M.n) (hx : x ∈ M.lattice) :
    f.lift x ∈ N.lattice := f.lift_exists.exists.choose_spec.1 x hx

theorem lift_projection (f : M.Hom N) (x : Coordinates M.n) :
    f.map (QuotientAddGroup.mk x) = QuotientAddGroup.mk (f.lift x) := by
  have he : f.map (QuotientAddGroup.mk x) = f.map 0 + QuotientAddGroup.mk (f.lift x) :=
    f.lift_exists.exists.choose_spec.2 x
  rwa [map_zero, zero_add] at he

theorem action_exists (f : M.Hom N) :
    ∃ L : H →ₗ[ℚ] K, ∀ z, N.chart (L.baseChange ℝ z) = f.lift (M.chart z) := by
  choose v hv using fun i => N.lattice_rational (f.lift_lattice _ (M.mark_mem i))
  let L : H →ₗ[ℚ] K := M.basis.constr ℚ v
  have he : N.chart.toLinearMap.comp (L.baseChange ℝ) =
      (f.lift.restrictScalars ℝ).toLinearMap.comp M.chart.toLinearMap := by
    apply (M.basis.baseChange ℝ).ext
    intro i
    rw [Module.Basis.baseChange_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
    change N.mark (L (M.basis i)) = f.lift (M.mark (M.basis i))
    rw [show L (M.basis i) = v i from M.basis.constr_basis ℚ v i, hv]
  exact ⟨L, fun z => DFunLike.congr_fun he z⟩

/-- The induced rational map in the marked lattices. -/
def action (f : M.Hom N) : H →ₗ[ℚ] K := f.action_exists.choose

theorem action_real (f : M.Hom N) (z : RealSpace H) :
    N.chart (f.action.baseChange ℝ z) = f.lift (M.chart z) :=
  f.action_exists.choose_spec z

theorem action_mark (f : M.Hom N) (v : H) : N.mark (f.action v) = f.lift (M.mark v) := by
  have he := f.action_real (1 ⊗ₜ[ℚ] v)
  rw [LinearMap.baseChange_tmul] at he
  exact he

theorem action_commutes (f : M.Hom N) (z : RealSpace H) :
    f.action.baseChange ℝ (J z) = J' (f.action.baseChange ℝ z) := by
  apply N.chart.injective
  rw [action_real, M.complex, N.complex, action_real, map_smul]

end Hom

end Model

end Tori

end TruthMines.KugaSatakeContractions
