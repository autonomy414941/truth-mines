module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.TorusComparison
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Filtration

/-!
# Testing the Hodge filtration on a compact complex torus

A constant form that belongs to F^q up to an exact form belongs to
F^q pointwise. This uses the cohomology of the full smooth quotient
complex and its translation-invariant representative.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus

open TorusHodge TorusHodge.Spectral Forms
open scoped ContDiff Manifold

attribute [local instance] torusChartedSpace torus_isRealManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {k p : ℕ}

local notation "X" => ComplexTorus L
local notation "ins" => DirectSum.of (SmoothForm E X)

theorem invariant_sub_d {a : Alt (k+1) E} (b : SmoothForm E X k)
    (h : InFiltration p (invariant L a - b.exteriorDerivative)) :
    Filtered p a := by
  let t : torusClosedForms L (k+1) := ⟨TorusSmoothForm.constant L _ a,
    TorusSmoothForm.exteriorD_constant L a⟩
  let y := smoothEquiv L k b
  let z : torusClosedForms L (k+1) := ⟨TorusSmoothForm.exteriorD L _ y,
    TorusSmoothForm.exteriorD_squared L y⟩
  have hz : z ∈ torusExactForms L _ := (mem_torusExactForms_succ_iff L _).mpr ⟨y, rfl⟩
  have ht : (torusExactForms L _).mkQ t = torusDeRhamEquiv L _ a := by
    rw [torusDeRhamEquiv_apply, torusDeRhamClass_eq_mkQ_constant]
  have he : (torusDeRhamEquiv L _).symm ((torusExactForms L _).mkQ (t-z)) = a := by
    rw [map_sub, ht, show (torusExactForms L _).mkQ z = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hz, sub_zero, LinearEquiv.symm_apply_apply]
  have hrep : (t-z).val = smoothEquiv L _ (invariant L a - b.exteriorDerivative) := by
    change t.val - TorusSmoothForm.exteriorD L k (smoothEquiv L k b) = _
    rw [← exteriorD]
    rfl
  intro i hi
  let T := (boundedWeight (k := k+1) (E := E) i).restrictScalars ℝ
  have hs (x : E) : T ((t-z).val.lift x) = 0 := by
    rw [hrep, TorusSmoothForm.lift_apply]
    exact (boundedWeight_eq _ _).trans (h (QuotientAddGroup.mk x) _ hi)
  have H := torusDeRhamEquiv_symm_linear_relation L (t-z) T 0 hs
  rw [he] at H
  rw [← boundedWeight_eq]
  exact H

/-- The same test in the total exterior ring. The potential primitive
is allowed to be inhomogeneous. -/
theorem invariant_mod_filtration {a : Alt (k+1) E} (u : SmoothExteriorRing E X)
    (h : FilteredSum p (ins (k+1) (invariant L a) - d u)) : Filtered p a := by
  have H := h (k+1)
  change InFiltration p (DirectSum.component ℝ ℕ (SmoothForm E X) (k+1)
    (ins (k+1) (invariant L a) - smoothExteriorDifferential u)) at H
  rw [map_sub, smoothExteriorComponent_of, smoothExteriorDifferential_component_succ] at H
  simp at H
  exact invariant_sub_d L _ H

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus
