module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.TorusFiltration
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Trace

/-!
# The scalar curvature pair of a complex torus

The exterior algebra itself, equipped with a closed scalar curvature
of type (1,1), is a curved algebra. There is no integrality condition
or choice of line bundle. The first semiregularity component detects
every invariant (0,2) form whose wedge with that curvature is nonzero.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus

open TorusHodge TorusHodge.Spectral Forms TorusHodgeRiemann
open scoped ContDiff Manifold

attribute [local instance] torusChartedSpace torus_isRealManifold torus_isManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]
  {w : Alt 2 E} (hw : K w = weight 2 1 • w)

local notation "X" => ComplexTorus L
local notation "Ω" => SmoothExteriorRing E X
local notation "ins" => DirectSum.of (SmoothForm E X)

/-- The scalar curved DG-pair of the translation-invariant two-form w. -/
def scalarPair (hw : K w = weight 2 1 • w) : Pair ℂ Ω where
  degree := degree E X
  grading := grading
  D := d
  F := ins 2 (invariant L w)
  leibniz := (deRham E X).leibniz
  square x := by
    have h := (gradedComm (E := E) (M := X)) 2 _ (of_mem (invariant L w)) x
    rw [ite_eq_left (by decide : Even (2:ℤ))] at h
    change smoothExteriorDifferential (smoothExteriorDifferential x) = _
    rw [smoothExteriorDifferential_sq, h, sub_self]
  curvature_closed := by
    change smoothExteriorDifferential (ins 2 (invariant L w)) = _
    rw [smoothExteriorDifferential_of, invariant_closed, map_zero]
  raises := (deRham E X).raises
  curvature := of_mem _
  I := (filtration E X 1).sub
  homogeneous := (filtration E X 1).homogeneous
  stable := (filtration E X 1).stable
  lie n x hx y _ := by
    have h := (gradedComm (E := E) (M := X)) n x hx y
    exact (show x * y - (if Even n then y else (deRham E X).s y) * x ∈
        (filtration E X 1).sub by rw [h, sub_self]; exact Submodule.zero_mem _)
  contains := by
    apply FilteredSum.of_form
    intro x
    rw [invariant_field]
    exact Filtered.of_eigen (by decide : 1 ≤ 2) le_rfl hw

/-- An invariant two-form as a cycle modulo positive holomorphic degree. -/
def twoCycle (z : Alt 2 E) : (scalarPair L hw).lieQuotient.cycles 2 := by
  refine ⟨ins 2 (invariant L z), of_mem _, ?_⟩
  change smoothExteriorDifferential (ins 2 (invariant L z)) ∈ (filtration E X 1).sub
  rw [smoothExteriorDifferential_of, invariant_closed, map_zero]
  exact Submodule.zero_mem _

theorem truncation_le (k : ℕ) : (scalarPair L hw).truncation k ≤ (filtration E X (k+1)).sub := by
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, x, hx, y, rfl⟩
    have h := (gradedComm (E := E) (M := X)) n x hx y
    change x * y - (if Even n then y else (deRham E X).s y) * x ∈ (filtration E X _).sub
    rw [h, sub_self]
    exact Submodule.zero_mem _
  · suffices ∀ n, (scalarPair L hw).I ^ n * ⊤ ≤ (filtration E X n).sub from this _
    intro n
    induction n with
    | zero => exact fun _ _ => FilteredSum.all _
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      intro z hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        change FilteredSum (n+1) (x*y)
        rw [add_comm]
        exact FilteredSum.mul (p := 1) (q := n) hx (ih hy)
      · exact fun _ _ => Submodule.add_mem _

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem wedge_invariant {k l : ℕ} (a : Alt k E) (b : Alt l E) :
    (invariant L a).wedge (invariant L b) = invariant L (wedgeCovector a b) := by
  apply SmoothForm.ext
  funext x
  rw [SmoothForm.wedge_field, invariant_field, invariant_field, invariant_field]
  rfl

variable [IsZLattice ℝ L]

/-- Nonvanishing is tested in the full quotient complex, allowing
arbitrary smooth primitives. -/
theorem sigma_one_ne_zero {z : Alt 2 E} (hz : K z = weight 2 0 • z)
    (hne : wedgeCovector w z ≠ 0) :
    (scalarPair L hw).sigma 1
      ((scalarPair L hw).lieQuotient.toH 2 (twoCycle L hw z)) ≠ 0 := by
  intro h
  rw [Pair.sigma_apply, Nat.factorial_one, Nat.cast_one (R := ℂ), inv_one, one_smul] at h
  obtain ⟨u, _, hu⟩ := (Pair.QuotientData.toH_eq_zero _ _ _).mp h
  have H := truncation_le L hw 1 hu
  change FilteredSum 2 ((ins 2 (invariant L w)) ^ 1 * ins 2 (invariant L z) - d u) at H
  rw [pow_one, smoothExterior_of_mul, wedge_invariant] at H
  have hf := invariant_mod_filtration L (k := 3) (a := wedgeCovector (k := 2) (l := 2) w z) u H
  have he := hf 1 (by decide)
  rw [isolateWeight_eq_of_eigen K 4 1 1 (by decide)
    (Filtered.wedge_eigen (k := 2) (l := 2) (p := 1) (q := 0) hw hz), ite_eq_left rfl] at he
  exact hne he

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus
