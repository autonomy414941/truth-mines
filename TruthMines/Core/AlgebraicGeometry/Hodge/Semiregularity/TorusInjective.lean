module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Nonvanishing
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.TorusRepresentatives

/-!
# A semiregular curved DG-pair on every compact complex torus of dimension at least three

Constant representatives in the quotient by positive holomorphic
degree and Hard Lefschetz give injectivity on the whole obstruction
space. The scalar problem itself is unobstructed by graded
commutativity. The matrix version uses the result to identify the
kernel of the traced component on a genuinely obstructed pair.
The cyclic target is the original one of the curved DG-pair.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus

open TorusHodge TorusHodge.Spectral Forms TorusLefschetz
open scoped ContDiff Manifold

attribute [local instance] torusChartedSpace torus_isRealManifold torus_isManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

local notation "X" => ComplexTorus L
local notation "ins" => DirectSum.of (SmoothForm E X)

theorem twoCycle_surjective {w : Alt 2 E} (hw : K w = weight 2 1 • w)
    (x : (scalarPair L hw).lieQuotient.H 2) :
    ∃ z : Alt 2 E, K z = weight 2 0 • z ∧
      (scalarPair L hw).lieQuotient.toH 2 (twoCycle L hw z) = x := by
  let Q := (scalarPair L hw).lieQuotient
  obtain ⟨y, hy⟩ : ∃ y : Q.cycles 2, Q.toH 2 y = x := Submodule.mkQ_surjective _ x
  obtain ⟨a, ha⟩ : ∃ a : SmoothForm E X 2, y.val = ins 2 a := by
    have hd : y.val ∈ degree E X 2 := y.property.1
    rcases hd with hy | ⟨k, a, hk, h⟩
    · exact ⟨0, hy.trans (map_zero _).symm⟩
    obtain rfl : k = 2 := by omega
    exact ⟨a, h⟩
  have hd : InFiltration 1 a.exteriorDerivative := by
    have hd : FilteredSum 1 (smoothExteriorDifferential y.val) := y.property.2
    rw [ha, smoothExteriorDifferential_of] at hd
    have H := hd 3
    rw [smoothExteriorComponent_of] at H
    simpa using H
  obtain ⟨z, b, hz, hb⟩ := invariant_representative L (k := 1) a hd
  refine ⟨z, hz, ?_⟩
  change Q.toH 2 _ = x
  rw [← hy]
  symm
  rw [← sub_eq_zero, ← map_sub]
  refine (Q.toH_eq_zero _ _).mpr ⟨ins 1 b, of_mem _, ?_⟩
  change FilteredSum 1 (y.val - ins 2 (invariant L z) - smoothExteriorDifferential (ins 1 b))
  rw [ha, smoothExteriorDifferential_of, ← (ins 2).map_sub a (invariant L z),
    ← (ins 2).map_sub _ b.exteriorDerivative]
  exact FilteredSum.of_form hb

/-- Injectivity in positive weight on the full cohomology group, with
no restriction on smooth representatives or primitives. -/
theorem sigma_one_injective {n : ℕ} (B : Module.Basis (Fin n) ℂ E) (hn : 3 ≤ n) :
    Function.Injective ((scalarPair L (flatOmega_type11 B)).sigma 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z, hz, rfl⟩ := twoCycle_surjective L (flatOmega_type11 B) x
  by_cases h : z = 0
  · subst z
    have e : twoCycle L (flatOmega_type11 B) 0 = 0 := by
      apply Subtype.ext
      change ins 2 (invariant L 0) = 0
      rw [invariant, map_zero, map_zero, map_zero]
    rw [e, map_zero]
  · exact (detects_invariant B L hn hz h hx).elim

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus
