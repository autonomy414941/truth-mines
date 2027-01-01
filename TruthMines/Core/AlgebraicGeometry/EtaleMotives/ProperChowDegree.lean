/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperCurvePrincipalDegree

/-! # Degree on the actual zero-dimensional Chow group of a proper scheme
The map is defined using the canonical dimension function over the field and
Mathlib's residue-degree-weighted sum. It annihilates the full rational
equivalence subgroup, not just a list of principal divisors. The ambient
scheme is not required to be reduced, irreducible, geometrically connected,
smooth, or projective. -/

@[expose] public noncomputable section
open Classical _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
set_option backward.isDefEq.respectTransparency false

/-- Native residue-weighted degree equals the structural pushforward
evaluated at the only point, on every homogeneous zero cycle. -/
theorem degree_eq_pointPush (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s]
    (c : degreeCycles (.ofField s) 0) :
    AlgebraicCycle.degree s c.1 = toPointPush s c.1 default := by
  apply AlgebraicCycle.degree_eq_map_of_unique
  intro x hx _
  exact ((mem_degreeCycles _ _ _).mp c.2 x hx).trans (point_dim K _).symm

/-- Proper structural pushforward annihilates every zero-dimensional
rational equivalence generator, via its actual integral curve. -/
theorem degree_divisor_zero (s : X ⟶ Spec (.of K)) [IsProper s]
    (W : IntegralSubscheme X) (d : (CycleDimensionFunction.ofField s).dim
      (W.inclusion (genericPoint W.carrier)) = 0 + 1) (z : W.carrier.functionField) :
    AlgebraicCycle.degree s (W.divisor z) = 0 := by
  let c := W.divisorInDegree (.ofField s) 0 d z
  have hcurve : (CycleDimensionFunction.ofField (W.inclusion ≫ s)).dim (genericPoint W.carrier) = 1 := by
    rw [← ofField_onClosed W.inclusion s]
    change (CycleDimensionFunction.ofField s).dim (W.inclusion (genericPoint W.carrier)) = 1
    simpa using d
  have hp := proper_curve_principal_push_zero (W.inclusion ≫ s) hcurve z
  have hW := push_closed_principal s W z
  have hh := toPointPush_comp W.inclusion s (principalCycle z)
  rw [hW,hp] at hh
  exact (degree_eq_pointPush s c).trans (congrArg (fun t : AlgebraicCycle (Spec (.of K)) ℤ ↦ t default) hh)

/-- The degree homomorphism on the genuine Chow group for an arbitrary proper
scheme of finite type over an arbitrary field (Stacks 0AZ1). -/
def chowDegree (s : X ⟶ Spec (.of K)) [IsProper s] : ChowGroup (.ofField s) 0 →+ ℤ :=
  ChowGroup.lift _ _ ((AlgebraicCycle.degree s).comp (degreeCycles (.ofField s) 0).subtype)
    (fun W d z _ ↦ degree_divisor_zero s W d z)

@[simp] theorem chowDegree_mk (s : X ⟶ Spec (.of K)) [IsProper s] (c : degreeCycles (.ofField s) 0) :
    chowDegree s (QuotientAddGroup.mk' _ c) = AlgebraicCycle.degree s c.1 := rfl

/-- Evaluating the genuine degree on a cycle is the sum of local
multiplicities times the actual residue-field extension degrees. -/
theorem chowDegree_eq_finsum (s : X ⟶ Spec (.of K)) [IsProper s] (c : degreeCycles (.ofField s) 0) :
    chowDegree s (QuotientAddGroup.mk' _ c) = ∑ᶠ x, s.residueDegree x • c.1 x := rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
