/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TupleCoefficientFunctor

/-! Inner conjugations act trivially on native continuous cohomology:
equivariant homogeneous tuples turn conjugation into right translation,
which is connected to the identity by the existing simplex prism. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Inner conjugation is the usual continuous monoid homomorphism. -/
def continuousConjugation (t : G) : G →ₜ* G :=
  ⟨(MulAut.conj t).toMonoidHom, (continuous_const.mul continuous_id).mul continuous_const⟩

@[simp] theorem continuousConjugation_apply (t x : G) :
    continuousConjugation t x = t*x*t⁻¹ := rfl

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

/-- The intertwiner for the inner conjugation, given by the inverse action. -/
def innerConjugationCoefficient (A : Rep.{u} k G) (t : G) :
    Rep.res (continuousConjugation t : G →* G) A ⟶ A :=
  Rep.ofHom {
    toLinearMap := A.ρ t⁻¹
    isIntertwining' := fun g => by
      ext x
      change (A.ρ t⁻¹ * A.ρ (t*g*t⁻¹)) x = (A.ρ g * A.ρ t⁻¹) x
      rw [← map_mul, ← map_mul]
      simp [mul_assoc] }

variable [LocallyCompactSpace G]

set_option backward.isDefEq.respectTransparency false in
/-- On the actual native continuous cohomology groups, the composite
of conjugation and the inverse coefficient action is the identity. -/
theorem nativeContinuousInnerConjugation (A : Rep.{u} k G) (t : G) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep A)) :
    ContinuousCohomology.map (continuousConjugation t)
      (discreteTopHom (innerConjugationCoefficient A t)) n x = x := by
  let f : G → G := fun g => g*t⁻¹
  have hf : Continuous f := continuous_id.mul continuous_const
  have he (g x : G) : f (g • x) = g • f x := mul_assoc _ _ _
  have hmap : nativeContinuousTupleMap (continuousConjugation t)
      (innerConjugationCoefficient A t) = equivariantTupleComplexMap A f hf he := by
    ext m : 1
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    rw [nativeContinuousTupleMap_eval]
    change A.ρ t⁻¹ (c.val (fun i => t*(v i)*t⁻¹)) = c.val (fun i => v i*t⁻¹)
    have h : (fun i => t*(v i)*t⁻¹) = fun i => t • (v i*t⁻¹) :=
      funext fun i => mul_assoc _ _ _
    rw [h,c.prop.2]
    change (A.ρ t⁻¹ * A.ρ t) _ = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have hh := (equivariantTupleComplexHomotopy A f id hf continuous_id he
    (fun _ _ => rfl)).homologyMap_eq n
  rw [equivariantTupleComplexMap_id, homologyMap_id] at hh
  apply (nativeContinuousTupleCohomologyEquiv A n).injective
  rw [nativeContinuousTupleCohomologyEquiv_map, hmap, hh]
  rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
