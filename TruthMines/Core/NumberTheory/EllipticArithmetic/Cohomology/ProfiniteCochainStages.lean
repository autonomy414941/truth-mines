/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteResolutionFunctions
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteStageCochains

/-!
# The genuine finite quotient stages of continuous cochains

Inflation from the actual finite quotients G/N with the actual fixed
coefficient modules is an injective map of the Mathlib homogeneous
cochain complexes. Every native continuous cochain over a compact
profinite group with discrete coefficients occurs in such a stage.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteTuples

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Quotients by open normal subgroups have the native discrete quotient
group topology. -/
instance openNormalQuotientDiscrete (N : OpenNormalSubgroup G) :
    DiscreteTopology (G ⧸ N.toSubgroup) :=
  inferInstanceAs (DiscreteTopology (G ⧸ N.toOpenSubgroup.toSubgroup))

/-- In the compact case the actual open-normal quotient is finite. -/
theorem openNormalQuotient_finite [CompactSpace G] (N : OpenNormalSubgroup G) :
    Finite (G ⧸ N.toSubgroup) :=
  N.toSubgroup.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen

/-- The genuine continuous group projection to the quotient. -/
abbrev openNormalProjection (N : OpenNormalSubgroup G) :
    G →ₜ* G ⧸ N.toSubgroup :=
  ⟨QuotientGroup.mk' N.toSubgroup, QuotientGroup.continuous_mk⟩

/-- When M ⊆ N the finer quotient projects to the coarser quotient. -/
def openNormalTransition (N M : OpenNormalSubgroup G) (h : M ≤ N) :
    G ⧸ M.toSubgroup →ₜ* G ⧸ N.toSubgroup :=
  ⟨QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id G)
    (by exact h), continuous_of_discreteTopology⟩

@[simp] theorem openNormalTransition_projection (N M : OpenNormalSubgroup G)
    (h : M ≤ N) (g : G) :
    openNormalTransition N M h (openNormalProjection M g) = openNormalProjection N g := rfl

variable (A : Rep.{u} k G)

/-- The actual fixed-coefficient representation on the quotient. -/
abbrev finiteQuotientRep (N : OpenNormalSubgroup G) :=
  A.quotientToInvariants N.toSubgroup

/-- The actual fixed-coefficient inclusion into the original module. -/
abbrev finiteQuotientIncl (N : OpenNormalSubgroup G) :
    Rep.res (openNormalProjection N : G →* G ⧸ N.toSubgroup)
      (finiteQuotientRep A N) ⟶ A :=
  Rep.ofHom (A.ρ.quotientToInvariants_lift N.toSubgroup)

/-- Inclusion of fixed coefficients from an earlier to a finer stage,
equivariant with respect to the actual quotient transition. -/
def finiteQuotientCoeffTransition (N M : OpenNormalSubgroup G) (h : M ≤ N) :
    Rep.res (openNormalTransition N M h : G ⧸ M.toSubgroup →* G ⧸ N.toSubgroup)
      (finiteQuotientRep A N) ⟶ finiteQuotientRep A M :=
  Rep.ofHom {
    toLinearMap := Submodule.inclusion (by
      intro x hx g
      exact hx ⟨g.val, h g.prop⟩)
    isIntertwining' := fun q => QuotientGroup.induction_on q fun g => by
      ext x
      rfl }

abbrev finiteQuotientTop (N : OpenNormalSubgroup G) :=
  discreteTopRep (finiteQuotientRep A N)

/-- Inflation into the native continuous homogeneous complex. -/
abbrev finiteQuotientCochainIncl (N : OpenNormalSubgroup G) :=
  ContinuousCohomology.cochainsMap (openNormalProjection N)
    (discreteTopHom (finiteQuotientIncl A N))

/-- The native cochain transition between two genuine finite stages. -/
abbrev finiteQuotientCochainTransition (N M : OpenNormalSubgroup G) (h : M ≤ N) :=
  ContinuousCohomology.cochainsMap (openNormalTransition N M h)
    (discreteTopHom (finiteQuotientCoeffTransition A N M h))

/-- Every stage resolution inclusion is injective, since every quotient
tuple has a lift and the fixed-coefficient map is injective. -/
theorem finiteQuotientResolutionIncl_injective (N : OpenNormalSubgroup G) (n : ℕ) :
    Function.Injective ((resolutionMap (openNormalProjection N)
      (discreteTopHom (finiteQuotientIncl A N)) n).hom) := by
  intro x y h
  apply resolutionTupleEval_injective
  funext v
  let g : Fin n → G := fun i =>
    (QuotientGroup.mk'_surjective N.toSubgroup (v i)).choose
  have hg : openNormalProjection N ∘ g = v := funext fun i =>
    (QuotientGroup.mk'_surjective N.toSubgroup (v i)).choose_spec
  have e := congrArg (fun z : resolutionX (discreteTopRep A) n =>
    resolutionTupleEval (discreteTopRep A) n z g) h
  rw [resolutionTupleEval_map, resolutionTupleEval_map, hg] at e
  exact Subtype.ext e

theorem finiteQuotientCochainIncl_injective (N : OpenNormalSubgroup G) (n : ℕ) :
    Function.Injective ((finiteQuotientCochainIncl A N).f n) := by
  intro x y h
  apply Subtype.ext
  apply finiteQuotientResolutionIncl_injective A N (n+1)
  exact congrArg Subtype.val h

/-- The native stage cochain map into the original representation
commutes with refinement. -/
theorem finiteQuotientCochain_compatible (N M : OpenNormalSubgroup G) (h : M ≤ N) :
    finiteQuotientCochainTransition A N M h ≫ finiteQuotientCochainIncl A M =
      finiteQuotientCochainIncl A N := by
  ext n : 1
  ext : 1
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply resolutionTupleEval_injective
  funext v
  change resolutionTupleEval (discreteTopRep A) (n+1)
      ((resolutionMap (openNormalProjection M) (discreteTopHom (finiteQuotientIncl A M)) (n+1)).hom
        ((resolutionMap (openNormalTransition N M h)
          (discreteTopHom (finiteQuotientCoeffTransition A N M h)) (n+1)).hom x.val)) v =
    resolutionTupleEval (discreteTopRep A) (n+1)
      ((resolutionMap (openNormalProjection N) (discreteTopHom (finiteQuotientIncl A N)) (n+1)).hom x.val) v
  rw [resolutionTupleEval_map, resolutionTupleEval_map, resolutionTupleEval_map]
  rfl

section Compact

variable [CompactSpace G] [ZeroDimensionalSpace G] [LocallyCompactSpace G]

set_option backward.isDefEq.respectTransparency false in
/-- A genuine native continuous homogeneous cochain descends to an
actual finite quotient stage with fixed coefficients. -/
theorem finiteQuotientCochainIncl_joint_surjective (n : ℕ)
    (x : (homogeneousCochains (discreteTopRep A)).X n) :
    ∃ N, ∃ y : (homogeneousCochains (finiteQuotientTop A N)).X n,
      (finiteQuotientCochainIncl A N).f n y = x := by
  let T := discreteTopRep A
  let f : (Fin (n+1) → G) → T := resolutionTupleEval T (n+1) x.val
  let : MulAction G T := {
    smul := fun g a => T.ρ g a
    one_smul a := by change T.ρ 1 a = a; rw [map_one]; rfl
    mul_smul g h a := by change T.ρ (g*h) a = T.ρ g (T.ρ h a); rw [map_mul]; rfl }
  have hc : Continuous f := (resolutionTupleEval_continuous T (n+1)).comp
    (continuous_const.prodMk continuous_id)
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_continuous f).mpr hc
  have he (g : G) (v : Fin (n+1) → G) : f (fun i => g*v i) = g • f v :=
    invariantTupleEval_mul T n x g v
  obtain ⟨N,F,hF⟩ := locallyConstant_equivariant_tuple_factors f hf he
  let R := finiteQuotientTop A N
  let y₀ : resolutionX R (n+1) := resolutionTuplePack R (n+1) (fun v =>
    ⟨(F v).val, fun g => (F v).prop g⟩)
  have hy₀ : (resolutionMap (openNormalProjection N)
      (discreteTopHom (finiteQuotientIncl A N)) (n+1)).hom y₀ = x.val := by
    apply resolutionTupleEval_injective
    funext v
    rw [resolutionTupleEval_map]
    change (discreteTopHom (finiteQuotientIncl A N)).hom
      (resolutionTupleEval R (n+1) (resolutionTuplePack R (n+1) (fun v =>
        ⟨(F v).val, fun g => (F v).prop g⟩)) (openNormalProjection N ∘ v)) = f v
    rw [resolutionTupleEval_pack]
    exact hF v
  have hyinv (q : G ⧸ N.toSubgroup) : (resolutionX R (n+1)).ρ q y₀ = y₀ := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup q
    apply finiteQuotientResolutionIncl_injective A N (n+1)
    let m := resolutionMap (openNormalProjection N)
      (discreteTopHom (finiteQuotientIncl A N)) (n+1)
    change m.hom ((resolutionX R (n+1)).ρ (openNormalProjection N g) y₀) = m.hom y₀
    calc
      m.hom ((resolutionX R (n+1)).ρ (openNormalProjection N g) y₀) =
          (resolutionX T (n+1)).ρ g (m.hom y₀) := m.hom.isIntertwining g y₀
      _ = m.hom y₀ := by rw [show m.hom y₀ = x.val from hy₀]; exact x.prop g
  refine ⟨N, ⟨y₀,hyinv⟩, Subtype.ext hy₀⟩

end Compact

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
