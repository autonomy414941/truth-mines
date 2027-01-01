/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportFundamental
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComponentSectionCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DimensionPartZeroMultiplicity
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowCodimension

/-! # Fundamental multiplicities of a regular scalar cut on a pure scheme
The component weights are genuine local lengths and the scheme is not assumed
integral or reduced. The associated-prime condition is used on stalks, not
replaced by its weaker set-theoretic analogue. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Module IsLocalRing Opposite
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
attribute [local instance] topOpenNonempty
local instance pureCutGenericFinite : Fintype (genericPoints X) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype
local notation "hO" => scalarLineRankOne (X := X)

theorem scalarBranchCycle_componentSection (t : Γ(X,⊤)) (p : genericPoints X)
    (ht : (pointClosure X p.val).inclusion.appTop t ≠ 0) :
    scalarBranchCycle t p.val = componentSectionCycle hO (scalarLineSection t) p
      (fun h ↦ ht ((scalarPullSection_zero_iff _ t).mp h)) := by
  let W := pointClosure X p.val
  change cycleExtend _ (principalCycle (W.carrier.germToFunctionField ⊤ (W.inclusion.appTop t))) =
    cycleExtend _ (cartierWeilCycle W.carrier (sectionZeroCartier _ _ _))
  rw [sectionZeroCartier_fundamentalCycle,pulled_scalar_ideal,scalar_closedFundamental _ ht]

theorem scalarCut_eq_componentSum (t : Γ(X,⊤))
    (ht : ∀ p : genericPoints X,(pointClosure X p.val).inclusion.appTop t ≠ 0) :
    scalarCut t (fundamentalCycle X) = fundamentalSectionIntersection hO (scalarLineSection t)
      (fun p h ↦ ht p ((scalarPullSection_zero_iff _ t).mp h)) := by
  rw [fundamentalCycle_eq_sum_pointBasisOne]
  simp only [map_sum,map_zsmul,scalarCut_point,fundamentalSectionIntersection]
  exact Finset.sum_congr rfl fun p _ ↦ congrArg (fun z : AlgebraicCycle X ℤ ↦ (genericMultiplicity X p.val : ℤ) • z)
    (scalarBranchCycle_componentSection t p (ht p))

theorem scalar_closedCycle_length (t : Γ(X,⊤)) (x : X) :
    closedSubschemeCycle (sectionZeroIdeal hO (scalarLineSection t)) x =
      ((length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ Ideal.span {X.presheaf.germ ⊤ x trivial t})).toNat : ℤ) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let v := X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op t
  rw [principalSectionZeroIdeal, closedSubschemeCycle_local_eq _ x ⟨U,hU⟩ hx v (by
    rw [Scheme.IdealSheafData.ofIdealTop_ideal,Ideal.map_span,Set.image_singleton])]
  dsimp only [v]
  rw [X.presheaf.germ_res_apply]

private theorem scalarCut_eq_length_at_one (t : Γ(X,⊤))
    (ht : ∀ p : genericPoints X,(pointClosure X p.val).inclusion.appTop t ≠ 0)
    (x : X) (hx : coheight x = 1) (hr : X.presheaf.germ ⊤ x trivial t ∈ nonZeroDivisors (X.presheaf.stalk x)) :
    scalarCut t (fundamentalCycle X) x = closedSubschemeCycle (sectionZeroIdeal hO (scalarLineSection t)) x := by
  let O := (SheafOfModules.unit X.ringCatSheaf : X.Modules)
  let e : RationalFrame O := ⟨⊤,⟨⟨x,trivial⟩⟩,restrictGlobalModuleFrame (Iso.refl O) ⊤⟩
  have he : x ∈ e.U := trivial
  have hz : sectionLocalEquation (scalarLineSection t) e he = X.presheaf.germ ⊤ x trivial t := by
    unfold sectionLocalEquation
    congr 1
    change X.presheaf.map (𝟙 (op (⊤ : X.Opens))) t = t
    simp
  rw [scalarCut_eq_componentSum t ht,fundamentalSectionIntersection_at_point _ _ _ e he hx,hz,scalar_closedCycle_length]
  let R := X.presheaf.stalk x
  let a := X.presheaf.germ ⊤ x trivial t
  exact localEquationIndex_surjectiveAlgebra_ord (a := a) R (by intro y; exact ⟨y,rfl⟩) hr


/-- The Cartier cut of an equidimensional finite-type scheme is its genuine
scheme-theoretic zero cycle, also in the presence of nilpotents. -/
theorem scalarCut_fundamental_of_regular {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {d : ℕ} (hp : PureFieldDimension s d)
    (t : Γ(X,⊤)) (ht : ∀ p : genericPoints X,(pointClosure X p.val).inclusion.appTop t ≠ 0)
    (hr : ∀ x : X,X.presheaf.germ ⊤ x trivial t ∈ nonZeroDivisors (X.presheaf.stalk x)) :
    scalarCut t (fundamentalCycle X) = closedSubschemeCycle (sectionZeroIdeal hO (scalarLineSection t)) := by
  let δ := CycleDimensionFunction.ofField s
  let n : ℤ := (d : ℤ)-1
  have hd : fundamentalCycle X ∈ degreeCycles δ (n+1) :=
    fundamentalCycle_mem_of_genericDegree δ (n+1) (fun y ↦ (hp y).trans (by dsimp [n]; omega))
  have ho := (gradedScalarCut t δ n ⟨_,hd⟩).prop
  ext x
  by_cases hx : coheight x = 1
  · exact scalarCut_eq_length_at_one t ht x hx (hr x)
  · have hL : scalarCut t (fundamentalCycle X) x = 0 := by
      by_contra hn
      have he := (mem_degreeCycles δ n _).mp ho x hn
      have hdeg : δ.dim x = (d : ℤ)-1 := he
      have hc := coheight_eq_complement_degree s hp x
      change coheight x = (Int.toNat ((d : ℤ) - δ.dim x) : ℕ) at hc
      rw [hdeg,show (d : ℤ) - ((d : ℤ)-1)=1 by omega] at hc
      exact hx hc
    rw [hL,scalar_closedCycle_length]
    symm
    apply Int.natCast_eq_zero.mpr
    by_contra hn
    have hc := regular_finite_multiplicity_dimension (hr x) hn
    rw [ringKrullDim_stalk_eq_coheight] at hc
    exact hx (by exact_mod_cast hc)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame