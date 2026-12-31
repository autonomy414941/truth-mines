/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportBalance

/-! # Rational equivalence on the zero support, before pushing to the ambient scheme -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X D : Scheme.{u}} [IsIntegral X]
  [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian D]
  (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s]
  (i : D ⟶ X) [IsClosedImmersion i]

/-- The reduced closure of any point of a closed subscheme factors through that
actual subscheme, not just its reduction as a topological space. -/
theorem ker_le_pointClosure {x : X} (hx : x ∈ Set.range i) : i.ker ≤ (pointClosure X x).inclusion.ker := by
  let W := pointClosure X x
  rw [← reducedSource_radical_ker W.inclusion,← Scheme.IdealSheafData.vanishingIdeal_support,
    ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
  have hh : Set.range W.inclusion ⊆ Set.range i :=
    (pointClosure_range x) ▸ closure_minimal (Set.singleton_subset_iff.mpr hx) i.isClosedEmbedding.isClosed_range
  change (W.inclusion.ker.support : Set X) ⊆ (i.ker.support : Set X)
  simpa only [Scheme.Hom.support_ker, W.inclusion.isClosedEmbedding.isClosed_range.closure_eq,
    i.isClosedEmbedding.isClosed_range.closure_eq] using hh

def supportPrime (x : X) (hx : x ∈ Set.range i) : IntegralSubscheme D where
  carrier := (pointClosure X x).carrier
  inclusion := IsClosedImmersion.lift i (pointClosure X x).inclusion (ker_le_pointClosure i hx)
  isClosed := by
    let g := IsClosedImmersion.lift i (pointClosure X x).inclusion (ker_le_pointClosure i hx)
    have : IsClosedImmersion (g ≫ i) := by rw [IsClosedImmersion.lift_fac]; infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion g i

theorem supportPrime_fac (x : X) (hx : x ∈ Set.range i) :
    (supportPrime i x hx).inclusion ≫ i = (pointClosure X x).inclusion := IsClosedImmersion.lift_fac _ _ _

theorem supportPrime_divisor_restrict (x : X) (hx : x ∈ Set.range i)
    (f : (pointClosure X x).carrier.functionField) :
    (supportPrime i x hx).divisor f =
      cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ ((pointClosure X x).divisor f) := by
  let W := supportPrime i x hx
  let e : D ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
  let j : W.carrier ↪ D := ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩
  let l : W.carrier ↪ X := ⟨(pointClosure X x).inclusion,(pointClosure X x).inclusion.isClosedEmbedding.injective⟩
  have h : j.trans e = l := by
    ext y
    exact congrArg (fun t : W.carrier ⟶ X ↦ t y) (supportPrime_fac i x hx)
  change cycleExtend j (principalCycle f) = cycleRestrict e (cycleExtend l (principalCycle f))
  rw [← h,← cycleExtend_comp,cycleRestrict_extend]

/-- A rational function on an ambient prime divisor whose generic point belongs to
the closed support gives a principal relation already on that support. -/
theorem primeFunction_restriction_isRelation (δ : CycleDimensionFunction X) (x : X)
    (hc : coheight x = 1) (hx : x ∈ Set.range i) (u : (pointClosure X x).carrier.functionFieldˣ) :
    ∃ c ∈ rationalEquivalences (δ.onClosed i) (δ.dim (genericPoint X)-2), c.val =
      cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ ((pointClosure X x).divisor u.val) := by
  let W := supportPrime i x hx
  have hg : (δ.onClosed i).dim (W.inclusion (genericPoint W.carrier)) = δ.dim (genericPoint X)-2+1 := by
    change δ.dim (i (W.inclusion _)) = _
    rw [show i (W.inclusion (genericPoint W.carrier)) = x from
      (congrArg (fun m : W.carrier ⟶ X ↦ m (genericPoint W.carrier)) (supportPrime_fac i x hx)).trans (pointClosure_generic x)]
    have h := δ.step (codimensionOne_covBy_generic hc); omega
  exact ⟨W.divisorInDegree _ _ hg u.val, AddSubgroup.subset_closure ⟨W,hg,u.val,u.ne_zero,rfl⟩,
    supportPrime_divisor_restrict i x hx u.val⟩

/-- Every vertical term is a principal divisor *on the support* in the required degree. -/
theorem verticalCurve_restriction_isRelation (t : Γ(X,⊤)) (ht : t ≠ 0) (f : X.functionFieldˣ)
    (hi : Set.range i = (X.basicOpen t : Set X)ᶜ) (δ : CycleDimensionFunction X) (x : X)
    (hx : x ∈ verticalPoints t ht) :
    ∃ c ∈ rationalEquivalences (δ.onClosed i) (δ.dim (genericPoint X)-2), c.val =
      cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ (verticalCurveCycle s t (regularFunctionUnit t ht) f x) := by
  obtain ⟨hn,hc⟩ := (mem_verticalPoints t ht x).mp hx
  have hx' : x ∈ Set.range i := hi ▸ hn
  let u := primeCurveTameFunction s (pointClosure X x) (by rw [pointClosure_generic]; exact hc) (regularFunctionUnit t ht) f
  simpa only [verticalCurveCycle,dif_pos (show coheight x = 1 ∧ x ∉ X.basicOpen t from ⟨hc,hn⟩)]
    using primeFunction_restriction_isRelation i δ x hc hx' u

include s in
/-- The horizontal intersection cycle, restricted back to the closed support, is
rationally equivalent to zero *inside that support*. The conclusion is stronger
than the vanishing of its pushed-forward class. -/
theorem horizontal_restriction_isRelation (t : Γ(X,⊤)) (ht : t ≠ 0) (f : X.functionFieldˣ)
    (hi : Set.range i = (X.basicOpen t : Set X)ᶜ) (δ : CycleDimensionFunction X) :
    ∃ c ∈ rationalEquivalences (δ.onClosed i) (δ.dim (genericPoint X)-2), c.val =
      cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ (horizontalCycle t f) := by
  classical
  let T := verticalPoints t ht
  choose c hm he using fun x : T ↦ verticalCurve_restriction_isRelation s i t ht f hi δ x.val x.prop
  refine ⟨-(∑ x : T, c x),AddSubgroup.neg_mem _ (AddSubgroup.sum_mem _ (fun x _ ↦ hm x)),?_⟩
  rw [horizontalCycle_eq_neg_vertical s t ht f,map_neg]
  change -(((∑ x : T, c x) : degreeCycles _ _).val) = -_
  apply congrArg Neg.neg
  change (degreeCycles _ _).subtype (∑ x : T, c x) = _
  rw [map_sum]
  unfold verticalCycle
  rw [map_sum]
  change (∑ x : T, (c x).val) = _
  simp_rw [he]
  exact Finset.sum_attach T (fun x : X ↦ cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩
    (verticalCurveCycle s t (regularFunctionUnit t ht) f x))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
