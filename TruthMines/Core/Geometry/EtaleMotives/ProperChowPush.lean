/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProperRelativeDivisor

/-! # Proper pushforward of integral Chow groups
For arbitrary finite-type schemes over a field the dimension-filtered cycle
pushforward takes rational equivalences to rational equivalences. This gives
the proper pushforward in every degree, including singular and nonreduced
schemes, with no hypotheses about separability of their residue fields. -/

@[expose] public noncomputable section
open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}
variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
set_option backward.isDefEq.respectTransparency false

/-- Proper push of any single geometric principal generator is zero or
the genuine principal cycle of the norm on its integral schematic image. -/
theorem proper_push_generator (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) {c : degreeCycles (.ofField (f ≫ s)) k}
    (hc : IsRationalGenerator _ k c) :
    gradedPush f _ (.ofField s) k c = 0 ∨ IsRationalGenerator (.ofField s) k (gradedPush f _ _ k c) := by
  obtain ⟨W,hw,z,hz,rfl⟩ := hc
  let g := W.inclusion ≫ f
  let I := imageSubscheme g
  let t : W.carrier ⟶ I.carrier := g.toImage
  let j : I.carrier ⟶ Y := I.inclusion
  have he : t ≫ j = g := g.toImage_imageι
  have : IsDominant t := inferInstanceAs (IsDominant g.toImage)
  have : IsProper (t ≫ j) := he ▸ inferInstanceAs (IsProper g)
  have : IsProper t := IsProper.of_comp t j
  have hW : (CycleDimensionFunction.ofField (t ≫ j ≫ s)).dim (genericPoint W.carrier) = k + 1 := by
    have eqDim (a b : W.carrier ⟶ Spec (.of K)) [LocallyOfFiniteType a] [LocallyOfFiniteType b] (e : a = b) : (CycleDimensionFunction.ofField a).dim (genericPoint W.carrier) = (CycleDimensionFunction.ofField b).dim (genericPoint W.carrier) := by subst b; rfl
    refine (eqDim _ (W.inclusion ≫ f ≫ s) (by simp only [← Category.assoc,he,g])).trans ?_
    rw [← ofField_onClosed W.inclusion (f ≫ s)]
    exact hw
  have hI : (CycleDimensionFunction.ofField (j ≫ s)).dim (genericPoint I.carrier) ≤ k + 1 := by
    have hl := fieldDimension_image_le t (j ≫ s) (genericPoint W.carrier)
    rwa [map_generic_of_dominant t,hW] at hl
  have push0 := nativePushHom_comp_ofField t j s (principalCycle z)
  by_cases hd : (CycleDimensionFunction.ofField (j ≫ s)).dim (genericPoint I.carrier) = k + 1
  · right
    let n := schemeFieldNorm t z
    have hdim : (CycleDimensionFunction.ofField s).dim (j (genericPoint I.carrier)) = k + 1 := by
      rw [← ofField_onClosed j s] at hd
      exact hd
    refine ⟨I,hdim,n,schemeFieldNorm_ne_zero t hz,Subtype.ext ?_⟩
    change overPush f s (W.divisor z) = I.divisor n
    rw [← push_closed_principal (f ≫ s) W z]
    change nativePushHom f _ _ (nativePushHom W.inclusion _ _ _) = _
    rw [nativePushHom_comp_ofField]
    have hd' := proper_push_principal_of_equal_dimension t (j ≫ s) (hW.trans hd.symm) z hz
    change nativePushHom t _ _ (principalCycle z) = principalCycle n at hd'
    rw [hd'] at push0
    have hj := push_closed_principal s I n
    simpa only [← Category.assoc,he,g] using push0.symm.trans hj
  · left
    apply Subtype.ext
    change overPush f s (W.divisor z) = 0
    rw [← push_closed_principal (f ≫ s) W z]
    change nativePushHom f _ _ (nativePushHom W.inclusion _ _ _) = 0
    rw [nativePushHom_comp_ofField]
    have hd' := proper_push_principal_of_dimension_drop t (j ≫ s) z (hW.symm ▸ lt_of_le_of_ne hI hd)
    change nativePushHom t _ _ (principalCycle z) = 0 at hd'
    rw [hd',map_zero] at push0
    simpa only [← Category.assoc,he,g] using push0.symm

/-- Proper pushforward in every dimension, defined on the actual Chow group. -/
def properChowPush (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) : ChowGroup (.ofField (f ≫ s)) k →+ ChowGroup (.ofField s) k :=
  QuotientAddGroup.map _ _ (gradedPush f _ _ k) ((AddSubgroup.closure_le _).mpr (by
    intro c hc
    change gradedPush f _ (.ofField s) k c ∈ rationalEquivalences (.ofField s) k
    obtain h | h := proper_push_generator f s k hc
    · rw [h]; exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure h))

@[simp] theorem properChowPush_mk (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) (c : degreeCycles (.ofField (f ≫ s)) k) :
    properChowPush f s k (QuotientAddGroup.mk' _ c) =
      QuotientAddGroup.mk' _ (gradedPush f _ _ k c) := rfl

/-- Compatibility with finite pushforward is equality, not an abstract
isomorphism between two different Chow theories. -/
theorem properChowPush_of_finite (f : X ⟶ Y) [IsFinite f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) : properChowPush f s k = finiteChowPush f s k :=
  ChowGroup.hom_ext fun _ ↦ rfl

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
