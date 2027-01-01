/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperRelativeDivisor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowRelationCycles
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPullImage

/-! # Proper pushforward of integral Chow groups
For arbitrary finite-type schemes over a field the dimension-filtered cycle
pushforward takes rational equivalences to rational equivalences. This gives
the proper pushforward in every degree, including singular and nonreduced
schemes, with no hypotheses about separability of their residue fields. -/

@[expose] public noncomputable section
open Classical _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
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
    have e : t ≫ j ≫ s = W.inclusion ≫ f ≫ s := by simp only [← Category.assoc,he,g]
    rw [ofField_congr e]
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

/-- Proper pushforward with the source and target structure maps displayed
separately; equalities over the base need not be definitional. -/
def properChowPushOver (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (t : X ⟶ Spec (.of K)) [LocallyOfFiniteType t] (e : f ≫ s = t)
    (k : ℤ) : ChowGroup (.ofField t) k →+ ChowGroup (.ofField s) k :=
  QuotientAddGroup.map _ _ (gradedPush f _ _ k) (by
    subst t
    apply (AddSubgroup.closure_le _).mpr
    intro c hc
    change gradedPush f _ (.ofField s) k c ∈ rationalEquivalences (.ofField s) k
    obtain h | h := proper_push_generator f s k hc
    · rw [h]; exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure h)

/-- Proper pushforward in every dimension, defined on the actual Chow group. -/
abbrev properChowPush (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) : ChowGroup (.ofField (f ≫ s)) k →+ ChowGroup (.ofField s) k :=
  properChowPushOver f s (f ≫ s) rfl k

@[simp] theorem properChowPush_mk (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) (c : degreeCycles (.ofField (f ≫ s)) k) :
    properChowPush f s k (QuotientAddGroup.mk' _ c) =
      QuotientAddGroup.mk' _ (gradedPush f _ _ k c) := rfl

/-- Compatibility with finite pushforward is equality, not an abstract
isomorphism between two different Chow theories. -/
theorem properChowPush_of_finite (f : X ⟶ Y) [IsFinite f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) : properChowPush f s k = finiteChowPush f s k :=
  ChowGroup.hom_ext fun _ ↦ rfl

/-- Proper pushforward is the identity on identity morphisms. -/
theorem properChowPush_id (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ) :
    properChowPushOver (𝟙 X) s s (Category.id_comp s) k = AddMonoidHom.id _ := by
  apply ChowGroup.hom_ext
  intro c
  apply congrArg (QuotientAddGroup.mk' _)
  exact Subtype.ext (AlgebraicCycle.map_id _ _)

/-- Proper pushforwards compose on Chow classes in every degree. -/
theorem properChowPush_comp [_root_.AlgebraicGeometry.IsNoetherian Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [IsProper g] (s : Z ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) :
    (properChowPush g s k).comp (properChowPush f (g ≫ s) k) =
      properChowPushOver (f ≫ g) s (f ≫ g ≫ s) (Category.assoc f g s) k := by
  apply ChowGroup.hom_ext
  intro c
  apply congrArg (QuotientAddGroup.mk' _)
  exact Subtype.ext (nativePushHom_comp_ofField f g s c.val)

/-- The degree of zero-cycles is invariant under proper pushforward. -/
theorem chowDegree_push (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K)) [IsProper s] :
    (chowDegree s).comp (properChowPush f s 0) = chowDegree (f ≫ s) := by
  apply ChowGroup.hom_ext
  intro c
  have h := congrArg (fun v : AlgebraicCycle (Spec (.of K)) ℤ ↦ v default) (toPointPush_comp f s c.val)
  exact (degree_eq_pointPush s (gradedPush f _ _ 0 c)).trans (h.trans (degree_eq_pointPush (f ≫ s) c).symm)

/-- The degree map is the proper structural pushforward followed by the
canonical identification of the Chow group of the point with the integers. -/
theorem chowDegree_eq_structural (s : X ⟶ Spec (.of K)) [IsProper s] :
    chowDegree s = (chowPointEquivInt K).toAddMonoidHom.comp
      (properChowPushOver s (𝟙 _) s (Category.comp_id s) 0) := by
  apply ChowGroup.hom_ext
  intro c
  exact degree_eq_pointPush s c

/-- In degree zero over a field the residue extension at a point is finite.
This is Zariski's lemma on the closed residue point, not a convention about
the rank of infinite modules. -/
private theorem finiteDegree_of_dimension_zero {L : Type u} [Field L] {T : Scheme.{u}}
    (g : T ⟶ Spec (.of L)) [LocallyOfFiniteType g] (x : T)
    (h : (CycleDimensionFunction.ofField g).dim x = 0) : 0 < g.residueDegree x := by
  have hc : IsClosed ({x} : Set T) := closure_subset_iff_isClosed.mp (by
    intro t ht
    change t = x
    by_contra hn
    have sp : x ⤳ t := specializes_iff_mem_closure.mpr ht
    have hl : t < x := lt_of_le_not_ge sp (fun hh ↦ hn ((show t ⤳ x from hh).antisymm sp).eq)
    have hd := (CycleDimensionFunction.ofField g).strictMono hl
    rw [h] at hd
    exact (Int.natCast_nonneg (pointTranscendenceDegree g t).toNat).not_gt hd)
  let j := T.fromSpecResidueField x
  have : IsClosedImmersion j := isClosed_singleton_iff_isClosedImmersion.mp hc
  have : IsFinite (j ≫ g) := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let u := (default : Spec (T.residueField x))
  let := ((j ≫ g).residueFieldMap u).hom.toAlgebra
  have : Module.Finite _ _ := finite_residue_of_quasiFinite (j ≫ g) u
  have hp : 0 < (j ≫ g).residueDegree u := Module.finrank_pos
  rw [scheme_residueDegree_comp,residueDegree_of_surjective_stalk j,mul_one] at hp
  simpa [j,Scheme.fromSpecResidueField_apply] using hp

omit [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y] in
/-- The extension at every dimension-preserving point has positive finite
degree even for a morphism that is neither finite nor proper. Consequently
the cycle pushforward cannot use the zero value assigned to infinite rank. -/
theorem finite_residue_of_equal_dimension (f : X ⟶ Y) [LocallyOfFiniteType f]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] (x : X)
    (h : (CycleDimensionFunction.ofField (f ≫ s)).dim x = (CycleDimensionFunction.ofField s).dim (f x)) :
    (f.residueFieldMap x).hom.Finite := by
  let y := f x
  let v := f.asFiber x
  let g := f.fiberToSpecResidueField y
  have hv := fieldDimension_fiber f s y v
  rw [f.fiberι_asFiber,h] at hv
  have hg : (CycleDimensionFunction.ofField g).dim v = 0 := by
    change _ = (CycleDimensionFunction.ofField s).dim (f x) + (CycleDimensionFunction.ofField g).dim v at hv
    exact (add_left_cancel ((add_zero _).trans hv)).symm
  have hp := finiteDegree_of_dimension_zero g v hg
  rw [fiber_residueDegree,f.fiberι_asFiber] at hp
  let := (f.residueFieldMap x).hom.toAlgebra
  exact Module.finite_of_finrank_pos hp

omit [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y] in
/-- The function-field norm in the equal-dimension theorem is always the
determinant of multiplication on an actual finite extension. -/
theorem finite_generic_extension [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [LocallyOfFiniteType f]
    [IsDominant f] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (hd : (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X) =
      (CycleDimensionFunction.ofField s).dim (genericPoint Y)) :
    (functionFieldMapOfGeneric f (map_generic_of_dominant f)).hom.Finite := by
  let x := genericPoint X
  let hi := map_generic_of_dominant f
  let e := Y.presheaf.stalkCongr (.of_eq hi.symm)
  let r := f.residueFieldMap x
  have hr : r.hom.Finite := finite_residue_of_equal_dimension f s x (hd.trans (congrArg _ hi.symm))
  let a : X.functionField ⟶ X.residueField x := X.residue x
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).mpr ⟨a.hom.injective, X.residue_surjective _⟩
  let b := Y.residue (f x)
  have hb := RingHom.Finite.of_surjective b.hom (Y.residue_surjective _)
  have he := RingHom.Finite.of_surjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2
  have ha := RingHom.Finite.of_surjective (inv a).hom (ConcreteCategory.bijective_of_isIso (inv a)).2
  have hcomp : functionFieldMapOfGeneric f hi = (e.hom ≫ b ≫ r) ≫ inv a := by
    apply (cancel_mono a).mp
    simp only [functionFieldMapOfGeneric,e,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
    rw [show f.stalkMap x ≫ a = b ≫ r from (Scheme.residue_residueFieldMap f x).symm]
  rw [hcomp]
  exact ha.comp ((hr.comp hb).comp he)

/-- A finite extension point has degree its actual field degree, even for
purely inseparable extensions. In particular it is not always degree one. -/
theorem chowDegree_field_extension (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] :
    let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
    have : IsFinite s := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (show Module.Finite K L from inferInstance))
    let x := (default : Spec (.of L))
    have dx : (CycleDimensionFunction.ofField s).dim x = 0 := by
      have h := fieldDimension_quasiFinite s (𝟙 _) x
      rw [ofField_congr (Category.comp_id s)] at h
      exact h.trans (point_dim K _)
    chowDegree s (QuotientAddGroup.mk' _ ⟨pointBasisOne (Spec (.of L)) x,
      pointBasisOne_mem_degree _ _ x dx⟩) = (Module.finrank K L : ℤ) := by
  dsimp only
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let x := (default : Spec (.of L))
  change AlgebraicCycle.degree f (pointBasisOne (Spec (.of L)) x) = _
  have he : pointBasisOne (Spec (.of L)) x = Function.locallyFinsuppWithin.single x (1 : ℤ) := by
    ext t
    classical
    by_cases hp : t = x
    · subst t; simp [pointBasisOne_apply]
    · simp [pointBasisOne_apply,Ne.symm hp,Function.locallyFinsuppWithin.single,hp]
  rw [he,AlgebraicCycle.degree_single,spec_residueDegree_eq_inertiaDeg]
  let q : PrimeSpectrum L := x
  change q.asIdeal.inertiaDeg K • (1 : ℤ) = (Module.finrank K L : ℤ)
  rw [Ideal.eq_bot_of_prime q.asIdeal,Ideal.inertiaDeg_bot_eq_finrank]
  simp

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
