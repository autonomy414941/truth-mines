/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.TripleDiagonalGeometry
/-! # Last-two interchange on a triple exterior Chow product
Use associativity of exterior cycles, the ordinary geometric binary swap, and
covariance in closed factors. No diagonals or regular embeddings are used. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsSeparated s]
local notation "XX" => pullback s s
local notation "t" => pullback.fst s s ≫ s
local notation "W" => pullback (t) s
local notation "W'" => pullback s (t)
local notation "L" => exteriorAssociator s s s
local notation "σ" => (pullbackSymmetry s s).hom
private theorem sigma_base : (t) = (σ) ≫ (t) := by
  rw [pullbackSymmetry_hom_comp_fst_assoc]
  exact pullback.condition
private abbrev switchRight := pullback.map s (t) s (t) (𝟙 X) (σ) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (sigma_base s))
local notation "b" => switchRight s
private theorem shuffle :
    tripleFlip s ≫ (L).hom = (L).hom ≫ (b) := by
  apply pullback.hom_ext
  · simp only [Category.assoc,exteriorAssociator_fst,switchRight,pullback.map,pullback.lift_fst,
      Category.comp_id,tripleFlip_pair_assoc,firstThird_fst]
  · apply pullback.hom_ext
    · simp only [Category.assoc,exteriorAssociator_snd_fst,switchRight,pullback.map,pullback.lift_snd_assoc,
        pullbackSymmetry_hom_comp_fst,exteriorAssociator_snd_snd,tripleFlip_pair_assoc,firstThird_snd]
    · simp only [Category.assoc,exteriorAssociator_snd_snd,switchRight,pullback.map,pullback.lift_snd_assoc,
        pullbackSymmetry_hom_comp_snd,exteriorAssociator_snd_fst,tripleFlip_last]
private abbrev pushCycle {A B : Scheme.{u}} [CompactSpace A] [CompactSpace B]
    (j : A ⟶ B) [IsClosedImmersion j] := cycleExtend (X:=A) (Y:=B) ⟨j,j.isClosedEmbedding.injective⟩
private theorem pushCycle_comp {A B C : Scheme.{u}} [CompactSpace A] [CompactSpace B] [CompactSpace C]
    (i : A ⟶ B) [IsClosedImmersion i] (j : B ⟶ C) [IsClosedImmersion j] (a : AlgebraicCycle A ℤ) :
    pushCycle j (pushCycle i a) = pushCycle (i≫j) a := cycleExtend_comp _ _ a
private theorem pushCycle_congr {A B : Scheme.{u}} [CompactSpace A] [CompactSpace B]
    {i j : A ⟶ B} [IsClosedImmersion i] [IsClosedImmersion j] (h : i=j) (x : AlgebraicCycle A ℤ) :
    pushCycle i x = pushCycle j x := by subst j; rfl
private theorem pushCycle_inj {A B : Scheme.{u}} [CompactSpace A] [CompactSpace B]
    (i : A ⟶ B) [IsClosedImmersion i] : Function.Injective (pushCycle i) := by
  intro a a' h
  ext w
  exact (cycleExtend_apply_image _ _ w).symm.trans ((congrArg (fun z : AlgebraicCycle B ℤ ↦ z (i w)) h).trans
    (cycleExtend_apply_image _ _ w))
variable [LocallyOfFiniteType s] [QuasiCompact s] [AlgebraicGeometry.IsNoetherian X]
local instance swapPairNoeth : AlgebraicGeometry.IsNoetherian (XX) := noetherianOverField (t)
local instance swapTripleNoeth : AlgebraicGeometry.IsNoetherian (W) := noetherianOverField (pullback.fst (t) s ≫ (t))
local instance swapRightNoeth : AlgebraicGeometry.IsNoetherian (W') := noetherianOverField (pullback.fst s (t) ≫ s)
private instance switchRightClosed : IsClosedImmersion (b) := MorphismProperty.pullbackMap
  (P := (@IsClosedImmersion : MorphismProperty Scheme.{u})) (inferInstanceAs (IsClosedImmersion (𝟙 X)))
  (inferInstanceAs (IsClosedImmersion (σ))) (Category.id_comp _).symm (sigma_base s)
/-- The shuffle on the scheme-theoretic triple product preserves the
multiplicities in the exterior cycle of any three cycles. -/
theorem exteriorCycle_last_swap (a y z : AlgebraicCycle X ℤ) :
    cycleExtend ⟨tripleFlip s,(tripleFlip s).isClosedEmbedding.injective⟩ (exteriorCycle (t) s (exteriorCycle s s a y) z) =
        exteriorCycle (t) s (exteriorCycle s s a z) y := by
  change pushCycle (tripleFlip s) _ = _
  apply pushCycle_inj (L).hom
  refine (pushCycle_comp _ _ _).trans ((pushCycle_congr (shuffle s) _).trans ((pushCycle_comp _ _ _).symm.trans ?_))
  change pushCycle (b) (cycleExtend _ (exteriorCycle (t) s (exteriorCycle s s a y) z)) = cycleExtend _ _
  rw [exteriorCycle_assoc,exteriorCycle_assoc]
  have H := exteriorCycle_closedMorphisms s (t) s (t) (𝟙 X) (σ) (Category.id_comp s).symm (sigma_base s) a (exteriorCycle s s y z)
  have hrow : pushCycle (𝟙 X) a = a := by ext x; exact cycleExtend_apply_image _ _ x
  change pushCycle (b) (exteriorCycle s (t) a (exteriorCycle s s y z)) =
    exteriorCycle s (t) (pushCycle (𝟙 X) a) (pushCycle (σ) (exteriorCycle s s y z)) at H
  simpa only [hrow,exteriorCycle_swap] using H
/-- The canonical shuffle preserves arbitrary, possibly non-effectively
represented, graded integral Chow classes. -/
theorem chowExterior_last_swap (p q r i j n : ℤ)
    (hi : i=p+q) (hj : j=p+r) (hn : n=i+r) (hn' : n=j+q)
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField s) q) (z : ChowGroup (.ofField s) r) :
    properChowPushOver (tripleFlip s) (pullback.fst (t) s≫(t)) (pullback.fst (t) s≫(t))
      (by simp) n (exteriorAtField (t) s i r n hn (exteriorAtField s s p q i hi x y) z) =
    exteriorAtField (t) s j q n hn' (exteriorAtField s s p r j hj x z) y := by
  subst i
  subst j
  change properChowPushOver (tripleFlip s) _ _ _ n
    (exteriorAtField (t) s (p+q) r n hn (chowExterior s s p q x y) z) =
    exteriorAtField (t) s (p+r) q n hn' (chowExterior s s p r x z) y
  obtain ⟨aa,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨bb,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨cc,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  rw [chowExterior_mk,chowExterior_mk,exteriorAtField_mk,exteriorAtField_mk]
  let w := pullback.fst (t) s≫(t)
  apply congrArg (QuotientAddGroup.mk (s:=rationalEquivalences (.ofField w) n))
  apply Subtype.ext
  let dw := (CycleDimensionFunction.ofField w).dim
  have hw : tripleFlip s ≫ w = w := by simp [w]
  have eq : dw ∘ (tripleFlip s) = dw := congrArg CycleDimensionFunction.dim
    ((ofField_onClosed (tripleFlip s) w).trans (ofField_congr hw))
  let C := exteriorCycle (t) s (exteriorCycle s s aa.val bb.val) cc.val
  change AlgebraicCycle.map (tripleFlip s) dw dw C = _
  exact (congrArg (fun l ↦ AlgebraicCycle.map (tripleFlip s) l dw C) eq.symm).trans
    ((closedCyclePush_eq_extend (tripleFlip s) dw _).trans (exteriorCycle_last_swap s _ _ _))
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
