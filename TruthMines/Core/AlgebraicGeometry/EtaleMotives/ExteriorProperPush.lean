/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperFlatChowSquare
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowExterior
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.IntegralExteriorFiber

/-! # Proper pushforward and exterior products of cycles and Chow classes

Fulton, *Intersection Theory*, second edition, §1.10: exterior products
commute with proper pushforward in each variable. All coefficients below
refer to the native cycles with their true generic lengths and residue
degrees. Products need not be geometrically irreducible or reduced.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {X Y Z T S : Scheme.{u}} {k : Type u} [Field k]

-- Grading-independent notation on the underlying group of all cycles.
-- The identifier is private; the public Chow maps use their actual degrees.
private abbrev push [CompactSpace X] (i : X ⟶ Y) [QuasiCompact i] :=
  nativePushHom i (fun _ ↦ (0 : ℤ)) (fun _ ↦ (0 : ℤ))

private theorem push_field [CompactSpace X] (i : X ⟶ Y) [LocallyOfFiniteType i] [QuasiCompact i]
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    nativePushHom i (CycleDimensionFunction.ofField (i ≫ f)).dim (CycleDimensionFunction.ofField f).dim = push i := by
  apply AddMonoidHom.ext
  intro a
  ext y
  change (∑ᶠ x ∈ i ⁻¹' {y}, a x * (AlgebraicCycle.mapCoeff i (CycleDimensionFunction.ofField (i ≫ f)).dim
    (CycleDimensionFunction.ofField f).dim x : ℤ)) =
    ∑ᶠ x ∈ i ⁻¹' {y}, a x * (AlgebraicCycle.mapCoeff i (fun _ ↦ (0 : ℤ)) (fun _ ↦ (0 : ℤ)) x : ℤ)
  simp only [field_mapCoeff_eq_residueDegree i f]
  simp [AlgebraicCycle.mapCoeff]

private theorem push_congr [CompactSpace X] {i j : X ⟶ Y} [QuasiCompact i] [QuasiCompact j]
    (h : i = j) : push i = push j := by cases h; rfl

private theorem push_comp [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
    (i : X ⟶ Y) (j : Y ⟶ Z) [QuasiCompact i] [QuasiCompact j] (a : AlgebraicCycle X ℤ) :
    push j (push i a) = push (i ≫ j) a := by
  induction a using cycle_induction_on with
  | z => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | sg x n =>
    simp only [push,nativePushHom_single,AlgebraicCycle.mapCoeff,ite_true,scheme_residueDegree_comp,Nat.cast_mul]
    congr 2; ring

private theorem push_closed [CompactSpace X] [CompactSpace Y] (i : X ⟶ Y)
    [IsClosedImmersion i] (a : AlgebraicCycle X ℤ) :
    push i a = cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ a :=
  closedCyclePush_eq_extend i (fun _ ↦ (0 : ℤ)) a

/-- Map of scheme products from maps of both factors over a fixed base.
The projections are not required to commute definitionally. -/
private abbrev productCycleMap {A B C D : Scheme.{u}} {f : A ⟶ S} {g : B ⟶ S}
    {f' : C ⟶ S} {g' : D ⟶ S} (i : A ⟶ C) (j : B ⟶ D) (e : f = i ≫ f') (h : g = j ≫ g') :
    pullback f g ⟶ pullback f' g' :=
  pullback.map _ _ _ _ i j (𝟙 S) ((Category.comp_id _).trans e) ((Category.comp_id _).trans h)

set_option backward.isDefEq.respectTransparency.types false in
private theorem product_left_square {A B C : Scheme.{u}} {f : A ⟶ S} {g : B ⟶ S} {h : C ⟶ S}
    (i : A ⟶ C) (e : f = i ≫ h) :
    IsPullback (productCycleMap i (𝟙 B) e (Category.id_comp g).symm)
      (pullback.fst f g) (pullback.fst h g) i := by
  let m := productCycleMap i (𝟙 B) e (Category.id_comp g).symm
  have hf : m ≫ pullback.fst h g = pullback.fst f g ≫ i := pullback.lift_fst ..
  have hs : m ≫ pullback.snd h g = pullback.snd f g := (pullback.lift_snd ..).trans (Category.comp_id _)
  apply IsPullback.of_right (h₁₂ := pullback.snd h g) _ hf (IsPullback.of_hasPullback h g).flip
  rw [hs,← e]
  exact (IsPullback.of_hasPullback f g).flip

set_option backward.isDefEq.respectTransparency.types false in
private theorem proper_cross_integral {A B C : Scheme.{u}} [IsIntegral B]
    [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B] [_root_.AlgebraicGeometry.IsNoetherian C]
    (h : C ⟶ Spec (.of k)) (g : B ⟶ Spec (.of k)) [LocallyOfFiniteType h] [LocallyOfFiniteType g] [QuasiCompact g]
    (i : A ⟶ C) [IsProper i] (f : A ⟶ Spec (.of k)) [LocallyOfFiniteType f] (e : f = i ≫ h)
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] [_root_.AlgebraicGeometry.IsNoetherian (pullback h g)]
    (a : AlgebraicCycle A ℤ) :
    let m := productCycleMap i (𝟙 B) e (Category.id_comp g).symm
    have : IsProper m := MorphismProperty.of_isPullback (product_left_square (g := g) i e).flip (inferInstance : IsProper i)
    push m (exteriorCycle f g a (fundamentalCycle B)) =
      exteriorCycle h g (push i a) (fundamentalCycle B) := by
  let m := productCycleMap i (𝟙 B) e (Category.id_comp g).symm
  have : IsProper m := MorphismProperty.of_isPullback (product_left_square (g := g) i e).flip (inferInstance : IsProper i)
  have hs := properFlat_cycle_square (product_left_square (g := g) i e) h a
  rw [push_field,push_field,fiberPullCycle_eq_exterior_fundamental f g,fiberPullCycle_eq_exterior_fundamental h g] at hs
  exact hs


private abbrev rightInclusion {A B : Scheme.{u}} (f : A ⟶ S) (g : B ⟶ S) (D : IntegralSubscheme B) :
    pullback f (D.inclusion ≫ g) ⟶ pullback f g :=
  productCycleMap (𝟙 A) D.inclusion (Category.id_comp f).symm rfl

set_option backward.isDefEq.respectTransparency.types false in
private instance {A B : Scheme.{u}} (f : A ⟶ S) (g : B ⟶ S) (D : IntegralSubscheme B) :
    IsClosedImmersion (rightInclusion f g D) :=
  MorphismProperty.pullbackMap (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsClosedImmersion (𝟙 A))) D.isClosed (Category.id_comp f).symm rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem closed_right_integral (f : X ⟶ S) (g : Y ⟶ S)
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] (A : IntegralSubscheme X) (B : IntegralSubscheme Y) :
    letI := noetherian_of_immersion (rightInclusion f g B)
    push (rightInclusion f g B)
      (integralExteriorCycle f (B.inclusion ≫ g) A (.whole B.carrier)) = integralExteriorCycle f g A B := by
  let I := rightInclusion f g B
  let J := subschemeProductInclusion f (B.inclusion ≫ g) A (.whole B.carrier)
  let H := subschemeProductInclusion f g A B
  let := noetherian_of_immersion I
  let := noetherian_of_immersion J
  let e := pullback.congrHom (rfl : A.inclusion ≫ f = A.inclusion ≫ f) (Category.id_comp (B.inclusion ≫ g))
  rw [push_closed]
  refine (cycleExtend_comp (X := pullback (A.inclusion ≫ f)
    ((IntegralSubscheme.whole B.carrier).inclusion ≫ B.inclusion ≫ g))
    (Y := pullback f (B.inclusion ≫ g)) (Z := pullback f g)
    ⟨J,J.isClosedEmbedding.injective⟩ ⟨I,I.isClosedEmbedding.injective⟩ (fundamentalCycle _)).trans ?_
  apply cycleExtend_fundamental_iso (J ≫ I) H e
  apply pullback.hom_ext
  · simp [I,J,H,e,rightInclusion,productCycleMap,subschemeProductInclusion,pullback.map,IntegralSubscheme.whole]
  · simp [I,J,H,e,rightInclusion,productCycleMap,subschemeProductInclusion,pullback.map,IntegralSubscheme.whole]

set_option backward.isDefEq.respectTransparency.types false in
private theorem closed_right_cycle (f : X ⟶ S) (g : Y ⟶ S) [CompactSpace X]
    [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)]
    (a : AlgebraicCycle X ℤ) (y : Y) :
    let B := pointClosure Y y
    letI := noetherian_of_immersion (rightInclusion f g B)
    push (rightInclusion f g B) (exteriorCycle f (B.inclusion ≫ g) a (fundamentalCycle B.carrier)) =
      exteriorCycle f g a (pointBasisOne Y y) := by
  let B := pointClosure Y y
  let := noetherian_of_immersion (rightInclusion f g B)
  have h (x : X) : integralExteriorCycle f (B.inclusion ≫ g) (pointClosure X x) (.whole B.carrier) =
      integralExteriorCycle f (B.inclusion ≫ g) (pointClosure X x) (pointClosure B.carrier (genericPoint B.carrier)) :=
    integralExteriorCycle_congr _ _ _ _ _ _ (Iso.refl _) (pointClosureIso (.whole B.carrier))
      (Category.id_comp _) (pointClosureIso_over _)
  induction a using cycle_induction_on with
  | z => simp
  | add a b ha hb => simp only [map_add,AddMonoidHom.add_apply,ha,hb]
  | sg x n =>
    change push _ (exteriorCycle f (B.inclusion ≫ g) _ (fundamentalCycle B.carrier)) = _
    rw [fundamentalCycle_eq_pointBasisOne,exteriorCycle_point_pair,exteriorCycle_point_pair,←h,map_zsmul,
      closed_right_integral f g (pointClosure X x) B]


set_option backward.isDefEq.respectTransparency.types false in
private theorem proper_cross_left {A B C : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B] [_root_.AlgebraicGeometry.IsNoetherian C]
    (h : C ⟶ Spec (.of k)) (g : B ⟶ Spec (.of k)) [LocallyOfFiniteType h] [LocallyOfFiniteType g] [QuasiCompact g]
    (i : A ⟶ C) [IsProper i] (f : A ⟶ Spec (.of k)) [LocallyOfFiniteType f] (e : f = i ≫ h)
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] [_root_.AlgebraicGeometry.IsNoetherian (pullback h g)]
    (a : AlgebraicCycle A ℤ) (b : AlgebraicCycle B ℤ) :
    let m := productCycleMap i (𝟙 B) e (Category.id_comp g).symm
    have : IsProper m := MorphismProperty.of_isPullback (product_left_square (g := g) i e).flip (inferInstance : IsProper i)
    push m (exteriorCycle f g a b) = exteriorCycle h g (push i a) b := by
  let m := productCycleMap i (𝟙 B) e (Category.id_comp g).symm
  have : IsProper m := MorphismProperty.of_isPullback (product_left_square (g := g) i e).flip (inferInstance : IsProper i)
  change push m (exteriorCycle f g a b) = exteriorCycle h g (push i a) b
  induction b using cycle_induction_on with
  | z => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | sg y n =>
    have hy : (cycleFiniteEquiv B).symm (Finsupp.single y n) = n • pointBasisOne B y := by
      apply (cycleFiniteEquiv B).injective
      simp [pointBasisOne]
    rw [hy,map_zsmul,map_zsmul,map_zsmul]
    apply congrArg (n • ·)
    let D := pointClosure B y
    let I := rightInclusion f g D
    let J := rightInclusion h g D
    let m' := productCycleMap i (𝟙 D.carrier) e (Category.id_comp (D.inclusion ≫ g)).symm
    have : IsProper m' := MorphismProperty.of_isPullback (product_left_square (g := D.inclusion ≫ g) i e).flip
      (inferInstance : IsProper i)
    let := noetherian_of_immersion I
    let := noetherian_of_immersion J
    have he : I ≫ m = m' ≫ J := by
      apply pullback.hom_ext <;> simp [I,J,m,m',productCycleMap,rightInclusion,pullback.map]
    rw [← closed_right_cycle f g a y,← closed_right_cycle h g (push i a) y]
    change push m (push I _) = push J _
    rw [push_comp,push_congr he,← push_comp,proper_cross_integral h (D.inclusion ≫ g) i f e]


set_option backward.isDefEq.respectTransparency.types false in
private instance proper_productMap {A B C D : Scheme.{u}} {f : A ⟶ S} {g : B ⟶ S}
    {f' : C ⟶ S} {g' : D ⟶ S} (i : A ⟶ C) (j : B ⟶ D) [IsProper i] [IsProper j]
    (e : f = i ≫ f') (h : g = j ≫ g') : IsProper (productCycleMap i j e h) :=
  MorphismProperty.pullbackMap (P := (@IsProper : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsProper i)) (inferInstanceAs (IsProper j)) e h

private theorem push_swap {A B : Scheme.{u}} (f : A ⟶ S) (g : B ⟶ S) [CompactSpace A] [CompactSpace B]
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] [_root_.AlgebraicGeometry.IsNoetherian (pullback g f)]
    (a : AlgebraicCycle A ℤ) (b : AlgebraicCycle B ℤ) :
    push (pullbackSymmetry f g).hom (exteriorCycle f g a b) = exteriorCycle g f b a := by
  rw [push_closed]
  exact exteriorCycle_swap f g a b

set_option backward.isDefEq.respectTransparency.types false in
private theorem proper_cross_right {A B D : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B] [_root_.AlgebraicGeometry.IsNoetherian D]
    (f : A ⟶ Spec (.of k)) (g' : D ⟶ Spec (.of k)) [LocallyOfFiniteType f] [LocallyOfFiniteType g'] [QuasiCompact f]
    (j : B ⟶ D) [IsProper j] (g : B ⟶ Spec (.of k)) [LocallyOfFiniteType g] (h : g = j ≫ g')
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] [_root_.AlgebraicGeometry.IsNoetherian (pullback f g')]
    (a : AlgebraicCycle A ℤ) (b : AlgebraicCycle B ℤ) :
    push (productCycleMap (𝟙 A) j (Category.id_comp f).symm h) (exteriorCycle f g a b) =
      exteriorCycle f g' a (push j b) := by
  let s := (pullbackSymmetry f g).hom
  let t := (pullbackSymmetry g' f).hom
  let m := productCycleMap j (𝟙 A) h (Category.id_comp f).symm
  let := noetherian_of_immersion (pullbackSymmetry g f).hom
  let := noetherian_of_immersion t
  have e : productCycleMap (𝟙 A) j (Category.id_comp f).symm h = (s ≫ m) ≫ t := by
    apply pullback.hom_ext <;> simp [s,t,m,productCycleMap,pullback.map]
  rw [push_congr e,← push_comp,← push_comp,push_swap,proper_cross_left g' f j g h,push_swap]

set_option backward.isDefEq.respectTransparency.types false in
private theorem both_cross_cycles {A B C D : Scheme.{u}}
    (f : A ⟶ Spec (.of k)) (g : B ⟶ Spec (.of k)) (f' : C ⟶ Spec (.of k)) (g' : D ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [LocallyOfFiniteType f'] [LocallyOfFiniteType g']
    [QuasiCompact f] [QuasiCompact g] [QuasiCompact f'] [QuasiCompact g']
    [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B]
    [_root_.AlgebraicGeometry.IsNoetherian C] [_root_.AlgebraicGeometry.IsNoetherian D]
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] [_root_.AlgebraicGeometry.IsNoetherian (pullback f' g')]
    (i : A ⟶ C) (j : B ⟶ D) [IsProper i] [IsProper j] (e : f = i ≫ f') (h : g = j ≫ g')
    (a : AlgebraicCycle A ℤ) (b : AlgebraicCycle B ℤ) :
    push (productCycleMap i j e h) (exteriorCycle f g a b) = exteriorCycle f' g' (push i a) (push j b) := by
  let := noetherianOverField (pullback.fst f' g ≫ f')
  let m := productCycleMap i (𝟙 B) e (Category.id_comp g).symm
  let n := productCycleMap (𝟙 C) j (Category.id_comp f').symm h
  have he : productCycleMap i j e h = m ≫ n := by
    apply pullback.hom_ext <;> simp [m,n,productCycleMap,pullback.map]
  rw [push_congr he,← push_comp,proper_cross_left f' g i f e,proper_cross_right f' g' j g h]

set_option backward.isDefEq.respectTransparency.types false in
/-- The cycle-level form for arbitrary closed morphisms, whose sources need
not be integral: this matters for rebracketing three products over an
imperfect field. No passage to rational equivalence is involved. -/
theorem exteriorCycle_closedMorphisms {A B C D : Scheme.{u}}
    (f : A ⟶ Spec (.of k)) (g : B ⟶ Spec (.of k)) (f' : C ⟶ Spec (.of k)) (g' : D ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [LocallyOfFiniteType f'] [LocallyOfFiniteType g']
    [QuasiCompact f] [QuasiCompact g] [QuasiCompact f'] [QuasiCompact g']
    [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B]
    [_root_.AlgebraicGeometry.IsNoetherian C] [_root_.AlgebraicGeometry.IsNoetherian D]
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] [_root_.AlgebraicGeometry.IsNoetherian (pullback f' g')]
    (i : A ⟶ C) (j : B ⟶ D) [IsClosedImmersion i] [IsClosedImmersion j]
    (e : f = i ≫ f') (h : g = j ≫ g') (a : AlgebraicCycle A ℤ) (b : AlgebraicCycle B ℤ) :
    let m := pullback.map f g f' g' i j (𝟙 _) ((Category.comp_id _).trans e) ((Category.comp_id _).trans h)
    have : IsClosedImmersion m := MorphismProperty.pullbackMap (P:=(@IsClosedImmersion : MorphismProperty Scheme.{u}))
      (inferInstanceAs (IsClosedImmersion i)) (inferInstanceAs (IsClosedImmersion j)) e h
    cycleExtend ⟨m,m.isClosedEmbedding.injective⟩ (exteriorCycle f g a b) =
      exteriorCycle f' g' (cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ a)
        (cycleExtend ⟨j,j.isClosedEmbedding.injective⟩ b) := by
  have : IsClosedImmersion (productCycleMap i j e h) :=
    MorphismProperty.pullbackMap (P:=(@IsClosedImmersion : MorphismProperty Scheme.{u}))
      (inferInstanceAs (IsClosedImmersion i)) (inferInstanceAs (IsClosedImmersion j)) e h
  simpa only [push_closed] using both_cross_cycles f g f' g' i j e h a b

private theorem push_field_over [CompactSpace X] (i : X ⟶ Y) [LocallyOfFiniteType i] [QuasiCompact i]
    (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] [LocallyOfFiniteType t]
    (e : s = i ≫ t) :
    nativePushHom i (CycleDimensionFunction.ofField s).dim (CycleDimensionFunction.ofField t).dim = push i := by
  subst s
  exact push_field i t


set_option backward.isDefEq.respectTransparency.types false in
private theorem product_over {A B C D : Scheme.{u}} {f : A ⟶ S} {g : B ⟶ S}
    {f' : C ⟶ S} {g' : D ⟶ S} {i : A ⟶ C} {j : B ⟶ D}
    (e : f = i ≫ f') (h : g = j ≫ g') :
    productCycleMap i j e h ≫ pullback.fst f' g' ≫ f' = pullback.fst f g ≫ f := by
  rw [← Category.assoc,show productCycleMap i j e h ≫ pullback.fst f' g' =
    pullback.fst f g ≫ i from pullback.lift_fst ..,Category.assoc,← e]

set_option backward.isDefEq.respectTransparency.types false in
/-- Fulton, Proposition 1.10(b)(i): the integral exterior product commutes with proper
pushforward in both variables, on the *actual* Chow groups. The product
morphism is Mathlib's map between the scheme-theoretic fibre products. -/
theorem chowExterior_proper_push {A B C D : Scheme.{u}}
    (f : A ⟶ Spec (.of k)) (g : B ⟶ Spec (.of k)) (f' : C ⟶ Spec (.of k)) (g' : D ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [LocallyOfFiniteType f'] [LocallyOfFiniteType g']
    [QuasiCompact f] [QuasiCompact g] [QuasiCompact f'] [QuasiCompact g']
    (i : A ⟶ C) (j : B ⟶ D) [IsProper i] [IsProper j]
    (e : f = i ≫ f') (h : g = j ≫ g') (p q : ℤ) :
    letI := noetherianOverField f
    letI := noetherianOverField g
    letI := noetherianOverField f'
    letI := noetherianOverField g'
    letI := noetherianOverField (pullback.fst f g ≫ f)
    letI := noetherianOverField (pullback.fst f' g' ≫ f')
    let m := pullback.map f g f' g' i j (𝟙 _) ((Category.comp_id _).trans e) ((Category.comp_id _).trans h)
    have : IsProper m := MorphismProperty.pullbackMap (P := (@IsProper : MorphismProperty Scheme.{u}))
      (inferInstanceAs (IsProper i)) (inferInstanceAs (IsProper j)) e h
    ∀ (a : ChowGroup (.ofField f) p) (b : ChowGroup (.ofField g) q),
    properChowPushOver m (pullback.fst f' g' ≫ f') (pullback.fst f g ≫ f) (by
      rw [← Category.assoc,show m ≫ pullback.fst f' g' = pullback.fst f g ≫ i from pullback.lift_fst ..,
        Category.assoc,← e]) (p+q)
      (chowExterior f g p q a b) =
      chowExterior f' g' p q (properChowPushOver i f' f e.symm p a) (properChowPushOver j g' g h.symm q b) := by
  let := noetherianOverField f
  let := noetherianOverField g
  let := noetherianOverField f'
  let := noetherianOverField g'
  let := noetherianOverField (pullback.fst f g ≫ f)
  let := noetherianOverField (pullback.fst f' g' ≫ f')
  let m := productCycleMap i j e h
  dsimp only
  intro a b
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change nativePushHom m (CycleDimensionFunction.ofField (pullback.fst f g ≫ f)).dim
    (CycleDimensionFunction.ofField (pullback.fst f' g' ≫ f')).dim (exteriorCycle f g a.val b.val) =
    exteriorCycle f' g' (nativePushHom i (CycleDimensionFunction.ofField f).dim
      (CycleDimensionFunction.ofField f').dim a.val) (nativePushHom j (CycleDimensionFunction.ofField g).dim
      (CycleDimensionFunction.ofField g').dim b.val)
  rw [push_field_over m _ _ (product_over e h).symm,push_field_over i _ _ e,push_field_over j _ _ h]
  exact both_cross_cycles f g f' g' i j e h a.val b.val

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
