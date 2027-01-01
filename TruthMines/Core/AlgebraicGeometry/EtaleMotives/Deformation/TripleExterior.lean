/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ExteriorGysin
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalExterior
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorProperPush
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorSymmetry
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullComposition
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc

/-! # The associativity comparison on the actual triple product of schemes
Fundamental cycles take all generic multiplicities, including after an
inseparable scalar extension. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)
local notation "fg" => pullback.fst f g ≫ f
local notation "gh" => pullback.fst g h ≫ g

/-- The usual associator, with the structural convention that an exterior
product is graded over the structure morphism through its first factor. -/
def exteriorAssociator : pullback fg h ≅ pullback f gh :=
  pullback.congrHom pullback.condition rfl ≪≫ pullbackAssoc f g g h

@[reassoc] theorem exteriorAssociator_fst :
    (exteriorAssociator f g h).hom ≫ pullback.fst f gh =
    pullback.fst fg h ≫ pullback.fst f g := by simp [exteriorAssociator]
@[reassoc] theorem exteriorAssociator_snd_fst :
    (exteriorAssociator f g h).hom ≫ pullback.snd f gh ≫ pullback.fst g h =
    pullback.fst fg h ≫ pullback.snd f g := by simp [exteriorAssociator]
@[reassoc] theorem exteriorAssociator_snd_snd :
    (exteriorAssociator f g h).hom ≫ pullback.snd f gh ≫ pullback.snd g h =
    pullback.snd fg h := by simp [exteriorAssociator]

section ThreeMaps
variable {X' Y' Z' : Scheme.{u}}
private abbrev factorPair {A B C D : Scheme.{u}} {a : A ⟶ S} {b : B ⟶ S}
    {c : C ⟶ S} {d : D ⟶ S} (i : A ⟶ C) (j : B ⟶ D) (e : a = i≫c) (h : b=j≫d) :=
  pullback.map a b c d i j (𝟙 _) ((Category.comp_id _).trans e) ((Category.comp_id _).trans h)
@[reassoc] private theorem factor_fst {A B C D : Scheme.{u}} {a : A ⟶ S} {b : B ⟶ S}
    {c : C ⟶ S} {d : D ⟶ S} (i : A ⟶ C) (j : B ⟶ D) (e : a = i≫c) (h : b=j≫d) :
    factorPair i j e h ≫ pullback.fst c d = pullback.fst a b ≫ i := pullback.lift_fst ..
@[reassoc] private theorem factor_snd {A B C D : Scheme.{u}} {a : A ⟶ S} {b : B ⟶ S}
    {c : C ⟶ S} {d : D ⟶ S} (i : A ⟶ C) (j : B ⟶ D) (e : a = i≫c) (h : b=j≫d) :
    factorPair i j e h ≫ pullback.snd c d = pullback.snd a b ≫ j := pullback.lift_snd ..
private instance factor_closed {A B C D : Scheme.{u}} {a : A ⟶ S} {b : B ⟶ S}
    {c : C ⟶ S} {d : D ⟶ S} (i : A ⟶ C) (j : B ⟶ D) [IsClosedImmersion i] [IsClosedImmersion j]
    (e : a = i≫c) (h : b=j≫d) : IsClosedImmersion (factorPair i j e h) :=
  MorphismProperty.pullbackMap (P:=(@IsClosedImmersion : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsClosedImmersion i)) (inferInstanceAs (IsClosedImmersion j)) e h
private theorem pair_over {A B C D : Scheme.{u}} {a : A ⟶ S} {b : B ⟶ S}
    {c : C ⟶ S} {d : D ⟶ S} (i : A ⟶ C) (j : B ⟶ D) (e : a=i≫c) (h : b=j≫d) :
    pullback.fst a b ≫ a = factorPair i j e h ≫ pullback.fst c d ≫ c := by
  rw [factor_fst_assoc,←e]
variable (i : X' ⟶ X) (j : Y' ⟶ Y) (l : Z' ⟶ Z)
local notation "a" => i≫f
local notation "b" => j≫g
local notation "c" => l≫h
private abbrev mapLeftTriple :=
  factorPair (factorPair i j (rfl : (a) = _) (rfl : (b) = _)) l
    (pair_over i j (rfl : (a) = _) (rfl : (b) = _)) (rfl : (c) = _)
private abbrev mapRightTriple :=
  factorPair i (factorPair j l (rfl : (b) = _) (rfl : (c) = _))
    (rfl : (a) = _) (pair_over j l (rfl : (b) = _) (rfl : (c) = _))
private theorem triple_map_comm :
    mapLeftTriple f g h i j l ≫ (exteriorAssociator f g h).hom =
    (exteriorAssociator (a) (b) (c)).hom ≫ mapRightTriple f g h i j l := by
  apply pullback.hom_ext
  · simp only [mapLeftTriple,mapRightTriple,Category.assoc,exteriorAssociator_fst,
      factor_fst,factor_fst_assoc,exteriorAssociator_fst_assoc]
  · apply pullback.hom_ext
    · simp only [mapLeftTriple,mapRightTriple,Category.assoc,exteriorAssociator_snd_fst,
        factor_fst,factor_fst_assoc,factor_snd,factor_snd_assoc,exteriorAssociator_snd_fst_assoc]
    · simp only [mapLeftTriple,mapRightTriple,Category.assoc,exteriorAssociator_snd_snd,
        factor_snd,factor_snd_assoc,exteriorAssociator_snd_snd_assoc]
end ThreeMaps

variable {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k))
   [LocallyOfFiniteType s] [QuasiCompact s] [LocallyOfFiniteType t] [QuasiCompact t]
   [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
local instance tripleExteriorNoeth1 : _root_.AlgebraicGeometry.IsNoetherian (pullback s t) := noetherianOverField (pullback.fst s t ≫ s)
local instance tripleExteriorNoeth2 : _root_.AlgebraicGeometry.IsNoetherian (pullback t s) := noetherianOverField (pullback.fst t s ≫ t)

private theorem iso_fundamental {A B : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian A]
    [_root_.AlgebraicGeometry.IsNoetherian B] (e : A ≅ B) :
    cycleExtend (X:=A) (Y:=B) ⟨e.hom,e.hom.isClosedEmbedding.injective⟩ (fundamentalCycle A) =
    fundamentalCycle B := by
  ext b
  obtain ⟨a,rfl⟩ := e.hom.homeomorph.surjective b
  exact (cycleExtend_apply_image (X:=A) (Y:=B) _ _ a).trans (fundamentalCycle_iso_apply e a).symm

private theorem exterior_fundamental_integral_right [IsIntegral Y] :
    exteriorCycle s t (fundamentalCycle X) (fundamentalCycle Y) = fundamentalCycle (pullback s t) := by
  rw [←fiberPullCycle_eq_exterior_fundamental, fiberPullCycle_fundamental]

theorem exterior_fundamental_integral_left [IsIntegral X] :
    exteriorCycle s t (fundamentalCycle X) (fundamentalCycle Y) = fundamentalCycle (pullback s t) := by
  rw [←exteriorCycle_swap t s,exterior_fundamental_integral_right t s]
  exact iso_fundamental (pullbackSymmetry t s)

section Triple
variable (v : Z ⟶ Spec (.of k)) [LocallyOfFiniteType v] [QuasiCompact v]
    [_root_.AlgebraicGeometry.IsNoetherian Z]
local notation "st" => pullback.fst s t ≫ s
local notation "tv" => pullback.fst t v ≫ t
local instance tripleExteriorNoeth3 : _root_.AlgebraicGeometry.IsNoetherian (pullback t v) := noetherianOverField (pullback.fst t v ≫ t)
local instance tripleExteriorNoeth4 : _root_.AlgebraicGeometry.IsNoetherian (pullback st v) := noetherianOverField (pullback.fst st v ≫ st)
local instance tripleExteriorNoeth5 : _root_.AlgebraicGeometry.IsNoetherian (pullback s tv) := noetherianOverField (pullback.fst s tv ≫ s)

variable (A : IntegralSubscheme X) (B : IntegralSubscheme Y) (C : IntegralSubscheme Z)
local notation "α" => A.inclusion ≫ s
local notation "β" => B.inclusion ≫ t
local notation "γ" => C.inclusion ≫ v
local notation "ab" => pullback.fst (α) (β) ≫ (α)
local notation "bc" => pullback.fst (β) (γ) ≫ (β)
local notation "leftMap" => mapLeftTriple s t v A.inclusion B.inclusion C.inclusion
local notation "rightMap" => mapRightTriple s t v A.inclusion B.inclusion C.inclusion
local notation "asr" => exteriorAssociator s t v
private abbrev closedExtension {P Q : Scheme.{u}} [CompactSpace P] [CompactSpace Q]
    (i : P ⟶ Q) [IsClosedImmersion i] :=
  cycleExtend (X:=P) (Y:=Q) ⟨i,i.isClosedEmbedding.injective⟩
private theorem extension_pair {P Q R T : Scheme.{u}} {a : P ⟶ Spec (.of k)} {b : Q ⟶ Spec (.of k)}
    {c : R ⟶ Spec (.of k)} {d : T ⟶ Spec (.of k)}
    [LocallyOfFiniteType a] [LocallyOfFiniteType b] [LocallyOfFiniteType c] [LocallyOfFiniteType d]
    [QuasiCompact a] [QuasiCompact b] [QuasiCompact c] [QuasiCompact d]
    [_root_.AlgebraicGeometry.IsNoetherian P] [_root_.AlgebraicGeometry.IsNoetherian Q]
    [_root_.AlgebraicGeometry.IsNoetherian R] [_root_.AlgebraicGeometry.IsNoetherian T]
    [_root_.AlgebraicGeometry.IsNoetherian (pullback a b)] [_root_.AlgebraicGeometry.IsNoetherian (pullback c d)]
    (i : P ⟶ R) (j : Q ⟶ T) [IsClosedImmersion i] [IsClosedImmersion j]
    (he : a=i≫c) (hh : b=j≫d) (x : AlgebraicCycle P ℤ) (y : AlgebraicCycle Q ℤ) :
    closedExtension (factorPair i j he hh) (exteriorCycle a b x y) =
      exteriorCycle c d (closedExtension i x) (closedExtension j y) :=
  ChowPush.exteriorCycle_closedMorphisms a b c d i j he hh x y

private theorem triple_fundamental :
    closedExtension (asr).hom
      (exteriorCycle st v (exteriorCycle s t (closedExtension A.inclusion (fundamentalCycle _))
        (closedExtension B.inclusion (fundamentalCycle _))) (closedExtension C.inclusion (fundamentalCycle _))) =
    exteriorCycle s tv (closedExtension A.inclusion (fundamentalCycle _))
      (exteriorCycle t v (closedExtension B.inclusion (fundamentalCycle _)) (closedExtension C.inclusion (fundamentalCycle _))) := by
  let := noetherianOverField (pullback.fst (α) (β) ≫ (α))
  let := noetherianOverField (pullback.fst (β) (γ) ≫ (β))
  let := noetherianOverField (pullback.fst (ab) (γ) ≫ (ab))
  let := noetherianOverField (pullback.fst (α) (bc) ≫ (α))
  rw [←extension_pair A.inclusion B.inclusion rfl rfl,←extension_pair B.inclusion C.inclusion rfl rfl]
  rw [←extension_pair _ C.inclusion (pair_over A.inclusion B.inclusion rfl rfl) rfl,
    ←extension_pair A.inclusion _ rfl (pair_over B.inclusion C.inclusion rfl rfl),
    exteriorCycle_fundamental_pair (α) (β),exteriorCycle_fundamental_pair (β) (γ),
    exterior_fundamental_integral_right (ab) (γ),exterior_fundamental_integral_left (α) (bc)]
  change closedExtension (asr).hom (closedExtension (leftMap) (fundamentalCycle _)) =
    closedExtension (rightMap) (fundamentalCycle _)
  refine (cycleExtend_comp (X:=pullback (ab) (γ)) (Y:=pullback st v) (Z:=pullback s tv)
    ⟨leftMap,(leftMap).isClosedEmbedding.injective⟩
    ⟨(asr).hom,(asr).hom.isClosedEmbedding.injective⟩ (fundamentalCycle _)).trans ?_
  exact cycleExtend_fundamental_iso ((leftMap)≫(asr).hom) (rightMap)
    (exteriorAssociator (α) (β) (γ)) (triple_map_comm s t v _ _ _).symm

private theorem inductionClosed {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T]
    {P : AlgebraicCycle T ℤ → Prop} (a : AlgebraicCycle T ℤ) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b)) (smul : ∀ (n : ℤ) a, P a → P (n • a))
    (whole : ∀ W : IntegralSubscheme T, P (closedExtension W.inclusion (fundamentalCycle W.carrier))) : P a := by
  induction a using cycle_induction_on with
  | z => exact zero
  | add a b ha hb => exact add _ _ ha hb
  | sg t n =>
    let W := pointClosure T t
    have e : closedExtension W.inclusion (fundamentalCycle _) = pointBasisOne T t := by
      rw [fundamentalCycle_eq_pointBasisOne]
      change cycleExtend _ (pointBasisOne _ _) = _
      rw [cycleExtend_pointBasisOne]
      exact congrArg (pointBasisOne T) (pointClosure_generic t)
    have hn : (cycleFiniteEquiv T).symm (Finsupp.single t n) = n • pointBasisOne T t := by
      apply (cycleFiniteEquiv T).injective
      simp [pointBasisOne,Finsupp.smul_single]
    rw [hn,←e]
    exact smul _ _ (whole _)

/-- The geometric associator preserves three arbitrary cycles already on the
free integral group, with the true lengths on inseparable fibre products. -/
theorem exteriorCycle_assoc (x : AlgebraicCycle X ℤ) (y : AlgebraicCycle Y ℤ) (z : AlgebraicCycle Z ℤ) :
    cycleExtend ⟨(asr).hom,(asr).hom.isClosedEmbedding.injective⟩
      (exteriorCycle st v (exteriorCycle s t x y) z) =
    exteriorCycle s tv x (exteriorCycle t v y z) := by
  induction x using inductionClosed with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | smul n a ha => simp [ha]
  | whole A =>
    induction y using inductionClosed with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | smul n a ha => simp [ha]
    | whole B =>
      induction z using inductionClosed with
      | zero => simp
      | add a b ha hb => simp [ha,hb]
      | smul n a ha => simp [ha]
      | whole C => exact triple_fundamental s t v A B C

theorem exteriorAssociator_field :
    (asr).hom ≫ pullback.fst s tv ≫ s = pullback.fst st v ≫ st := by
  rw [exteriorAssociator_fst_assoc]

/-- Stacks, Lemma 42.61.5: integral external multiplication is associative
through the canonical geometric identification of the fibre products. -/
theorem chowExterior_assoc (p q r n : ℤ) (hn : n=(p+q)+r) (hn' : n=p+(q+r))
    (x : ChowGroup (.ofField s) p) (y : ChowGroup (.ofField t) q) (z : ChowGroup (.ofField v) r) :
    ChowPush.properChowPushOver (asr).hom (pullback.fst s tv ≫ s) (pullback.fst st v ≫ st)
      (exteriorAssociator_field s t v) n
      (exteriorAtField st v (p+q) r n hn (chowExterior s t p q x y) z) =
    exteriorAtField s tv p (q+r) n hn' x (chowExterior t v q r y z) := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  rw [chowExterior_mk,chowExterior_mk,exteriorAtField_mk,exteriorAtField_mk]
  apply congrArg (QuotientAddGroup.mk (s:=rationalEquivalences (.ofField (pullback.fst s tv ≫ s)) n))
  apply Subtype.ext
  let dl := (CycleDimensionFunction.ofField (pullback.fst st v ≫ st)).dim
  let dr := (CycleDimensionFunction.ofField (pullback.fst s tv ≫ s)).dim
  have eq : dr ∘ (asr).hom = dl :=
    congrArg CycleDimensionFunction.dim ((ofField_onClosed (asr).hom (pullback.fst s tv ≫ s)).trans
      (ofField_congr (exteriorAssociator_field s t v)))
  let leftCycle := exteriorCycle st v (exteriorCycle s t a.val b.val) c.val
  change AlgebraicCycle.map (asr).hom dl dr leftCycle = _
  exact (congrArg (fun l ↦ AlgebraicCycle.map (asr).hom l dr leftCycle) eq.symm).trans
    ((closedCyclePush_eq_extend (asr).hom dr _).trans (exteriorCycle_assoc s t v _ _ _))
end Triple

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
