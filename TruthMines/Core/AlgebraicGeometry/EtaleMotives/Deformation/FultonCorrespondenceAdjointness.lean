/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.FultonCorrespondenceGeometry
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NumericalPairing

/-! # Degree adjointness of a correspondence and its transpose

For actual smooth proper schemes over the same arbitrary field,
the integral and rational actions of a correspondence and its transpose
are adjoint under complementary intersection degree. This is the
intersection-theoretic adjointness consequence of Fulton's Definitions
16.1.1--2 and the refined projection formula (Proposition 8.1.1(c),
Example 8.1.7). The interchange of independent refined Gysin maps is
Fulton Theorem 6.4. Both independent diagonal cuts and their common support
are constructed; no abstract pairing compatibility is assumed. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open NormalDeformation NormalDeformation.ChangeAmbient ChowPush
@[expose] public noncomputable section
universe u

section FultonTransposeAdjointness
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian
attribute [local instance] subschemePullbackNoetherian fieldPullbackNoetherian

variable {k : Type u} [Field k]

/-- Structure morphism on the common intersection support `pullback iA iB ⟶ Spec k`. -/
abbrev commonSupportField {S X₁ X₂ : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (f : S ⟶ X₁) (I₁ : X₁.IdealSheafData)
    (g : S ⟶ X₂) (I₂ : X₂.IdealSheafData) :
    pullback (I₁.comap f).subschemeι (I₂.comap g).subschemeι ⟶ Spec (.of k) :=
  pullback.fst (I₁.comap f).subschemeι (I₂.comap g).subschemeι ≫
    (I₁.comap f).subschemeι ≫ s

/-- The existing centre map with the displayed target-test equality. -/
private abbrev comapCenterMap {S₁ S₂ W : Scheme.{u}}
    (Φ : S₁ ⟶ S₂) (g₁ : S₁ ⟶ W) (g₂ : S₂ ⟶ W) (hg : Φ ≫ g₂ = g₁)
    (I : W.IdealSheafData) :
    (I.comap g₁).subscheme ⟶ (I.comap g₂).subscheme :=
  centerOn Φ (I.comap g₂) (I.comap g₁)
    ((congrArg I.comap hg.symm).trans (I.comap_comp Φ g₂))

private theorem comapCenterMap_ambient {S₁ S₂ W : Scheme.{u}}
    (Φ : S₁ ⟶ S₂) (g₁ : S₁ ⟶ W) (g₂ : S₂ ⟶ W) (hg : Φ ≫ g₂ = g₁)
    (I : W.IdealSheafData) :
    comapCenterMap Φ g₁ g₂ hg I ≫ (I.comap g₂).subschemeι =
      (I.comap g₁).subschemeι ≫ Φ := by
  subst g₁
  exact testCenter_ambient Φ g₂ I

private theorem comapCenterMap_isProper {S₁ S₂ W : Scheme.{u}}
    (Φ : S₁ ⟶ S₂) [IsProper Φ] (g₁ : S₁ ⟶ W) (g₂ : S₂ ⟶ W) (hg : Φ ≫ g₂ = g₁)
    (I : W.IdealSheafData) :
    IsProper (comapCenterMap Φ g₁ g₂ hg I) := by
  have hcomp_p : IsProper (comapCenterMap Φ g₁ g₂ hg I ≫ (I.comap g₂).subschemeι) := by
    rw [comapCenterMap_ambient]
    infer_instance
  exact (IsProper.comp_iff
    (f := comapCenterMap Φ g₁ g₂ hg I)
    (g := (I.comap g₂).subschemeι)).mp hcomp_p

attribute [local instance] comapCenterMap_isProper

private theorem comapCenterMap_over {S₁ S₂ W : Scheme.{u}}
    (s₁ : S₁ ⟶ Spec (.of k)) (s₂ : S₂ ⟶ Spec (.of k))
    (Φ : S₁ ⟶ S₂) (hΦ : Φ ≫ s₂ = s₁)
    (g₁ : S₁ ⟶ W) (g₂ : S₂ ⟶ W) (hg : Φ ≫ g₂ = g₁)
    (I : W.IdealSheafData) :
    comapCenterMap Φ g₁ g₂ hg I ≫ (I.comap g₂).subschemeι ≫ s₂ =
      (I.comap g₁).subschemeι ≫ s₁ := by
  rw [← Category.assoc, comapCenterMap_ambient, Category.assoc, hΦ]

private theorem comapCenterMap_comp_test {S₁ S₂ X₁ X₂ : Scheme.{u}}
    (Φ : S₁ ⟶ S₂)
    (f₁ : S₁ ⟶ X₁) (f₂ : S₂ ⟶ X₁) (hf : Φ ≫ f₂ = f₁)
    (g₁ : S₁ ⟶ X₂) (g₂ : S₂ ⟶ X₂) (hg : Φ ≫ g₂ = g₁)
    (I₂ : X₂.IdealSheafData) :
    comapCenterMap Φ g₁ g₂ hg I₂ ≫ ((I₂.comap g₂).subschemeι ≫ f₂) =
      (I₂.comap g₁).subschemeι ≫ f₁ := by
  rw [← Category.assoc, comapCenterMap_ambient, Category.assoc, hf]

private theorem proper_gysinOn_comap {S₁ S₂ W : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian S₁] [_root_.AlgebraicGeometry.IsNoetherian S₂]
    (s₁ : S₁ ⟶ Spec (.of k)) (s₂ : S₂ ⟶ Spec (.of k))
    [LocallyOfFiniteType s₁] [LocallyOfFiniteType s₂]
    [QuasiCompact s₁] [QuasiCompact s₂] [IsSeparated s₁] [IsSeparated s₂]
    (Φ : S₁ ⟶ S₂) [IsProper Φ] (hΦ : Φ ≫ s₂ = s₁)
    (g₁ : S₁ ⟶ W) (g₂ : S₂ ⟶ W) (hg : Φ ≫ g₂ = g₁)
    (I : W.IdealSheafData) (r : ℕ) (hr : LocallyRegularSequence I r)
    (p n : ℤ) (hn : n = p + (r : ℤ)) (Θ : ChowGroup (.ofField s₁) n) :
    properChowPushOver (comapCenterMap Φ g₁ g₂ hg I)
      ((I.comap g₂).subschemeι ≫ s₂) ((I.comap g₁).subschemeι ≫ s₁)
      (comapCenterMap_over s₁ s₂ Φ hΦ g₁ g₂ hg I) p
      (gysinOnAt g₁ I (I.comap g₁) rfl r hr s₁ p n hn Θ) =
    gysinOnAt g₂ I (I.comap g₂) rfl r hr s₂ p n hn
      (properChowPushOver Φ s₂ s₁ hΦ n Θ) := by
  subst hn
  exact proper_gysinOn Φ g₂ g₁ hg I (I.comap g₂) (I.comap g₁) rfl rfl r hr s₂ s₁ hΦ
    (comapCenterMap Φ g₁ g₂ hg I)
    (comapCenterMap_ambient Φ g₁ g₂ hg I)
    (comapCenterMap_over s₁ s₂ Φ hΦ g₁ g₂ hg I) p Θ

private theorem chowDegree_orderedRefinedIntersection {S X₁ X₂ : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian S]
    (s : S ⟶ Spec (.of k)) [IsProper s]
    (f : S ⟶ X₁) (I₁ : X₁.IdealSheafData) (r₁ : ℕ) (hr₁ : LocallyRegularSequence I₁ r₁)
    (g : S ⟶ X₂) (I₂ : X₂.IdealSheafData) (r₂ : ℕ) (hr₂ : LocallyRegularSequence I₂ r₂)
    (n : ℤ) (hn : n = 0 + (r₁ : ℤ) + (r₂ : ℤ))
    (Θ : ChowGroup (.ofField s) n) :
    chowDegree (commonSupportField s f I₁ g I₂)
      (orderedRefinedIntersection f I₁ g I₂ s r₁ hr₁ r₂ hr₂ 0 n hn Θ) =
    chowDegree ((I₁.comap ((I₂.comap g).subschemeι ≫ f)).subschemeι ≫
        (I₂.comap g).subschemeι ≫ s)
      (refinedGysin ((I₂.comap g).subschemeι ≫ f) I₁ r₁ hr₁
        ((I₂.comap g).subschemeι ≫ s) 0
        (gysinOnAt g I₂ (I₂.comap g) rfl r₂ hr₂ s (0 + (r₁ : ℤ)) n hn Θ)) :=
  chowDegree_properPushOver (orderedCenterToCommon f I₁ g I₂).hom
    (commonSupportField s f I₁ g I₂)
    ((I₁.comap ((I₂.comap g).subschemeι ≫ f)).subschemeι ≫ (I₂.comap g).subschemeι ≫ s)
    (orderedCenterToCommon_field f I₁ g I₂ s)
    (refinedGysin ((I₂.comap g).subschemeι ≫ f) I₁ r₁ hr₁
      ((I₂.comap g).subschemeι ≫ s) 0
      (gysinOnAt g I₂ (I₂.comap g) rfl r₂ hr₂ s (0 + (r₁ : ℤ)) n hn Θ))

/-- Commutation of `chowDegree` across the two orderings of `orderedRefinedIntersection`. -/
theorem orderedDegree_commute {S X₁ X₂ : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian S]
    (s : S ⟶ Spec (.of k)) [IsProper s]
    (f : S ⟶ X₁) (I₁ : X₁.IdealSheafData) (r₁ : ℕ) (hr₁ : LocallyRegularSequence I₁ r₁)
    (g : S ⟶ X₂) (I₂ : X₂.IdealSheafData) (r₂ : ℕ) (hr₂ : LocallyRegularSequence I₂ r₂)
    (n : ℤ) (hn : n = 0 + (r₁ : ℤ) + (r₂ : ℤ))
    (Θ : ChowGroup (.ofField s) n) :
    chowDegree (commonSupportField s f I₁ g I₂)
      (orderedRefinedIntersection f I₁ g I₂ s r₁ hr₁ r₂ hr₂ 0 n hn Θ) =
    chowDegree (commonSupportField s g I₂ f I₁)
      (orderedRefinedIntersection g I₂ f I₁ s r₂ hr₂ r₁ hr₁ 0 n (by omega) Θ) :=
  (chowDegree_properPushOver
    (pullbackSymmetry (I₁.comap f).subschemeι (I₂.comap g).subschemeι).hom
    (commonSupportField s g I₂ f I₁) (commonSupportField s f I₁ g I₂)
    (supportSwap_field s f I₁ g I₂)
    (orderedRefinedIntersection f I₁ g I₂ s r₁ hr₁ r₂ hr₂ 0 n hn Θ)).symm.trans
    (congrArg (chowDegree (commonSupportField s g I₂ f I₁))
      (refinedGysin_commute s f I₁ r₁ hr₁ g I₂ r₂ hr₂ 0 n hn Θ))

/-- Proper covariance of `chowDegree` on `orderedRefinedIntersection`. -/
theorem orderedDegree_proper_transport {S₁ S₂ X₁ X₂ : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian S₁] [_root_.AlgebraicGeometry.IsNoetherian S₂]
    (s₁ : S₁ ⟶ Spec (.of k)) (s₂ : S₂ ⟶ Spec (.of k))
    [IsProper s₁] [IsProper s₂]
    (Φ : S₁ ⟶ S₂) [IsProper Φ] (hΦ : Φ ≫ s₂ = s₁)
    (f₁ : S₁ ⟶ X₁) (f₂ : S₂ ⟶ X₁) (hf : Φ ≫ f₂ = f₁)
    (I₁ : X₁.IdealSheafData) (r₁ : ℕ) (hr₁ : LocallyRegularSequence I₁ r₁)
    (g₁ : S₁ ⟶ X₂) (g₂ : S₂ ⟶ X₂) (hg : Φ ≫ g₂ = g₁)
    (I₂ : X₂.IdealSheafData) (r₂ : ℕ) (hr₂ : LocallyRegularSequence I₂ r₂)
    (n : ℤ) (hn : n = 0 + (r₁ : ℤ) + (r₂ : ℤ))
    (Θ : ChowGroup (.ofField s₁) n) :
    chowDegree (commonSupportField s₁ f₁ I₁ g₁ I₂)
      (orderedRefinedIntersection f₁ I₁ g₁ I₂ s₁ r₁ hr₁ r₂ hr₂ 0 n hn Θ) =
    chowDegree (commonSupportField s₂ f₂ I₁ g₂ I₂)
      (orderedRefinedIntersection f₂ I₁ g₂ I₂ s₂ r₁ hr₁ r₂ hr₂ 0 n hn
        (properChowPushOver Φ s₂ s₁ hΦ n Θ)) := by
  have hL := chowDegree_orderedRefinedIntersection s₁ f₁ I₁ r₁ hr₁ g₁ I₂ r₂ hr₂ n hn Θ
  have hR := chowDegree_orderedRefinedIntersection s₂ f₂ I₁ r₁ hr₁ g₂ I₂ r₂ hr₂ n hn
    (properChowPushOver Φ s₂ s₁ hΦ n Θ)
  have hg₁ := proper_gysinOn_comap s₁ s₂ Φ hΦ g₁ g₂ hg I₂ r₂ hr₂ (0 + (r₁ : ℤ)) n hn Θ
  have hg₂ := proper_gysinOn_comap
    ((I₂.comap g₁).subschemeι ≫ s₁) ((I₂.comap g₂).subschemeι ≫ s₂)
    (comapCenterMap Φ g₁ g₂ hg I₂) (comapCenterMap_over s₁ s₂ Φ hΦ g₁ g₂ hg I₂)
    ((I₂.comap g₁).subschemeι ≫ f₁) ((I₂.comap g₂).subschemeι ≫ f₂)
    (comapCenterMap_comp_test Φ f₁ f₂ hf g₁ g₂ hg I₂)
    I₁ r₁ hr₁ 0 (0 + (r₁ : ℤ)) rfl
    (gysinOnAt g₁ I₂ (I₂.comap g₁) rfl r₂ hr₂ s₁ (0 + (r₁ : ℤ)) n hn Θ)
  have hdeg_m₂ := chowDegree_properPushOver
    (comapCenterMap (comapCenterMap Φ g₁ g₂ hg I₂)
      ((I₂.comap g₁).subschemeι ≫ f₁) ((I₂.comap g₂).subschemeι ≫ f₂)
      (comapCenterMap_comp_test Φ f₁ f₂ hf g₁ g₂ hg I₂) I₁)
    ((I₁.comap ((I₂.comap g₂).subschemeι ≫ f₂)).subschemeι ≫ (I₂.comap g₂).subschemeι ≫ s₂)
    ((I₁.comap ((I₂.comap g₁).subschemeι ≫ f₁)).subschemeι ≫ (I₂.comap g₁).subschemeι ≫ s₁)
    (comapCenterMap_over ((I₂.comap g₁).subschemeι ≫ s₁) ((I₂.comap g₂).subschemeι ≫ s₂)
      (comapCenterMap Φ g₁ g₂ hg I₂) (comapCenterMap_over s₁ s₂ Φ hΦ g₁ g₂ hg I₂)
      ((I₂.comap g₁).subschemeι ≫ f₁) ((I₂.comap g₂).subschemeι ≫ f₂)
      (comapCenterMap_comp_test Φ f₁ f₂ hf g₁ g₂ hg I₂) I₁)
    (refinedGysin ((I₂.comap g₁).subschemeι ≫ f₁) I₁ r₁ hr₁
      ((I₂.comap g₁).subschemeι ≫ s₁) 0
      (gysinOnAt g₁ I₂ (I₂.comap g₁) rfl r₂ hr₂ s₁ (0 + (r₁ : ℤ)) n hn Θ))
  exact hL.trans (hdeg_m₂.symm.trans ((congrArg
    (chowDegree ((I₁.comap ((I₂.comap g₂).subschemeι ≫ f₂)).subschemeι ≫
      (I₂.comap g₂).subschemeι ≫ s₂))
    (hg₂.trans (congrArg
      (refinedGysin ((I₂.comap g₂).subschemeι ≫ f₂) I₁ r₁ hr₁
        ((I₂.comap g₂).subschemeι ≫ s₂) 0)
      hg₁))).trans hR.symm))

private theorem quadSecondOnFirst_over {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    (((Scheme.Hom.ker (pullback.diagonal sX)).comap (quadTestFirst sX sY)).subschemeι ≫
      quadTestSecond sX sY) ≫ (pullback.fst sY sY ≫ sY) =
    ((Scheme.Hom.ker (pullback.diagonal sX)).comap (quadTestFirst sX sY)).subschemeι ≫
      corrQuadStructure sX sY := by
  rw [Category.assoc, quadTestSecond_over]

private theorem quadSecondOnFirst_isProper {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY] :
    IsProper (((Scheme.Hom.ker (pullback.diagonal sX)).comap (quadTestFirst sX sY)).subschemeι ≫
      quadTestSecond sX sY) := by
  have hcomp_p : IsProper ((((Scheme.Hom.ker (pullback.diagonal sX)).comap (quadTestFirst sX sY)).subschemeι ≫
      quadTestSecond sX sY) ≫ (pullback.fst sY sY ≫ sY)) := by
    rw [quadSecondOnFirst_over]
    infer_instance
  exact (IsProper.comp_iff
    (f := ((Scheme.Hom.ker (pullback.diagonal sX)).comap (quadTestFirst sX sY)).subschemeι ≫ quadTestSecond sX sY)
    (g := pullback.fst sY sY ≫ sY)).mp hcomp_p

private theorem orderedDegree_eval_push {X Y : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX : ℕ) [SmoothOfRelativeDimension dX sX]
    (p' r m₀ n : ℤ) (hm₀ : m₀ = p' + r) (hn : n = m₀ + (dX : ℤ))
    (X_pair : ChowGroup (.ofField (corrTripleStructure sX sY)) (p' + (dX : ℤ)))
    (u : ChowGroup (.ofField sY) r) :
    haveI : IsProper (((Scheme.Hom.ker (pullback.diagonal sX)).comap (quadTestFirst sX sY)).subschemeι ≫
      quadTestSecond sX sY) := quadSecondOnFirst_isProper sX sY
    HEq
      (properChowPushOver
        (((Scheme.Hom.ker (pullback.diagonal sX)).comap (quadTestFirst sX sY)).subschemeι ≫
          quadTestSecond sX sY)
        (pullback.fst sY sY ≫ sY)
        (((Scheme.Hom.ker (pullback.diagonal sX)).comap (quadTestFirst sX sY)).subschemeι ≫
          corrQuadStructure sX sY)
        (quadSecondOnFirst_over sX sY) m₀
        (gysinOnAt (quadTestFirst sX sY) (Scheme.Hom.ker (pullback.diagonal sX)) _ rfl
          dX (locallyRegularSequence_diagonal sX dX) (corrQuadStructure sX sY) m₀ n hn
          (exteriorAtField (corrTripleStructure sX sY) sY (p' + (dX : ℤ)) r n (by omega) X_pair u)))
      (chowExterior sY sY p' r
        (properChowPushOver (corrActionProjY sX sY) sY
          (((Scheme.Hom.ker (pullback.diagonal sX)).comap (corrFirstTest sX sY)).subschemeι ≫
            corrTripleStructure sX sY)
          (corrActionProjY_over sX sY) p'
          (refinedGysin (corrFirstTest sX sY) (Scheme.Hom.ker (pullback.diagonal sX))
            dX (locallyRegularSequence_diagonal sX dX) (corrTripleStructure sX sY) p' X_pair)) u) := by
  subst hm₀
  subst hn
  apply heq_of_eq
  let I_X := Scheme.Hom.ker (pullback.diagonal sX)
  let R_X := locallyRegularSequence_diagonal sX dX
  let f := quadTestSecond sX sY
  let g := quadTestFirst sX sY
  let iB := (I_X.comap g).subschemeι
  let sYY := pullback.fst sY sY ≫ sY
  let J_X := I_X.comap (corrFirstTest sX sY)
  let sA₁ := J_X.subschemeι ≫ corrTripleStructure sX sY
  let projY : J_X.subscheme ⟶ Y := corrActionProjY sX sY
  have hprojY_over : projY ≫ sY = sA₁ := corrActionProjY_over sX sY
  have hbf_prop : IsProper (iB ≫ f) := quadSecondOnFirst_isProper sX sY
  let prodProjY : pullback sA₁ sY ⟶ pullback sY sY :=
    pullback.map sA₁ sY sY sY projY (𝟙 Y) (𝟙 _)
      ((Category.comp_id _).trans hprojY_over.symm)
      ((Category.comp_id _).trans (Category.id_comp sY).symm)
  have hprodProjY_prop : IsProper prodProjY :=
    MorphismProperty.pullbackMap (P := (@IsProper : MorphismProperty Scheme.{u}))
      (inferInstanceAs (IsProper projY)) (inferInstanceAs (IsProper (𝟙 Y)))
      hprojY_over.symm (Category.id_comp sY).symm
  have hprodProjY_over : prodProjY ≫ sYY = pullback.fst sA₁ sY ≫ sA₁ := by
    dsimp only [prodProjY, sYY]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, hprojY_over]
  let ex := exteriorCenterIso (corrTripleStructure sX sY) sY (corrFirstTest sX sY) I_X
  have hex_comp : ex.hom ≫ prodProjY = iB ≫ f := by
    apply pullback.hom_ext
    · dsimp only [prodProjY, f, quadTestSecond, projY, corrActionProjY]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc ex.hom,
          exteriorCenterIso_fst, testCenter_ambient_assoc, Category.assoc, pullback.lift_fst]
    · dsimp only [prodProjY, f, quadTestSecond]
      rw [Category.assoc, pullback.lift_snd, Category.comp_id,
          exteriorCenterIso_snd, Category.assoc, pullback.lift_snd]
  rw [ChangeAmbient.properPushOver_congr hex_comp.symm sYY (iB ≫ corrQuadStructure sX sY)
        (quadSecondOnFirst_over sX sY)
        (by rw [Category.assoc, hprodProjY_over, exteriorCenter_field]),
      ← ChangeAmbient.properComp ex.hom prodProjY
        (iB ≫ corrQuadStructure sX sY) (pullback.fst sA₁ sY ≫ sA₁) sYY
        (exteriorCenter_field (corrTripleStructure sX sY) sY (corrFirstTest sX sY) I_X)
        hprodProjY_over (by rw [Category.assoc, hprodProjY_over, exteriorCenter_field]),
      AddMonoidHom.comp_apply]
  have hrg := refinedGysin_exterior (corrTripleStructure sX sY) sY (corrFirstTest sX sY)
    I_X dX R_X p' r X_pair u
  dsimp only [exteriorTestGysin, AddMonoidHom.comp_apply] at hrg
  rw [hrg]
  have hpush_p := chowExterior_proper_push sA₁ sY sY sY projY (𝟙 Y)
    hprojY_over.symm (Category.id_comp sY).symm p' r
    (refinedGysin (corrFirstTest sX sY) I_X dX R_X (corrTripleStructure sX sY) p' X_pair) u
  have hid_u : properChowPushOver (𝟙 Y) sY sY (Category.id_comp sY) r u = u :=
    DFunLike.congr_fun (properChowPush_id sY r) u
  exact hpush_p.trans (by rw [hid_u])

/-- Evaluation of the first-then-second diagonal intersection degree on
`(((X ×_k Y) ×_k X) ×_k Y)` as `deg_Y(Γ_*(w) ·_Y u)`. -/
theorem orderedDegree_eval_first {X Y : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q r n : ℤ) (hn_sum : n = (p + q) + r)
    (hn_dim : n = 0 + (dY : ℤ) + (dX : ℤ))
    (hY : (p + q - (dX : ℤ)) + r = (dY : ℤ))
    (Γ : ChowGroup (.ofField (prodStructureMorphism sX sY)) p)
    (w : ChowGroup (.ofField sX) q)
    (u : ChowGroup (.ofField sY) r) :
    chowDegree
      (commonSupportField (corrQuadStructure sX sY)
        (quadTestSecond sX sY) (Scheme.Hom.ker (pullback.diagonal sY))
        (quadTestFirst sX sY) (Scheme.Hom.ker (pullback.diagonal sX)))
      (orderedRefinedIntersection
        (quadTestSecond sX sY) (Scheme.Hom.ker (pullback.diagonal sY))
        (quadTestFirst sX sY) (Scheme.Hom.ker (pullback.diagonal sX))
        (corrQuadStructure sX sY)
        dY (locallyRegularSequence_diagonal sY dY)
        dX (locallyRegularSequence_diagonal sX dX)
        0 n hn_dim
        (exteriorAtField (corrTripleStructure sX sY) sY (p + q) r n hn_sum
          (chowExterior (prodStructureMorphism sX sY) sX p q Γ w) u)) =
    intersectionDegree sY dY (p + q - (dX : ℤ)) r hY
      (chowCorrespondenceAction sX sY dX p q Γ w) u := by
  let sYY := pullback.fst sY sY ≫ sY
  let I_Y := Scheme.Hom.ker (pullback.diagonal sY)
  let I_X := Scheme.Hom.ker (pullback.diagonal sX)
  let R_Y := locallyRegularSequence_diagonal sY dY
  let R_X := locallyRegularSequence_diagonal sX dX
  let f := quadTestSecond sX sY
  let g := quadTestFirst sX sY
  let iB := (I_X.comap g).subschemeι
  let sT := commonSupportField (corrQuadStructure sX sY) f I_Y g I_X
  have hbf_over : (iB ≫ f) ≫ sYY = iB ≫ corrQuadStructure sX sY := quadSecondOnFirst_over sX sY
  have hbf_prop : IsProper (iB ≫ f) := quadSecondOnFirst_isProper sX sY
  dsimp only [orderedRefinedIntersection, AddMonoidHom.comp_apply]
  rw [chowDegree_properPushOver (orderedCenterToCommon f I_Y g I_X).hom sT _
        (orderedCenterToCommon_field f I_Y g I_X (corrQuadStructure sX sY))]
  let z_img : I_Y.subscheme ⟶ Y := inv (pullback.diagonal sY).toImage
  let u_img : (I_Y.comap (iB ≫ f)).subscheme ⟶ Y := ChangeAmbient.centerMap (iB ≫ f) I_Y ≫ z_img
  have hu_prop : IsProper u_img := by
    have hcm_prop : IsProper (ChangeAmbient.centerMap (iB ≫ f) I_Y) := by
      have hcomp_cm : IsProper (ChangeAmbient.centerMap (iB ≫ f) I_Y ≫ I_Y.subschemeι) := by
        rw [← (centerCartesian (iB ≫ f) I_Y).w]; infer_instance
      exact (IsProper.comp_iff (f := ChangeAmbient.centerMap (iB ≫ f) I_Y) (g := I_Y.subschemeι)).mp hcomp_cm
    dsimp only [u_img]
    infer_instance
  have hu_over : u_img ≫ sY = (I_Y.comap (iB ≫ f)).subschemeι ≫ iB ≫ corrQuadStructure sX sY := by
    dsimp only [u_img, z_img]
    rw [Category.assoc, image_over sY, ← Category.assoc, ← (centerCartesian (iB ≫ f) I_Y).w,
        Category.assoc, hbf_over]
  have hmap := mappedCentreOver I_Y (iB ≫ f) dY R_Y sYY (iB ≫ corrQuadStructure sX sY) hbf_over
    sY z_img (image_over sY) u_img hu_over rfl 0
    (diagonalPull sY dY 0 (0 + (dY : ℤ)) rfl) (centerEvaluationHom sY dY 0)
    (gysinOnAt g I_X _ rfl dX R_X (corrQuadStructure sX sY) (0 + (dY : ℤ)) n hn_dim
      (exteriorAtField (corrTripleStructure sX sY) sY (p + q) r n hn_sum
        (chowExterior (prodStructureMorphism sX sY) sX p q Γ w) u))
  rw [← chowDegree_properPushOver u_img sY _ hu_over, hmap]
  dsimp only [intersectionDegree, AddMonoidHom.comp_apply, AddMonoidHom.compHom,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  apply congrArg (chowDegree sY)
  rw [chowCorrespondenceAction_eq_direct sX sY dX p q Γ w]
  let p' := p + q - (dX : ℤ)
  have hpull_heq : ∀ (a₁ a₂ : ℤ) (ha : a₁ = a₂) (ha₁ : a₁ = 0 + (dY : ℤ))
      (c₁ : ChowGroup (.ofField sYY) a₁) (c₂ : ChowGroup (.ofField sYY) a₂),
      HEq c₁ c₂ →
      diagonalPull sY dY 0 a₁ ha₁ c₁ = diagonalPull sY dY 0 a₂ (by omega) c₂ := by
    intro a₁ a₂ ha ha₁ c₁ c₂ hcc
    subst ha
    cases eq_of_heq hcc
    rfl
  refine hpull_heq (0 + (dY : ℤ)) (p' + r) (by omega) rfl _ _ ?_
  have hgen_pair : ∀ (m₁ m₂ : ℤ) (hm : m₁ = m₂) (hm₂ : m₂ = p' + (dX : ℤ))
      (hn₁ : n = m₁ + r)
      (C₁ : ChowGroup (.ofField (corrTripleStructure sX sY)) m₁)
      (C₂ : ChowGroup (.ofField (corrTripleStructure sX sY)) m₂),
      HEq C₁ C₂ →
      HEq
        (properChowPushOver (iB ≫ f) sYY (iB ≫ corrQuadStructure sX sY) hbf_over (0 + (dY : ℤ))
          (gysinOnAt g I_X _ rfl dX R_X (corrQuadStructure sX sY) (0 + (dY : ℤ)) n hn_dim
            (exteriorAtField (corrTripleStructure sX sY) sY m₁ r n hn₁ C₁ u)))
        (chowExterior sY sY p' r
          (properChowPushOver (corrActionProjY sX sY) sY
            (((Scheme.Hom.ker (pullback.diagonal sX)).comap (corrFirstTest sX sY)).subschemeι ≫
              corrTripleStructure sX sY)
            (corrActionProjY_over sX sY) p'
            (gysinOnAt (corrFirstTest sX sY) I_X _ rfl dX R_X (corrTripleStructure sX sY)
              p' m₁ (by omega) C₁)) u) := by
    intro m₁ m₂ hm hm₂ hn₁ C₁ C₂ hCC
    subst hm
    cases eq_of_heq hCC
    subst hm₂
    simpa only [gysinOnAt_refl] using
      orderedDegree_eval_push sX sY dX p' r (0 + (dY : ℤ)) n (by omega) hn_dim C₁ u
  have hpq : p + q = p' + (dX : ℤ) := by omega
  have hcast : ∀ (a b : ℤ) (hab : a = b)
      (C : ChowGroup (.ofField (corrTripleStructure sX sY)) a),
      HEq C (hab ▸ C) := by
    intro a b hab C
    subst hab
    rfl
  exact hgen_pair (p + q) (p' + (dX : ℤ)) hpq rfl hn_sum
    (chowExterior (prodStructureMorphism sX sY) sX p q Γ w)
    (hpq ▸ chowExterior (prodStructureMorphism sX sY) sX p q Γ w)
    (hcast (p + q) (p' + (dX : ℤ)) hpq _)

private theorem chowCorrespondenceAction_adjoint_aux {X Y : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q r : ℤ)
    (hY : (p + q - (dX : ℤ)) + r = (dY : ℤ))
    (hX : q + (p + r - (dY : ℤ)) = (dX : ℤ))
    (Γ : ChowGroup (.ofField (prodStructureMorphism sX sY)) p)
    (w : ChowGroup (.ofField sX) q) (u : ChowGroup (.ofField sY) r) :
    intersectionDegree sY dY (p + q - (dX : ℤ)) r hY
      (chowCorrespondenceAction sX sY dX p q Γ w) u =
    intersectionDegree sX dX q (p + r - (dY : ℤ)) hX
      w (chowCorrespondenceAction sY sX dY p r (chowCorrespondenceTranspose sX sY p Γ) u) := by
  have heval_XY := orderedDegree_eval_first sX sY dX dY p q r ((p + q) + r) rfl (by omega) hY Γ w u
  have heval_YX := orderedDegree_eval_first sY sX dY dX p r q ((p + q) + r) (by omega) (by omega)
    (by omega : (p + r - (dY : ℤ)) + q = (dX : ℤ))
    (chowCorrespondenceTranspose sX sY p Γ) u w
  have hcomm := orderedDegree_commute (corrQuadStructure sX sY)
    (quadTestSecond sX sY) (Scheme.Hom.ker (pullback.diagonal sY))
    dY (locallyRegularSequence_diagonal sY dY)
    (quadTestFirst sX sY) (Scheme.Hom.ker (pullback.diagonal sX))
    dX (locallyRegularSequence_diagonal sX dX)
    ((p + q) + r) (by omega)
    (exteriorAtField (corrTripleStructure sX sY) sY (p + q) r ((p + q) + r) rfl
      (chowExterior (prodStructureMorphism sX sY) sX p q Γ w) u)
  have htrans := orderedDegree_proper_transport
    (corrQuadStructure sX sY) (corrQuadStructure sY sX)
    (fourFactorSwap sX sY) (fourFactorSwap_over sX sY)
    (quadTestFirst sX sY) (quadTestSecond sY sX) (fourFactorSwap_comp_second sX sY)
    (Scheme.Hom.ker (pullback.diagonal sX)) dX (locallyRegularSequence_diagonal sX dX)
    (quadTestSecond sX sY) (quadTestFirst sY sX) (fourFactorSwap_comp_first sX sY)
    (Scheme.Hom.ker (pullback.diagonal sY)) dY (locallyRegularSequence_diagonal sY dY)
    ((p + q) + r) (by omega)
    (exteriorAtField (corrTripleStructure sX sY) sY (p + q) r ((p + q) + r) rfl
      (chowExterior (prodStructureMorphism sX sY) sX p q Γ w) u)
  have hswap := congrArg
    (fun z ↦ chowDegree
      (commonSupportField (corrQuadStructure sY sX)
        (quadTestSecond sY sX) (Scheme.Hom.ker (pullback.diagonal sX))
        (quadTestFirst sY sX) (Scheme.Hom.ker (pullback.diagonal sY)))
      (orderedRefinedIntersection
        (quadTestSecond sY sX) (Scheme.Hom.ker (pullback.diagonal sX))
        (quadTestFirst sY sX) (Scheme.Hom.ker (pullback.diagonal sY))
        (corrQuadStructure sY sX)
        dX (locallyRegularSequence_diagonal sX dX)
        dY (locallyRegularSequence_diagonal sY dY)
        0 ((p + q) + r) (by omega) z))
    (chowExterior_fourFactorSwap sX sY p q r ((p + q) + r) rfl (by omega) Γ w u)
  exact heval_XY.symm.trans (hcomm.trans (htrans.trans (hswap.trans
    (heval_YX.trans (intersectionDegree_comm sX dX (p + r - (dY : ℤ)) q (by omega) hX _ w)))))

/-- **Integral degree adjointness** (Fulton, Theorem 6.4 and Proposition 8.1.1(c)):
On any smooth proper `k`-schemes `sX : X ⟶ Spec k` (relative dimension `dX`)
and `sY : Y ⟶ Spec k` (relative dimension `dY`), the correspondence action `Γ_*`
and the transposed correspondence action `(Γ^t)_*` are adjoint with respect to
the complementary integral intersection degree pairing:
`deg_Y(Γ_*(w) ·_Y u) = deg_X(w ·_X (Γ^t)_*(u))`. -/
theorem chowCorrespondenceAction_adjoint {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q r : ℤ)
    (hY : (p + q - (dX : ℤ)) + r = (dY : ℤ))
    (hX : q + (p + r - (dY : ℤ)) = (dX : ℤ)) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    ∀ (Γ : ChowGroup (.ofField (prodStructureMorphism sX sY)) p)
      (w : ChowGroup (.ofField sX) q) (u : ChowGroup (.ofField sY) r),
      intersectionDegree sY dY (p + q - (dX : ℤ)) r hY
        (chowCorrespondenceAction sX sY dX p q Γ w) u =
      intersectionDegree sX dX q (p + r - (dY : ℤ)) hX
        w (chowCorrespondenceAction sY sX dY p r (chowCorrespondenceTranspose sX sY p Γ) u) :=
  @chowCorrespondenceAction_adjoint_aux k _ X Y (noetherianOverField sX) (noetherianOverField sY)
    sX sY _ _ dX dY _ _ p q r hY hX

private theorem ratMap_one_tmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (a : A) :
    ratMap f ((1 : ℚ) ⊗ₜ[ℤ] a) = (1 : ℚ) ⊗ₜ[ℤ] (f a) := by
  simp [ratMap]

/-- **Rational degree adjointness** (Fulton, Theorem 6.4 and Proposition 8.1.1(c)):
On any smooth proper `k`-schemes `sX : X ⟶ Spec k` (relative dimension `dX`)
and `sY : Y ⟶ Spec k` (relative dimension `dY`), `rationalCorrespondenceAction`
and `rationalCorrespondenceTranspose` are adjoint under `rationalIntersectionDegree`:
`⟨Γ_*(w), u⟩_{Y, ℚ} = ⟨w, (Γ^t)_*(u)⟩_{X, ℚ}`. -/
theorem rationalCorrespondenceAction_adjoint {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q r : ℤ)
    (hY : (p + q - (dX : ℤ)) + r = (dY : ℤ))
    (hX : q + (p + r - (dY : ℤ)) = (dX : ℤ)) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    ∀ (Γ : RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p)
      (w : RationalChowGroup (.ofField sX) q)
      (u : RationalChowGroup (.ofField sY) r),
      rationalIntersectionDegree sY dY (p + q - (dX : ℤ)) r hY
        (rationalCorrespondenceAction sX sY dX p q Γ w) u =
      rationalIntersectionDegree sX dX q (p + r - (dY : ℤ)) hX
        w (rationalCorrespondenceAction sY sX dY p r
            (rationalCorrespondenceTranspose sX sY p Γ) u) := by
  let := noetherianOverField sX
  let := noetherianOverField sY
  let := noetherianOverField (prodStructureMorphism sX sY)
  let := noetherianOverField (prodStructureMorphism sY sX)
  let L_tri := (rationalCorrespondenceAction sX sY dX p q).compr₂
    (rationalIntersectionDegree sY dY (p + q - (dX : ℤ)) r hY)
  let actT := (rationalCorrespondenceAction sY sX dY p r).comp
    (rationalCorrespondenceTranspose sX sY p)
  let R_tri := (LinearMap.lflip (R₀ := ℚ)).toLinearMap.comp (actT.compr₂
    (rationalIntersectionDegree sX dX q (p + r - (dY : ℤ)) hX).flip)
  have htri : L_tri = R_tri := by
    apply ratMap_ext_one
    intro Γ₀
    apply ratMap_ext_one
    intro w₀
    apply ratMap_ext_one
    intro u₀
    dsimp only [L_tri, R_tri, actT]
    simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lflip_apply,
      LinearMap.flip_apply]
    unfold rationalCorrespondenceAction rationalCorrespondenceTranspose
    rw [ratBilinear_tmul, ratMap_one_tmul, ratBilinear_tmul,
        rationalIntersectionDegree_tmul, rationalIntersectionDegree_tmul]
    simp only [one_mul]
    exact congrArg (Int.cast (R := ℚ))
      (chowCorrespondenceAction_adjoint sX sY dX dY p q r hY hX Γ₀ w₀ u₀)
  intro Γ w u
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun htri Γ) w) u

end FultonTransposeAdjointness
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
