/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.FultonCorrespondence
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.OrderedGysinEvaluation
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ExteriorGysinCovariance
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.TripleExterior

/-! # Geometric comparison of correspondence actions

Actual proper transport, factor swaps and refined cuts identify the
correspondence action with the direct diagonal-cut construction over
the common scheme-theoretic support. This is the geometric part of the
degree-adjointness proof (Fulton, Definitions 16.1.1--2 and refined
projection formula, Proposition 8.1.1(c)). -/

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

local instance subschemePullbackNoetherian {S X₁ X₂ : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian S]
    (f : S ⟶ X₁) (I₁ : X₁.IdealSheafData) (g : S ⟶ X₂) (I₂ : X₂.IdealSheafData) :
    _root_.AlgebraicGeometry.IsNoetherian (pullback (I₁.comap f).subschemeι (I₂.comap g).subschemeι) :=
  noetherian_of_immersion (pullback.fst (I₁.comap f).subschemeι (I₂.comap g).subschemeι)

private theorem correspondence_subscheme_eqToHom_ι {W : Scheme.{u}} {L₁ L₂ : W.IdealSheafData} (h : L₁ = L₂) :
    eqToHom (congrArg Scheme.IdealSheafData.subscheme h) ≫ L₂.subschemeι = L₁.subschemeι := by
  subst h
  exact Category.id_comp _

variable {k : Type u} [Field k]

local instance fieldPullbackNoetherian {A B : Scheme.{u}}
    (u : A ⟶ Spec (.of k)) (v : B ⟶ Spec (.of k))
    [LocallyOfFiniteType u] [LocallyOfFiniteType v]
    [QuasiCompact u] [QuasiCompact v] :
    _root_.AlgebraicGeometry.IsNoetherian (pullback u v) :=
  noetherianOverField (pullback.fst u v ≫ u)

instance prodStructureMorphism_isSeparated {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsSeparated sX] [IsSeparated sY] :
    IsSeparated (prodStructureMorphism sX sY) := by
  unfold prodStructureMorphism
  infer_instance

theorem fst_comp_eq_prodStructureMorphism {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    pullback.fst sX sY ≫ sX = prodStructureMorphism sX sY :=
  rfl

theorem snd_comp_eq_prodStructureMorphism {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    pullback.snd sX sY ≫ sY = prodStructureMorphism sX sY :=
  (pullback.condition (f := sX) (g := sY)).symm

private theorem properChowPushOver_comp {W₁ W₂ W₃ : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian W₁] [_root_.AlgebraicGeometry.IsNoetherian W₂]
    [_root_.AlgebraicGeometry.IsNoetherian W₃]
    (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) [IsProper f] [IsProper g]
    (u₃ : W₃ ⟶ Spec (.of k)) (u₂ : W₂ ⟶ Spec (.of k)) (u₁ : W₁ ⟶ Spec (.of k))
    [LocallyOfFiniteType u₃] [LocallyOfFiniteType u₂] [LocallyOfFiniteType u₁]
    (ef : f ≫ u₂ = u₁) (eg : g ≫ u₃ = u₂) (p : ℤ)
    (x : ChowGroup (.ofField u₁) p) :
    properChowPushOver g u₃ u₂ eg p (properChowPushOver f u₂ u₁ ef p x) =
      properChowPushOver (f ≫ g) u₃ u₁ (by rw [Category.assoc, eg, ef]) p x :=
  DFunLike.congr_fun (ChangeAmbient.properComp f g u₁ u₂ u₃ ef eg
    (by rw [Category.assoc, eg, ef]) p) x

private theorem properChowPushOver_congr {W₁ W₂ : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian W₁] [_root_.AlgebraicGeometry.IsNoetherian W₂]
    (f₁ f₂ : W₁ ⟶ W₂) [IsProper f₁] [IsProper f₂]
    (u₂ : W₂ ⟶ Spec (.of k)) (u₁ : W₁ ⟶ Spec (.of k))
    [LocallyOfFiniteType u₂] [LocallyOfFiniteType u₁]
    (ef₁ : f₁ ≫ u₂ = u₁) (ef₂ : f₂ ≫ u₂ = u₁)
    (hf : f₁ = f₂) (p : ℤ) (x : ChowGroup (.ofField u₁) p) :
    properChowPushOver f₁ u₂ u₁ ef₁ p x = properChowPushOver f₂ u₂ u₁ ef₂ p x :=
  DFunLike.congr_fun (ChangeAmbient.properPushOver_congr hf u₂ u₁ ef₁ ef₂ p) x

theorem chowDegree_properPushOver {W₁ W₂ : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian W₁] [_root_.AlgebraicGeometry.IsNoetherian W₂]
    (f : W₁ ⟶ W₂) [IsProper f]
    (u₂ : W₂ ⟶ Spec (.of k)) (u₁ : W₁ ⟶ Spec (.of k))
    [IsProper u₂] [IsProper u₁]
    (ef : f ≫ u₂ = u₁) (x : ChowGroup (.ofField u₁) 0) :
    chowDegree u₂ (properChowPushOver f u₂ u₁ ef 0 x) = chowDegree u₁ x := by
  subst ef
  exact DFunLike.congr_fun (chowDegree_push f u₂) x

/-- Heterogeneous two-factor exterior swap across possibly distinct schemes.
The existing single-scheme diagonal-exterior swap does not have this type. -/
theorem chowExterior_swap_general {A B : Scheme.{u}}
    (f : A ⟶ Spec (.of k)) (g : B ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    [QuasiCompact f] [QuasiCompact g]
    (p q n : ℤ) (hn : n = p + q) (hn' : n = q + p) :
    letI := noetherianOverField f
    letI := noetherianOverField g
    letI := noetherianOverField (pullback.fst f g ≫ f)
    letI := noetherianOverField (pullback.fst g f ≫ g)
    ∀ (a : ChowGroup (.ofField f) p) (b : ChowGroup (.ofField g) q),
      properChowPushOver (pullbackSymmetry f g).hom
        (pullback.fst g f ≫ g) (pullback.fst f g ≫ f)
        (pullbackSymmetry_over f g) n
        (exteriorAtField f g p q n hn a b) =
      exteriorAtField g f q p n hn' b a := by
  let := noetherianOverField f
  let := noetherianOverField g
  let := noetherianOverField (pullback.fst f g ≫ f)
  let := noetherianOverField (pullback.fst g f ≫ g)
  intro a b
  obtain ⟨aa, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨bb, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  rw [exteriorAtField_mk, exteriorAtField_mk]
  apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences (.ofField (pullback.fst g f ≫ g)) n))
  apply Subtype.ext
  let hfg := (CycleDimensionFunction.ofField (pullback.fst f g ≫ f)).dim
  let hgf := (CycleDimensionFunction.ofField (pullback.fst g f ≫ g)).dim
  have eq : hgf ∘ (pullbackSymmetry f g).hom = hfg :=
    congrArg CycleDimensionFunction.dim
      ((ofField_onClosed (pullbackSymmetry f g).hom (pullback.fst g f ≫ g)).trans
        (ofField_congr (pullbackSymmetry_over f g)))
  change AlgebraicCycle.map (pullbackSymmetry f g).hom hfg hgf
      (exteriorCycle f g aa.val bb.val) =
    exteriorCycle g f bb.val aa.val
  exact (congrArg (fun l ↦ AlgebraicCycle.map (pullbackSymmetry f g).hom l hgf
      (exteriorCycle f g aa.val bb.val)) eq.symm).trans
    ((closedCyclePush_eq_extend (pullbackSymmetry f g).hom hgf _).trans
      (exteriorCycle_swap f g aa.val bb.val))

/-- Canonical morphism `(P ×_k X) ×_k Y ⟶ (P ×_k Y) ×_k X` exchanging the last
two factors via `exteriorAssociator` and `pullbackSymmetry`. -/
def tripleSwapLast {P X Y : Scheme.{u}}
    (s₁ : P ⟶ Spec (.of k)) (s₂ : X ⟶ Spec (.of k)) (s₃ : Y ⟶ Spec (.of k)) :
    pullback (pullback.fst s₁ s₂ ≫ s₁) s₃ ⟶ pullback (pullback.fst s₁ s₃ ≫ s₁) s₂ :=
  (exteriorAssociator s₁ s₂ s₃).hom ≫
    pullback.map s₁ (pullback.fst s₂ s₃ ≫ s₂) s₁ (pullback.fst s₃ s₂ ≫ s₃)
      (𝟙 P) (pullbackSymmetry s₂ s₃).hom (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (pullbackSymmetry_over s₂ s₃).symm) ≫
    (exteriorAssociator s₁ s₃ s₂).inv

instance tripleSwapLast_isIso {P X Y : Scheme.{u}}
    (s₁ : P ⟶ Spec (.of k)) (s₂ : X ⟶ Spec (.of k)) (s₃ : Y ⟶ Spec (.of k)) :
    IsIso (tripleSwapLast s₁ s₂ s₃) := by
  unfold tripleSwapLast
  have hmid : IsIso (pullback.map s₁ (pullback.fst s₂ s₃ ≫ s₂) s₁ (pullback.fst s₃ s₂ ≫ s₃)
      (𝟙 P) (pullbackSymmetry s₂ s₃).hom (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (pullbackSymmetry_over s₂ s₃).symm)) := by
    refine ⟨⟨pullback.map s₁ (pullback.fst s₃ s₂ ≫ s₃) s₁ (pullback.fst s₂ s₃ ≫ s₂)
      (𝟙 P) (pullbackSymmetry s₃ s₂).hom (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (pullbackSymmetry_over s₃ s₂).symm), ?_, ?_⟩⟩
    · apply pullback.hom_ext
      · simp
      · apply pullback.hom_ext <;> simp
    · apply pullback.hom_ext
      · simp
      · apply pullback.hom_ext <;> simp
  infer_instance

@[reassoc] theorem tripleSwapLast_fst_fst {P X Y : Scheme.{u}}
    (s₁ : P ⟶ Spec (.of k)) (s₂ : X ⟶ Spec (.of k)) (s₃ : Y ⟶ Spec (.of k)) :
    tripleSwapLast s₁ s₂ s₃ ≫ pullback.fst (pullback.fst s₁ s₃ ≫ s₁) s₂ ≫ pullback.fst s₁ s₃ =
      pullback.fst (pullback.fst s₁ s₂ ≫ s₁) s₃ ≫ pullback.fst s₁ s₂ := by
  unfold tripleSwapLast
  have h1 := exteriorAssociator_fst s₁ s₃ s₂
  have h1' : (exteriorAssociator s₁ s₃ s₂).inv ≫
      pullback.fst (pullback.fst s₁ s₃ ≫ s₁) s₂ ≫ pullback.fst s₁ s₃ =
    pullback.fst s₁ (pullback.fst s₃ s₂ ≫ s₃) := by
    rw [← h1, Iso.inv_hom_id_assoc]
  rw [Category.assoc, Category.assoc, h1', pullback.lift_fst,
      Category.comp_id, exteriorAssociator_fst]

@[reassoc] theorem tripleSwapLast_fst_snd {P X Y : Scheme.{u}}
    (s₁ : P ⟶ Spec (.of k)) (s₂ : X ⟶ Spec (.of k)) (s₃ : Y ⟶ Spec (.of k)) :
    tripleSwapLast s₁ s₂ s₃ ≫ pullback.fst (pullback.fst s₁ s₃ ≫ s₁) s₂ ≫ pullback.snd s₁ s₃ =
      pullback.snd (pullback.fst s₁ s₂ ≫ s₁) s₃ := by
  unfold tripleSwapLast
  have h2 := exteriorAssociator_snd_fst s₁ s₃ s₂
  have h2' : (exteriorAssociator s₁ s₃ s₂).inv ≫
      pullback.fst (pullback.fst s₁ s₃ ≫ s₁) s₂ ≫ pullback.snd s₁ s₃ =
    pullback.snd s₁ (pullback.fst s₃ s₂ ≫ s₃) ≫ pullback.fst s₃ s₂ := by
    rw [← h2, Iso.inv_hom_id_assoc]
  rw [Category.assoc, Category.assoc, h2', pullback.lift_snd_assoc, Category.assoc,
      pullbackSymmetry_hom_comp_fst, exteriorAssociator_snd_snd]

@[reassoc] theorem tripleSwapLast_snd {P X Y : Scheme.{u}}
    (s₁ : P ⟶ Spec (.of k)) (s₂ : X ⟶ Spec (.of k)) (s₃ : Y ⟶ Spec (.of k)) :
    tripleSwapLast s₁ s₂ s₃ ≫ pullback.snd (pullback.fst s₁ s₃ ≫ s₁) s₂ =
      pullback.fst (pullback.fst s₁ s₂ ≫ s₁) s₃ ≫ pullback.snd s₁ s₂ := by
  unfold tripleSwapLast
  have h3 := exteriorAssociator_snd_snd s₁ s₃ s₂
  have h3' : (exteriorAssociator s₁ s₃ s₂).inv ≫
      pullback.snd (pullback.fst s₁ s₃ ≫ s₁) s₂ =
    pullback.snd s₁ (pullback.fst s₃ s₂ ≫ s₃) ≫ pullback.snd s₃ s₂ := by
    rw [← h3, Iso.inv_hom_id_assoc]
  rw [Category.assoc, Category.assoc, h3', pullback.lift_snd_assoc, Category.assoc,
      pullbackSymmetry_hom_comp_snd, exteriorAssociator_snd_fst]

theorem tripleSwapLast_over {P X Y : Scheme.{u}}
    (s₁ : P ⟶ Spec (.of k)) (s₂ : X ⟶ Spec (.of k)) (s₃ : Y ⟶ Spec (.of k)) :
    tripleSwapLast s₁ s₂ s₃ ≫
        (pullback.fst (pullback.fst s₁ s₃ ≫ s₁) s₂ ≫ pullback.fst s₁ s₃ ≫ s₁) =
      pullback.fst (pullback.fst s₁ s₂ ≫ s₁) s₃ ≫ pullback.fst s₁ s₂ ≫ s₁ := by
  have h := congrArg (· ≫ s₁) (tripleSwapLast_fst_fst s₁ s₂ s₃)
  simpa only [Category.assoc] using h

/-- Pushing `((a × y) × z)` along `tripleSwapLast s₁ s₂ s₃` yields `((a × z) × y)`.
This is the heterogeneous-support version of the existing same-scheme
`TripleExteriorSwap.chowExterior_last_swap`; the three factors may be distinct. -/
theorem chowExterior_tripleSwapLast {P X Y : Scheme.{u}}
    (s₁ : P ⟶ Spec (.of k)) (s₂ : X ⟶ Spec (.of k)) (s₃ : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType s₁] [LocallyOfFiniteType s₂] [LocallyOfFiniteType s₃]
    [QuasiCompact s₁] [QuasiCompact s₂] [QuasiCompact s₃]
    (p q r n : ℤ) (hn : n = (p + q) + r) (hn' : n = (p + r) + q) :
    letI := noetherianOverField s₁
    letI := noetherianOverField s₂
    letI := noetherianOverField s₃
    letI := noetherianOverField (pullback.fst s₁ s₂ ≫ s₁)
    letI := noetherianOverField (pullback.fst s₁ s₃ ≫ s₁)
    letI := noetherianOverField (pullback.fst (pullback.fst s₁ s₂ ≫ s₁) s₃ ≫ pullback.fst s₁ s₂ ≫ s₁)
    letI := noetherianOverField (pullback.fst (pullback.fst s₁ s₃ ≫ s₁) s₂ ≫ pullback.fst s₁ s₃ ≫ s₁)
    ∀ (a : ChowGroup (.ofField s₁) p) (y : ChowGroup (.ofField s₂) q) (z : ChowGroup (.ofField s₃) r),
      properChowPushOver (tripleSwapLast s₁ s₂ s₃)
        (pullback.fst (pullback.fst s₁ s₃ ≫ s₁) s₂ ≫ pullback.fst s₁ s₃ ≫ s₁)
        (pullback.fst (pullback.fst s₁ s₂ ≫ s₁) s₃ ≫ pullback.fst s₁ s₂ ≫ s₁)
        (tripleSwapLast_over s₁ s₂ s₃) n
        (exteriorAtField (pullback.fst s₁ s₂ ≫ s₁) s₃ (p + q) r n hn
          (chowExterior s₁ s₂ p q a y) z) =
      exteriorAtField (pullback.fst s₁ s₃ ≫ s₁) s₂ (p + r) q n hn'
        (chowExterior s₁ s₃ p r a z) y := by
  subst hn
  let := noetherianOverField s₁
  let := noetherianOverField s₂
  let := noetherianOverField s₃
  let := noetherianOverField (pullback.fst s₁ s₂ ≫ s₁)
  let := noetherianOverField (pullback.fst s₁ s₃ ≫ s₁)
  let := noetherianOverField (pullback.fst s₂ s₃ ≫ s₂)
  let := noetherianOverField (pullback.fst s₃ s₂ ≫ s₃)
  let := noetherianOverField (pullback.fst (pullback.fst s₁ s₂ ≫ s₁) s₃ ≫ pullback.fst s₁ s₂ ≫ s₁)
  let := noetherianOverField (pullback.fst (pullback.fst s₁ s₃ ≫ s₁) s₂ ≫ pullback.fst s₁ s₃ ≫ s₁)
  let := noetherianOverField (pullback.fst s₁ (pullback.fst s₂ s₃ ≫ s₂) ≫ s₁)
  let := noetherianOverField (pullback.fst s₁ (pullback.fst s₃ s₂ ≫ s₃) ≫ s₁)
  intro a y z
  let L₁ := exteriorAssociator s₁ s₂ s₃
  let L₂ := exteriorAssociator s₁ s₃ s₂
  let mid := pullback.map s₁ (pullback.fst s₂ s₃ ≫ s₂) s₁ (pullback.fst s₃ s₂ ≫ s₃)
    (𝟙 P) (pullbackSymmetry s₂ s₃).hom (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (pullbackSymmetry_over s₂ s₃).symm)
  have hmid_proper : IsProper mid :=
    MorphismProperty.pullbackMap (P := (@IsProper : MorphismProperty Scheme.{u}))
      (inferInstanceAs (IsProper (𝟙 P))) (inferInstanceAs (IsProper (pullbackSymmetry s₂ s₃).hom))
      (Category.id_comp _).symm (pullbackSymmetry_over s₂ s₃).symm
  have hmid_over : mid ≫ (pullback.fst s₁ (pullback.fst s₃ s₂ ≫ s₃) ≫ s₁) =
      pullback.fst s₁ (pullback.fst s₂ s₃ ≫ s₂) ≫ s₁ := by
    rw [← Category.assoc, pullback.lift_fst, Category.comp_id]
  have hL₂_inj : Function.Injective
      (properChowPushOver L₂.hom
        (pullback.fst s₁ (pullback.fst s₃ s₂ ≫ s₃) ≫ s₁)
        (pullback.fst (pullback.fst s₁ s₃ ≫ s₁) s₂ ≫ pullback.fst s₁ s₃ ≫ s₁)
        (exteriorAssociator_field s₁ s₃ s₂) ((p + q) + r)) := by
    intro c₁ c₂ hc
    have hL₂_inv_over : L₂.inv ≫ (pullback.fst (pullback.fst s₁ s₃ ≫ s₁) s₂ ≫ pullback.fst s₁ s₃ ≫ s₁) =
        pullback.fst s₁ (pullback.fst s₃ s₂ ≫ s₃) ≫ s₁ := by
      rw [← exteriorAssociator_field s₁ s₃ s₂, Iso.inv_hom_id_assoc]
    have hleft : ∀ c, properChowPushOver L₂.inv _ _ hL₂_inv_over ((p + q) + r)
        (properChowPushOver L₂.hom _ _ (exteriorAssociator_field s₁ s₃ s₂) ((p + q) + r) c) = c := by
      intro c
      rw [properChowPushOver_comp, properChowPushOver_congr (L₂.hom ≫ L₂.inv) (𝟙 _) _ _ _
        (Category.id_comp _) L₂.hom_inv_id]
      exact DFunLike.congr_fun (properChowPush_id _ ((p + q) + r)) c
    exact (hleft c₁).symm.trans ((congrArg _ hc).trans (hleft c₂))
  apply hL₂_inj
  rw [properChowPushOver_comp]
  have hcomp_eq : tripleSwapLast s₁ s₂ s₃ ≫ L₂.hom = L₁.hom ≫ mid := by
    unfold tripleSwapLast
    simp [L₁, L₂, mid]
  rw [properChowPushOver_congr (tripleSwapLast s₁ s₂ s₃ ≫ L₂.hom) (L₁.hom ≫ mid) _ _ _
    (by rw [Category.assoc, hmid_over, exteriorAssociator_field]) hcomp_eq,
    ← properChowPushOver_comp L₁.hom mid
      (pullback.fst s₁ (pullback.fst s₃ s₂ ≫ s₃) ≫ s₁)
      (pullback.fst s₁ (pullback.fst s₂ s₃ ≫ s₂) ≫ s₁)
      (pullback.fst (pullback.fst s₁ s₂ ≫ s₁) s₃ ≫ pullback.fst s₁ s₂ ≫ s₁)
      (exteriorAssociator_field s₁ s₂ s₃) hmid_over]
  rw [chowExterior_assoc s₁ s₂ s₃ p q r ((p + q) + r) rfl (by omega) a y z]
  rw [chowExterior_assoc s₁ s₃ s₂ p r q ((p + q) + r) hn' (by omega) a z y]
  have hpush_mid :
      properChowPushOver mid
        (pullback.fst s₁ (pullback.fst s₃ s₂ ≫ s₃) ≫ s₁)
        (pullback.fst s₁ (pullback.fst s₂ s₃ ≫ s₂) ≫ s₁)
        hmid_over ((p + q) + r)
        (exteriorAtField s₁ (pullback.fst s₂ s₃ ≫ s₂) p (q + r) ((p + q) + r) (by omega)
          a (chowExterior s₂ s₃ q r y z)) =
      exteriorAtField s₁ (pullback.fst s₃ s₂ ≫ s₃) p (r + q) ((p + q) + r) (by omega)
        a (chowExterior s₃ s₂ r q z y) := by
    have hswap' : properChowPushOver (pullbackSymmetry s₂ s₃).hom
        (pullback.fst s₃ s₂ ≫ s₃) (pullback.fst s₂ s₃ ≫ s₂)
        (pullbackSymmetry_over s₂ s₃) (q + r) (chowExterior s₂ s₃ q r y z) =
      exteriorAtField s₃ s₂ r q (q + r) (add_comm q r) z y :=
      chowExterior_swap_general s₂ s₃ q r (q + r) rfl (add_comm q r) y z
    have hid_a : properChowPushOver (𝟙 P) s₁ s₁ (Category.id_comp _) p a = a :=
      DFunLike.congr_fun (properChowPush_id s₁ p) a
    have hgen : ∀ (n₀ qr rq : ℤ) (hqr : qr = rq) (hn₀ : n₀ = p + qr)
        (c₁ : ChowGroup (.ofField (pullback.fst s₂ s₃ ≫ s₂)) qr)
        (c₂ : ChowGroup (.ofField (pullback.fst s₃ s₂ ≫ s₃)) rq),
        HEq (properChowPushOver (pullbackSymmetry s₂ s₃).hom
          (pullback.fst s₃ s₂ ≫ s₃) (pullback.fst s₂ s₃ ≫ s₂)
          (pullbackSymmetry_over s₂ s₃) qr c₁) c₂ →
        properChowPushOver mid
          (pullback.fst s₁ (pullback.fst s₃ s₂ ≫ s₃) ≫ s₁)
          (pullback.fst s₁ (pullback.fst s₂ s₃ ≫ s₂) ≫ s₁)
          hmid_over n₀ (exteriorAtField s₁ (pullback.fst s₂ s₃ ≫ s₂) p qr n₀ hn₀ a c₁) =
        exteriorAtField s₁ (pullback.fst s₃ s₂ ≫ s₃) p rq n₀ (hqr ▸ hn₀) a c₂ := by
      intro n₀ qr rq hqr hn₀ c₁ c₂ hcc
      subst hqr
      subst hn₀
      change properChowPushOver mid _ _ hmid_over (p + qr)
          (chowExterior s₁ (pullback.fst s₂ s₃ ≫ s₂) p qr a c₁) =
        chowExterior s₁ (pullback.fst s₃ s₂ ≫ s₃) p qr a c₂
      have h1' := chowExterior_proper_push s₁ (pullback.fst s₂ s₃ ≫ s₂)
        s₁ (pullback.fst s₃ s₂ ≫ s₃) (𝟙 P) (pullbackSymmetry s₂ s₃).hom
        (Category.id_comp _).symm (pullbackSymmetry_over s₂ s₃).symm p qr a c₁
      exact h1'.trans (by rw [hid_a, eq_of_heq hcc])
    refine hgen ((p + q) + r) (q + r) (r + q) (add_comm q r) (by omega)
      (chowExterior s₂ s₃ q r y z) (chowExterior s₃ s₂ r q z y) ?_
    rw [hswap']
    have hext : ∀ (m : ℤ) (hm : m = r + q),
        HEq (exteriorAtField s₃ s₂ r q m hm z y) (chowExterior s₃ s₂ r q z y) := by
      intro m hm
      subst hm
      rfl
    exact hext (q + r) (add_comm q r)
  exact hpush_mid

/-- Direct diagonal test morphism `(X ×_k Y) ×_k X ⟶ X ×_k X` comparing the first
projection of `X ×_k Y` with the second factor `X`. -/
def corrFirstTest {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    pullback (prodStructureMorphism sX sY) sX ⟶ pullback sX sX :=
  pullback.map (prodStructureMorphism sX sY) sX sX sX
    (pullback.fst sX sY) (𝟙 X) (𝟙 _)
    ((Category.comp_id _).trans (fst_comp_eq_prodStructureMorphism sX sY).symm)
    ((Category.comp_id _).trans (Category.id_comp sX).symm)

/-- Structure morphism `((X ×_k Y) ×_k X) ⟶ Spec k`. -/
abbrev corrTripleStructure {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    pullback (prodStructureMorphism sX sY) sX ⟶ Spec (.of k) :=
  pullback.fst (prodStructureMorphism sX sY) sX ≫ prodStructureMorphism sX sY

/-- Structure morphism `(((X ×_k Y) ×_k X) ×_k Y) ⟶ Spec k`. -/
abbrev corrQuadStructure {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    pullback (corrTripleStructure sX sY) sY ⟶ Spec (.of k) :=
  pullback.fst (corrTripleStructure sX sY) sY ≫ corrTripleStructure sX sY

/-- First diagonal test `(((X ×_k Y) ×_k X) ×_k Y) ⟶ X ×_k X` on coordinates `(1, 3)`. -/
abbrev quadTestFirst {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    pullback (corrTripleStructure sX sY) sY ⟶ pullback sX sX :=
  pullback.fst (corrTripleStructure sX sY) sY ≫ corrFirstTest sX sY

/-- Second diagonal test `(((X ×_k Y) ×_k X) ×_k Y) ⟶ Y ×_k Y` on coordinates `(2, 4)`. -/
def quadTestSecond {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    pullback (corrTripleStructure sX sY) sY ⟶ pullback sY sY :=
  pullback.lift
    (pullback.fst (corrTripleStructure sX sY) sY ≫
      pullback.fst (prodStructureMorphism sX sY) sX ≫ pullback.snd sX sY)
    (pullback.snd (corrTripleStructure sX sY) sY)
    (by
      have h1 : (pullback.fst (corrTripleStructure sX sY) sY ≫
          pullback.fst (prodStructureMorphism sX sY) sX ≫ pullback.snd sX sY) ≫ sY =
        corrQuadStructure sX sY := by
        dsimp only [corrQuadStructure, corrTripleStructure]
        rw [Category.assoc, Category.assoc, snd_comp_eq_prodStructureMorphism]
      have h2 : pullback.snd (corrTripleStructure sX sY) sY ≫ sY = corrQuadStructure sX sY :=
        (pullback.condition (f := corrTripleStructure sX sY) (g := sY)).symm
      exact h1.trans h2.symm)

theorem quadTestSecond_over {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    quadTestSecond sX sY ≫ pullback.fst sY sY ≫ sY = corrQuadStructure sX sY := by
  dsimp only [quadTestSecond, corrQuadStructure, corrTripleStructure]
  rw [← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
      snd_comp_eq_prodStructureMorphism]

/-- Four-factor interchange `(((X ×_k Y) ×_k X) ×_k Y) ⟶ (((Y ×_k X) ×_k Y) ×_k X)`
sending `(((x, y), x'), y') ↦ (((y, x), y'), x')`. -/
def fourFactorSwap {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    pullback (corrTripleStructure sX sY) sY ⟶ pullback (corrTripleStructure sY sX) sX :=
  pullback.map (corrTripleStructure sX sY) sY
      (pullback.fst (prodStructureMorphism sY sX) sX ≫ prodStructureMorphism sY sX) sY
      (pullback.map (prodStructureMorphism sX sY) sX (prodStructureMorphism sY sX) sX
        (pullbackSymmetry sX sY).hom (𝟙 X) (𝟙 _)
        ((Category.comp_id _).trans (pullbackSymmetry_over sX sY).symm)
        ((Category.comp_id _).trans (Category.id_comp sX).symm))
      (𝟙 Y) (𝟙 _)
      ((Category.comp_id _).trans (by
        dsimp only [corrTripleStructure]
        rw [pullback.lift_fst_assoc, Category.assoc, pullbackSymmetry_over]))
      ((Category.comp_id _).trans (Category.id_comp sY).symm) ≫
    tripleSwapLast (prodStructureMorphism sY sX) sX sY

instance fourFactorSwap_isProper {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    IsProper (fourFactorSwap sX sY) := by
  unfold fourFactorSwap
  have h1 : IsProper (pullback.map (prodStructureMorphism sX sY) sX (prodStructureMorphism sY sX) sX
      (pullbackSymmetry sX sY).hom (𝟙 X) (𝟙 _)
      ((Category.comp_id _).trans (pullbackSymmetry_over sX sY).symm)
      ((Category.comp_id _).trans (Category.id_comp sX).symm)) :=
    MorphismProperty.pullbackMap (P := (@IsProper : MorphismProperty Scheme.{u}))
      (inferInstanceAs (IsProper (pullbackSymmetry sX sY).hom))
      (inferInstanceAs (IsProper (𝟙 X)))
      (pullbackSymmetry_over sX sY).symm (Category.id_comp sX).symm
  have h2 : IsProper (pullback.map (corrTripleStructure sX sY) sY
      (pullback.fst (prodStructureMorphism sY sX) sX ≫ prodStructureMorphism sY sX) sY
      (pullback.map (prodStructureMorphism sX sY) sX (prodStructureMorphism sY sX) sX
        (pullbackSymmetry sX sY).hom (𝟙 X) (𝟙 _)
        ((Category.comp_id _).trans (pullbackSymmetry_over sX sY).symm)
        ((Category.comp_id _).trans (Category.id_comp sX).symm))
      (𝟙 Y) (𝟙 _)
      ((Category.comp_id _).trans (by
        dsimp only [corrTripleStructure]
        rw [pullback.lift_fst_assoc, Category.assoc, pullbackSymmetry_over]))
      ((Category.comp_id _).trans (Category.id_comp sY).symm)) :=
    MorphismProperty.pullbackMap (P := (@IsProper : MorphismProperty Scheme.{u}))
      h1 (inferInstanceAs (IsProper (𝟙 Y)))
      (by dsimp only [corrTripleStructure]; rw [pullback.lift_fst_assoc, Category.assoc, pullbackSymmetry_over])
      (Category.id_comp sY).symm
  infer_instance

theorem fourFactorSwap_over {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    fourFactorSwap sX sY ≫ corrQuadStructure sY sX = corrQuadStructure sX sY := by
  unfold fourFactorSwap corrQuadStructure corrTripleStructure
  rw [Category.assoc, tripleSwapLast_over, pullback.lift_fst_assoc, Category.assoc,
      pullback.lift_fst_assoc, Category.assoc, pullbackSymmetry_over]

theorem fourFactorSwap_comp_first {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    fourFactorSwap sX sY ≫ quadTestFirst sY sX = quadTestSecond sX sY := by
  unfold fourFactorSwap quadTestFirst quadTestSecond corrFirstTest
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, tripleSwapLast_fst_fst_assoc,
      pullback.lift_fst_assoc, pullbackSymmetry_hom_comp_fst]
  · simp only [Category.assoc, pullback.lift_snd, Category.comp_id,
      tripleSwapLast_fst_snd]

theorem fourFactorSwap_comp_second {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    fourFactorSwap sX sY ≫ quadTestSecond sY sX = quadTestFirst sX sY := by
  unfold fourFactorSwap quadTestFirst quadTestSecond corrFirstTest
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, tripleSwapLast_fst_fst_assoc,
      pullback.lift_fst_assoc, pullbackSymmetry_hom_comp_snd]
  · simp only [Category.assoc, pullback.lift_snd, Category.comp_id,
      tripleSwapLast_snd, pullback.lift_fst_assoc]

/-- Pushing `(((Γ × w) × u))` along `fourFactorSwap sX sY` yields `(((Γ^t × u) × w))`. -/
theorem chowExterior_fourFactorSwap {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    [QuasiCompact sX] [QuasiCompact sY]
    (p q r n : ℤ) (hn : n = (p + q) + r) (hn' : n = (p + r) + q) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    letI := noetherianOverField (corrTripleStructure sX sY)
    letI := noetherianOverField (corrTripleStructure sY sX)
    letI := noetherianOverField (corrQuadStructure sX sY)
    letI := noetherianOverField (corrQuadStructure sY sX)
    ∀ (Γ : ChowGroup (.ofField (prodStructureMorphism sX sY)) p)
      (w : ChowGroup (.ofField sX) q) (u : ChowGroup (.ofField sY) r),
      properChowPushOver (fourFactorSwap sX sY)
        (corrQuadStructure sY sX) (corrQuadStructure sX sY)
        (fourFactorSwap_over sX sY) n
        (exteriorAtField (corrTripleStructure sX sY) sY (p + q) r n hn
          (chowExterior (prodStructureMorphism sX sY) sX p q Γ w) u) =
      exteriorAtField (corrTripleStructure sY sX) sX (p + r) q n hn'
        (chowExterior (prodStructureMorphism sY sX) sY p r
          (chowCorrespondenceTranspose sX sY p Γ) u) w := by
  subst hn
  let := noetherianOverField sX
  let := noetherianOverField sY
  let := noetherianOverField (prodStructureMorphism sX sY)
  let := noetherianOverField (prodStructureMorphism sY sX)
  let := noetherianOverField (corrTripleStructure sX sY)
  let := noetherianOverField (corrTripleStructure sY sX)
  let := noetherianOverField (corrQuadStructure sX sY)
  let := noetherianOverField (corrQuadStructure sY sX)
  let sMid3 := pullback.fst (prodStructureMorphism sY sX) sX ≫ prodStructureMorphism sY sX
  let sMid4 := pullback.fst sMid3 sY ≫ sMid3
  let := noetherianOverField sMid3
  let := noetherianOverField sMid4
  intro Γ w u
  let m3 := pullback.map (prodStructureMorphism sX sY) sX (prodStructureMorphism sY sX) sX
    (pullbackSymmetry sX sY).hom (𝟙 X) (𝟙 _)
    ((Category.comp_id _).trans (pullbackSymmetry_over sX sY).symm)
    ((Category.comp_id _).trans (Category.id_comp sX).symm)
  have hm3_prop : IsProper m3 :=
    MorphismProperty.pullbackMap (P := (@IsProper : MorphismProperty Scheme.{u}))
      (inferInstanceAs (IsProper (pullbackSymmetry sX sY).hom))
      (inferInstanceAs (IsProper (𝟙 X)))
      (pullbackSymmetry_over sX sY).symm (Category.id_comp sX).symm
  have hm3_over : m3 ≫ sMid3 = corrTripleStructure sX sY := by
    dsimp only [m3, sMid3, corrTripleStructure]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, pullbackSymmetry_over]
  let m4 := pullback.map (corrTripleStructure sX sY) sY sMid3 sY
    m3 (𝟙 Y) (𝟙 _)
    ((Category.comp_id _).trans hm3_over.symm)
    ((Category.comp_id _).trans (Category.id_comp sY).symm)
  have hm4_prop : IsProper m4 :=
    MorphismProperty.pullbackMap (P := (@IsProper : MorphismProperty Scheme.{u}))
      hm3_prop (inferInstanceAs (IsProper (𝟙 Y))) hm3_over.symm (Category.id_comp sY).symm
  have hm4_over : m4 ≫ sMid4 = corrQuadStructure sX sY := by
    dsimp only [m4, sMid4, corrQuadStructure]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, hm3_over]
  have hcomp : fourFactorSwap sX sY = m4 ≫ tripleSwapLast (prodStructureMorphism sY sX) sX sY := rfl
  rw [properChowPushOver_congr (fourFactorSwap sX sY) (m4 ≫ tripleSwapLast (prodStructureMorphism sY sX) sX sY)
      (corrQuadStructure sY sX) (corrQuadStructure sX sY) (fourFactorSwap_over sX sY)
      (by rw [Category.assoc, tripleSwapLast_over, hm4_over]) hcomp,
      ← properChowPushOver_comp m4 (tripleSwapLast (prodStructureMorphism sY sX) sX sY)
        (corrQuadStructure sY sX) sMid4 (corrQuadStructure sX sY)
        hm4_over (tripleSwapLast_over (prodStructureMorphism sY sX) sX sY)]
  have hpush3 : properChowPushOver m3 sMid3 (corrTripleStructure sX sY) hm3_over (p + q)
      (chowExterior (prodStructureMorphism sX sY) sX p q Γ w) =
    chowExterior (prodStructureMorphism sY sX) sX p q (chowCorrespondenceTranspose sX sY p Γ) w := by
    have h1 := chowExterior_proper_push (prodStructureMorphism sX sY) sX
      (prodStructureMorphism sY sX) sX (pullbackSymmetry sX sY).hom (𝟙 X)
      (pullbackSymmetry_over sX sY).symm (Category.id_comp sX).symm p q Γ w
    have hid_w : properChowPushOver (𝟙 X) sX sX (Category.id_comp sX) q w = w :=
      DFunLike.congr_fun (properChowPush_id sX q) w
    have htr_eq : properChowPushOver (pullbackSymmetry sX sY).hom
        (prodStructureMorphism sY sX) (prodStructureMorphism sX sY)
        (pullbackSymmetry_over sX sY) p Γ = chowCorrespondenceTranspose sX sY p Γ := by
      unfold chowCorrespondenceTranspose
      rfl
    exact h1.trans (by rw [htr_eq, hid_w])
  have hpush4 : properChowPushOver m4 sMid4 (corrQuadStructure sX sY) hm4_over ((p + q) + r)
      (exteriorAtField (corrTripleStructure sX sY) sY (p + q) r ((p + q) + r) rfl
        (chowExterior (prodStructureMorphism sX sY) sX p q Γ w) u) =
    exteriorAtField sMid3 sY (p + q) r ((p + q) + r) rfl
      (chowExterior (prodStructureMorphism sY sX) sX p q (chowCorrespondenceTranspose sX sY p Γ) w) u := by
    change properChowPushOver m4 sMid4 (corrQuadStructure sX sY) hm4_over ((p + q) + r)
        (chowExterior (corrTripleStructure sX sY) sY (p + q) r
          (chowExterior (prodStructureMorphism sX sY) sX p q Γ w) u) =
      chowExterior sMid3 sY (p + q) r
        (chowExterior (prodStructureMorphism sY sX) sX p q (chowCorrespondenceTranspose sX sY p Γ) w) u
    have h2 := chowExterior_proper_push (corrTripleStructure sX sY) sY sMid3 sY
      m3 (𝟙 Y) hm3_over.symm (Category.id_comp sY).symm (p + q) r
      (chowExterior (prodStructureMorphism sX sY) sX p q Γ w) u
    have hid_u : properChowPushOver (𝟙 Y) sY sY (Category.id_comp sY) r u = u :=
      DFunLike.congr_fun (properChowPush_id sY r) u
    exact h2.trans (by rw [hpush3, hid_u])
  rw [hpush4]
  exact chowExterior_tripleSwapLast (prodStructureMorphism sY sX) sX sY p q r ((p + q) + r) rfl hn'
    (chowCorrespondenceTranspose sX sY p Γ) w u

/-- Projection from the correspondence diagonal locus in `(X ×_k Y) ×_k X` to `Y`. -/
def corrActionProjY {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    ((Scheme.Hom.ker (pullback.diagonal sX)).comap (corrFirstTest sX sY)).subscheme ⟶ Y :=
  ((Scheme.Hom.ker (pullback.diagonal sX)).comap (corrFirstTest sX sY)).subschemeι ≫
    pullback.fst (prodStructureMorphism sX sY) sX ≫ pullback.snd sX sY

theorem corrActionProjY_over {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    corrActionProjY sX sY ≫ sY =
      ((Scheme.Hom.ker (pullback.diagonal sX)).comap (corrFirstTest sX sY)).subschemeι ≫
        corrTripleStructure sX sY := by
  dsimp only [corrActionProjY, corrTripleStructure]
  rw [Category.assoc, Category.assoc, snd_comp_eq_prodStructureMorphism]

instance corrActionProjY_isProper {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY] :
    IsProper (corrActionProjY sX sY) := by
  have hcomp_prop : IsProper (corrActionProjY sX sY ≫ sY) := by
    rw [corrActionProjY_over]; infer_instance
  exact (IsProper.comp_iff (f := corrActionProjY sX sY) (g := sY)).mp hcomp_prop

/-- Direct formula for `chowCorrespondenceAction` eliminating `pairCenterIso` and `𝟙 X ≫ sX`. -/
theorem chowCorrespondenceAction_eq_direct {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX : ℕ) [SmoothOfRelativeDimension dX sX]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (corrTripleStructure sX sY)
    ∀ (Γ : ChowGroup (.ofField (prodStructureMorphism sX sY)) p)
      (w : ChowGroup (.ofField sX) q),
      chowCorrespondenceAction sX sY dX p q Γ w =
        properChowPushOver (corrActionProjY sX sY) sY
          (((Scheme.Hom.ker (pullback.diagonal sX)).comap (corrFirstTest sX sY)).subschemeι ≫
            corrTripleStructure sX sY)
          (corrActionProjY_over sX sY)
          (p + q - dX)
          (gysinOnAt (corrFirstTest sX sY) (Scheme.Hom.ker (pullback.diagonal sX))
            ((Scheme.Hom.ker (pullback.diagonal sX)).comap (corrFirstTest sX sY)) rfl
            dX (locallyRegularSequence_diagonal sX dX)
            (corrTripleStructure sX sY) (p + q - dX) (p + q) (by omega)
            (chowExterior (prodStructureMorphism sX sY) sX p q Γ w)) := by
  let := noetherianOverField sX
  let := noetherianOverField sY
  let := noetherianOverField (prodStructureMorphism sX sY)
  let := noetherianOverField (corrTripleStructure sX sY)
  let f₀ : pullback sX sY ⟶ X := pullback.fst sX sY
  let g₀ : X ⟶ X := 𝟙 X
  let t₀ := pullback.fst (f₀ ≫ sX) (g₀ ≫ sX) ≫ f₀ ≫ sX
  let b₀ := pullback.fst f₀ g₀ ≫ f₀ ≫ sX
  let := noetherianOverField (g₀ ≫ sX)
  let := noetherianOverField t₀
  let := noetherianOverField b₀
  let I_X := Scheme.Hom.ker (pullback.diagonal sX)
  let J_X := I_X.comap (corrFirstTest sX sY)
  let J₀ := I_X.comap (pairTest sX f₀ g₀)
  intro Γ w
  unfold chowCorrespondenceAction
  dsimp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom, AddMonoidHom.flip_apply,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  unfold refinedIntersection
  dsimp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hf₀ : f₀ ≫ sX = prodStructureMorphism sX sY := rfl
  let idR : pullback (prodStructureMorphism sX sY) sX ⟶ pullback (f₀ ≫ sX) (g₀ ≫ sX) :=
    pullback.map (prodStructureMorphism sX sY) sX (f₀ ≫ sX) (g₀ ≫ sX)
      (𝟙 _) (𝟙 X) (𝟙 _)
      ((Category.comp_id _).trans ((Category.id_comp _).trans hf₀).symm)
      ((Category.comp_id _).trans (Category.id_comp sX).symm)
  have hidR_prop : IsProper idR :=
    MorphismProperty.pullbackMap (P := (@IsProper : MorphismProperty Scheme.{u}))
      (inferInstanceAs (IsProper (𝟙 _))) (inferInstanceAs (IsProper (𝟙 X)))
      ((Category.id_comp _).trans hf₀).symm (Category.id_comp sX).symm
  have hidR_over : idR ≫ t₀ = corrTripleStructure sX sY := by
    dsimp only [idR, t₀, corrTripleStructure]
    rw [← Category.assoc, pullback.lift_fst, Category.comp_id, hf₀]
  have hidR_test : idR ≫ pairTest sX f₀ g₀ = corrFirstTest sX sY := by
    apply pullback.hom_ext <;> simp [idR, pairTest, corrFirstTest, f₀, g₀]
  have hext_push : properChowPushOver idR t₀ (corrTripleStructure sX sY) hidR_over (p + q)
      (chowExterior (prodStructureMorphism sX sY) sX p q Γ w) =
    chowExterior (f₀ ≫ sX) (g₀ ≫ sX) p q Γ
      (chowStructureTransport sX (g₀ ≫ sX) (Category.id_comp sX).symm q w) := by
    have h1 := chowExterior_proper_push (prodStructureMorphism sX sY) sX (f₀ ≫ sX) (g₀ ≫ sX)
      (𝟙 _) (𝟙 X) ((Category.id_comp _).trans hf₀).symm (Category.id_comp sX).symm p q Γ w
    have hid_Γ : properChowPushOver (𝟙 _) (f₀ ≫ sX) (prodStructureMorphism sX sY)
        ((Category.id_comp _).trans hf₀.symm) p Γ = Γ :=
      DFunLike.congr_fun (properChowPush_id (prodStructureMorphism sX sY) p) Γ
    exact h1.trans (by rw [hid_Γ]; rfl)
  have hJ_eq : J_X = I_X.comap (idR ≫ pairTest sX f₀ g₀) := congrArg I_X.comap hidR_test.symm
  let i_ctr : J_X.subscheme ⟶ J₀.subscheme :=
    eqToHom (congrArg Scheme.IdealSheafData.subscheme hJ_eq) ≫ testCenterMap idR (pairTest sX f₀ g₀) I_X
  have hi_ctr_amb : i_ctr ≫ J₀.subschemeι = J_X.subschemeι ≫ idR := by
    dsimp only [i_ctr, J_X, J₀]
    rw [Category.assoc, testCenter_ambient, ← Category.assoc, correspondence_subscheme_eqToHom_ι hJ_eq]
  have hi_ctr_prop : IsProper i_ctr := by
    have hcomp_p : IsProper (i_ctr ≫ J₀.subschemeι) := by
      rw [hi_ctr_amb]; infer_instance
    exact (IsProper.comp_iff (f := i_ctr) (g := J₀.subschemeι)).mp hcomp_p
  have hwi : i_ctr ≫ J₀.subschemeι ≫ t₀ = J_X.subschemeι ≫ corrTripleStructure sX sY := by
    rw [← Category.assoc, hi_ctr_amb, Category.assoc, hidR_over]
  have hgys : gysinOnAt (pairTest sX f₀ g₀) I_X J₀ rfl dX (locallyRegularSequence_diagonal sX dX)
      t₀ (p + q - dX) (p + q) (by omega)
      (properChowPushOver idR t₀ (corrTripleStructure sX sY) hidR_over (p + q)
        (chowExterior (prodStructureMorphism sX sY) sX p q Γ w)) =
    properChowPushOver i_ctr (J₀.subschemeι ≫ t₀) (J_X.subschemeι ≫ corrTripleStructure sX sY) hwi
      (p + q - dX)
      (gysinOnAt (corrFirstTest sX sY) I_X J_X rfl dX (locallyRegularSequence_diagonal sX dX)
        (corrTripleStructure sX sY) (p + q - dX) (p + q) (by omega)
        (chowExterior (prodStructureMorphism sX sY) sX p q Γ w)) := by
    have hgen : ∀ (m n : ℤ) (hmn : n = m + dX)
        (z : ChowGroup (.ofField (corrTripleStructure sX sY)) n),
        properChowPushOver i_ctr (J₀.subschemeι ≫ t₀) (J_X.subschemeι ≫ corrTripleStructure sX sY) hwi m
          (gysinOnAt (corrFirstTest sX sY) I_X J_X rfl dX (locallyRegularSequence_diagonal sX dX)
            (corrTripleStructure sX sY) m n hmn z) =
        gysinOnAt (pairTest sX f₀ g₀) I_X J₀ rfl dX (locallyRegularSequence_diagonal sX dX)
          t₀ m n hmn (properChowPushOver idR t₀ (corrTripleStructure sX sY) hidR_over n z) := by
      intro m n hmn z
      subst hmn
      exact proper_gysinOn idR (pairTest sX f₀ g₀) (corrFirstTest sX sY) hidR_test
        I_X J₀ J_X rfl rfl dX (locallyRegularSequence_diagonal sX dX)
        t₀ (corrTripleStructure sX sY) hidR_over i_ctr hi_ctr_amb hwi m z
    exact (hgen (p + q - dX) (p + q) (by omega) _).symm
  let outY : pullback f₀ g₀ ⟶ Y := pullback.fst f₀ g₀ ≫ pullback.snd sX sY
  have houtY_over : outY ≫ sY = b₀ := by
    dsimp only [outY, b₀, f₀]
    rw [Category.assoc, ← pullback.condition (f := sX) (g := sY)]
  have houtY_prop : IsProper outY := by
    have hc : IsProper (outY ≫ sY) := by rw [houtY_over]; infer_instance
    exact (IsProper.comp_iff (f := outY) (g := sY)).mp hc
  let P_out := properChowPushOver outY sY b₀ houtY_over (p + q - dX)
  let P_pair := properChowPushOver (pairCenterIso sX f₀ g₀).hom b₀ (J₀.subschemeι ≫ t₀)
    (pairCenterIso_over sX f₀ g₀) (p + q - dX)
  let G_pair := gysinOnAt (pairTest sX f₀ g₀) I_X J₀ rfl dX
    (locallyRegularSequence_diagonal sX dX) t₀ (p + q - dX) (p + q) (by omega)
  change P_out (P_pair (G_pair
      (chowExterior (f₀ ≫ sX) (g₀ ≫ sX) p q Γ
        (chowStructureTransport sX (g₀ ≫ sX) (Category.id_comp sX).symm q w)))) = _
  refine (congrArg (fun z ↦ P_out (P_pair (G_pair z))) hext_push.symm).trans ?_
  refine (congrArg (fun z ↦ P_out (P_pair z)) hgys).trans ?_
  dsimp only [P_out, P_pair]
  rw [properChowPushOver_comp, properChowPushOver_comp]
  apply properChowPushOver_congr
  dsimp only [corrActionProjY, outY]
  rw [pairCenterIso_fst_assoc, ← Category.assoc i_ctr, hi_ctr_amb, Category.assoc]
  have hfst : idR ≫ pullback.fst (f₀ ≫ sX) (g₀ ≫ sX) =
      pullback.fst (prodStructureMorphism sX sY) sX := by
    dsimp only [idR]
    rw [pullback.lift_fst, Category.comp_id]
  rw [← Category.assoc idR, hfst]


end FultonTransposeAdjointness

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
