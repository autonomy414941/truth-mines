/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.CorrespondenceStandardConjectures
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.OrderedGysinEvaluation
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ExteriorGysinCovariance
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.TripleExterior

/-! # Fulton Correspondence-Transpose Adjointness, Numerical Motives Action, and Unconditional `A_num`/`B`/`D`/`I` Unification on Genuine Schemes

Proves Fulton's correspondence-transpose degree and numerical adjointness theorem
(`[Ful98, Prop. 16.1.2(c)]`) directly on genuine smooth proper `Scheme`s over an
arbitrary field `k` of any characteristic `p ≥ 0` (including imperfect base
fields, with zero finite-dimensionality or positivity hypotheses):

1. **Integral & Rational Fulton Correspondence-Transpose Degree Adjointness**:
   For any smooth proper `k`-schemes `sX : X ⟶ Spec k` (relative dimension `dX`)
   and `sY : Y ⟶ Spec k` (relative dimension `dY`), and any `p, q, r : ℤ` with
   `p + q + r = dX + dY`:
   - `chowCorrespondenceAction_adjoint`:
     `deg_Y(Γ_*(w) ·_Y u) = deg_X(w ·_X (Γ^t)_*(u))` in `ℤ`;
   - `rationalCorrespondenceAction_adjoint`:
     `⟨Γ_*(w), u⟩_{Y, ℚ} = ⟨w, (Γ^t)_*(u)⟩_{X, ℚ}` in `ℚ`.
   The proof uses Vistoli–Fulton commutation of independent diagonal Gysin cuts
   (`refinedGysin_commute`) and exterior Gysin covariance (`refinedGysin_exterior`)
   on the four-factor fiber product `((X ×_k Y) ×_k X) ×_k Y`.
2. **Descent to Numerical Equivalence (Genuine Numerical Motives Action on `Scheme`s)**:
   Every rational correspondence `Γ ∈ CH_p(X ×_k Y)_ℚ` preserves numerical
   equivalence (`ker(deg_X) ≤ ker(deg_Y ∘ Γ_*)`) and therefore descends
   canonically to `numericalCorrespondenceAction : CH_p(X ×_k Y)_ℚ →ₗ[ℚ]
   NumericalChowGroup sX dX q →ₗ[ℚ] NumericalChowGroup sY dY (p + q - dX)` and
   `numericalSquareCodimAction : CH^c(X ×_k X)_ℚ →ₗ[ℚ] NumericalCodimGroup s d i →ₗ[ℚ]
   NumericalCodimGroup s d j` (`j = i + c - d`), satisfying numerical adjointness
   `numericalSquareCodimAction_adjoint` and `rationalSquareCodimAction_numerical_adjoint`.
3. **Unconditional `hadj`-Free Standard Conjectures Unification & Threefold Target G2**:
   Discharges the numerical correspondence-transpose adjointness hypothesis `hadj`
   unconditionally in:
   - `compD_and_Anum_of_lowD_and_standardConjectureB_unconditional`
     (`B_{2r}(X) + D^r(X) ⟹ D^{d - r}(X) ∧ A_num^r(X, L)`),
   - `total_standard_conjectures_of_lowD_B_and_semidefinite_unconditional`
     (`B_{2r} + D^r + D^{d - r + 1} + Semidef_r ⟹ D^r, D^{d - r}, A_num^r, I_hom^r, I_num^r`),
   - `threefold_total_standard_conjectures_of_B2_unconditional`
     (`README.md` Target G2 on smooth proper `3`-dimensional `Scheme`s). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open NormalDeformation NormalDeformation.ChangeAmbient ChowPush
@[expose] public noncomputable section
universe u

section FultonTransposeAdjointness
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian

local instance subschemePullbackNoetherian {S X₁ X₂ : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S]
    (f : S ⟶ X₁) (I₁ : X₁.IdealSheafData) (g : S ⟶ X₂) (I₂ : X₂.IdealSheafData) :
    AlgebraicGeometry.IsNoetherian (pullback (I₁.comap f).subschemeι (I₂.comap g).subschemeι) :=
  noetherian_of_immersion (pullback.fst (I₁.comap f).subschemeι (I₂.comap g).subschemeι)

private theorem subscheme_eqToHom_ι {W : Scheme.{u}} {L₁ L₂ : W.IdealSheafData} (h : L₁ = L₂) :
    eqToHom (congrArg Scheme.IdealSheafData.subscheme h) ≫ L₂.subschemeι = L₁.subschemeι := by
  subst h
  exact Category.id_comp _

variable {k : Type u} [Field k]

local instance fieldPullbackNoetherian {A B : Scheme.{u}}
    (u : A ⟶ Spec (.of k)) (v : B ⟶ Spec (.of k))
    [LocallyOfFiniteType u] [LocallyOfFiniteType v]
    [QuasiCompact u] [QuasiCompact v] :
    AlgebraicGeometry.IsNoetherian (pullback u v) :=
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

theorem properChowPushOver_congr {W₁ W₂ : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian W₁] [AlgebraicGeometry.IsNoetherian W₂]
    (f₁ f₂ : W₁ ⟶ W₂) [IsProper f₁] [IsProper f₂]
    (u₂ : W₂ ⟶ Spec (.of k)) (u₁ : W₁ ⟶ Spec (.of k))
    [LocallyOfFiniteType u₂] [LocallyOfFiniteType u₁]
    (ef₁ : f₁ ≫ u₂ = u₁) (ef₂ : f₂ ≫ u₂ = u₁)
    (hf : f₁ = f₂) (p : ℤ) (x : ChowGroup (.ofField u₁) p) :
    properChowPushOver f₁ u₂ u₁ ef₁ p x = properChowPushOver f₂ u₂ u₁ ef₂ p x := by
  subst hf
  rfl

theorem chowDegree_properPushOver {W₁ W₂ : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian W₁] [AlgebraicGeometry.IsNoetherian W₂]
    (f : W₁ ⟶ W₂) [IsProper f]
    (u₂ : W₂ ⟶ Spec (.of k)) (u₁ : W₁ ⟶ Spec (.of k))
    [IsProper u₂] [IsProper u₁]
    (ef : f ≫ u₂ = u₁) (x : ChowGroup (.ofField u₁) 0) :
    chowDegree u₂ (properChowPushOver f u₂ u₁ ef 0 x) = chowDegree u₁ x := by
  subst ef
  exact DFunLike.congr_fun (chowDegree_push f u₂) x

/-- General two-factor Chow exterior swap across distinct schemes over `Spec k`. -/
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

/-- Pushing `((a × y) × z)` along `tripleSwapLast s₁ s₂ s₃` yields `((a × z) × y)`. -/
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
    have h1 := chowExterior_proper_push s₁ (pullback.fst s₂ s₃ ≫ s₂)
      s₁ (pullback.fst s₃ s₂ ≫ s₃) (𝟙 P) (pullbackSymmetry s₂ s₃).hom
      (Category.id_comp _).symm (pullbackSymmetry_over s₂ s₃).symm
      p (q + r) a (chowExterior s₂ s₃ q r y z)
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
    rw [Category.assoc, testCenter_ambient, ← Category.assoc, subscheme_eqToHom_ι hJ_eq]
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

/-- Structure morphism on the common intersection support `pullback iA iB ⟶ Spec k`. -/
abbrev commonSupportField {S X₁ X₂ : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (f : S ⟶ X₁) (I₁ : X₁.IdealSheafData)
    (g : S ⟶ X₂) (I₂ : X₂.IdealSheafData) :
    pullback (I₁.comap f).subschemeι (I₂.comap g).subschemeι ⟶ Spec (.of k) :=
  pullback.fst (I₁.comap f).subschemeι (I₂.comap g).subschemeι ≫
    (I₁.comap f).subschemeι ≫ s

def comapCenterMap {S₁ S₂ W : Scheme.{u}}
    (Φ : S₁ ⟶ S₂) (g₁ : S₁ ⟶ W) (g₂ : S₂ ⟶ W) (hg : Φ ≫ g₂ = g₁)
    (I : W.IdealSheafData) :
    (I.comap g₁).subscheme ⟶ (I.comap g₂).subscheme :=
  eqToHom (congrArg Scheme.IdealSheafData.subscheme (congrArg I.comap hg.symm)) ≫
    testCenterMap Φ g₂ I

private theorem comapCenterMap_ambient {S₁ S₂ W : Scheme.{u}}
    (Φ : S₁ ⟶ S₂) (g₁ : S₁ ⟶ W) (g₂ : S₂ ⟶ W) (hg : Φ ≫ g₂ = g₁)
    (I : W.IdealSheafData) :
    comapCenterMap Φ g₁ g₂ hg I ≫ (I.comap g₂).subschemeι =
      (I.comap g₁).subschemeι ≫ Φ := by
  dsimp only [comapCenterMap]
  rw [Category.assoc, testCenter_ambient, ← Category.assoc,
      subscheme_eqToHom_ι (congrArg I.comap hg.symm)]

local instance comapCenterMap_isProper {S₁ S₂ W : Scheme.{u}}
    (Φ : S₁ ⟶ S₂) [IsProper Φ] (g₁ : S₁ ⟶ W) (g₂ : S₂ ⟶ W) (hg : Φ ≫ g₂ = g₁)
    (I : W.IdealSheafData) :
    IsProper (comapCenterMap Φ g₁ g₂ hg I) := by
  have hcomp_p : IsProper (comapCenterMap Φ g₁ g₂ hg I ≫ (I.comap g₂).subschemeι) := by
    rw [comapCenterMap_ambient]
    infer_instance
  exact (IsProper.comp_iff
    (f := comapCenterMap Φ g₁ g₂ hg I)
    (g := (I.comap g₂).subschemeι)).mp hcomp_p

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
    [AlgebraicGeometry.IsNoetherian S₁] [AlgebraicGeometry.IsNoetherian S₂]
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
    [AlgebraicGeometry.IsNoetherian S]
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
    [AlgebraicGeometry.IsNoetherian S]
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
    [AlgebraicGeometry.IsNoetherian S₁] [AlgebraicGeometry.IsNoetherian S₂]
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
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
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
  rw [properChowPushOver_congr (iB ≫ f) (ex.hom ≫ prodProjY) sYY (iB ≫ corrQuadStructure sX sY)
        (quadSecondOnFirst_over sX sY)
        (by rw [Category.assoc, hprodProjY_over, exteriorCenter_field]) hex_comp.symm,
      ← properChowPushOver_comp ex.hom prodProjY
        sYY (pullback.fst sA₁ sY ≫ sA₁) (iB ≫ corrQuadStructure sX sY)
        (exteriorCenter_field (corrTripleStructure sX sY) sY (corrFirstTest sX sY) I_X)
        hprodProjY_over]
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
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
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
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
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

/-- **Fulton, *Intersection Theory*, Proposition 16.1.2(c) (Integral Form)**:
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

private def flipBilinear {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ A] [Module ℚ B] [Module ℚ C] :
    (A →ₗ[ℚ] B →ₗ[ℚ] C) →ₗ[ℚ] (B →ₗ[ℚ] A →ₗ[ℚ] C) where
  toFun F := F.flip
  map_add' F₁ F₂ := by ext b a; rfl
  map_smul' c F := by ext b a; rfl

private theorem ratMap_one_tmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (a : A) :
    ratMap f ((1 : ℚ) ⊗ₜ[ℤ] a) = (1 : ℚ) ⊗ₜ[ℤ] (f a) := by
  simp [ratMap]

/-- **Fulton, *Intersection Theory*, Proposition 16.1.2(c) (Rational Form)**:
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
  let R_tri := flipBilinear.comp (actT.compr₂
    (rationalIntersectionDegree sX dX q (p + r - (dY : ℤ)) hX).flip)
  have htri : L_tri = R_tri := by
    apply ratMap_ext_one
    intro Γ₀
    apply ratMap_ext_one
    intro w₀
    apply ratMap_ext_one
    intro u₀
    dsimp only [L_tri, R_tri, actT, flipBilinear]
    simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.flip_apply]
    unfold rationalCorrespondenceAction rationalCorrespondenceTranspose
    rw [ratBilinear_tmul, ratMap_one_tmul, ratBilinear_tmul,
        rationalIntersectionDegree_tmul, rationalIntersectionDegree_tmul]
    simp only [one_mul]
    exact congrArg (Int.cast (R := ℚ))
      (chowCorrespondenceAction_adjoint sX sY dX dY p q r hY hX Γ₀ w₀ u₀)
  intro Γ w u
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun htri Γ) w) u

end FultonTransposeAdjointness

section NumericalMotivesAndUnconditionalUnification

variable {k : Type u} [Field k]

theorem rationalIntersectionDegree_transport_left {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (p₁ p₂ q : ℤ) (hp : p₁ = p₂) (h₁ : p₁ + q = d) (h₂ : p₂ + q = d)
    (a : RationalChowGroup (.ofField s) p₁) (b : RationalChowGroup (.ofField s) q) :
    rationalIntersectionDegree s d p₂ q h₂ (rationalChowIndexTransport s p₁ p₂ hp a) b =
      rationalIntersectionDegree s d p₁ q h₁ a b := by
  unfold rationalChowIndexTransport
  subst hp
  rfl

theorem rationalIntersectionDegree_transport_right {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (p q₁ q₂ : ℤ) (hq : q₁ = q₂) (h₁ : p + q₁ = d) (h₂ : p + q₂ = d)
    (a : RationalChowGroup (.ofField s) p) (b : RationalChowGroup (.ofField s) q₁) :
    rationalIntersectionDegree s d p q₂ h₂ a (rationalChowIndexTransport s q₁ q₂ hq b) =
      rationalIntersectionDegree s d p q₁ h₁ a b := by
  unfold rationalChowIndexTransport
  subst hq
  rfl

theorem numericalCodimPairing_mk {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (i j : ℤ) (hij : i + j = d)
    (a : RationalCodimGroup s d i) (b : RationalCodimGroup s d j) :
    numericalCodimPairing s d i j hij (mkNumericalCodim s d i a) (mkNumericalCodim s d j b) =
      rationalIntersectionDegree s d ((d : ℤ) - i) ((d : ℤ) - j) (by omega) a b :=
  rfl

private theorem rationalSquareCodimAction_eq {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j : ℤ) (hj : j = i + c - (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c) (w : RationalCodimGroup s d i) :
    rationalSquareCodimAction s d c i j hj Γ w =
      rationalChowIndexTransport s
        ((((2 * d : ℕ) : ℤ) - c) + ((d : ℤ) - i) - (d : ℤ)) ((d : ℤ) - j) (by omega)
        (rationalCorrespondenceAction s s d (((2 * d : ℕ) : ℤ) - c) ((d : ℤ) - i) Γ w) := by
  unfold rationalSquareCodimAction
  rfl

private theorem rationalSquareTranspose_eq {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (d : ℕ) (c : ℤ) (Γ : RationalSquareCodimGroup s d c) :
    rationalSquareTranspose s d c Γ =
      rationalCorrespondenceTranspose s s (((2 * d : ℕ) : ℤ) - c) Γ := by
  unfold rationalSquareTranspose
  rfl

/-- **Unconditional Codimension-Graded Numerical Adjointness on `X ×_k X`**:
For any `d`-dimensional smooth proper `Scheme` `s : X ⟶ Spec k` and any
codimensions `c, i, j, i', j'` with `j = i + c - d`, `j + j' = d`, `i' = j' + c - d`,
and `i + i' = d`, `rationalSquareCodimAction` and `rationalSquareTranspose`
are unconditionally adjoint under `numericalCodimPairing`. -/
theorem rationalSquareCodimAction_numerical_adjoint {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j j' i' : ℤ)
    (hj : j = i + c - (d : ℤ))
    (hjj' : j + j' = (d : ℤ))
    (hi' : i' = j' + c - (d : ℤ))
    (hii' : i + i' = (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c)
    (w : RationalCodimGroup s d i)
    (u : RationalCodimGroup s d j') :
    numericalCodimPairing s d j j' hjj'
      (mkNumericalCodim s d j (rationalSquareCodimAction s d c i j hj Γ w))
      (mkNumericalCodim s d j' u) =
    numericalCodimPairing s d i i' hii'
      (mkNumericalCodim s d i w)
      (mkNumericalCodim s d i' (rationalSquareCodimAction s d c j' i' hi'
        (rationalSquareTranspose s d c Γ) u)) := by
  rw [numericalCodimPairing_mk, numericalCodimPairing_mk,
      rationalSquareCodimAction_eq, rationalSquareCodimAction_eq,
      rationalSquareTranspose_eq]
  exact (rationalIntersectionDegree_transport_left s d
      ((((2 * d : ℕ) : ℤ) - c) + ((d : ℤ) - i) - (d : ℤ)) ((d : ℤ) - j) ((d : ℤ) - j')
      (by omega) (by omega) (by omega) _ u).trans
    ((rationalCorrespondenceAction_adjoint s s d d
      (((2 * d : ℕ) : ℤ) - c) ((d : ℤ) - i) ((d : ℤ) - j') (by omega) (by omega) Γ w u).trans
      (rationalIntersectionDegree_transport_right s d ((d : ℤ) - i)
        ((((2 * d : ℕ) : ℤ) - c) + ((d : ℤ) - j') - (d : ℤ)) ((d : ℤ) - i')
        (by omega) (by omega) (by omega) w _).symm)

/-- Every rational correspondence `Γ ∈ CH_p(X ×_k Y)_ℚ` preserves numerical equivalence
and therefore descends to a linear operator on `NumericalChowGroup`s. -/
theorem ker_numerical_le_rationalCorrespondenceAction {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    ∀ Γ : RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p,
      LinearMap.ker (rationalIntersectionDegree sX dX q ((dX : ℤ) - q) (by omega)) ≤
        LinearMap.ker ((Submodule.mkQ
          (LinearMap.ker (rationalIntersectionDegree sY dY (p + q - (dX : ℤ))
            ((dY : ℤ) - (p + q - (dX : ℤ))) (by omega)))).comp
          (rationalCorrespondenceAction sX sY dX p q Γ)) := by
  let := noetherianOverField sX
  let := noetherianOverField sY
  let := noetherianOverField (prodStructureMorphism sX sY)
  let := noetherianOverField (prodStructureMorphism sY sX)
  intro Γ w hw
  rw [LinearMap.mem_ker] at hw ⊢
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  apply LinearMap.ext
  intro u
  rw [LinearMap.zero_apply,
      rationalCorrespondenceAction_adjoint sX sY dX dY p q
        ((dY : ℤ) - (p + q - (dX : ℤ))) (by omega) (by omega) Γ w u]
  let u' := rationalChowIndexTransport sX
    (p + ((dY : ℤ) - (p + q - (dX : ℤ))) - (dY : ℤ)) ((dX : ℤ) - q) (by omega)
    (rationalCorrespondenceAction sY sX dY p ((dY : ℤ) - (p + q - (dX : ℤ)))
      (rationalCorrespondenceTranspose sX sY p Γ) u)
  have htr := rationalIntersectionDegree_transport_right sX dX q
    (p + ((dY : ℤ) - (p + q - (dX : ℤ))) - (dY : ℤ)) ((dX : ℤ) - q) (by omega)
    (by omega) (by omega) w
    (rationalCorrespondenceAction sY sX dY p ((dY : ℤ) - (p + q - (dX : ℤ)))
      (rationalCorrespondenceTranspose sX sY p Γ) u)
  rw [← htr]
  exact DFunLike.congr_fun hw u'

/-- **Genuine Numerical Motives Action on `Scheme`s**:
Canonical descent of Fulton's `rationalCorrespondenceAction` to numerical
equivalence groups `NumericalChowGroup sX dX q →ₗ[ℚ] NumericalChowGroup sY dY (p + q - dX)`. -/
def numericalCorrespondenceAction {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p →ₗ[ℚ]
      NumericalChowGroup sX dX q →ₗ[ℚ]
      NumericalChowGroup sY dY (p + q - (dX : ℤ)) :=
  letI := noetherianOverField sX
  letI := noetherianOverField sY
  letI := noetherianOverField (prodStructureMorphism sX sY)
  { toFun := fun Γ ↦ Submodule.liftQ _
      ((Submodule.mkQ _).comp (rationalCorrespondenceAction sX sY dX p q Γ))
      (ker_numerical_le_rationalCorrespondenceAction sX sY dX dY p q Γ)
    map_add' := fun Γ₁ Γ₂ ↦ by
      apply LinearMap.ext
      intro wbar
      induction wbar using Submodule.Quotient.induction_on with
      | _ w =>
        simp only [LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.comp_apply, map_add]
    map_smul' := fun c Γ ↦ by
      apply LinearMap.ext
      intro wbar
      induction wbar using Submodule.Quotient.induction_on with
      | _ w =>
        simp only [LinearMap.smul_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
          map_smul, RingHom.id_apply] }

/-- Codimension-graded numerical correspondence action on `X ×_k X`:
`CH^c(X ×_k X)_ℚ →ₗ[ℚ] N^i(X)_ℚ →ₗ[ℚ] N^j(X)_ℚ` for `j = i + c - d`. -/
def numericalSquareCodimAction {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j : ℤ) (hj : j = i + c - (d : ℤ)) :
    RationalSquareCodimGroup s d c →ₗ[ℚ]
      NumericalCodimGroup s d i →ₗ[ℚ]
      NumericalCodimGroup s d j where
  toFun Γ := liftOfSurjectiveKerLe (mkNumericalCodim s d i)
    (mkNumericalCodim_surjective s d i)
    ((mkNumericalCodim s d j).comp (rationalSquareCodimAction s d c i j hj Γ))
    (fun w hw ↦ by
      rw [LinearMap.mem_ker] at hw ⊢
      rw [LinearMap.comp_apply]
      apply (numericalCodimPairing_nondegenerate s d j ((d : ℤ) - j) (by omega)).1
      intro ubar
      obtain ⟨u, rfl⟩ := mkNumericalCodim_surjective s d ((d : ℤ) - j) ubar
      rw [rationalSquareCodimAction_numerical_adjoint s d c i j ((d : ℤ) - j) ((d : ℤ) - i)
            hj (by omega) (by omega) (by omega) Γ w u,
          hw, map_zero, LinearMap.zero_apply])
  map_add' Γ₁ Γ₂ := by
    apply LinearMap.ext
    intro wbar
    obtain ⟨w, rfl⟩ := mkNumericalCodim_surjective s d i wbar
    simp only [LinearMap.add_apply, liftOfSurjectiveKerLe_apply, LinearMap.comp_apply, map_add]
  map_smul' q Γ := by
    apply LinearMap.ext
    intro wbar
    obtain ⟨w, rfl⟩ := mkNumericalCodim_surjective s d i wbar
    simp only [LinearMap.smul_apply, liftOfSurjectiveKerLe_apply, LinearMap.comp_apply,
      map_smul, RingHom.id_apply]

theorem numericalSquareCodimAction_mk {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j : ℤ) (hj : j = i + c - (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c)
    (w : RationalCodimGroup s d i) :
    numericalSquareCodimAction s d c i j hj Γ (mkNumericalCodim s d i w) =
      mkNumericalCodim s d j (rationalSquareCodimAction s d c i j hj Γ w) :=
  liftOfSurjectiveKerLe_apply _ _ _ _ w

theorem numericalSquareCodimAction_adjoint {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j j' i' : ℤ)
    (hj : j = i + c - (d : ℤ))
    (hjj' : j + j' = (d : ℤ))
    (hi' : i' = j' + c - (d : ℤ))
    (hii' : i + i' = (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c)
    (wbar : NumericalCodimGroup s d i)
    (ubar : NumericalCodimGroup s d j') :
    numericalCodimPairing s d j j' hjj'
      (numericalSquareCodimAction s d c i j hj Γ wbar) ubar =
    numericalCodimPairing s d i i' hii'
      wbar (numericalSquareCodimAction s d c j' i' hi' (rationalSquareTranspose s d c Γ) ubar) := by
  obtain ⟨w, rfl⟩ := mkNumericalCodim_surjective s d i wbar
  obtain ⟨u, rfl⟩ := mkNumericalCodim_surjective s d j' ubar
  rw [numericalSquareCodimAction_mk, numericalSquareCodimAction_mk]
  exact rationalSquareCodimAction_numerical_adjoint s d c i j j' i' hj hjj' hi' hii' Γ w u

/-- **Unconditional (`hadj`-Free) Dimension-Free Defect-Zero `D`-Upgrade & `A_num` Theorem
(`B_{2r}(X) + D^r(X) ⟹ D^{d - r}(X) ∧ A_num^r(X, L)`)**:
Discharges numerical correspondence-transpose adjointness unconditionally via
Fulton's Proposition 16.1.2(c) (`rationalSquareCodimAction_numerical_adjoint`). -/
theorem compD_and_Anum_of_lowD_and_standardConjectureB_unconditional
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]
    (r : ℕ) (hr : 2 * r ≤ d)
    (L_rat : RationalCodimGroup s d 1)
    (cl_r : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (cl_dr : RationalCodimGroup s d ((d - r : ℕ) : ℤ) →+ CoeffCohomology R X (2 * (d - r)))
    (L_op : CoeffCohomology R X (2 * r) →ₗ[R] CoeffCohomology R X (2 * d - 2 * r))
    (corrAct : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ) →+
      (CoeffCohomology R X (2 * d - 2 * r) →ₗ[R] CoeffCohomology R X (2 * r)))
    (hB : SatisfiesStandardConjectureBAt s R d (2 * r) hr L_op corrAct)
    (hDr : SatisfiesStandardConjectureDAt R s d r cl_r)
    (hhom_le_num_dr : ∀ w : RationalCodimGroup s d ((d - r : ℕ) : ℤ),
      cl_dr w = 0 → mkNumericalCodim s d ((d - r : ℕ) : ℤ) w = 0)
    (hL_intertwine : ∀ z : RationalCodimGroup s d r,
      coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r)
        (cl_dr (rationalCodimTransport s d ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ))
          ((d - r : ℕ) : ℤ) (by omega)
          (rationalLefschetzPow s d L_rat (d - 2 * r) r z))) =
        L_op (cl_r z))
    (hcorr_cl : ∀ (Γ : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ))
        (w : RationalCodimGroup s d ((d - r : ℕ) : ℤ)),
      cl_r (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
        ((d - r : ℕ) : ℤ) (r : ℤ) (by omega) Γ w) =
        corrAct Γ (coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r) (cl_dr w))) :
    SatisfiesStandardConjectureDAt R s d (d - r) cl_dr ∧
      SatisfiesStandardConjectureA_numAt s d (mkNumericalCodim s d 1 L_rat) r hr :=
  compD_and_Anum_of_lowD_and_standardConjectureB R s d r hr L_rat cl_r cl_dr L_op corrAct
    hB hDr hhom_le_num_dr hL_intertwine hcorr_cl
    (fun Γ w u ↦ rationalSquareCodimAction_numerical_adjoint s d
      ((2 * r : ℕ) : ℤ) ((d - r : ℕ) : ℤ) (r : ℤ) ((d - r : ℕ) : ℤ) (r : ℤ)
      (by omega) (by omega) (by omega) (by omega) Γ w u)

/-- **Unconditional (`hadj`-Free) Total Standard Conjectures Package at Codimension `r`
(`B_{2r}(X) + D^r(X) + D^{d - r + 1}(X) + Semidefinite_r ⟹ D^r, D^{d - r}, A_num^r, I_hom^r, I_num^r`)**:
On any `d`-dimensional smooth proper `Scheme` `s : X ⟶ Spec k` (`2r ≤ d`) over an
arbitrary field `k` (`p ≥ 0`), requires zero numerical-adjointness or
finite-dimensionality assumptions. -/
theorem total_standard_conjectures_of_lowD_B_and_semidefinite_unconditional
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]
    (r : ℕ) (hr : 2 * r ≤ d)
    (L_rat : RationalCodimGroup s d 1)
    (cl_r : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (cl_dr : RationalCodimGroup s d ((d - r : ℕ) : ℤ) →+ CoeffCohomology R X (2 * (d - r)))
    (cl_top : RationalCodimGroup s d ((d - r + 1 : ℕ) : ℤ) →+
      CoeffCohomology R X (2 * (d - r + 1)))
    (L_op : CoeffCohomology R X (2 * r) →ₗ[R] CoeffCohomology R X (2 * d - 2 * r))
    (L_coh_prim : CoeffCohomology R X (2 * r) →+ CoeffCohomology R X (2 * (d - r + 1)))
    (corrAct : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ) →+
      (CoeffCohomology R X (2 * d - 2 * r) →ₗ[R] CoeffCohomology R X (2 * r)))
    (hB : SatisfiesStandardConjectureBAt s R d (2 * r) hr L_op corrAct)
    (hDr : SatisfiesStandardConjectureDAt R s d r cl_r)
    (hD_top : SatisfiesStandardConjectureDAt R s d (d - r + 1) cl_top)
    (hhom_le_num_dr : ∀ w : RationalCodimGroup s d ((d - r : ℕ) : ℤ),
      cl_dr w = 0 → mkNumericalCodim s d ((d - r : ℕ) : ℤ) w = 0)
    (hL_intertwine : ∀ z : RationalCodimGroup s d r,
      coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r)
        (cl_dr (rationalCodimTransport s d ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ))
          ((d - r : ℕ) : ℤ) (by omega)
          (rationalLefschetzPow s d L_rat (d - 2 * r) r z))) =
        L_op (cl_r z))
    (hprim_intertwine : ∀ z : RationalCodimGroup s d r,
      cl_top (rationalCodimTransport s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ))
        ((d - r + 1 : ℕ) : ℤ) (by omega)
        (rationalLefschetzPow s d L_rat (d - 2 * r + 1) r z)) =
        L_coh_prim (cl_r z))
    (hcorr_cl : ∀ (Γ : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ))
        (w : RationalCodimGroup s d ((d - r : ℕ) : ℤ)),
      cl_r (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
        ((d - r : ℕ) : ℤ) (r : ℤ) (by omega) Γ w) =
        corrAct Γ (coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r) (cl_dr w)))
    (hsemi : SatisfiesSemidefiniteHodgeEqualityAt R s d r hr L_rat cl_r L_coh_prim) :
    SatisfiesStandardConjectureDAt R s d r cl_r ∧
      SatisfiesStandardConjectureDAt R s d (d - r) cl_dr ∧
      SatisfiesStandardConjectureA_numAt s d (mkNumericalCodim s d 1 L_rat) r hr ∧
      SatisfiesStandardConjectureI_homAt R s d r hr L_rat cl_r L_coh_prim ∧
      SatisfiesNumericalHodgeRiemannAt s d (mkNumericalCodim s d 1 L_rat) r hr :=
  total_standard_conjectures_of_lowD_B_and_semidefinite
    R s d r hr L_rat cl_r cl_dr cl_top L_op L_coh_prim corrAct
    hB hDr hD_top hhom_le_num_dr hL_intertwine hprim_intertwine hcorr_cl
    (fun Γ w u ↦ rationalSquareCodimAction_numerical_adjoint s d
      ((2 * r : ℕ) : ℤ) ((d - r : ℕ) : ℤ) (r : ℤ) ((d - r : ℕ) : ℤ) (r : ℤ)
      (by omega) (by omega) (by omega) (by omega) Γ w u)
    hsemi

/-- **Unconditional (`hadj`-Free) Threefold Total Equivalence Theorem on Genuine `3`-Dimensional `Scheme`s
(`README.md` Target G2: `B_2(X_3) ⟹ D^1, D^2, A_num^1, I_hom^1, I_num^1`)**:
On any `3`-dimensional smooth proper `Scheme` `s : X ⟶ Spec k` (`hd : d = 3`,
`hr1 : r = 1`), `B_2(X)` (`δ_2(X) = 0`), Matsusaka's `D^1(X)`, `0`-cycle `D^3(X)`,
and the codimension-`1` surface Hodge Index semidefinite equality simultaneously
establish `D^1(X)`, `D^2(X)` (`1`-cycles), `A_num^1(X, L)`, `I_hom^1(X, L)`, and
strict `I_num^1(X, L)` with zero numerical-adjointness or finite-dimensionality
hypothesis. -/
theorem threefold_total_standard_conjectures_of_B2_unconditional
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    {d r : ℕ} [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]
    (hd : d = 3) (hr1 : r = 1)
    (L_rat : RationalCodimGroup s d 1)
    (cl₁ : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (cl₂ : RationalCodimGroup s d ((d - r : ℕ) : ℤ) →+ CoeffCohomology R X (2 * (d - r)))
    (cl₃ : RationalCodimGroup s d ((d - r + 1 : ℕ) : ℤ) →+
      CoeffCohomology R X (2 * (d - r + 1)))
    (L_op : CoeffCohomology R X (2 * r) →ₗ[R] CoeffCohomology R X (2 * d - 2 * r))
    (L_coh_prim : CoeffCohomology R X (2 * r) →+ CoeffCohomology R X (2 * (d - r + 1)))
    (corrAct : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ) →+
      (CoeffCohomology R X (2 * d - 2 * r) →ₗ[R] CoeffCohomology R X (2 * r)))
    (hB2 : SatisfiesStandardConjectureBAt s R d (2 * r) (by omega) L_op corrAct)
    (hD1 : SatisfiesStandardConjectureDAt R s d r cl₁)
    (hD3 : SatisfiesStandardConjectureDAt R s d (d - r + 1) cl₃)
    (hhom_le_num_2 : ∀ w : RationalCodimGroup s d ((d - r : ℕ) : ℤ),
      cl₂ w = 0 → mkNumericalCodim s d ((d - r : ℕ) : ℤ) w = 0)
    (hL_intertwine : ∀ z : RationalCodimGroup s d r,
      coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r)
        (cl₂ (rationalCodimTransport s d ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ))
          ((d - r : ℕ) : ℤ) (by omega)
          (rationalLefschetzPow s d L_rat (d - 2 * r) r z))) =
        L_op (cl₁ z))
    (hprim_intertwine : ∀ z : RationalCodimGroup s d r,
      cl₃ (rationalCodimTransport s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ))
        ((d - r + 1 : ℕ) : ℤ) (by omega)
        (rationalLefschetzPow s d L_rat (d - 2 * r + 1) r z)) =
        L_coh_prim (cl₁ z))
    (hcorr_cl : ∀ (Γ : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ))
        (w : RationalCodimGroup s d ((d - r : ℕ) : ℤ)),
      cl₁ (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
        ((d - r : ℕ) : ℤ) (r : ℤ) (by omega) Γ w) =
        corrAct Γ (coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r) (cl₂ w)))
    (hsemi1 : SatisfiesSemidefiniteHodgeEqualityAt R s d r (by omega) L_rat cl₁ L_coh_prim) :
    SatisfiesStandardConjectureDAt R s d r cl₁ ∧
      SatisfiesStandardConjectureDAt R s d (d - r) cl₂ ∧
      SatisfiesStandardConjectureA_numAt s d (mkNumericalCodim s d 1 L_rat) r (by omega) ∧
      SatisfiesStandardConjectureI_homAt R s d r (by omega) L_rat cl₁ L_coh_prim ∧
      SatisfiesNumericalHodgeRiemannAt s d (mkNumericalCodim s d 1 L_rat) r (by omega) :=
  threefold_total_standard_conjectures_of_B2 R s hd hr1 L_rat cl₁ cl₂ cl₃ L_op L_coh_prim
    corrAct hB2 hD1 hD3 hhom_le_num_2 hL_intertwine hprim_intertwine hcorr_cl
    (fun Γ w u ↦ rationalSquareCodimAction_numerical_adjoint s d
      ((2 * r : ℕ) : ℤ) ((d - r : ℕ) : ℤ) (r : ℤ) ((d - r : ℕ) : ℤ) (r : ℤ)
      (by omega) (by omega) (by omega) (by omega) Γ w u)
    hsemi1

end NumericalMotivesAndUnconditionalUnification

section UniformPrimeIndependentCayleyHamiltonLefschetz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

local instance fieldPullbackNoetherian' {A B : Scheme.{u}}
    (u : A ⟶ Spec (.of k)) (v : B ⟶ Spec (.of k))
    [LocallyOfFiniteType u] [LocallyOfFiniteType v]
    [QuasiCompact u] [QuasiCompact v] :
    AlgebraicGeometry.IsNoetherian (pullback u v) :=
  noetherianOverField (pullback.fst u v ≫ u)

/-- Degree transport along equal dimension indices on `RationalChowGroup`. -/
def rationalChowDegTransport {W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]
    (δ : CycleDimensionFunction W) {p q : ℤ} (h : p = q) :
    RationalChowGroup δ p →ₗ[ℚ] RationalChowGroup δ q := by
  subst h
  exact LinearMap.id

/-- Degree-preserving left composition `Γ ↦ Ψ ∘ Γ` on `CH^i(X ×_k X)_ℚ`
(`RationalSquareCodimGroup s d i`) by a codimension-`d` rational correspondence
`Ψ ∈ CH^d(X ×_k X)_ℚ = CH_d(X ×_k X)_ℚ`. -/
def rationalSquareLeftComp {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (d : ℕ) [SmoothOfRelativeDimension d s] (i : ℤ)
    (Ψ : RationalChowGroup (.ofField (prodStructureMorphism s s)) (d : ℤ)) :
    RationalSquareCodimGroup s d i →ₗ[ℚ] RationalSquareCodimGroup s d i :=
  (rationalChowDegTransport (.ofField (prodStructureMorphism s s))
      (by omega : (((2 * d : ℕ) : ℤ) - i) + (d : ℤ) - (d : ℤ) = ((2 * d : ℕ) : ℤ) - i)).comp
    ((rationalCorrespondenceComp s s s d (((2 * d : ℕ) : ℤ) - i) (d : ℤ)).flip Ψ)

/-- Horner evaluation `Q(Ψ ∘ -)(C) ∈ CH^i(X ×_k X)_ℚ` of a rational polynomial
`Q(T) = q₀ + T (q₁ + T (⋯))` (`qCoeffs = [q₀, q₁, ...]`) applied to a candidate
correspondence `C ∈ CH^i(X ×_k X)_ℚ` under left Fulton composition by `Ψ`. -/
def rationalHornerCorrespondence {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (d : ℕ) [SmoothOfRelativeDimension d s] (i : ℤ)
    (Ψ : RationalChowGroup (.ofField (prodStructureMorphism s s)) (d : ℤ))
    (C : RationalSquareCodimGroup s d i) :
    List ℚ → RationalSquareCodimGroup s d i
  | [] => 0
  | q :: rest =>
      q • C + rationalSquareLeftComp s d i Ψ (rationalHornerCorrespondence s d i Ψ C rest)

/-- Horner evaluation `Q(U) ∈ End_K(V)` of a rational coefficient list `qCoeffs : List ℚ`
at a `K`-linear endomorphism `U : V →ₗ[K] V` (`Algebra ℚ K`). -/
def linearHornerEnd {K V : Type*} [Field K] [Algebra ℚ K]
    [AddCommGroup V] [Module K V] (U : V →ₗ[K] V) : List ℚ → (V →ₗ[K] V)
  | [] => 0
  | q :: rest => algebraMap ℚ K q • LinearMap.id + U.comp (linearHornerEnd U rest)

theorem corrAct_rationalHornerCorrespondence
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (d : ℕ) [SmoothOfRelativeDimension d s] (i : ℤ)
    (Ψ : RationalChowGroup (.ofField (prodStructureMorphism s s)) (d : ℤ))
    (C : RationalSquareCodimGroup s d i)
    {K H_low H_high : Type*} [Field K] [Algebra ℚ K]
    [AddCommGroup H_low] [Module K H_low] [AddCommGroup H_high] [Module K H_high]
    (corrAct : RationalSquareCodimGroup s d i →+ (H_high →ₗ[K] H_low))
    (hsmul : ∀ (q : ℚ) (Γ : RationalSquareCodimGroup s d i),
      corrAct (q • Γ) = algebraMap ℚ K q • corrAct Γ)
    (U : H_low →ₗ[K] H_low)
    (hcomp : ∀ Γ : RationalSquareCodimGroup s d i,
      corrAct (rationalSquareLeftComp s d i Ψ Γ) = U.comp (corrAct Γ)) :
    ∀ qCoeffs : List ℚ,
      corrAct (rationalHornerCorrespondence s d i Ψ C qCoeffs) =
        (linearHornerEnd U qCoeffs).comp (corrAct C)
  | [] => by
      dsimp only [rationalHornerCorrespondence, linearHornerEnd]
      rw [map_zero, LinearMap.zero_comp]
  | q :: rest => by
      dsimp only [rationalHornerCorrespondence, linearHornerEnd]
      rw [map_add, hsmul, hcomp,
          corrAct_rationalHornerCorrespondence s d i Ψ C corrAct hsmul U hcomp rest,
          LinearMap.add_comp, LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_assoc]

/-- **Prime-Independent Uniform Rational Lefschetz Correspondence Theorem via
Rational Characteristic Polynomial & Cayley–Hamilton (Avoiding Relative-Chow
Finite-Dimensionality)**:
Given a candidate correspondence `C ∈ CH^i(X ×_k X)_ℚ` and endomorphism cycle
`Ψ ∈ CH^d(X ×_k X)_ℚ` (such as `Ψ = C ∘ Δ_{X,*}(L^{d - i})`) whose cohomological
realizations `U_l = (corrAct_l C) ∘ L_l` across an arbitrary index family `l : ι`
(e.g. all primes `ℓ ≠ char k`) share a rational annihilating/characteristic polynomial
`a₀ + T · Q(T) ∈ ℚ[T]` (`qCoeffs : List ℚ`, cf. Shuddhodan–Varshavsky *Alg. Geom.* 9
(2022), §3.1.9) with `a₀ ≠ 0` (certified by invertibility at a single prime `l₀`),
the **single `l`-independent rational cycle**
`Γ := (-a₀⁻¹) • Q(Ψ ∘ -)(C) ∈ CH^i(X ×_k X)_ℚ`
simultaneously furnishes a two-sided inverse to `L_l : H_low l →ₗ[K l] H_high l` for
**every** `l : ι`, requiring zero finite-dimensionality hypothesis on any Chow group. -/
theorem uniform_standardConjectureB_of_rationalCayleyHamilton
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (d : ℕ) [SmoothOfRelativeDimension d s] (i : ℤ)
    (Ψ : RationalChowGroup (.ofField (prodStructureMorphism s s)) (d : ℤ))
    (C : RationalSquareCodimGroup s d i)
    (a₀ : ℚ) (ha₀ : a₀ ≠ 0) (qCoeffs : List ℚ)
    {ι : Type*}
    (K : ι → Type*) [∀ l, Field (K l)] [∀ l, Algebra ℚ (K l)]
    (H_low H_high : ι → Type*)
    [∀ l, AddCommGroup (H_low l)] [∀ l, Module (K l) (H_low l)]
    [∀ l, AddCommGroup (H_high l)] [∀ l, Module (K l) (H_high l)]
    [∀ l, FiniteDimensional (K l) (H_low l)]
    [∀ l, FiniteDimensional (K l) (H_high l)]
    (hdim : ∀ l : ι, Module.finrank (K l) (H_low l) = Module.finrank (K l) (H_high l))
    (L_op : ∀ l : ι, H_low l →ₗ[K l] H_high l)
    (corrAct : ∀ l : ι, RationalSquareCodimGroup s d i →+ (H_high l →ₗ[K l] H_low l))
    (hsmul : ∀ (l : ι) (q : ℚ) (Γ : RationalSquareCodimGroup s d i),
      corrAct l (q • Γ) = algebraMap ℚ (K l) q • corrAct l Γ)
    (hcomp : ∀ (l : ι) (Γ : RationalSquareCodimGroup s d i),
      corrAct l (rationalSquareLeftComp s d i Ψ Γ) =
        ((corrAct l C).comp (L_op l)).comp (corrAct l Γ))
    (hCH : ∀ l : ι,
      algebraMap ℚ (K l) a₀ • (LinearMap.id : H_low l →ₗ[K l] H_low l) +
        (linearHornerEnd ((corrAct l C).comp (L_op l)) qCoeffs).comp
          ((corrAct l C).comp (L_op l)) = 0) :
    ∃ Γ : RationalSquareCodimGroup s d i,
      ∀ l : ι,
        (corrAct l Γ).comp (L_op l) = LinearMap.id ∧
          (L_op l).comp (corrAct l Γ) = LinearMap.id := by
  refine ⟨(-a₀⁻¹) • rationalHornerCorrespondence s d i Ψ C qCoeffs, fun l ↦ ?_⟩
  let U := (corrAct l C).comp (L_op l)
  have hact :
      corrAct l ((-a₀⁻¹) • rationalHornerCorrespondence s d i Ψ C qCoeffs) =
        algebraMap ℚ (K l) (-a₀⁻¹) • ((linearHornerEnd U qCoeffs).comp (corrAct l C)) := by
    rw [hsmul,
        corrAct_rationalHornerCorrespondence s d i Ψ C (corrAct l) (hsmul l) U (hcomp l) qCoeffs]
  have hleft :
      (corrAct l ((-a₀⁻¹) • rationalHornerCorrespondence s d i Ψ C qCoeffs)).comp (L_op l) =
        LinearMap.id := by
    rw [hact, LinearMap.smul_comp, LinearMap.comp_assoc]
    change algebraMap ℚ (K l) (-a₀⁻¹) • ((linearHornerEnd U qCoeffs).comp U) = LinearMap.id
    have h1 : (linearHornerEnd U qCoeffs).comp U =
        -(algebraMap ℚ (K l) a₀ • (LinearMap.id : H_low l →ₗ[K l] H_low l)) :=
      eq_neg_of_add_eq_zero_right (hCH l)
    rw [h1, smul_neg, smul_smul, ← map_mul, neg_mul, inv_mul_cancel₀ ha₀,
        map_neg, map_one, neg_smul, one_smul, neg_neg]
  refine ⟨hleft, ?_⟩
  have hinj_L : Function.Injective (L_op l) :=
    Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hleft x)
  let eL : H_low l ≃ₗ[K l] H_high l := (L_op l).linearEquivOfInjective hinj_L (hdim l)
  ext y
  obtain ⟨x, rfl⟩ : ∃ x : H_low l, eL x = y := ⟨eL.symm y, eL.apply_symm_apply y⟩
  change L_op l ((corrAct l _) (L_op l x)) = L_op l x
  exact congrArg (L_op l) (DFunLike.congr_fun hleft x)

end UniformPrimeIndependentCayleyHamiltonLefschetz

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
