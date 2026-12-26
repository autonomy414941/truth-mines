/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.GysinChernFamilies
/-! # Refined intersection in a geometric Cartesian presentation
The scheme carrying the operator may be replaced by its actual identified
Cartesian model. The two maps needed for the projective Chern relation
commute in that model, including its pulled-back polarization. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChernAction
open Projectivization Projectivization.Relative ProjectiveSpace ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y P Q : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
  (r : ℕ) (hr : LocallyRegularSequence I r) (s : Y ⟶ Spec (.of k))
  [AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "j" => (I.comap f).subschemeι
attribute [local instance] NormalDeformation.centerNoetherian testCenter_flat testCenter_lft testCenter_qc
variable (g : P ⟶ Y) (q : Q ⟶ (I.comap f).subscheme) (b : Q ⟶ P)
    (cart : IsPullback b q g j)
local notation "L" => I.comap (g ≫ f)
local notation "i₀" => testCenterMap g f I
def modelIso (f : Y ⟶ X) (I : X.IdealSheafData) (g : P ⟶ Y)
    (q : Q ⟶ (I.comap f).subscheme) (b : Q ⟶ P)
    (cart : IsPullback b q g (I.comap f).subschemeι) :
    (I.comap (g ≫ f)).subscheme ≅ Q := by
  exact (testCenter_cartesian g f I).isoIsPullback P (I.comap f).subscheme cart
local notation "e₀" => modelIso f I g q b cart
@[reassoc] theorem model_fst : (e₀).hom ≫ b = (L).subschemeι :=
  (testCenter_cartesian g f I).isoIsPullback_hom_fst _ _ cart
@[reassoc] theorem model_snd : (e₀).hom ≫ q = i₀ :=
  (testCenter_cartesian g f I).isoIsPullback_hom_snd _ _ cart
local notation "t" => g ≫ s
local notation "u₀" => j ≫ s
local notation "u₁" => q ≫ j ≫ s
local notation "t₁" => (L).subschemeι ≫ g ≫ s

theorem modelField : (e₀).hom ≫ u₁ = t₁ := by
  rw [model_snd_assoc, testCenter_ambient_assoc]

variable [AlgebraicGeometry.IsNoetherian P] [AlgebraicGeometry.IsNoetherian Q]
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g] [Flat g]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] [Flat q]

def modelFamily : fieldChowFamily (t) →+ fieldChowFamily (u₁) :=
  (Graded.push (e₀).hom (u₁) (t₁) (modelField f I s g q b cart)).comp
    (gysinFamily (g ≫ f) I r hr (t))

theorem modelFamily_pull {d : ℕ} (hg : FibersOfPureDimension g d) (hq : FibersOfPureDimension q d)
    (a : fieldChowFamily s) :
    modelFamily f I r hr s g q b cart (Graded.pull g s (t) rfl hg a) =
      Graded.pull q (u₀) (u₁) rfl hq (gysinFamily f I r hr s a) := by
  funext p
  obtain ⟨l,rfl⟩ : ∃ l : ℤ, p=l+d := ⟨p-d,by omega⟩
  change properChowPushOver (e₀).hom (u₁) (t₁) _ (l+d)
      (refinedGysin (g ≫ f) I r hr (t) (l+d) (Graded.pull g s (t) rfl hg a ((l+d)+r))) = _
  rw [Graded.pull_apply g s (t) rfl hg ((l+d)+r) (l+r) (by omega),
      Graded.pull_apply q (u₀) (u₁) rfl hq (l+d) l rfl]
  have H := flat_gysinOn_models g f (g ≫ f) rfl I (I.comap f) (L) rfl rfl r hr s (t) rfl (i₀)
    (testCenter_ambient g f I) (testCenter_field g f I s) hg (testCenter_pure g f I hg)
    (e₀) (Iso.refl _) q hq
    ((model_snd f I g q b cart).trans (Category.comp_id _).symm)
    (u₀) (u₁) (Category.id_comp _) (modelField f I s g q b cart) rfl l (a (l+r))
  exact H.trans (congrArg (chowFlatPull q (u₀) hq l) (DFunLike.congr_fun (properChowPush_id (u₀) l) _))

theorem modelFamily_cap {M : P.Modules} {N : Q.Modules}
    (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) (hb : (Scheme.Modules.pullback b).obj M ≅ N) :
    Function.Semiconj (modelFamily f I r hr s g q b cart) (Graded.cap (t) hM) (Graded.cap (u₁) hN) := by
  intro a
  let e' : (Scheme.Modules.pullback (e₀).hom).obj N ≅ (Scheme.Modules.pullback (L).subschemeι).obj M :=
    (Scheme.Modules.pullback (e₀).hom).mapIso hb.symm ≪≫ ((Scheme.Modules.pullbackComp (e₀).hom b).app M) ≪≫
      eqToIso (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj M)
        (model_fst f I g q b cart))
  change Graded.push (e₀).hom (u₁) (t₁) _ (gysinFamily (g ≫ f) I r hr (t) (Graded.cap (t) hM a)) = _
  rw [gysinFamily_cap (g ≫ f) I r hr (t) hM a]
  rw [← Graded.cap_iso (t₁) e' (isRankOneSchemeModule_pullback (e₀).hom hN)
    (isRankOneSchemeModule_pullback (L).subschemeι hM)]
  exact Graded.push_cap (e₀).hom (u₁) (t₁) (modelField f I s g q b cart) hN _
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChernAction
