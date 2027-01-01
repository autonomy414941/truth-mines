/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GysinChernFamilies
/-! # Refined intersection in a geometric Cartesian presentation
The scheme carrying the operator may be replaced by its actual identified
Cartesian model. The two maps needed for the projective Chern relation
commute in that model, including its pulled-back polarization. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChernAction
open Projectivization Projectivization.Relative ProjectiveSpace ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y P Q : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
  (r : ℕ) (hr : LocallyRegularSequence I r) (s : Y ⟶ Spec (.of k))
  [_root_.AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "j" => (I.comap f).subschemeι
attribute [local instance] NormalDeformation.centerNoetherian testCenter_flat testCenter_lft testCenter_qc
variable (g : P ⟶ Y) (q : Q ⟶ (I.comap f).subscheme) (b : Q ⟶ P)
local notation "L" => I.comap (g ≫ f)
local notation "i₀" => testCenterMap g f I
def modelIso (f : Y ⟶ X) (I : X.IdealSheafData) (g : P ⟶ Y)
    (q : Q ⟶ (I.comap f).subscheme) (b : Q ⟶ P)
    (cart : IsPullback b q g (I.comap f).subschemeι) :
    (I.comap (g ≫ f)).subscheme ≅ Q := by
  exact (testCenter_cartesian g f I).isoIsPullback P (I.comap f).subscheme cart
@[reassoc] theorem model_fst (cart : IsPullback b q g (I.comap f).subschemeι) : (modelIso f I g q b cart).hom ≫ b = (I.comap (g ≫ f)).subschemeι :=
  (testCenter_cartesian g f I).isoIsPullback_hom_fst _ _ cart
@[reassoc] theorem model_snd (cart : IsPullback b q g (I.comap f).subschemeι) : (modelIso f I g q b cart).hom ≫ q = i₀ :=
  (testCenter_cartesian g f I).isoIsPullback_hom_snd _ _ cart
local notation "t" => g ≫ s
local notation "u₀" => j ≫ s
local notation "u₁" => q ≫ j ≫ s
local notation "t₁" => (I.comap (g ≫ f)).subschemeι ≫ g ≫ s

theorem modelField (cart : IsPullback b q g (I.comap f).subschemeι) : (modelIso f I g q b cart).hom ≫ u₁ = t₁ := by
  rw [model_snd_assoc, testCenter_ambient_assoc]

variable [_root_.AlgebraicGeometry.IsNoetherian P] [_root_.AlgebraicGeometry.IsNoetherian Q]
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g] [Flat g]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] [Flat q]

def modelFamily (cart : IsPullback b q g (I.comap f).subschemeι) : fieldChowFamily (g ≫ s) →+ fieldChowFamily (q ≫ (I.comap f).subschemeι ≫ s) :=
  (Graded.push (modelIso f I g q b cart).hom (q ≫ (I.comap f).subschemeι ≫ s) ((I.comap (g ≫ f)).subschemeι ≫ g ≫ s) (modelField f I s g q b cart)).comp
    (gysinFamily (g ≫ f) I r hr (g ≫ s))

theorem modelFamily_pull (cart : IsPullback b q g (I.comap f).subschemeι) {d : ℕ} (hg : FibersOfPureDimension g d) (hq : FibersOfPureDimension q d)
    (a : fieldChowFamily s) :
    modelFamily f I r hr s g q b cart (Graded.pull g s (g ≫ s) rfl hg a) =
      Graded.pull q ((I.comap f).subschemeι ≫ s) (q ≫ (I.comap f).subschemeι ≫ s) rfl hq (gysinFamily f I r hr s a) := by
  funext p
  obtain ⟨l,rfl⟩ : ∃ l : ℤ, p=l+d := ⟨p-d,by omega⟩
  change properChowPushOver (modelIso f I g q b cart).hom (q ≫ (I.comap f).subschemeι ≫ s) ((I.comap (g ≫ f)).subschemeι ≫ g ≫ s) (modelField f I s g q b cart) (l+d)
      (refinedGysin (g ≫ f) I r hr (g ≫ s) (l+d) (Graded.pull g s (g ≫ s) rfl hg a ((l+d)+r))) = _
  rw [Graded.pull_apply g s (g ≫ s) rfl hg ((l+d)+r) (l+r) (by omega),
      Graded.pull_apply q ((I.comap f).subschemeι ≫ s) (q ≫ (I.comap f).subschemeι ≫ s) rfl hq (l+d) l rfl]
  have H := flat_gysinOn_models g f (g ≫ f) rfl I (I.comap f) (I.comap (g ≫ f)) rfl rfl r hr s (g ≫ s) rfl (testCenterMap g f I)
    (testCenter_ambient g f I) (testCenter_field g f I s) hg (testCenter_pure g f I hg)
    (modelIso f I g q b cart) (Iso.refl _) q hq
    ((model_snd f I g q b cart).trans (Category.comp_id _).symm)
    ((I.comap f).subschemeι ≫ s) (q ≫ (I.comap f).subschemeι ≫ s) (Category.id_comp _) (modelField f I s g q b cart) rfl l (a (l+r))
  exact H.trans (congrArg (chowFlatPull q ((I.comap f).subschemeι ≫ s) hq l) (DFunLike.congr_fun (properChowPush_id ((I.comap f).subschemeι ≫ s) l) _))

theorem modelFamily_cap (cart : IsPullback b q g (I.comap f).subschemeι) {M : P.Modules} {N : Q.Modules}
    (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) (hb : (Scheme.Modules.pullback b).obj M ≅ N) :
    Function.Semiconj (modelFamily f I r hr s g q b cart) (Graded.cap (g ≫ s) hM) (Graded.cap (q ≫ (I.comap f).subschemeι ≫ s) hN) := by
  intro a
  let e' : (Scheme.Modules.pullback (modelIso f I g q b cart).hom).obj N ≅ (Scheme.Modules.pullback (I.comap (g ≫ f)).subschemeι).obj M :=
    (Scheme.Modules.pullback (modelIso f I g q b cart).hom).mapIso hb.symm ≪≫ ((Scheme.Modules.pullbackComp (modelIso f I g q b cart).hom b).app M) ≪≫
      eqToIso (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj M)
        (model_fst f I g q b cart))
  change Graded.push (modelIso f I g q b cart).hom (q ≫ (I.comap f).subschemeι ≫ s) ((I.comap (g ≫ f)).subschemeι ≫ g ≫ s) (modelField f I s g q b cart) (gysinFamily (g ≫ f) I r hr (g ≫ s) (Graded.cap (g ≫ s) hM a)) = _
  rw [gysinFamily_cap (g ≫ f) I r hr (g ≫ s) hM a]
  rw [← Graded.cap_iso ((I.comap (g ≫ f)).subschemeι ≫ g ≫ s) e' (isRankOneSchemeModule_pullback (modelIso f I g q b cart).hom hN)
    (isRankOneSchemeModule_pullback (I.comap (g ≫ f)).subschemeι hM)]
  exact Graded.push_cap (modelIso f I g q b cart).hom (q ≫ (I.comap f).subschemeι ≫ s) ((I.comap (g ≫ f)).subschemeι ≫ g ≫ s) (modelField f I s g q b cart) hN _
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChernAction
