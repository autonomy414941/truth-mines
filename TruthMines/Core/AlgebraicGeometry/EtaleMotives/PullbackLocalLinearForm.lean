/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ModuleSectionPullback

/-! # Pullback of a local linear functional

Evaluate a true linear form on a Zariski open against a section of the
pullback sheaf. The construction commutes with the native semilinear
section map, without flatness or dominance. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace LocalLinearForm
universe u
variable {T X Y : Scheme.{u}} {M : Y.Modules} {U : Y.Opens}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Form (M : Y.Modules) (U : Y.Opens) :=
  M.over U ⟶ SheafOfModules.unit (Y.ringCatSheaf.over U)

def coord (b : Form M U) {S : Y.Opens} (h : S ≤ U) : Γ(M,S) →ₗ[Γ(Y,S)] Γ(Y,S) :=
  (b.val.app (op (Over.mk (homOfLE h)))).hom

theorem coord_restrict (b : Form M U) {S W : Y.Opens} (h : W ≤ S) (hs : S ≤ U) (m : Γ(M,S)) :
    Y.presheaf.map (homOfLE h).op (coord b hs m) =
      coord b (h.trans hs) (M.presheaf.map (homOfLE h).op m) := by
  let t : Over.mk (homOfLE (h.trans hs)) ⟶ Over.mk (homOfLE hs) := Over.homMk (homOfLE h) (by subsingleton)
  exact (PresheafOfModules.naturality_apply b.val t.op m).symm

def intersection (b : Form M U) (S : Y.Opens) (m : Γ(M,S)) : Γ(Y,S ⊓ U) :=
  coord b inf_le_right (M.presheaf.map (homOfLE (inf_le_left (a:=S) (b:=U))).op m)

theorem intersection_res (b : Form M U) {S W : Y.Opens} (h : W ≤ S) (m : Γ(M,S)) :
    Y.presheaf.map (homOfLE (inf_le_inf_right U h)).op (intersection b S m) =
      intersection b W (M.presheaf.map (homOfLE h).op m) := by
  unfold intersection
  rw [coord_restrict]
  congr 1
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp,← Functor.map_comp]
  rfl

theorem input (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (S : Y.Opens) : g ⁻¹ᵁ S ≤ g ⁻¹ᵁ (S ⊓ U) :=
  fun t ht ↦ ⟨ht,hg t⟩

def value (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (b : Form M U)
    (S : Y.Opens) (m : Γ(M,S)) : Γ(T,g ⁻¹ᵁ S) :=
  g.appLE (S ⊓ U) (g ⁻¹ᵁ S) (input g hg S) (intersection b S m)

theorem value_smul (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (b : Form M U)
    (S : Y.Opens) (r : Γ(Y,S)) (m : Γ(M,S)) :
    value g hg b S (r • m) = g.app S r * value g hg b S m := by
  unfold value intersection
  rw [M.map_smul,map_smul,smul_eq_mul,map_mul]
  congr 1
  exact congrArg (fun z : Γ(Y,S) ⟶ Γ(T,g ⁻¹ᵁ S) ↦ z r)
    (show Y.presheaf.map (homOfLE (inf_le_left (a:=S) (b:=U))).op ≫ g.appLE _ _ _ = g.app S from
      (g.map_appLE _ _).trans g.appLE_eq_app)

theorem value_res (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (b : Form M U)
    {W S : Y.Opens} (h : W ≤ S) (m : Γ(M,S)) :
    T.presheaf.map ((Opens.map g.base).map (homOfLE h)).op (value g hg b S m) =
      value g hg b W (M.presheaf.map (homOfLE h).op m) := by
  unfold value
  rw [← intersection_res b h]
  exact congrArg (fun z : Γ(Y,S ⊓ U) ⟶ Γ(T,g ⁻¹ᵁ W) ↦ z (intersection b S m))
    ((g.appLE_map _ _).trans (g.map_appLE _ _).symm)

def beforePullback (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (b : Form M U) :
    M ⟶ (Scheme.Modules.pushforward g).obj (SheafOfModules.unit T.ringCatSheaf) where
  val.app := by
    rintro ⟨S⟩
    let q : Γ(M,S) →+ Γ(T,g ⁻¹ᵁ S) :=
      { toFun := value g hg b S
        map_zero' := by simp [value,intersection]
        map_add' := by intro m n; simp [value,intersection] }
    refine ModuleCat.homMk (AddCommGrpCat.ofHom q) ?_
    intro r; ext m; exact (value_smul g hg b S r m).symm
  val.naturality := by
    rintro ⟨V⟩ ⟨W⟩ i
    ext m; exact (value_res g hg b i.unop.le m).symm

/-- The local linear form as a functional on the actual pulled-back sheaf. -/
def pulled (f : X ⟶ Y) (b : Form M U) :
    (Scheme.Modules.pullback f).obj M ⟶
      (Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).obj (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M _).symm
    (beforePullback ((f ⁻¹ᵁ U).ι ≫ f) (fun t ↦ t.2) b ≫
      (Scheme.Modules.pushforwardComp (f ⁻¹ᵁ U).ι f).inv.app _)

theorem value_on (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (b : Form M U) {S : Y.Opens} (hs : S ≤ U) (m : Γ(M,S)) :
    value g hg b S m = g.app S (coord b hs m) := by
  unfold value intersection
  rw [← coord_restrict b (inf_le_left (a:=S) (b:=U)) hs]
  exact congrArg (fun z : Γ(Y,S) ⟶ Γ(T,g ⁻¹ᵁ S) ↦ z (coord b hs m))
    ((g.map_appLE _ _).trans g.appLE_eq_app)

theorem pulled_app (f : X ⟶ Y) (b : Form M U) {S : Y.Opens} (hs : S ≤ U) (m : Γ(M,S)) :
    (pulled f b).app (f ⁻¹ᵁ S) (pullModuleSection f M S m) =
      ((f ⁻¹ᵁ U).ι ≫ f).app S (coord b hs m) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  let H := beforePullback ((f ⁻¹ᵁ U).ι ≫ f) (fun t ↦ t.2) b ≫
      (Scheme.Modules.pushforwardComp (f ⁻¹ᵁ U).ι f).inv.app _
  have eq : A.unit.app M ≫ (Scheme.Modules.pushforward f).map (pulled f b) = H :=
    (A.homEquiv_unit M _ (pulled f b)).symm.trans ((A.homEquiv _ _).apply_symm_apply _)
  exact (congrArg (fun z : M ⟶ _ ↦ z.app S m) eq).trans
    (value_on ((f ⁻¹ᵁ U).ι ≫ f) (fun t ↦ t.2) b hs m)

end LocalLinearForm
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
