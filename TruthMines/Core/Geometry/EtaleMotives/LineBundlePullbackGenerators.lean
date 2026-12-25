/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ModuleSectionPullback
public import TruthMines.Core.Geometry.EtaleMotives.LineBundleFrames

/-! # A pulled local generator of an invertible module is a basis in every frame -/

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace TruthMines.Core.Geometry.EtaleMotives
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {T Y : Scheme.{u}} {M : Y.Modules} {U : Y.Opens}

def frameOnIntersection (e : OpenModuleFrame M U) (V : Y.Opens) (m : Γ(M,V)) : Γ(Y,V ⊓ U) :=
  (openFrameEquiv e inf_le_right).symm (M.presheaf.map (homOfLE (inf_le_left (a := V) (b := U))).op m)

theorem frameOnIntersection_res (e : OpenModuleFrame M U) {V W : Y.Opens} (h : W ≤ V) (m : Γ(M,V)) :
    Y.presheaf.map (homOfLE (inf_le_inf_right U h)).op (frameOnIntersection e V m) =
      frameOnIntersection e W (M.presheaf.map (homOfLE h).op m) := by
  unfold frameOnIntersection
  rw [openFrameEquiv_inv_restrict]
  congr 1
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp,← Functor.map_comp]
  rfl

theorem chartInput (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (V : Y.Opens) : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ (V ⊓ U) :=
  fun t ht ↦ ⟨ht,hg t⟩

def frameFunctionalValue (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (e : OpenModuleFrame M U)
    (V : Y.Opens) (m : Γ(M,V)) : Γ(T,g ⁻¹ᵁ V) :=
  g.appLE (V ⊓ U) (g ⁻¹ᵁ V) (chartInput g hg V) (frameOnIntersection e V m)

theorem frameFunctionalValue_add (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (e : OpenModuleFrame M U)
    (V : Y.Opens) (m n : Γ(M,V)) :
    frameFunctionalValue g hg e V (m+n) = frameFunctionalValue g hg e V m + frameFunctionalValue g hg e V n := by
  simp only [frameFunctionalValue,frameOnIntersection,map_add]

theorem frameFunctionalValue_smul (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (e : OpenModuleFrame M U)
    (V : Y.Opens) (r : Γ(Y,V)) (m : Γ(M,V)) :
    frameFunctionalValue g hg e V (r • m) = g.app V r * frameFunctionalValue g hg e V m := by
  unfold frameFunctionalValue frameOnIntersection
  rw [M.map_smul,map_smul,smul_eq_mul,map_mul]
  congr 1
  apply congrArg (fun k : Γ(Y,V) ⟶ Γ(T,g ⁻¹ᵁ V) ↦ k r)
    (show Y.presheaf.map (homOfLE (inf_le_left (a := V) (b := U))).op ≫ g.appLE _ _ _ = g.app V from
      (g.map_appLE _ _).trans g.appLE_eq_app)

theorem frameFunctionalValue_res (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (e : OpenModuleFrame M U)
    {W V : Y.Opens} (h : W ≤ V) (m : Γ(M,V)) :
    T.presheaf.map ((Opens.map g.base).map (homOfLE h)).op (frameFunctionalValue g hg e V m) =
      frameFunctionalValue g hg e W (M.presheaf.map (homOfLE h).op m) := by
  unfold frameFunctionalValue
  rw [← frameOnIntersection_res e h]
  exact congrArg (fun k : Γ(Y,V ⊓ U) ⟶ Γ(T,g ⁻¹ᵁ W) ↦ k (frameOnIntersection e V m))
    ((g.appLE_map _ _).trans (g.map_appLE _ _).symm)

def frameFunctional (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (e : OpenModuleFrame M U) :
    M ⟶ (Scheme.Modules.pushforward g).obj (SheafOfModules.unit T.ringCatSheaf) where
  val.app := by
    rintro ⟨V⟩
    let h : Γ(M,V) →+ Γ(T,g ⁻¹ᵁ V) :=
      { toFun := frameFunctionalValue g hg e V
        map_add' := frameFunctionalValue_add g hg e V
        map_zero' := by simp [frameFunctionalValue,frameOnIntersection] }
    refine ModuleCat.homMk (AddCommGrpCat.ofHom h) ?_
    intro r
    ext m
    exact (frameFunctionalValue_smul g hg e V r m).symm
  val.naturality := by
    rintro ⟨V⟩ ⟨W⟩ i
    ext m
    exact (frameFunctionalValue_res g hg e i.unop.le m).symm

theorem frameFunctional_on_generator (g : T ⟶ Y) (hg : ∀ t, g t ∈ U) (e : OpenModuleFrame M U) :
    frameFunctionalValue g hg e U (openFrameEquiv e le_rfl (1 : Γ(Y,U))) = 1 := by
  unfold frameFunctionalValue frameOnIntersection
  rw [openFrameEquiv_restrict,LinearEquiv.symm_apply_apply,map_one,map_one]

end
end TruthMines.Core.Geometry.EtaleMotives

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace TruthMines.Core.Geometry.EtaleMotives
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} {M : Y.Modules} {U : Y.Opens}

def dualFrameBeforeAdjunction (f : X ⟶ Y) (e : OpenModuleFrame M U) :
    M ⟶ (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).obj
      (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf)) :=
  frameFunctional ((f ⁻¹ᵁ U).ι ≫ f) (fun t ↦ t.2) e ≫
    (Scheme.Modules.pushforwardComp (f ⁻¹ᵁ U).ι f).inv.app _

def pullFrameRetraction (f : X ⟶ Y) (e : OpenModuleFrame M U) :
    (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).obj
      (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M _).symm (dualFrameBeforeAdjunction f e)

theorem dualFrameBeforeAdjunction_generator (f : X ⟶ Y) (e : OpenModuleFrame M U) :
    (dualFrameBeforeAdjunction f e).app U (openFrameEquiv e le_rfl (1 : Γ(Y,U))) =
      (1 : Γ((f ⁻¹ᵁ U).toScheme,(f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ U))) :=
  frameFunctional_on_generator ((f ⁻¹ᵁ U).ι ≫ f) (fun t ↦ t.2) e

theorem pullFrameRetraction_generator (f : X ⟶ Y) (e : OpenModuleFrame M U) :
    (pullFrameRetraction f e).app (f ⁻¹ᵁ U)
      (pullModuleSection f M U (openFrameEquiv e le_rfl (1 : Γ(Y,U)))) =
      (1 : Γ((f ⁻¹ᵁ U).toScheme,(f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ U))) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  have hh : A.unit.app M ≫ (Scheme.Modules.pushforward f).map (pullFrameRetraction f e) = dualFrameBeforeAdjunction f e := by
    exact (A.homEquiv_unit M _ (pullFrameRetraction f e)).symm.trans ((A.homEquiv _ _).apply_symm_apply _)
  exact (congrArg (fun k : M ⟶ _ ↦ k.app U (openFrameEquiv e le_rfl 1)) hh).trans (dualFrameBeforeAdjunction_generator f e)

theorem pullFrameRetraction_generator_res (f : X ⟶ Y) (e : OpenModuleFrame M U)
    {W : X.Opens} (hW : W ≤ f ⁻¹ᵁ U) :
    (pullFrameRetraction f e).app W (((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hW).op
      (pullModuleSection f M U (openFrameEquiv e le_rfl (1 : Γ(Y,U))))) =
      (1 : Γ((f ⁻¹ᵁ U).toScheme,(f ⁻¹ᵁ U).ι ⁻¹ᵁ W)) := by
  let b := pullFrameRetraction f e
  let s := pullModuleSection f M U (openFrameEquiv e le_rfl (1 : Γ(Y,U)))
  have hr := b.mapPresheaf.naturality (homOfLE hW).op
  have hh := congrArg (fun q : Γ((Scheme.Modules.pullback f).obj M,f ⁻¹ᵁ U) ⟶ _ ↦ q s) hr
  change b.app W _ = (f ⁻¹ᵁ U).toScheme.presheaf.map _ (b.app (f ⁻¹ᵁ U) s) at hh
  rw [show b.app (f ⁻¹ᵁ U) s = (1 : Γ((f ⁻¹ᵁ U).toScheme,(f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ U))) from
    pullFrameRetraction_generator f e,map_one] at hh
  exact hh

end
end TruthMines.Core.Geometry.EtaleMotives

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace TruthMines.Core.Geometry.EtaleMotives
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} {M : Y.Modules} {U : Y.Opens} {V : X.Opens}

def restrictedPullGenerator (f : X ⟶ Y) (e : OpenModuleFrame M U) (W : X.Opens) (hw : W ≤ f ⁻¹ᵁ U) :
    Γ((Scheme.Modules.pullback f).obj M,W) :=
  ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hw).op
    (pullModuleSection f M U (openFrameEquiv e le_rfl (1 : Γ(Y,U))))

def pullFrameCoordinate (f : X ⟶ Y) (e : OpenModuleFrame M U)
    (b : OpenModuleFrame ((Scheme.Modules.pullback f).obj M) V) (W : X.Opens)
    (hw : W ≤ f ⁻¹ᵁ U) (hv : W ≤ V) : Γ(X,W) :=
  (openFrameEquiv b hv).symm (restrictedPullGenerator f e W hw)

theorem pullFrameCoordinate_isUnit (f : X ⟶ Y) (e : OpenModuleFrame M U)
    (b : OpenModuleFrame ((Scheme.Modules.pullback f).obj M) V) (W : X.Opens)
    (hw : W ≤ f ⁻¹ᵁ U) (hv : W ≤ V) : IsUnit (pullFrameCoordinate f e b W hw hv) := by
  let j := (f ⁻¹ᵁ U).ι
  let R := pullFrameRetraction f e
  let c := pullFrameCoordinate f e b W hw hv
  let v := openFrameEquiv b hv (1 : Γ(X,W))
  let v' : Γ((f ⁻¹ᵁ U).toScheme,j ⁻¹ᵁ W) := R.app W v
  have hm : (c • v : Γ((Scheme.Modules.pullback f).obj M,W)) = restrictedPullGenerator f e W hw := by
    dsimp [v]
    rw [← map_smul,smul_eq_mul,mul_one]
    exact (openFrameEquiv b hv).apply_symm_apply _
  have ht : (j.app W c) * v' = 1 := by
    calc
      (j.app W c) * v' = R.app W (c • v) := (R.app_smul c v).symm
      _ = R.app W (restrictedPullGenerator f e W hw) := congrArg (fun m ↦ R.app W m) hm
      _ = _ := pullFrameRetraction_generator_res f e hw
  have hunit : IsUnit (j.app W c) := isUnit_iff_exists_inv.mpr ⟨v',ht⟩
  let hJ : IsIso (j.app W) := j.isIso_app W (by simpa [j] using hw)
  let q := (asIso (j.app W)).commRingCatIsoToRingEquiv
  have h' := hunit.map q.symm.toMonoidHom
  change IsUnit (q.symm (q c)) at h'
  simpa only [q.symm_apply_apply] using h'

def pulledFrameUnit (f : X ⟶ Y) (e : OpenModuleFrame M U)
    (b : OpenModuleFrame ((Scheme.Modules.pullback f).obj M) V) (W : X.Opens)
    (hw : W ≤ f ⁻¹ᵁ U) (hv : W ≤ V) : Γ(X,W)ˣ := (pullFrameCoordinate_isUnit f e b W hw hv).unit

theorem pulledFrameUnit_val (f : X ⟶ Y) (e : OpenModuleFrame M U)
    (b : OpenModuleFrame ((Scheme.Modules.pullback f).obj M) V) (W : X.Opens)
    (hw : W ≤ f ⁻¹ᵁ U) (hv : W ≤ V) : (pulledFrameUnit f e b W hw hv : Γ(X,W)) =
      pullFrameCoordinate f e b W hw hv := (pullFrameCoordinate_isUnit f e b W hw hv).unit_spec

end
end TruthMines.Core.Geometry.EtaleMotives
