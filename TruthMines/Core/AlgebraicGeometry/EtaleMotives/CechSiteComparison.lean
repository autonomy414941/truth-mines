module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
# Čech augmentation comparison across sites and coefficient universes

A map of actual choice presheaves along a functor gives compatible maps
of their free-abelian augmentation and kernel, after the required
coefficient universe lift. The actual cocycle kernel maps commute with
these maps.
-/

@[expose] public section
open CategoryTheory Limits Opposite
noncomputable section
universe u v w a
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt

variable {C : Type v} {D : Type w} [Category.{u} C] [Category.{u} D]
variable (j : C ⥤ D) (P : Cᵒᵖ ⥤ Type a) (Q : Dᵒᵖ ⥤ Type (a+1))
variable (r : ∀ U : Cᵒᵖ, P.obj U → Q.obj (j.op.obj U))
variable (rn : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (p : P.obj U),
    r V (P.map f p) = Q.map (j.op.map f) (r U p))

abbrev liftF : Ab.{a} ⥤ Ab.{a+1} := AddCommGrpCat.uliftFunctor.{a+1}
abbrev restrictF := (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ Ab.{a+1}).obj j.op
abbrev liftPF := (Functor.whiskeringRight Cᵒᵖ Ab.{a} Ab.{a+1}).obj liftF

def crossFree : liftPF.obj (freePresheaf P) ⟶ (restrictF j).obj (freePresheaf Q) where
  app U := AddCommGrpCat.ofHom ((FreeAbelianGroup.map (r U)).comp AddEquiv.ulift.toAddMonoidHom)
  naturality U V f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change FreeAbelianGroup.map (r V) (FreeAbelianGroup.map (P.map f) x.down) =
      FreeAbelianGroup.map (Q.map (j.op.map f)) (FreeAbelianGroup.map (r U) x.down)
    generalize x.down = z
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp only [map_zero]
    | of p => simp only [FreeAbelianGroup.map_of]; exact congrArg FreeAbelianGroup.of (rn f p)
    | neg p ih => simp only [_root_.map_neg,ih]
    | add p q hp hq => simp only [_root_.map_add,hp,hq]

abbrev constLowerUp : Ab.{a+1} := liftF.obj (AddCommGrpCat.of (ULift.{a} ℤ))
abbrev constUpper : Ab.{a+1} := AddCommGrpCat.of (ULift.{a+1} ℤ)

/-- The canonical identification of the two lifted integral generators. -/
def crossInt : (liftPF.obj (intPresheaf P)) ≅ (restrictF j).obj (intPresheaf Q) :=
  let e : constLowerUp.{a} ≅ constUpper.{a} :=
    (AddEquiv.ulift.trans (AddEquiv.ulift.trans AddEquiv.ulift.symm)).toAddCommGrpIso
  NatIso.ofComponents (fun _ => e) (by
    intro U V f
    change 𝟙 _ ≫ e.hom = e.hom ≫ 𝟙 _
    simp)

theorem crossFree_aug :
    crossFree j P Q r rn ≫ (restrictF j).map (augmentationPresheaf Q) =
      liftPF.map (augmentationPresheaf P) ≫ (crossInt j P Q).hom := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change augmentationUp (Q.obj (j.op.obj U)) (FreeAbelianGroup.map (r U) x.down) =
    ULift.up (augmentationUp (P.obj U) x.down).down
  rw [augmentationUp_eq,augmentationUp_eq,augmentation_map]

def crossKernel : liftPF.obj (augmentationKernel P) ⟶ (restrictF j).obj (augmentationKernel Q) :=
  kernel.lift ((restrictF j).map (augmentationPresheaf Q))
    (liftPF.map (kernel.ι (augmentationPresheaf P)) ≫ crossFree j P Q r rn) (by
      rw [Category.assoc,crossFree_aug,← Category.assoc,← Functor.map_comp,kernel.condition,Functor.map_zero,zero_comp]) ≫
    (PreservesKernel.iso (restrictF j) (augmentationPresheaf Q)).inv

theorem crossKernel_ι :
    crossKernel j P Q r rn ≫ (restrictF j).map (kernel.ι (augmentationPresheaf Q)) =
      liftPF.map (kernel.ι (augmentationPresheaf P)) ≫ crossFree j P Q r rn := by
  rw [crossKernel,Category.assoc,PreservesKernel.iso_inv_ι,kernel.lift_ι]

theorem crossKernel_val (U : Cᵒᵖ) (x : (augmentationKernel P).obj U) :
    kernelValue Q (j.op.obj U) ((crossKernel j P Q r rn).app U (ULift.up x)) =
      FreeAbelianGroup.map (r U) (kernelValue P U x) := by
  exact congrArg (fun k => k.app U (ULift.up x)) (crossKernel_ι j P Q r rn)

variable {P Q} {A : Cᵒᵖ ⥤ Ab.{a}} {B : Dᵒᵖ ⥤ Ab.{a+1}}
variable (d : liftPF.obj A ⟶ (restrictF j).obj B)
variable (c : Cocycle P A) (c' : Cocycle Q B)
variable (h : ∀ U p q, d.app U (ULift.up (c.val U p q)) =
    c'.val (j.op.obj U) (r U p) (r U q))

include h in
theorem crossKernel_cocycle :
    crossKernel j P Q r rn ≫ (restrictF j).map (cocycleKernelMap c') =
      liftPF.map (cocycleKernelMap c) ≫ d := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change cocycleEvaluation c' (j.op.obj U) ((crossKernel j P Q r rn).app U x) =
    d.app U (ULift.up (cocycleEvaluation c U x.down))
  classical
  by_cases he : Nonempty (P.obj U)
  · let p := Classical.choice he
    rw [cocycleEvaluation_base c' (j.op.obj U) (r U p),cocycleEvaluation_base c U p]
    have hx : x = ULift.up x.down := rfl
    conv_lhs => rw [hx,crossKernel_val j P Q r rn U x.down]
    rw [← FreeAbelianGroup.lift_comp]
    have heq : (c'.val (j.op.obj U) (r U p)) ∘ (r U) =
        fun q => d.app U (ULift.up (c.val U p q)) := funext (fun q => (h U p q).symm)
    rw [heq]
    let d₀ : A.obj U →+ B.obj (j.op.obj U) := (d.app U).hom.comp AddEquiv.ulift.symm.toAddMonoidHom
    exact FreeAbelianGroup.lift_comp_apply (kernelValue P U x.down) (c.val U p) d₀
  · rw [cocycleEvaluation_empty c U he]
    change _ = d.app U 0
    rw [map_zero]
    have hz : kernelValue P U x.down = 0 := by
      letI : IsEmpty (P.obj U) := not_nonempty_iff.mp he
      exact Subsingleton.elim _ _
    by_cases hq : Nonempty (Q.obj (j.op.obj U))
    · rw [cocycleEvaluation_base c' _ (Classical.choice hq)]
      have hx : x = ULift.up x.down := rfl
      rw [hx,crossKernel_val j P Q r rn U x.down,hz,map_zero,map_zero]
    · exact cocycleEvaluation_empty c' _ hq _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt.SheafTranspose
open CategoryTheory.Functor

variable {C A B D : Type*} [Category* C] [Category* A] [Category* B] [Category* D]
variable (J : GrothendieckTopology C) (L : A ⥤ B)
  [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose L] [J.PreservesSheafification L]
variable {P : Cᵒᵖ ⥤ A} {Q : Sheaf J A}

abbrev a₁ := sheafificationAdjunction J A
abbrev a₂ := sheafificationAdjunction J B
abbrev liftShify := sheafComposeNatIso J L (a₁ J) (a₂ J)

theorem liftShifyNatIso_transpose (k : (presheafToSheaf J A).obj P ⟶ Q) :
    (liftShify J L).hom.app P ≫ (sheafCompose J L).map k =
      ((a₂ J).homEquiv (P ⋙ L) ((sheafCompose J L).obj Q)).symm
        (whiskerRight (((a₁ J).homEquiv P Q) k) L) := by
  change ((a₂ J).homEquiv (P ⋙ L) ((sheafCompose J L).obj ((presheafToSheaf J A).obj P))).symm
      (whiskerRight ((a₁ J).unit.app P) L) ≫ (sheafCompose J L).map k = _
  rw [← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  change whiskerRight ((a₁ J).unit.app P) L ≫ whiskerRight k.hom L = _
  rw [← whiskerRight_comp]
  exact congrArg (fun f => whiskerRight f L) ((a₁ J).homEquiv_unit P Q k).symm

variable {L₂ : Sheaf J B ⥤ D} {R₂ : D ⥤ Sheaf J B} (adj : L₂ ⊣ R₂)
variable {G : D}

theorem comparisonSheafLift_coeff (b : P ⟶ Q.obj) (d : (sheafCompose J L).obj Q ⟶ R₂.obj G) :
    (adj.homEquiv ((sheafCompose J L).obj ((presheafToSheaf J A).obj P)) G).symm
      ((liftShify J L).inv.app P ≫
       ((a₂ J).homEquiv (P ⋙ L) (R₂.obj G)).symm (whiskerRight b L ≫ d.hom)) =
    L₂.map ((sheafCompose J L).map (((a₁ J).homEquiv P Q).symm b)) ≫
      (adj.homEquiv ((sheafCompose J L).obj Q) G).symm d := by
  let k := ((a₁ J).homEquiv P Q).symm b
  have h := liftShifyNatIso_transpose J L k
  rw [Equiv.apply_symm_apply] at h
  have H : ((a₂ J).homEquiv (P ⋙ L) (R₂.obj G)).symm (whiskerRight b L ≫ d.hom) =
      ((a₂ J).homEquiv (P ⋙ L) ((sheafCompose J L).obj Q)).symm (whiskerRight b L) ≫ d :=
    (a₂ J).homEquiv_naturality_right_symm (whiskerRight b L) d
  rw [H,← h,Category.assoc,Iso.inv_hom_id_app_assoc]
  exact adj.homEquiv_naturality_left_symm ((sheafCompose J L).map k) d

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt.SheafTranspose
