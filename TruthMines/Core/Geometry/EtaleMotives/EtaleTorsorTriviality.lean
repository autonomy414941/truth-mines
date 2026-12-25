module
public import TruthMines.Core.Geometry.EtaleMotives.EtaleTorsorRebase
public import TruthMines.Core.Geometry.EtaleMotives.LineBundleFrames

/-! # Triviality of a torsor whose descended module is trivial
An isomorphism from the canonical descent datum of the actual structure
sheaf provides a unit-coordinate trivialization on the cover. The
ordinary descent compatibility is the exact matching relation on the
torsor points. The genuine étale sheaf condition glues this point. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor
open TruthMines.Core.CategoryTheory.DescentComparison
noncomputable section
universe u
namespace TruthMines.Core.Geometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X A V W : Scheme.{u}} (m : A ⟶ X) [Etale m] (a : V ⟶ A) [Etale a]
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))
variable (p : T.carrier.obj.obj (op (src m a)))

def frameUnit (e : (Scheme.Modules.pullback a).obj (unit A) ≅ unit V) : Γ(V,⊤)ˣ :=
  basisTransitionUnit (LinearEquiv.refl Γ(V,⊤) Γ(V,⊤))
    (schemeModuleIsoEquiv ((schemeUnitPullback a).symm ≪≫ e) ⊤)

theorem frameUnit_val (e : (Scheme.Modules.pullback a).obj (unit A) ≅ unit V) :
    (frameUnit a e : Γ(V,⊤)) = e.hom.app ⊤ (pullTop a (unit A) (1 : Γ(A,⊤))) := by
  have h := basisTransitionUnit_spec (LinearEquiv.refl Γ(V,⊤) Γ(V,⊤))
    (schemeModuleIsoEquiv ((schemeUnitPullback a).symm ≪≫ e) ⊤)
  change (frameUnit a e : Γ(V,⊤)) =
    e.hom.app ⊤ ((schemeUnitPullback a).inv.app ⊤ (1 : Γ(V,⊤))) at h
  have hg : (schemeUnitPullback a).inv.app ⊤ (1 : Γ(V,⊤)) =
      pullTop a (unit A) (1 : Γ(A,⊤)) := by
    rw [← unitPull_generator a]
    change ((schemeUnitPullback a).hom ≫ (schemeUnitPullback a).inv).app ⊤ _ = _
    rw [Iso.hom_inv_id]
    rfl
  exact h.trans (congrArg _ hg)

theorem pullTop_unit_scalar (f : W ⟶ V) (r : Γ(V,⊤)) :
    pullTop f (unit V) r = f.appTop r • pullTop f (unit V) (1 : Γ(V,⊤)) := by
  calc
    _ = pullTop f (unit V) (r • (1 : Γ(V,⊤))) := by
      congr 1
      change r = r * 1
      exact (mul_one r).symm
    _ = _ := pullTop_smul f _ _ _

variable (e : (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a)).obj (unit A) ≅
  torsorDescentData m a T p)

abbrev localFrame := datumComponentIso a e

set_option maxHeartbeats 1000000 in
theorem frameUnit_matching (g h : W ⟶ V) (eq : g ≫ a = h ≫ a) :
    Units.map g.appTop.hom.toMonoidHom (frameUnit a (localFrame m a T p e)) *
      spanUnit m a T p g h eq =
      Units.map h.appTop.hom.toMonoidHom (frameUnit a (localFrame m a T p e)) := by
  let e₀ : (Scheme.Modules.pullback a).obj (unit A) ≅ unit V := localFrame m a T p e
  let r := frameUnit a e₀
  let q := g ≫ a
  let c1 : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback a).obj (unit A)) ⟶
      (Scheme.Modules.pullback q).obj (unit A) :=
    (schemeF.{u}.mapComp' a.op.toLoc g.op.toLoc q.op.toLoc rfl).inv.toNatTrans.app _
  let c2 : (Scheme.Modules.pullback q).obj (unit A) ⟶
      (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback a).obj (unit A)) :=
    (schemeF.{u}.mapComp' a.op.toLoc h.op.toLoc q.op.toLoc
      (congrArg (fun z => z.op.toLoc) eq.symm)).hom.toNatTrans.app _
  have H := e.hom.comm q (i₁ := PUnit.unit) (i₂ := PUnit.unit) g h rfl eq.symm
  change (Scheme.Modules.pullback g).map e₀.hom ≫ unitTransition g h (spanUnit m a T p g h eq) =
    c1 ≫ c2 ≫ (Scheme.Modules.pullback h).map e₀.hom at H
  let z := pullTop g ((Scheme.Modules.pullback a).obj (unit A))
    (pullTop a (unit A) (1 : Γ(A,⊤)))
  have H' := congrArg (fun k : (Scheme.Modules.pullback g).obj
      ((Scheme.Modules.pullback a).obj (unit A)) ⟶ (Scheme.Modules.pullback h).obj (unit V) =>
        k.app ⊤ z) H
  change (unitTransition g h (spanUnit m a T p g h eq)).app ⊤
    (((Scheme.Modules.pullback g).map e₀.hom).app ⊤ z) =
      ((Scheme.Modules.pullback h).map e₀.hom).app ⊤ (c2.app ⊤ (c1.app ⊤ z)) at H'
  have hc1 : c1.app ⊤ z = pullTop q (unit A) (1 : Γ(A,⊤)) :=
    nativeComp_inv_top g a q rfl (unit A) _
  have hc2 : c2.app ⊤ (pullTop q (unit A) (1 : Γ(A,⊤))) =
      pullTop h ((Scheme.Modules.pullback a).obj (unit A)) (pullTop a (unit A) (1 : Γ(A,⊤))) :=
    nativeComp_hom_top h a q eq.symm (unit A) _
  have hr : e₀.hom.app ⊤ (pullTop a (unit A) (1 : Γ(A,⊤))) = (r : Γ(V,⊤)) :=
    (frameUnit_val a e₀).symm
  unfold z at H'
  rw [hc1, hc2, pullTop_natural g e₀.hom, pullTop_natural h e₀.hom, hr, pullTop_unit_scalar g (r : Γ(V,⊤)), pullTop_unit_scalar h (r : Γ(V,⊤)),
    Scheme.Modules.Hom.app_smul, unitTransition_gen, ← mul_smul] at H'
  have J := congrArg (fun v => (schemeUnitPullback h).hom.app ⊤ v) H'
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, unitPull_generator] at J
  apply Units.ext
  change g.appTop (r : Γ(V,⊤)) * (spanUnit m a T p g h eq : Γ(W,⊤)) = h.appTop (r : Γ(V,⊤))
  change (g.appTop (r : Γ(V,⊤)) * (spanUnit m a T p g h eq : Γ(W,⊤))) * 1 =
    h.appTop (r : Γ(V,⊤)) * 1 at J
  simpa using J

def coverArrow : src m a ⟶ Scheme.Etale.mk m :=
  MorphismProperty.Over.homMk a rfl

include p e in
theorem torsorPoint_of_trivialDescent [Surjective a] :
    Nonempty (T.carrier.obj.obj (op (Scheme.Etale.mk m))) := by
  let f := coverArrow m a
  let r := frameUnit a (localFrame m a T p e)
  let y := T.act (op (src m a)) (Additive.ofMul r) p
  haveI : Surjective f.left := inferInstanceAs (Surjective a)
  have hc := ofArrows_singleton_mem_smallEtaleTopology f
  have hS : Presieve.IsSheafFor T.carrier.obj (Presieve.singleton f) := by
    rw [Presieve.isSheafFor_iff_generate, ← Presieve.ofArrows_pUnit.{0}, ← Sieve.ofArrows]
    exact (isSheaf_iff_isSheaf_of_type _ _).1 T.carrier.property _ hc
  obtain ⟨z,hz,_⟩ := (Presieve.isSheafFor_singleton (P := T.carrier.obj)).1 hS y (by
    intro Q g h eq
    have eq' : g.left ≫ a = h.left ≫ a :=
      (Scheme.Etale.forget X ⋙ Over.forget X).congr_map eq
    have H := frameUnit_matching m a T p e g.left h.left eq'
    change Units.map g.left.appTop.hom.toMonoidHom r * spanUnit m a T p g.left h.left eq' =
      Units.map h.left.appTop.hom.toMonoidHom r at H
    have J := spanUnit_eq_delta m a T p Q g h eq'
    let F : Γ(Q.left,⊤)ˣ ≃ (gmSheaf X).obj.obj (op Q) := Additive.ofMul
    have H' : F (Units.map g.left.appTop.hom.toMonoidHom r) +
      T.delta (op Q) (T.carrier.obj.map h.op p) (T.carrier.obj.map g.op p) =
      F (Units.map h.left.appTop.hom.toMonoidHom r) := by
      have J' : F (spanUnit m a T p g.left h.left eq') = _ := J
      rw [← J']
      exact congrArg F H
    change T.carrier.obj.map g.op (T.act _ _ p) = T.carrier.obj.map h.op (T.act _ _ p)
    rw [T.map_act,T.map_act]
    have hh := T.delta_spec (op Q) (T.carrier.obj.map h.op p) (T.carrier.obj.map g.op p)
    rw [← hh, ← T.act_add]
    exact congrArg (fun b => T.act (op Q) b (T.carrier.obj.map h.op p)) H')
  exact ⟨z⟩

end TruthMines.Core.Geometry.EtaleMotives.PicardDescent
