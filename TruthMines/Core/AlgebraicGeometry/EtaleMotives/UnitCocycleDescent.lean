module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SchemeUnitDescent
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineRankOneDescent

/-! # Multiplicative descent data
A normalized unit cocycle on genuine scheme test spans determines a native
rank-one descent datum. Coordinate trivialization, base change and faithful
flat affine effectivity apply independently of the topology of the cover. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

section Common
variable {A V A' V' W : Scheme.{u}} (a : V ⟶ A)

abbrev tripleScheme := pullback (pullback.fst a a ≫ a) a
abbrev tripleFst : tripleScheme a ⟶ V := pullback.fst (pullback.fst a a ≫ a) a ≫ pullback.fst a a
abbrev tripleMid : tripleScheme a ⟶ V := pullback.fst (pullback.fst a a ≫ a) a ≫ pullback.snd a a
abbrev tripleLst : tripleScheme a ⟶ V := pullback.snd (pullback.fst a a ≫ a) a

theorem tripleFst_mid : tripleFst a ≫ a = tripleMid a ≫ a := by
  simp only [tripleFst,tripleMid, Category.assoc, pullback.condition]
theorem tripleFst_lst : tripleFst a ≫ a = tripleLst a ≫ a := by
  change (pullback.fst (pullback.fst a a ≫ a) a ≫ pullback.fst a a) ≫ a =
    pullback.snd (pullback.fst a a ≫ a) a ≫ a
  rw [Category.assoc]
  exact pullback.condition
theorem tripleMid_lst : tripleMid a ≫ a = tripleLst a ≫ a :=
  (tripleFst_mid a).symm.trans (tripleFst_lst a)

def datumComponentIso {D E : schemeF.{u}.DescentData (fun (_ : PUnit.{1}) => a)}
    (e : D ≅ E) : D.obj PUnit.unit ≅ E.obj PUnit.unit where
  hom := e.hom.hom PUnit.unit
  inv := e.inv.hom PUnit.unit
  hom_inv_id := congrArg (fun k : D ⟶ D => k.hom PUnit.unit) e.hom_inv_id
  inv_hom_id := congrArg (fun k : E ⟶ E => k.hom PUnit.unit) e.inv_hom_id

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

theorem rebasedUnitTransition (j : V' ⟶ V) (g h : W ⟶ V') (r : Γ(W,⊤)) :
    (Scheme.Modules.pullback g).map (schemeUnitPullback j).hom ≫ unitTransition g h r =
      (Scheme.Modules.pullbackComp g j).hom.app (unit V) ≫
        unitTransition (g ≫ j) (h ≫ j) r ≫
          (Scheme.Modules.pullbackComp h j).inv.app (unit V) ≫
            (Scheme.Modules.pullback h).map (schemeUnitPullback j).hom := by
  let c := ((Scheme.Modules.pullbackComp g j).app (unit V)).symm
  apply (Iso.cancel_iso_hom_left c _ _).1
  apply pullUnitHom_ext (g ≫ j)
  let x : Γ(unit V,⊤) := (1 : Γ(V,⊤))
  let y : Γ(unit V',⊤) := (1 : Γ(V',⊤))
  change (unitTransition g h r).app ⊤ (((Scheme.Modules.pullback g).map
    (schemeUnitPullback j).hom).app ⊤ (c.hom.app ⊤ (pullTop (g ≫ j) (unit V) x))) =
    ((Scheme.Modules.pullback h).map (schemeUnitPullback j).hom).app ⊤
      (((Scheme.Modules.pullbackComp h j).inv.app (unit V)).app ⊤
        ((unitTransition (g ≫ j) (h ≫ j) r).app ⊤
          (c.inv.app ⊤ (c.hom.app ⊤ (pullTop (g ≫ j) (unit V) x)))))
  have hc : c.inv.app ⊤ (c.hom.app ⊤ (pullTop (g ≫ j) (unit V) x)) =
      pullTop (g ≫ j) (unit V) x := by
    change (c.hom ≫ c.inv).app ⊤ _ = _
    rw [c.hom_inv_id]
    rfl
  have hg : c.hom.app ⊤ (pullTop (g ≫ j) (unit V) x) =
      pullTop g ((Scheme.Modules.pullback j).obj (unit V)) (pullTop j (unit V) x) :=
    pullTop_comp_inv g j (unit V) x
  rw [hc, hg, pullTop_natural, unitPull_generator, unitTransition_gen, unitTransition_gen]
  rw [Scheme.Modules.Hom.app_smul, pullTop_comp_inv, Scheme.Modules.Hom.app_smul,
      pullTop_natural, unitPull_generator]

variable (i : A' ⟶ A) (a' : V' ⟶ A') (j : V' ⟶ V) (w : j ≫ a = a' ≫ i)

abbrev datumRebase :=
  DescentData.pullFunctor schemeF.{u} (f := fun (_ : PUnit.{1}) => a)
    (f' := fun (_ : PUnit.{1}) => a') (α := id) (p := i)
      (p' := fun _ => j) (fun _ => w)

end Common

/-- A normalized multiplicative descent cocycle on a scheme cover,
written on all actual test spans. -/
structure UnitCocycle {A V : Scheme.{u}} (a : V ⟶ A) where
  val : ∀ {W : Scheme.{u}} (g h : W ⟶ V), g ≫ a = h ≫ a → Γ(W,⊤)ˣ
  natural : ∀ {W W' : Scheme.{u}} (g h : W ⟶ V) (e : g ≫ a = h ≫ a) (b : W' ⟶ W),
    Units.map b.appTop.hom.toMonoidHom (val g h e) = val (b ≫ g) (b ≫ h) (by simp [e])
  self : ∀ {W : Scheme.{u}} (g : W ⟶ V), val g g rfl = 1
  comp : ∀ {W : Scheme.{u}} (g h k : W ⟶ V) (e : g ≫ a = h ≫ a) (e' : h ≫ a = k ≫ a),
    val g h e * val h k e' = val g k (e.trans e')

namespace UnitCocycle
variable {A V : Scheme.{u}} {a : V ⟶ A} (C : UnitCocycle a)

abbrev transition {W : Scheme.{u}} (g h : W ⟶ V) (e : g ≫ a = h ≫ a) :
    (Scheme.Modules.pullback g).obj (unit V) ⟶ (Scheme.Modules.pullback h).obj (unit V) :=
  unitTransition g h (C.val g h e)

theorem transition_natural {W W' : Scheme.{u}} (g h : W ⟶ V) (eq : g ≫ a = h ≫ a)
    (b : W' ⟶ W) (g' h' : W' ⟶ V) (hg : b ≫ g = g') (hh : b ≫ h = h')
    (eq' : g' ≫ a = h' ≫ a) :
    pullHom (F := schemeF.{u}) (M₁ := unit V) (M₂ := unit V) (f₁ := g) (f₂ := h)
      (C.transition g h eq) b g' h' hg hh = C.transition g' h' eq' := by
  let r := C.val g h eq
  let s := C.val g' h' eq'
  have H := pullHom_unitTransition g h (r : Γ(W,⊤)) b g' h' hg hh
  have H' : Units.map b.appTop.hom.toMonoidHom r = s := by
    subst g'; subst h'
    exact C.natural g h eq b
  have hv : b.appTop (r : Γ(W,⊤)) = (s : Γ(W',⊤)) :=
    congrArg (fun z : Γ(W',⊤)ˣ => z.val) H'
  exact H.trans (congrArg (fun z : Γ(W',⊤) => unitTransition g' h' z) hv)

theorem transition_self {W : Scheme.{u}} (g : W ⟶ V) :
    C.transition g g rfl = 𝟙 _ := by
  exact (congrArg (fun z : Γ(W,⊤)ˣ => unitTransition g g z) (C.self g)).trans
    (unitTransition_self g)

theorem transition_comp {W : Scheme.{u}} (g h k : W ⟶ V)
    (eq : g ≫ a = h ≫ a) (eq' : h ≫ a = k ≫ a) :
    C.transition g h eq ≫ C.transition h k eq' = C.transition g k (eq.trans eq') := by
  let r := C.val g h eq
  let s := C.val h k eq'
  let t := C.val g k (eq.trans eq')
  have hv : (r : Γ(W,⊤)) * (s : Γ(W,⊤)) = (t : Γ(W,⊤)) :=
    congrArg (fun z : Γ(W,⊤)ˣ => z.val) (C.comp g h k eq eq')
  exact (unitTransition_comp g h k (r : Γ(W,⊤)) (s : Γ(W,⊤))).trans
    (congrArg (fun z : Γ(W,⊤) => unitTransition g k z) hv)

/-- The actual rank-one descent datum associated to the unit cocycle. -/
def datum : schemeF.{u}.DescentData (fun (_ : PUnit.{1}) => a) where
  obj _ := unit V
  hom _ _ _ _ g h eg eh := C.transition g h (eg.trans eh.symm)
  pullHom_hom _ _ b _ _ _ _ _ g h eg eh g' h' hg hh :=
    C.transition_natural g h (eg.trans eh.symm) b g' h' hg hh _
  hom_self _ _ _ g _ := C.transition_self g
  hom_comp _ _ _ _ _ g h k eg eh ek := C.transition_comp g h k (eg.trans eh.symm) (eh.trans ek.symm)

variable (e : (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a)).obj (unit A) ≅ C.datum)

theorem frame_matching {W : Scheme.{u}} (g h : W ⟶ V) (eq : g ≫ a = h ≫ a) :
    Units.map g.appTop.hom.toMonoidHom (frameUnit a (datumComponentIso a e)) * C.val g h eq =
      Units.map h.appTop.hom.toMonoidHom (frameUnit a (datumComponentIso a e)) := by
  let e₀ : (Scheme.Modules.pullback a).obj (unit A) ≅ unit V := datumComponentIso a e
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
  change (Scheme.Modules.pullback g).map e₀.hom ≫ unitTransition g h (C.val g h eq) =
    c1 ≫ c2 ≫ (Scheme.Modules.pullback h).map e₀.hom at H
  let z := pullTop g ((Scheme.Modules.pullback a).obj (unit A))
    (pullTop a (unit A) (1 : Γ(A,⊤)))
  have H' := congrArg (fun k : (Scheme.Modules.pullback g).obj
      ((Scheme.Modules.pullback a).obj (unit A)) ⟶ (Scheme.Modules.pullback h).obj (unit V) =>
        k.app ⊤ z) H
  change (unitTransition g h (C.val g h eq)).app ⊤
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
  rw [hc1,hc2,pullTop_natural g e₀.hom,pullTop_natural h e₀.hom,hr,
    pullTop_unit_scalar g (r : Γ(V,⊤)),pullTop_unit_scalar h (r : Γ(V,⊤)),
    Scheme.Modules.Hom.app_smul,unitTransition_gen,← mul_smul] at H'
  have J := congrArg (fun v => (schemeUnitPullback h).hom.app ⊤ v) H'
  rw [Scheme.Modules.Hom.app_smul,Scheme.Modules.Hom.app_smul,unitPull_generator] at J
  apply Units.ext
  change g.appTop (r : Γ(V,⊤)) * (C.val g h eq : Γ(W,⊤)) = h.appTop (r : Γ(V,⊤))
  change (g.appTop (r : Γ(V,⊤)) * (C.val g h eq : Γ(W,⊤))) * 1 = h.appTop (r : Γ(V,⊤)) * 1 at J
  simpa using J

section Rebase
variable {A' V' : Scheme.{u}} (i : A' ⟶ A) (a' : V' ⟶ A') (j : V' ⟶ V)
variable (w : j ≫ a = a' ≫ i)

include w in
theorem rebasedEq {W : Scheme.{u}} (g h : W ⟶ V') (e : g ≫ a' = h ≫ a') :
    (g ≫ j) ≫ a = (h ≫ j) ≫ a := by
  simpa only [Category.assoc,w] using congrArg (fun t : W ⟶ A' => t ≫ i) e

def rebase : UnitCocycle a' where
  val g h e := C.val (g ≫ j) (h ≫ j) (rebasedEq i a' j w g h e)
  natural g h e b := by
    simpa only [Category.assoc] using C.natural (g ≫ j) (h ≫ j) (rebasedEq i a' j w g h e) b
  self g := C.self _
  comp g h k e e' := C.comp _ _ _ _ _

def datumRebaseIso : (datumRebase a i a' j w).obj C.datum ≅ (C.rebase i a' j w).datum :=
  DescentData.isoMk (fun _ => schemeUnitPullback j) (by
    intro W q i₁ i₂ g h eg eh
    cases i₁; cases i₂
    let r : Γ(W,⊤)ˣ := C.val (g ≫ j) (h ≫ j) (rebasedEq i a' j w g h (eg.trans eh.symm))
    change (Scheme.Modules.pullback g).map (schemeUnitPullback j).hom ≫ unitTransition g h r =
      (Scheme.Modules.pullbackComp g j).hom.app (unit V) ≫
        unitTransition (g ≫ j) (h ≫ j) r ≫
          (Scheme.Modules.pullbackComp h j).inv.app (unit V) ≫
            (Scheme.Modules.pullback h).map (schemeUnitPullback j).hom
    exact rebasedUnitTransition j g h r)

def datumRebaseComparison (M : A.Modules)
    (e : (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a)).obj M ≅ C.datum) :
    (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a')).obj
        ((Scheme.Modules.pullback i).obj M) ≅ (C.rebase i a' j w).datum :=
  ((DescentData.toDescentDataCompPullFunctorIso schemeF.{u}
      (f := fun (_ : PUnit.{1}) => a) (f' := fun (_ : PUnit.{1}) => a') (α := id) (p := i)
      (p' := fun _ => j) (fun _ => w)).app M).symm ≪≫
    (datumRebase a i a' j w).mapIso e ≪≫ C.datumRebaseIso i a' j w

end Rebase

theorem ext_val {C D : UnitCocycle a}
    (h : ∀ {W : Scheme.{u}} (g k : W ⟶ V) (e : g ≫ a = k ≫ a), C.val g k e = D.val g k e) :
    C = D := by
  cases C with
  | mk C n s c =>
    cases D with
    | mk D n' s' c' =>
      have H : @C = @D := by
        funext W g k e
        exact h g k e
      cases H
      rfl

end UnitCocycle
namespace UnitCocycle

variable {R B : CommRingCat.{u}} (φ : R ⟶ B) (C : UnitCocycle (Spec.map φ))
variable (hφ : φ.hom.FaithfullyFlat)

def affineDatum : (affineGeometricDescentProperty φ.op).FullSubcategory :=
  ⟨C.datum,fun _ => by
    change (unit (Spec B)).IsQuasicoherent
    exact (isQuasicoherent_iff_isIso_fromTildeΓ _).2 inferInstance⟩

def affineDescend : affineQC R :=
  (faithfullyFlat_geometricAffineQCEquivalence φ.op hφ).inverse.obj (C.affineDatum φ)

set_option maxHeartbeats 800000 in
def affineComparison :
    (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => Spec.map φ)).obj
      (C.affineDescend φ hφ).obj ≅ C.datum :=
  (affineGeometricDescentProperty φ.op).ι.mapIso
    ((faithfullyFlat_geometricAffineQCEquivalence φ.op hφ).counitIso.app (C.affineDatum φ))

end UnitCocycle


end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
