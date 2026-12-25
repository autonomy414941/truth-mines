module
public import TruthMines.Core.Geometry.EtaleMotives.EtaleTorsorDescent

/-! # Base change of the multiplicative descent datum
The canonical base-change functor on native descent data sends the
torsor's trivializing module and its transition functions to the same
trivializing module and transition functions on the pulled-back cover. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TruthMines.Core.CategoryTheory.DescentComparison
noncomputable section
universe u
namespace TruthMines.Core.Geometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X A V A' V' W : Scheme.{u}}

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

variable (m : A ⟶ X) [Etale m] (a : V ⟶ A) [Etale a]
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))
variable (p : T.carrier.obj.obj (op (src m a)))
variable (i : A' ⟶ A) [Etale i] (a' : V' ⟶ A') [Etale a'] (j : V' ⟶ V)
variable (w : j ≫ a = a' ≫ i)

abbrev datumRebase :=
  DescentData.pullFunctor schemeF.{u} (f := fun (_ : PUnit.{1}) => a)
    (f' := fun (_ : PUnit.{1}) => a') (α := id) (p := i)
      (p' := fun _ => j) (fun _ => w)

def torsorDatumRebaseIso :
    (datumRebase a i a' j w).obj (torsorDescentData m a T p) ≅
      torsorDescentData (i ≫ m) a' T (baseChangedPoint m a T p i a' j w) :=
  DescentData.isoMk (fun _ => schemeUnitPullback j) (by
    intro W q i₁ i₂ g h eg eh
    cases i₁; cases i₂
    let r : Γ(W,⊤)ˣ := spanUnit (i ≫ m) a' T (baseChangedPoint m a T p i a' j w) g h
      (eg.trans eh.symm)
    have hr := spanUnit_baseChange m a T p i a' j w g h (eg.trans eh.symm)
    change (Scheme.Modules.pullback g).map (schemeUnitPullback j).hom ≫
      unitTransition g h r =
      (Scheme.Modules.pullbackComp g j).hom.app (unit V) ≫
        unitTransition (g ≫ j) (h ≫ j)
          (spanUnit m a T p (g ≫ j) (h ≫ j) _) ≫
        (Scheme.Modules.pullbackComp h j).inv.app (unit V) ≫
          (Scheme.Modules.pullback h).map (schemeUnitPullback j).hom
    exact (rebasedUnitTransition j g h r).trans (congrArg
      (fun k : Γ(W,⊤)ˣ => (Scheme.Modules.pullbackComp g j).hom.app (unit V) ≫
        unitTransition (g ≫ j) (h ≫ j) k ≫
          (Scheme.Modules.pullbackComp h j).inv.app (unit V) ≫
            (Scheme.Modules.pullback h).map (schemeUnitPullback j).hom) hr))

/-- Pulling the descended trivialization through a base-change square gives
a comparison isomorphism for the actual torsor on the new cover. -/
def torsorDatumRebaseComparison (M : A.Modules)
    (e : (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a)).obj M ≅ torsorDescentData m a T p) :
    (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a')).obj
        ((Scheme.Modules.pullback i).obj M) ≅
      torsorDescentData (i ≫ m) a' T (baseChangedPoint m a T p i a' j w) :=
  ((DescentData.toDescentDataCompPullFunctorIso schemeF.{u}
      (f := fun (_ : PUnit.{1}) => a) (f' := fun (_ : PUnit.{1}) => a')
      (α := id) (p := i) (p' := fun _ => j) (fun _ => w)).app M).symm ≪≫
    (datumRebase a i a' j w).mapIso e ≪≫ torsorDatumRebaseIso m a T p i a' j w

end TruthMines.Core.Geometry.EtaleMotives.PicardDescent
