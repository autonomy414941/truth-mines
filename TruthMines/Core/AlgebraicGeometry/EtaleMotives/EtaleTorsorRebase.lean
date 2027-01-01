module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleTorsorDescent

/-! # Base change of the multiplicative descent datum
The canonical base-change functor on native descent data sends the
torsor's trivializing module and its transition functions to the same
trivializing module and transition functions on the pulled-back cover. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TruthMines.Core.CategoryTheory.DescentComparison
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X A V A' V' W : Scheme.{u}}

variable (m : A ⟶ X) [Etale m] (a : V ⟶ A) [Etale a]
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))
variable (p : T.carrier.obj.obj (op (src m a)))
variable (i : A' ⟶ A) [Etale i] (a' : V' ⟶ A') [Etale a'] (j : V' ⟶ V)
variable (w : j ≫ a = a' ≫ i)

def torsorDatumRebaseIso :
    (datumRebase a i a' j w).obj (torsorDescentData m a T p) ≅
      torsorDescentData (i ≫ m) a' T (baseChangedPoint m a T p i a' j w) :=
  (etaleTorsorCocycle m a T p).datumRebaseIso i a' j w ≪≫
    eqToIso (congrArg UnitCocycle.datum (SiteUnits.cocycle_rebase (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE etaleEN T p i inferInstance a' inferInstance j w)).symm

/-- Pulling the descended trivialization through a base-change square gives
a comparison isomorphism for the actual torsor on the new cover. -/
def torsorDatumRebaseComparison (M : A.Modules)
    (e : (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a)).obj M ≅ torsorDescentData m a T p) :
    (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a')).obj
        ((Scheme.Modules.pullback i).obj M) ≅
      torsorDescentData (i ≫ m) a' T (baseChangedPoint m a T p i a' j w) :=
  (etaleTorsorCocycle m a T p).datumRebaseComparison i a' j w M e ≪≫
    eqToIso (congrArg UnitCocycle.datum (SiteUnits.cocycle_rebase (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE etaleEN T p i inferInstance a' inferInstance j w)).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
