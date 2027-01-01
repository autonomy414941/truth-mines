module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleTorsorRebase
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleFrames

/-! # Triviality of a torsor whose descended module is trivial
An isomorphism from the canonical descent datum of the actual structure
sheaf provides a unit-coordinate trivialization on the cover. The
ordinary descent compatibility is the exact matching relation on the
torsor points. The genuine étale sheaf condition glues this point. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor
open TruthMines.Core.CategoryTheory.DescentComparison
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X A V W : Scheme.{u}} (m : A ⟶ X) [Etale m] (a : V ⟶ A) [Etale a]
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))
variable (p : T.carrier.obj.obj (op (src m a)))

variable (e : (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a)).obj (unit A) ≅
  torsorDescentData m a T p)

abbrev localFrame := datumComponentIso a e

set_option maxHeartbeats 1000000 in
theorem frameUnit_matching (g h : W ⟶ V) (eq : g ≫ a = h ≫ a) :
    Units.map g.appTop.hom.toMonoidHom (frameUnit a (localFrame m a T p e)) *
      spanUnit m a T p g h eq =
      Units.map h.appTop.hom.toMonoidHom (frameUnit a (localFrame m a T p e)) :=
  (etaleTorsorCocycle m a T p).frame_matching e g h eq

def coverArrow : src m a ⟶ Scheme.Etale.mk m :=
  SiteUnits.coverArrow (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance

include p e in
theorem torsorPoint_of_trivialDescent [Surjective a] :
    Nonempty (T.carrier.obj.obj (op (Scheme.Etale.mk m))) :=
  by
    let f := coverArrow m a
    haveI : Surjective f.left := inferInstanceAs (Surjective a)
    have hc := ofArrows_singleton_mem_smallEtaleTopology f
    have hc' : Sieve.generate (Presieve.singleton f) ∈ X.smallEtaleTopology (Scheme.Etale.mk m) := by
      rw [← Presieve.ofArrows_pUnit.{0}, ← Sieve.ofArrows]
      exact hc
    exact SiteUnits.point_of_trivial (@Etale : MorphismProperty Scheme.{u}) m inferInstance a inferInstance etaleE etaleEN T p e hc'

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
