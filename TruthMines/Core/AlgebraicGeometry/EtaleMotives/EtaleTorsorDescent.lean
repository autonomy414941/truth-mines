module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SchemeUnitDescent
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleTorsorOverlap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineRankOneDescent
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition

/-! # Effective geometric descent of multiplicative torsors
The unit difference on the actual double overlap of an étale trivialization
provides ordinary module descent data. Its extension to every scheme test span
uses pullback of units, not an evaluation of an étale sheaf on an arbitrary
non-étale object. Faithfully flat affine quasi-coherent descent is then applied
to this datum. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.AlgebraicGeometry.AffineModuleDescent

noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X A V : Scheme.{u}} (m : A ⟶ X) [Etale m] (a : V ⟶ A) [Etale a]
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))
variable (p : T.carrier.obj.obj (op (src m a)))

abbrev torsorTransition {W : Scheme.{u}} (g h : W ⟶ V) (eq : g ≫ a = h ≫ a) :
    (Scheme.Modules.pullback g).obj (unit V) ⟶ (Scheme.Modules.pullback h).obj (unit V) :=
  (etaleTorsorCocycle m a T p).transition g h eq

theorem spanUnit_natural' {W W' : Scheme.{u}}
    (g h : W ⟶ V) (eq : g ≫ a = h ≫ a) (b : W' ⟶ W)
    (g' h' : W' ⟶ V) (hg : b ≫ g = g') (hh : b ≫ h = h')
    (eq' : g' ≫ a = h' ≫ a) :
    Units.map b.appTop.hom.toMonoidHom (spanUnit m a T p g h eq) =
      spanUnit m a T p g' h' eq' := by
  subst g'; subst h'
  exact spanUnit_natural m a T p g h eq b

set_option maxHeartbeats 600000 in
theorem torsorTransition_natural {W W' : Scheme.{u}}
    (g h : W ⟶ V) (eq : g ≫ a = h ≫ a) (b : W' ⟶ W)
    (g' h' : W' ⟶ V) (hg : b ≫ g = g') (hh : b ≫ h = h')
    (eq' : g' ≫ a = h' ≫ a) :
    pullHom (F := schemeF.{u}) (M₁ := unit V) (M₂ := unit V) (f₁ := g) (f₂ := h)
      (torsorTransition m a T p g h eq) b g' h' hg hh =
      torsorTransition m a T p g' h' eq' :=
  (etaleTorsorCocycle m a T p).transition_natural g h eq b g' h' hg hh eq'

theorem torsorTransition_self {W : Scheme.{u}} (g : W ⟶ V) :
    torsorTransition m a T p g g rfl = 𝟙 _ :=
  (etaleTorsorCocycle m a T p).transition_self g

set_option maxHeartbeats 600000 in
theorem torsorTransition_comp {W : Scheme.{u}} (g h l : W ⟶ V)
    (eq : g ≫ a = h ≫ a) (eq' : h ≫ a = l ≫ a) :
    torsorTransition m a T p g h eq ≫ torsorTransition m a T p h l eq' =
      torsorTransition m a T p g l (eq.trans eq') :=
  (etaleTorsorCocycle m a T p).transition_comp g h l eq eq'

set_option maxHeartbeats 800000 in
/-- Ordinary descent for the trivial module over the trivializing cover.
The transition converts frame coordinates in the direction of the descent arrow. -/
def torsorDescentData : schemeF.{u}.DescentData (fun (_ : PUnit.{1}) => a) :=
  (etaleTorsorCocycle m a T p).datum

section AffineEffectivity

variable {R B : CommRingCat.{u}}
  (φ : R ⟶ B) [Etale (Spec.map φ)] (m₀ : Spec R ⟶ X) [Etale m₀]
  (p₀ : T.carrier.obj.obj (op (src m₀ (Spec.map φ))))
  (hφ : φ.hom.FaithfullyFlat)

/-- This is exactly the ordinary geometric descent datum in the canonical
affine quasi-coherent descent theorem. -/
def torsorAffineDatum : (affineGeometricDescentProperty φ.op).FullSubcategory :=
  (etaleTorsorCocycle m₀ (Spec.map φ) T p₀).affineDatum φ

/-- The actual descended quasi-coherent module on the affine base. -/
def torsorDescendedModule : affineQC R :=
  (etaleTorsorCocycle m₀ (Spec.map φ) T p₀).affineDescend φ hφ

set_option maxHeartbeats 1000000 in
def torsorDescendedComparison :
    (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => Spec.map φ)).obj
        (torsorDescendedModule (T := T) φ m₀ p₀ hφ).obj ≅ torsorDescentData m₀ (Spec.map φ) T p₀ :=
  (etaleTorsorCocycle m₀ (Spec.map φ) T p₀).affineComparison φ hφ

/-- The comparison trivializes the pullback of the genuine descended
quasi-coherent module. -/
def torsorDescendedFrame :
    (Scheme.Modules.pullback (Spec.map φ)).obj (torsorDescendedModule (T := T) φ m₀ p₀ hφ).obj ≅ unit (Spec B) :=
  datumComponentIso (Spec.map φ) (torsorDescendedComparison (T := T) φ m₀ p₀ hφ)

theorem torsorDescendedLocalFrame (x : PrimeSpectrum R) :
    ∃ r ∉ x.asIdeal, Nonempty
      (((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))).obj
        (torsorDescendedModule (T := T) φ m₀ p₀ hφ).obj) ≅
          unit (Spec (CommRingCat.of (Localization.Away r)))) :=
  affineLocalRankOne φ (torsorDescendedModule (T := T) φ m₀ p₀ hφ) hφ
    (torsorDescendedFrame (T := T) φ m₀ p₀ hφ) x

end AffineEffectivity

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
