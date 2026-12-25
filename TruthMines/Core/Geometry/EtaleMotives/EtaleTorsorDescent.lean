module

public import TruthMines.Core.Geometry.EtaleMotives.SchemeUnitDescent
public import TruthMines.Core.Geometry.EtaleMotives.EtaleTorsorOverlap
public import TruthMines.Core.Geometry.EtaleMotives.AffineRankOneDescent
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition

/-! # Effective geometric descent of multiplicative torsors
The unit difference on the actual double overlap of an étale trivialization
provides ordinary module descent data. Its extension to every scheme test span
uses pullback of units, not an evaluation of an étale sheaf on an arbitrary
non-étale object. Faithfully flat affine quasi-coherent descent is then applied
to this datum. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.AlgebraicGeometry.AffineModuleDescent

noncomputable section
universe u
namespace TruthMines.Core.Geometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X A V : Scheme.{u}} (m : A ⟶ X) [Etale m] (a : V ⟶ A) [Etale a]
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))
variable (p : T.carrier.obj.obj (op (src m a)))

abbrev torsorTransition {W : Scheme.{u}} (g h : W ⟶ V) (eq : g ≫ a = h ≫ a) :
    (Scheme.Modules.pullback g).obj (unit V) ⟶ (Scheme.Modules.pullback h).obj (unit V) :=
  unitTransition g h (spanUnit m a T p g h eq)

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
      torsorTransition m a T p g' h' eq' := by
  let r := spanUnit m a T p g h eq
  let s := spanUnit m a T p g' h' eq'
  have H := pullHom_unitTransition g h (r : Γ(W,⊤)) b g' h' hg hh
  have H' := spanUnit_natural' m a T p g h eq b g' h' hg hh eq'
  have hv : b.appTop (r : Γ(W,⊤)) = (s : Γ(W',⊤)) :=
    congrArg (fun z : Γ(W',⊤)ˣ => z.val) H'
  exact H.trans (congrArg (fun z : Γ(W',⊤) => unitTransition g' h' z) hv)

theorem torsorTransition_self {W : Scheme.{u}} (g : W ⟶ V) :
    torsorTransition m a T p g g rfl = 𝟙 _ := by
  exact (congrArg (fun z : Γ(W,⊤)ˣ => unitTransition g g z) (spanUnit_self m a T p g)).trans
    (unitTransition_self g)

set_option maxHeartbeats 600000 in
theorem torsorTransition_comp {W : Scheme.{u}} (g h l : W ⟶ V)
    (eq : g ≫ a = h ≫ a) (eq' : h ≫ a = l ≫ a) :
    torsorTransition m a T p g h eq ≫ torsorTransition m a T p h l eq' =
      torsorTransition m a T p g l (eq.trans eq') := by
  let r := spanUnit m a T p g h eq
  let s := spanUnit m a T p h l eq'
  let t := spanUnit m a T p g l (eq.trans eq')
  have hv : (r : Γ(W,⊤)) * (s : Γ(W,⊤)) = (t : Γ(W,⊤)) :=
    congrArg (fun z : Γ(W,⊤)ˣ => z.val) (spanUnit_comp m a T p g h l eq eq')
  exact (unitTransition_comp g h l (r : Γ(W,⊤)) (s : Γ(W,⊤))).trans
    (congrArg (fun z : Γ(W,⊤) => unitTransition g l z) hv)

set_option maxHeartbeats 800000 in
/-- Ordinary descent for the trivial module over the trivializing cover.
The transition converts frame coordinates in the direction of the descent arrow. -/
def torsorDescentData : schemeF.{u}.DescentData (fun (_ : PUnit.{1}) => a) where
  obj _ := unit V
  hom _ _ _ _ g h eg eh := torsorTransition m a T p g h (eg.trans eh.symm)
  pullHom_hom _ _ b _ _ _ _ _ g h eg eh g' h' hg hh :=
    torsorTransition_natural m a T p g h (eg.trans eh.symm) b g' h' hg hh _
  hom_self _ _ _ g _ := torsorTransition_self m a T p g
  hom_comp _ _ _ _ _ g h l eg eh el :=
    torsorTransition_comp m a T p g h l (eg.trans eh.symm) (eh.trans el.symm)

section AffineEffectivity

variable {R B : CommRingCat.{u}}
  (φ : R ⟶ B) [Etale (Spec.map φ)] (m₀ : Spec R ⟶ X) [Etale m₀]
  (p₀ : T.carrier.obj.obj (op (src m₀ (Spec.map φ))))
  (hφ : φ.hom.FaithfullyFlat)

/-- This is exactly the ordinary geometric descent datum in the canonical
affine quasi-coherent descent theorem. -/
def torsorAffineDatum : (affineGeometricDescentProperty φ.op).FullSubcategory :=
  ⟨torsorDescentData m₀ (Spec.map φ) T p₀, fun _ => by
    change (unit (Spec B)).IsQuasicoherent
    exact (isQuasicoherent_iff_isIso_fromTildeΓ _).2 inferInstance⟩

/-- The actual descended quasi-coherent module on the affine base. -/
def torsorDescendedModule : affineQC R :=
  (faithfullyFlat_geometricAffineQCEquivalence φ.op hφ).inverse.obj
    (torsorAffineDatum (T := T) φ m₀ p₀)

set_option maxHeartbeats 1000000 in
def torsorDescendedComparison :
    (schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => Spec.map φ)).obj
        (torsorDescendedModule (T := T) φ m₀ p₀ hφ).obj ≅ torsorDescentData m₀ (Spec.map φ) T p₀ :=
  (affineGeometricDescentProperty φ.op).ι.mapIso
    ((faithfullyFlat_geometricAffineQCEquivalence φ.op hφ).counitIso.app
        (torsorAffineDatum (T := T) φ m₀ p₀))

def datumComponentIso {D E : schemeF.{u}.DescentData (fun (_ : PUnit.{1}) => a)}
    (e : D ≅ E) : D.obj PUnit.unit ≅ E.obj PUnit.unit where
  hom := e.hom.hom PUnit.unit
  inv := e.inv.hom PUnit.unit
  hom_inv_id := congrArg (fun k : D ⟶ D => k.hom PUnit.unit) e.hom_inv_id
  inv_hom_id := congrArg (fun k : E ⟶ E => k.hom PUnit.unit) e.inv_hom_id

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

end TruthMines.Core.Geometry.EtaleMotives.PicardDescent
