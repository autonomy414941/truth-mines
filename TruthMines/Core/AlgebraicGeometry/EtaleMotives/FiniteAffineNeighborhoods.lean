module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit
/-!
# Simultaneous affine étale lifting over a finite morphism

Use the finite local Henselian decomposition, lift each specified geometric point
in its local component and combine the component maps by the product algebra.
Finite presentation then descends this morphism to one affine pointed neighborhood,
with the exact prescribed behavior at every geometric lift. This also treats the
empty fiber through the empty product.
-/

@[expose] public section
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.HenselianFiniteAlgebra
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open IsLocalRing
noncomputable section
universe u
set_option maxHeartbeats 40000
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteAffineNeighborhoods
attribute [local instance] limitAlgebra limitFinite evalLocal componentHenselian componentFinite
  componentLocalHom componentSepClosed componentPointLocal

variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsAlgClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (f : Y ⟶ X) [IsAffine X] [IsAffine Y] [IsFinite f]
  (M : FiniteModel s f)

def componentScheme (i : Fin M.n) : Spec (.of (component s f M i)) ⟶ Y :=
  Spec.map (componentQuotient s f M i) ≫ limitSchemeMap s f

theorem componentScheme_point (i : Fin M.n) :
    Spec.map (CommRingCat.ofHom (componentPoint s f M i)) ≫ componentScheme s f M i =
      (componentLift s f M i).left := by
  have h := specMap_affineMap_chain (Z:=Y) (limitBase s f) (componentQuotient s f M i)
    (CommRingCat.ofHom (componentPoint s f M i))
  have h' := congrArg (affineMap (Z:=Y))
    (Category.assoc (limitBase s f) (componentQuotient s f M i) (CommRingCat.ofHom (componentPoint s f M i)))
  exact h.trans h'


section Target
variable {W : Scheme.{u}} [IsAffine W] (g : W ⟶ Y) [Etale g]
  (w : ∀ z : Lift s f, Spec (.of Ω) ⟶ W) (hw : ∀ z, w z ≫ g = z.left)

include hw in
theorem componentChosenLift (i : Fin M.n) :
    ∃ l : Spec (.of (component s f M i)) ⟶ W,
      l ≫ g = componentScheme s f M i ∧
      Spec.map (CommRingCat.ofHom (componentPoint s f M i)) ≫ l = w (componentLift s f M i) :=
  localPointLift (componentScheme s f M i) (componentPoint s f M i) g
    (w (componentLift s f M i)) ((hw _).trans (componentScheme_point s f M i).symm)

variable (l : ∀ i : Fin M.n, Spec (.of (component s f M i)) ⟶ W)

def assembledRingMap : Γ(W,⊤) ⟶ limitRing s f :=
  CommRingCat.ofHom ((finiteComponentEquiv (germRing s) (limitRing s f) M.d M.hd).symm.toRingHom.comp
    (RingHom.pi fun i => (affineRingMap (l i)).hom))

theorem assembledRingMap_proj (i : Fin M.n) :
    assembledRingMap s f M l ≫ componentQuotient s f M i = affineRingMap (l i) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  let E := finiteComponentEquiv (germRing s) (limitRing s f) M.d M.hd
  exact congrArg (fun x => x i) (E.apply_symm_apply (fun j => (affineRingMap (l j)) a))


variable (hl : ∀ i : Fin M.n, l i ≫ g = componentScheme s f M i)

include hl in
theorem assembledRingMap_base : g.appTop ≫ assembledRingMap s f M l = limitBase s f := by
  have hc (i : Fin M.n) : (g.appTop ≫ assembledRingMap s f M l) ≫ componentQuotient s f M i =
      limitBase s f ≫ componentQuotient s f M i := by
    have h₁ := Category.assoc g.appTop (assembledRingMap s f M l) (componentQuotient s f M i)
    have h₂ := congrArg (fun t => g.appTop ≫ t) (assembledRingMap_proj s f M l i)
    have h₃ : g.appTop ≫ affineRingMap (l i) = affineRingMap (l i ≫ g) :=
      (Scheme.Hom.comp_appTop_assoc _ _ _).symm
    have h₄ := congrArg (affineRingMap (Z:=Y)) (hl i)
    have h₅ := congrArg (affineRingMap (Z:=Y))
      (specMap_affineMap (Z:=Y) (limitBase s f) (componentQuotient s f M i))
    have h₆ := affineRingMap_affineMap (Z:=Y) (limitBase s f ≫ componentQuotient s f M i)
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  let E := finiteComponentEquiv (germRing s) (limitRing s f) M.d M.hd
  apply E.injective
  funext i
  exact congrArg (fun t : Γ(Y,⊤) ⟶ CommRingCat.of (component s f M i) => t a) (hc i)


include hw in
theorem affineNeighborhoodDescentRaw :
    ∃ (P : (affinePointed s)ᵒᵖ) (m : Spec (stageRing s f P) ⟶ W),
      m ≫ g = stageSchemeMap s f P ∧
      ∀ z, Spec.map (pointToLimit s f z) ≫ Spec.map (stageMapToLimit s f P) ≫ m = w z := by
  let M := finiteModel s f
  choose l hl hr using fun i => componentChosenLift s f M g w hw i
  let b := assembledRingMap s f M l
  have hb : g.appTop ≫ b = limitBase s f := assembledRingMap_base s f M g l hl
  have hfp : g.appTop.hom.FinitePresentation :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp
      ((HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp
        (show Etale g from inferInstance))).2.2
  obtain ⟨P,b',hb',hfac⟩ := stageFactorization s f g.appTop hfp b hb
  have hfac' : b = b' ≫ stageMapToLimit s f P := hfac
  refine ⟨P,affineMap (Z:=W) b',?_,?_⟩
  · exact (affineMap_comp b' g).trans (congrArg (affineMap (Z:=Y)) hb')
  · intro z
    obtain ⟨i,rfl⟩ := componentLift_surjective s f M z
    let z₀ := componentLift s f M i
    let c := CommRingCat.ofHom (componentPoint s f M i)
    have hpt : pointToLimit s f z₀ = componentPointLimit s f M i :=
      pointToLimit_fromLimit s f (componentPointLimit s f M i) (componentPointLimit_base s f M i)
    have h₁ := specMap_affineMap_chain (Z:=W) b' (stageMapToLimit s f P) (pointToLimit s f z₀)
    have h₂ : (b' ≫ stageMapToLimit s f P) ≫ pointToLimit s f z₀ = b ≫ componentPointLimit s f M i :=
      (congrArg (fun t => t ≫ pointToLimit s f z₀) hfac'.symm).trans (congrArg (fun t => b ≫ t) hpt)
    have h₃ : b ≫ componentPointLimit s f M i = affineRingMap (l i) ≫ c :=
      (Category.assoc b (componentQuotient s f M i) c).symm.trans
        (congrArg (fun t => t ≫ c) (assembledRingMap_proj s f M l i))
    have h₄ := (specMap_affineMap (Z:=W) (affineRingMap (l i)) c).symm
    have h₅ := congrArg (fun t => Spec.map c ≫ t) (affineMap_affineRingMap (Z:=W) (l i))
    exact h₁.trans ((congrArg (affineMap (Z:=W)) (h₂.trans h₃)).trans
      (h₄.trans (h₅.trans (hr i))))

end Target
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteAffineNeighborhoods
