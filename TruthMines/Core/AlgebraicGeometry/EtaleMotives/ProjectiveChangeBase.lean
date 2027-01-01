/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChangeBaseChart
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTwistDiagram

/-! # Arbitrary base change for the projectivization of a locally free sheaf

The comparison is a particular morphism of actual schemes, built from the
unit of pullback on sections, and its defining square is Cartesian.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChangeBase
open Relative
open TruthMines.Core.Algebra.SymmetricGrading
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (d : ℕ) (h : HasLocalFrames E d)





abbrev pullCover : (projectivization ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)).OpenCover :=
  (pairCover f E d h).pullback₁ (projection ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h))

instance : Preorder (pullCover f E d h).I₀ := inferInstanceAs (Preorder (Pair f E d))

abbrev sourceIso (A : Pair f E d) := (affineChart_isPullback ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) A.framed).flip.isoPullback

def localMap (A : Pair f E d) : ((pairCover f E d h).pullback₁ (projection ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h))).X A ⟶ projectivization E d h :=
  (sourceIso f E d h A).inv ≫ A.chartMap ≫ (gluing E d h).cover.f A.target

set_option backward.isDefEq.respectTransparency false in
theorem localMap_compatible {A B : Pair f E d} (hh : A ≤ B) :
    (pullCover f E d h).trans (homOfLE hh) ≫ localMap f E d h B = localMap f E d h A := by
  let b := (chartFunctor ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)).map (homOfLE (show A.framed ≤ B.framed from hh.1))
  let c := (chartFunctor E d h).map (homOfLE (show A.target ≤ B.target from hh.2))
  have hb : (sourceIso f E d h A).hom ≫ (pullCover f E d h).trans (homOfLE hh) =
      b ≫ (sourceIso f E d h B).hom := by
    apply (cancel_mono ((pullCover f E d h).f B)).mp
    have hA : (sourceIso f E d h A).hom ≫ (pullCover f E d h).f A = (gluing ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)).cover.f A.framed :=
      IsPullback.isoPullback_hom_fst _
    have hB : (sourceIso f E d h B).hom ≫ (pullCover f E d h).f B = (gluing ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)).cover.f B.framed :=
      IsPullback.isoPullback_hom_fst _
    rw [Category.assoc,Scheme.Cover.trans_map,hA,Category.assoc,hB]
    exact (chartOver ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) (show A.framed ≤ B.framed from hh.1)).symm
  have hc : b ≫ B.chartMap = A.chartMap ≫ c := by
    change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _ ≫ Proj.map _ _
    rw [←Proj.map_comp,←Proj.map_comp]; congr 1; exact (Pair.graded_refine hh).symm
  apply (cancel_epi (sourceIso f E d h A).hom).mp
  calc
    _ = ((sourceIso f E d h A).hom ≫ (pullCover f E d h).trans (homOfLE hh)) ≫ localMap f E d h B := (Category.assoc ..).symm
    _ = b ≫ B.chartMap ≫ (gluing E d h).cover.f B.target := by rw [hb,Category.assoc]; simp [localMap]
    _ = A.chartMap ≫ (gluing E d h).cover.f A.target := by
      rw [←Category.assoc,hc,Category.assoc]
      exact congrArg (fun q ↦ A.chartMap ≫ q) (chartOver E d h (show A.target ≤ B.target from hh.2))
    _ = _ := by simp [localMap]


/-- The global morphism induced by the adjunction on every affine chart. -/
def map : projectivization ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h) ⟶ projectivization E d h :=
  (pullCover f E d h).glueMorphismsOfLocallyDirected (localMap f E d h)
    (fun u ↦ localMap_compatible f E d h (leOfHom u))

@[reassoc] theorem map_on_chart (A : Pair f E d) :
    (gluing ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)).cover.f A.framed ≫ map f E d h =
      A.chartMap ≫ (gluing E d h).cover.f A.target := by
  have H := (pullCover f E d h).map_glueMorphismsOfLocallyDirected (localMap f E d h)
    (fun u ↦ localMap_compatible f E d h (leOfHom u)) A
  have he : (sourceIso f E d h A).hom ≫ (pullCover f E d h).f A = (gluing ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)).cover.f A.framed := IsPullback.isoPullback_hom_fst _
  calc
    _ = ((sourceIso f E d h A).hom ≫ (pullCover f E d h).f A) ≫ map f E d h := by rw [he]
    _ = (sourceIso f E d h A).hom ≫ localMap f E d h A := by
      rw [Category.assoc]; exact congrArg ((sourceIso f E d h A).hom ≫ ·) H
    _ = _ := by simp [localMap]


/-- Grothendieck projectivization of the actual pulled vector sheaf is the
scheme fiber product, without flatness or reducedness assumptions. -/
theorem cartesian : IsPullback (map f E d h) (projection ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)) (projection E d h) f := by
  apply IsPullback.flip
  apply Scheme.isPullback_of_openCover _ _ _ _ (pairCover f E d h)
  intro A
  let e := sourceIso f E d h A
  have H := A.chartCartesian.flip.paste_vert (affineChart_isPullback E d h A.target)
  apply H.of_iso e (.refl _) (.refl _) (.refl _)
  · simp; exact (IsPullback.isoPullback_hom_snd _).symm
  · simp only [Iso.refl_hom,Category.comp_id]
    change _ = e.hom ≫ pullback.fst (projection ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)) A.source.val.ι ≫ map f E d h
    have he : e.hom ≫ pullback.fst (projection ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)) A.source.val.ι = (gluing ((Scheme.Modules.pullback f).obj E) d (HasLocalFrames.pullback f h)).cover.f A.framed := IsPullback.isoPullback_hom_fst _
    rw [←Category.assoc,he,map_on_chart]
  · simp [Scheme.Hom.resLE_comp_ι,pairCover]
  · simp

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChangeBase
