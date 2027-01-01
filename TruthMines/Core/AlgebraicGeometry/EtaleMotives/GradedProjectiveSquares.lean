/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GradedProjectiveOperations
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperFlatChowSquare
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveGenericDetection

/-! # Cartesian and compositional identities in every Chow degree -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Graded
universe u
variable {k : Type u} [Field k] {P T Y X : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian P] [_root_.AlgebraicGeometry.IsNoetherian T]
  [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian X]

theorem proper_flat_square {l : P ⟶ T} {q : P ⟶ Y} {j : T ⟶ X} {i : Y ⟶ X}
    (sq : IsPullback l q j i) [IsProper i] [IsProper l] [LocallyOfFiniteType j] [QuasiCompact j] [Flat j]
    [LocallyOfFiniteType q] [QuasiCompact q] [Flat q]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] (et : j ≫ s = t)
    (y : Y ⟶ Spec (.of k)) [LocallyOfFiniteType y] (ey : i ≫ s = y)
    (v : P ⟶ Spec (.of k)) [LocallyOfFiniteType v] (ev : l ≫ t = v) (eq : q ≫ y = v)
    {r : ℕ} (hj : FibersOfPureDimension j r) (hq : FibersOfPureDimension q r) (a : Family y) :
    push l t v ev (pull q y v eq hq a) = pull j s t et hj (push i s y ey a) := by
  subst t; subst y; subst v
  funext p
  obtain ⟨d,rfl⟩ : ∃ d : ℤ, p = d+r := ⟨p-r,by omega⟩
  change ChowPush.properChowPushOver l (j ≫ s) (l ≫ j ≫ s) rfl (d+r) (pull q (i ≫ s) (l ≫ j ≫ s) eq hq a (d+r)) = _
  rw [pull_apply _ _ _ _ _ (d+r) d rfl,pull_apply _ _ _ _ _ (d+r) d rfl]
  exact DFunLike.congr_fun (ChowPush.properFlat_chow_square sq s hj d) (a d)

theorem push_comp (f : T ⟶ Y) (g : Y ⟶ X) [IsProper f] [IsProper g]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (y : Y ⟶ Spec (.of k)) [LocallyOfFiniteType y]
    (ey : g ≫ s = y) (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] (et : f ≫ y = t) (a : Family t) :
    push g s y ey (push f y t et a) = push (f ≫ g) s t (by rw [Category.assoc,ey,et]) a := by
  subst y; subst t
  funext p; exact DFunLike.congr_fun (ChowPush.properChowPush_comp f g s p) (a p)

theorem pull_comp (f : T ⟶ Y) (g : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
    [LocallyOfFiniteType g] [QuasiCompact g] [Flat g]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (y : Y ⟶ Spec (.of k)) [LocallyOfFiniteType y]
    (ey : g ≫ s = y) (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] (et : f ≫ y = t)
    {r v : ℕ} (hg : FibersOfPureDimension g r) (hf : FibersOfPureDimension f v) (a : Family s) :
    pull f y t et hf (pull g s y ey hg a) =
      pull (f ≫ g) s t (by rw [Category.assoc,ey,et]) (FibersOfPureDimension.comp f g hg hf) a := by
  subst y; subst t
  funext p
  obtain ⟨d,rfl⟩ : ∃ d : ℤ, p = d+((r+v : ℕ) : ℤ) := ⟨p-((r+v : ℕ) : ℤ),by omega⟩
  rw [pull_apply _ _ _ _ _ _ (d+r) (by push_cast; omega),pull_apply _ _ _ _ _ _ d rfl,
    pull_apply _ _ _ _ _ _ d rfl]
  exact (DFunLike.congr_fun (fieldFlatChowPull_comp f g s hg hf d) (a d)).symm

theorem push_pull_iso (f : T ⟶ X) [IsIso f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : f ≫ s = t) (a : Family s) :
    push f s t e (pull f s t e (pureDimension_openOverField f s) a) = a := by
  subst t; funext p
  change ChowPush.properChowPush f s p (pull f s (f ≫ s) rfl _ a p) = a p
  rw [pull_apply _ _ _ _ _ p p (by simp)]
  exact push_pull_of_iso f s p (a p)

/-- An arbitrary isomorphism transports, and does not quotient, the
entire graded family of Chow classes. -/
theorem pull_iso_bijective (f : T ⟶ X) [IsIso f] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] (e : f ≫ s = t) :
    Function.Bijective (pull f s t e (pureDimension_openOverField f s)) := by
  subst t
  let hr := pureDimension_openOverField f s
  have h (p : ℤ) : Function.Bijective (fieldFlatChowPull f s (f ≫ s) rfl hr p p (by simp)) := by
    refine ⟨?_,(fieldFlatChowPull_surjective_iff (j := f) s _ _ hr p p (by simp)).mpr
      ((chowGenerated_iff_surjective f s hr).mp (ChowGenerated.iso (asIso f) s) p)⟩
    intro a b he
    exact (push_pull_of_iso f s p a).symm.trans ((congrArg (ChowPush.properChowPush f s p) he).trans (push_pull_of_iso f s p b))
  constructor
  · intro a b he
    funext p; apply (h p).1
    simpa only [pull_apply _ _ _ _ hr p p (by simp)] using congrFun he p
  · intro z
    choose a ha using fun p ↦ (h p).2 (z p)
    exact ⟨a,funext fun p ↦ (pull_apply _ _ _ _ hr p p (by simp) a).trans (ha p)⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Graded
