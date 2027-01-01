/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChangeBase
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveBundleChow

/-! # Towers of genuine Grothendieck projective bundles

The stages are projectivizations of actual locally free sheaves, not
arbitrary proper flat maps with postulated Chow behavior. The rank
index records the total relative dimension. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
open Relative
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

inductive ProjectiveSheafTower : {T X : Scheme.{u}} → (T ⟶ X) → ℕ → Prop where
  | iso {T X : Scheme.{u}} (f : T ⟶ X) [IsIso f] : ProjectiveSheafTower f 0
  | bundle {X : Scheme.{u}} (E : X.Modules) (n : ℕ) (he : HasLocalFrames E (n+1)) :
      ProjectiveSheafTower (projection E (n+1) he) n
  | comp {T Y X : Scheme.{u}} {f : T ⟶ Y} {g : Y ⟶ X} {v r : ℕ}
      (F : ProjectiveSheafTower f v) (G : ProjectiveSheafTower g r) :
      ProjectiveSheafTower (f ≫ g) (r+v)

/-- Every Cartesian square, not only a flat one, again exhibits a true
tower of projectivizations of the same total relative dimension. -/
theorem ProjectiveSheafTower.baseChange {T X : Scheme.{u}} {π : T ⟶ X} {n : ℕ}
    (H : ProjectiveSheafTower π n) {Z Y : Scheme.{u}} {l : Z ⟶ T} {q : Z ⟶ Y} {j : Y ⟶ X}
    (sq : IsPullback l q π j) : ProjectiveSheafTower q n := by
  induction H generalizing Z Y with
  | iso f =>
    have := sq.isIso_snd_of_isIso
    exact .iso q
  | bundle E n he =>
    let t := ChangeBase.cartesian j E (n+1) he
    let e := sq.isoPullback ≪≫ t.isoPullback.symm
    let p := projection ((Scheme.Modules.pullback j).obj E) (n+1) (HasLocalFrames.pullback j he)
    have hp : e.hom ≫ p = q := by
      change (sq.isoPullback.hom ≫ t.isoPullback.inv) ≫ _ = _
      rw [Category.assoc,t.isoPullback_inv_snd,sq.isoPullback_hom_snd]
    rw [← hp]
    simpa only [Nat.add_zero] using (ProjectiveSheafTower.comp (.iso e.hom)
      (.bundle ((Scheme.Modules.pullback j).obj E) n (HasLocalFrames.pullback j he)))
  | @comp T Y X f g v r F G ihf ihg =>
    let R := IsPullback.of_hasPullback j g
    let k := R.lift q (l ≫ f) (by rw [← sq.w,Category.assoc])
    have hk : k ≫ pullback.fst j g = q := R.lift_fst ..
    have L : IsPullback l k f (pullback.snd j g) := (sq.flip.of_right' R).flip
    rw [← hk]
    exact .comp (ihf L) (ihg R.flip)
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
