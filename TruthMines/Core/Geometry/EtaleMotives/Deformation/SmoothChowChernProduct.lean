/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ChowChernExterior
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.SmoothChowRing
/-! # Chern classes multiply in the actual smooth Chow ring
Capping the fundamental class gives the ordinary Chow class of a bundle.
Its geometric diagonal product with any cycle is the corresponding integral
Chern action on that cycle. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChernAction
open Projectivization Projectivization.Relative ProjectiveSpace ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
theorem gysinOn_chern (f : Y ⟶ X) (I : X.IdealSheafData) (J : Y.IdealSheafData) (e : J=I.comap f)
    (r : ℕ) (hr : LocallyRegularSequence I r) (s : Y ⟶ Spec (.of k))
    [AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (E : Y.Modules) (d : ℕ) (h : HasLocalFrames E d) (i : ℕ) (p n : ℤ) (hn : n=(p+i)+r)
    (x : fieldChow s n) :
    gysinOnAt f I J e r hr s p (p+r) rfl (chernAt E s d h i (p+r) n (by omega) x) =
      chernAt ((Scheme.Modules.pullback J.subschemeι).obj E) (J.subschemeι ≫ s) d
        (HasLocalFrames.pullback J.subschemeι h) i p (p+i) rfl
        (gysinOnAt f I J e r hr s (p+i) n hn x) := by
  subst J
  subst n
  exact refinedGysin_chowChern f I r hr s E d h i p x

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChernAction

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChernAction Projectivization Projectivization.Relative ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
    [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
    [AlgebraicGeometry.IsNoetherian X] (E : X.Modules) (b : ℕ) (h : HasLocalFrames E b)
local notation "j" => pullback.fst s s
local notation "t" => (j) ≫ s
local notation "Δ" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (Δ)
local notation "uZ" => (I).subschemeι ≫ (t)
local notation "v" => inv (Δ).toImage
local notation "EP" => (Scheme.Modules.pullback (j)).obj E
local notation "hP" => HasLocalFrames.pullback (j) h
attribute [local instance] squareNoetherian NormalDeformation.centerNoetherian

private theorem diagonalImage_first : (I).subschemeι ≫ j = v := by
  change (Δ).imageι ≫ j = v
  apply (cancel_epi (Δ).toImage).mp
  rw [← Category.assoc, (Δ).toImage_imageι, IsIso.hom_inv_id]
  simp

theorem diagonalPull_chern (i : ℕ) (p n : ℤ) (hn : n=(p+i)+d) (x : fieldChow (t) n) :
    diagonalPull s d p (p+d) rfl (chernAt (EP) (t) b (hP) i (p+d) n (by omega) x) =
      chernAt E s b h i p (p+i) rfl (diagonalPull s d (p+i) n hn x) := by
  let Z := (I).subschemeι
  let e' : (Scheme.Modules.pullback Z).obj (EP) ≅ (Scheme.Modules.pullback (v)).obj E :=
    ((Scheme.Modules.pullbackComp Z (j)).app E) ≪≫ eqToIso
      (congrArg (fun a ↦ (Scheme.Modules.pullback a).obj E) (diagonalImage_first s))
  let y := gysinOnAt (𝟙 _) (I) (I) (Scheme.IdealSheafData.comap_id (I)).symm d
    (locallyRegularSequence_diagonal s d) (t) (p+i) n hn x
  have H := gysinOn_chern (𝟙 _) (I) (I) (Scheme.IdealSheafData.comap_id (I)).symm d
    (locallyRegularSequence_diagonal s d) (t) (EP) b (hP) i p n hn x
  have C := chernAt_iso _ (uZ) b (HasLocalFrames.pullback Z (hP))
    (HasLocalFrames.pullback (v) h) e' i p (p+i) rfl y
  have D := chernAt_proper (v) E (uZ) s (image_over s) b h i p (p+i) rfl y
  exact ((congrArg (properChowPushOver (v) s (uZ) (image_over s) p) (H.trans C))).trans D

private theorem exterior_chern_at (i : ℕ) (p a q z w : ℤ) (ha : a=p+i) (hz : z=p+q)
    (hw : w=a+q) (x : fieldChow s a) (y : fieldChow s q) :
    chernAt (EP) (t) b (hP) i z w (by omega) (exteriorAt s a q w hw x y) =
      exteriorAt s p q z hz (chernAt E s b h i p a ha x) y := by
  subst a
  subst z
  subst w
  exact chowChern_exterior s s E b h i p q x y

/-- The same identity before specializing the first factor to [X]. -/
theorem intersection_chern_left (i : ℕ) (p a q l u : ℤ) (ha : a=p+i) (hu : u=l+i)
    (he : l+d=p+q) (x : fieldChow s a) (y : fieldChow s q) :
    intersectionAt s d p q l (l+d) he rfl (chernAt E s b h i p a ha x) y =
      chernAt E s b h i l u hu (intersectionAt s d a q u (u+d) (by omega) rfl x y) := by
  subst u
  change diagonalPull s d l (l+d) rfl (exteriorAt s p q (l+d) he (chernAt E s b h i p a ha x) y) = _
  rw [←exterior_chern_at s E b h i p a q (l+d) ((l+i)+d) ha he (by omega) x y]
  exact diagonalPull_chern s d E b h i l ((l+i)+d) rfl _

/-- The class in codimension i obtained by capping the fundamental cycle. -/
def geometricChernClass (i : ℕ) : codimensionGroup s d i :=
  chernAt E s b h i ((d:ℤ)-i) d (by omega) (smoothFundamentalClass s d)

/-- Intersection with the geometric Chern class is the original operation
on arbitrary cycles, not just on smooth or geometrically integral supports. -/
theorem intersection_geometricChern (i : ℕ) (p q : ℤ) (hq : q=p+i) (y : fieldChow s q) :
    intersectionAt s d ((d:ℤ)-i) q p (p+d) (by omega) rfl (geometricChernClass s d E b h i) y =
      chernAt E s b h i p q hq y := by
  unfold geometricChernClass
  rw [intersection_chern_left s d E b h i ((d:ℤ)-i) d q p q (by omega) hq (by omega)
    (smoothFundamentalClass s d) y,intersection_left_unit]

/-- In the integral direct sum ring multiplication by cᵢ(E) literally
acts by the i-th Chern operator on each homogeneous summand. -/
theorem chowRing_chern_mul (i : ℕ) (z : ℤ) (y : codimensionGroup s d z) :
    DirectSum.of (codimensionGroup s d) (i:ℤ) (geometricChernClass s d E b h i) *
      DirectSum.of (codimensionGroup s d) z y =
    DirectSum.of (codimensionGroup s d) ((i:ℤ)+z)
      (chernAt E s b h i ((d:ℤ)-(i+z)) ((d:ℤ)-z) (by omega) y) := by
  rw [chowRing_of_mul]
  exact congrArg (DirectSum.of (codimensionGroup s d) ((i:ℤ)+z))
    (intersection_geometricChern s d E b h i ((d:ℤ)-(i+z)) ((d:ℤ)-z) (by omega) y)

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
