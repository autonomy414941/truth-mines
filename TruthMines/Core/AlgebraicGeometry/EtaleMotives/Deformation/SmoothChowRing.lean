/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Algebra.DirectSum.Ring
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SmoothChowAssociativity
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SmoothChowUnit

/-! # The Chow ring of a smooth scheme
The component of codimension i is CH_(d-i) itself, with ordinary integer
coefficients. Homogeneous multiplication is the refined pullback of the
exterior product along the diagonal, and the ring unit is the fundamental
cycle of the whole scheme. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DirectSum

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
@[expose] public noncomputable section
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (d : ℕ)
  [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]

/-- The integral Chow group in codimension i, indexed using fixed dimension d. -/
def codimensionGroup (i : ℤ) := ChowGroup (.ofField s) ((d:ℤ)-i)

instance (i : ℤ) : AddCommGroup (codimensionGroup s d i) :=
  inferInstanceAs (AddCommGroup (ChowGroup (.ofField s) ((d:ℤ)-i)))

variable [SmoothOfRelativeDimension d s] [IsSeparated s] [QuasiCompact s]
attribute [local instance] squareNoetherian

/-- Multiplication with a displayed output codimension. -/
def codimensionMul (i j l : ℤ) (e : l=i+j) (x : codimensionGroup s d i) (y : codimensionGroup s d j) :
    codimensionGroup s d l :=
  intersectionAt s d (d-i) (d-j) (d-l) ((d-l)+d) (by omega) rfl x y

/-- The fundamental class transported to an equal dimension index. -/
def fundamentalAt (j : ℤ) (e : j=d) : ChowGroup (.ofField s) j :=
  e.symm ▸ smoothFundamentalClass s d

/-- The fundamental class in codimension zero. -/
def codimensionOne : codimensionGroup s d 0 := fundamentalAt s d (d-0) (sub_zero _)

private theorem unitAt_right (p j : ℤ) (e : j=d) (hp : p+d=p+j) (x : ChowGroup (.ofField s) p) :
    intersectionAt s d p j p (p+d) hp rfl x (fundamentalAt s d j e) = x := by
  subst j
  exact intersection_right_unit s d p x

private theorem unitAt_left (p j : ℤ) (e : j=d) (hp : p+d=j+p) (x : ChowGroup (.ofField s) p) :
    intersectionAt s d j p p (p+d) hp rfl (fundamentalAt s d j e) x = x := by
  subst j
  exact intersection_left_unit s d p x

private theorem codimension_mul_homogeneous (i j l : ℤ) (e : l=i+j)
    (x : codimensionGroup s d i) (y : codimensionGroup s d j) :
    GradedMonoid.mk (i+j) (codimensionMul s d i j (i+j) rfl x y) =
    GradedMonoid.mk l (codimensionMul s d i j l e x y) := by subst l; rfl

private theorem intersect_bilinear (p q r n : ℤ) (h : n=p+q) (h' : n=r+d) :
    ∃ F : ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) q →+ ChowGroup (.ofField s) r,
      ∀ x y, intersectionAt s d p q r n h h' x y = F x y := by
  subst n
  exact ⟨(AddMonoidHom.compHom (diagonalPull s d r (p+q) h')).comp (chowExterior s s p q),fun _ _ ↦ rfl⟩

instance : GradedMonoid.GOne (codimensionGroup s d) := ⟨codimensionOne s d⟩
instance : GradedMonoid.GMul (codimensionGroup s d) := ⟨fun {i j} ↦ codimensionMul s d i j (i+j) rfl⟩

private theorem homogeneous_one_right {i : ℤ} (x : codimensionGroup s d i) :
    codimensionMul s d i 0 i (add_zero i).symm x (codimensionOne s d) = x := by
  exact unitAt_right s d (d-i) (d-0) (sub_zero _) (by omega) x
private theorem homogeneous_one_left {i : ℤ} (x : codimensionGroup s d i) :
    codimensionMul s d 0 i i (zero_add i).symm (codimensionOne s d) x = x := by
  exact unitAt_left s d (d-i) (d-0) (sub_zero _) (by omega) x

/-- The ordinary integral intersection with its canonical commutative ring
structure on the direct sum of all codimensions. -/
instance intersectionGradedRing : DirectSum.GCommRing (codimensionGroup s d) where
  one_mul := by
    rintro ⟨i,x⟩
    exact (codimension_mul_homogeneous s d 0 i i (zero_add i).symm _ x).trans
      (congrArg (GradedMonoid.mk i) (homogeneous_one_left s d x))
  mul_one := by
    rintro ⟨i,x⟩
    exact (codimension_mul_homogeneous s d i 0 i (add_zero i).symm x _).trans
      (congrArg (GradedMonoid.mk i) (homogeneous_one_right s d x))
  mul_comm := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    refine (congrArg (GradedMonoid.mk (i+j)) ?_).trans ((codimension_mul_homogeneous s d j i (i+j) (add_comm _ _) y x).symm)
    exact intersection_comm s d (d-i) (d-j) (d-(i+j)) ((d-(i+j))+d) (by omega) (by omega) rfl x y
  mul_assoc := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩
    refine (codimension_mul_homogeneous s d (i+j) l (i+(j+l)) (add_assoc ..).symm _ z).trans ?_
    apply congrArg (GradedMonoid.mk (i+(j+l)))
    exact intersection_assoc s d (d-i) (d-j) (d-l) (d-(i+j)) (d-(j+l)) (d-(i+(j+l)))
      (by omega) (by omega) (by omega) (by omega) x y z
  zero_mul := by
    intro i j y
    obtain ⟨F,e⟩ := intersect_bilinear s d (d-i) (d-j) (d-(i+j)) ((d-(i+j))+d) (by omega) rfl
    exact (e 0 y).trans (DFunLike.congr_fun (map_zero F) y)
  mul_zero := by
    intro i j x
    obtain ⟨F,e⟩ := intersect_bilinear s d (d-i) (d-j) (d-(i+j)) ((d-(i+j))+d) (by omega) rfl
    exact (e x 0).trans (map_zero _)
  add_mul := by
    intro i j x y z
    obtain ⟨F,e⟩ := intersect_bilinear s d (d-i) (d-j) (d-(i+j)) ((d-(i+j))+d) (by omega) rfl
    exact ((e (x+y) z).trans (DFunLike.congr_fun (map_add F x y) z)).trans (congrArg₂ (·+·) (e x z).symm (e y z).symm)
  mul_add := by
    intro i j x y z
    obtain ⟨F,e⟩ := intersect_bilinear s d (d-i) (d-j) (d-(i+j)) ((d-(i+j))+d) (by omega) rfl
    exact ((e x (y+z)).trans (map_add (F x) y z)).trans (congrArg₂ (·+·) (e x y).symm (e x z).symm)
  natCast n := n • codimensionOne s d
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • codimensionOne s d
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by simp

/-- The integral Chow ring, with no properness assumption on the smooth scheme. -/
abbrev chowRing := ⨁ i : ℤ, codimensionGroup s d i

/-- Multiplication on individual graded summands is the geometric diagonal product. -/
theorem chowRing_of_mul (i j : ℤ) (x : codimensionGroup s d i) (y : codimensionGroup s d j) :
    DirectSum.of (codimensionGroup s d) i x * DirectSum.of (codimensionGroup s d) j y =
      DirectSum.of (codimensionGroup s d) (i+j) (codimensionMul s d i j (i+j) rfl x y) :=
  DirectSum.of_mul_of x y

/-- The unit is the integral fundamental class of the whole smooth scheme. -/
theorem chowRing_of_fundamental :
    DirectSum.of (codimensionGroup s d) 0 (codimensionOne s d) = (1 : chowRing s d) :=
  DirectSum.of_zero_one (codimensionGroup s d)
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
