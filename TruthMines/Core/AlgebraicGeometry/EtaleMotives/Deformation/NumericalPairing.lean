/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.DiagonalChowIntersection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperChowDegree
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RationalChowQuotient
public import Mathlib.LinearAlgebra.Quotient.Bilinear
/-! # Numerical equivalence for the genuine complementary intersection pairing
The product is the diagonal Gysin on integral cycles. Its degree is the
geometric pushforward to the field and is then extended to rational classes.
No finite-dimensionality, positivity or standard conjecture is assumed. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable (d : ℕ) [SmoothOfRelativeDimension d s]
variable [_root_.AlgebraicGeometry.IsNoetherian X]
local instance pairNoetherian : _root_.AlgebraicGeometry.IsNoetherian (pullback s s) :=
  noetherianOverField (pullback.fst s s ≫ s)

/-- Degree of the genuine integral intersection in two complementary dimensions. -/
def intersectionDegree (p q : ℤ) (h : p+q=d) :
    ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) q →+ ℤ :=
  (AddMonoidHom.compHom ((chowDegree s).comp (diagonalPull s d 0 (p+q) (by omega)))).comp
    (chowExterior s s p q)

def rationalDegreeRight {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (l : A →+ B →+ ℤ) : A →+ (ℚ ⊗[ℤ] B →ₗ[ℚ] ℚ) where
  toFun x := (((Int.castAddHom ℚ).comp (l x)).toIntLinearMap).liftBaseChange ℚ
  map_zero' := by
    apply ratMap_ext_one
    intro b
    simp
  map_add' a b := by
    apply ratMap_ext_one
    intro c
    simp

/-- The rational degree pairing on the actual rational Chow groups. -/
def rationalIntersectionDegree (p q : ℤ) (h : p+q=d) :
    RationalChowGroup (.ofField s) p →ₗ[ℚ] RationalChowGroup (.ofField s) q →ₗ[ℚ] ℚ :=
  (rationalDegreeRight (intersectionDegree s d p q h)).toIntLinearMap.liftBaseChange ℚ

@[simp] theorem rationalIntersectionDegree_tmul (p q : ℤ) (h : p+q=d)
    (c c' : ℚ) (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    rationalIntersectionDegree s d p q h (c ⊗ₜ a) (c' ⊗ₜ b) =
      c * c' * (intersectionDegree s d p q h a b : ℚ) := by
  simp [rationalIntersectionDegree,rationalDegreeRight,mul_assoc]

/-- Intersection degree is the residue-field-weighted degree of the actual zero-dimensional diagonal intersection. -/
theorem intersectionDegree_common (p q n : ℤ) (h : p+q=d)
    (e : n=p+q) (h' : n=0+d) (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    intersectionDegree s d p q h a b = chowDegree s (intersectionAt s d p q 0 n e h' a b) := by
  subst n
  rfl

/-- Symmetry of the geometric degree pairing, on integral classes. -/
theorem intersectionDegree_comm (p q : ℤ) (h : p+q=d) (h' : q+p=d)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    intersectionDegree s d p q h a b = intersectionDegree s d q p h' b a :=
  (intersectionDegree_common s d p q d h h.symm (by simp) a b).trans
    ((congrArg (chowDegree s) (intersection_comm s d p q 0 d h.symm h'.symm (by simp) a b)).trans
      (intersectionDegree_common s d q p d h' h'.symm (by simp) b a).symm)

/-- The two complementary dimensions give transposed rational pairings. -/
theorem rationalIntersectionDegree_comm (p q : ℤ) (h : p+q=d) (h' : q+p=d)
    (a : RationalChowGroup (.ofField s) p) (b : RationalChowGroup (.ofField s) q) :
    rationalIntersectionDegree s d p q h a b = rationalIntersectionDegree s d q p h' b a := by
  have m : rationalIntersectionDegree s d p q h = (rationalIntersectionDegree s d q p h').flip := by
    apply ratMap_ext_one
    intro z
    apply ratMap_ext_one
    intro w
    simp [LinearMap.flip_apply,intersectionDegree_comm s d p q h h' z w]
  exact DFunLike.congr_fun (DFunLike.congr_fun m a) b

/-- The numerical group in dimension p, displaying its complementary dimension q. -/
abbrev NumericalChowGroupAt (p q : ℤ) (h : p+q=d) :=
  RationalChowGroup (.ofField s) p ⧸ LinearMap.ker (rationalIntersectionDegree s d p q h)

private theorem transpose_degree (p q : ℤ) (h : p+q=d) (h' : q+p=d) :
    (rationalIntersectionDegree s d p q h).flip = rationalIntersectionDegree s d q p h' := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  exact rationalIntersectionDegree_comm s d p q h h' b a

/-- The geometric pairing descends on both sides, without choosing representatives. -/
def numericalDegreePairing (p q : ℤ) (h : p+q=d) (h' : q+p=d) :
    NumericalChowGroupAt s d p q h →ₗ[ℚ] NumericalChowGroupAt s d q p h' →ₗ[ℚ] ℚ :=
  (rationalIntersectionDegree s d p q h).liftQ₂ _ _ le_rfl
    (by rw [transpose_degree s d p q h h'])

@[simp] theorem numericalDegreePairing_mk (p q : ℤ) (h : p+q=d) (h' : q+p=d)
    (a : RationalChowGroup (.ofField s) p) (b : RationalChowGroup (.ofField s) q) :
    numericalDegreePairing s d p q h h' (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      rationalIntersectionDegree s d p q h a b := rfl

/-- The descended pairing has zero left and right radicals. This does not identify
either numerical group with the entire algebraic dual of the other. -/
theorem numericalDegreePairing_nondegenerate (p q : ℤ) (h : p+q=d) (h' : q+p=d) :
    (∀ a, (∀ b, numericalDegreePairing s d p q h h' a b = 0) → a = 0) ∧
    (∀ b, (∀ a, numericalDegreePairing s d p q h h' a b = 0) → b = 0) := by
  constructor
  · intro a
    induction a using Submodule.Quotient.induction_on with
    | _ a =>
      intro hz
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact LinearMap.ext (fun b ↦ hz (Submodule.Quotient.mk b))
  · intro b
    induction b using Submodule.Quotient.induction_on with
    | _ b =>
      intro hz
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply LinearMap.ext
      intro a
      exact (rationalIntersectionDegree_comm s d q p h' h b a).trans (hz (Submodule.Quotient.mk a))

/-- Dimension-p rational numerical classes: quotient by the radical of the
degree pairing with every complementary-dimensional Chow class. -/
abbrev NumericalChowGroup (p : ℤ) := NumericalChowGroupAt s d p (d-p) (by omega)

/-- Vanishing numerically is equivalent to testing on integral complementary classes;
testing on rational ones would give exactly the same condition. -/
theorem numericalClass_zero_iff (p : ℤ) (x : RationalChowGroup (.ofField s) p) :
    (Submodule.mkQ (LinearMap.ker (rationalIntersectionDegree s d p (d-p) (by omega))) x :
      NumericalChowGroup s d p) = 0 ↔
      ∀ b : ChowGroup (.ofField s) (d-p), rationalIntersectionDegree s d p (d-p) (by omega) x (1 ⊗ₜ[ℤ] b) = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,LinearMap.mem_ker]
  constructor
  · intro h b
    exact DFunLike.congr_fun h _
  · intro h
    exact ratMap_ext_one h

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
