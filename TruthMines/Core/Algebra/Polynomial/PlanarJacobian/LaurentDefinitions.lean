/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Tactic.Ring

/-!
# Polynomial-Laurent vocabulary for planar Jacobians

The actual additive monoid algebra on integer and natural exponents models
K[x±¹,y]. This module contains its two derivations, bracket, weighted homogeneous
components, ordered face endpoints, the polynomial-support predicate and coordinate shears.
These are the established definitions used by the planar Jacobian results.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Algebra.PlanarJacobian

/-- The bivariate polynomial-Laurent ring `L^{(1)} = K[x^{±1}, y]`, modeled as the additive
monoid algebra of `ℤ × ℕ` over `K`. By substituting `t = x^{1/l}`, any `L^{(l)} = K[x^{±1/l}, y]`
is isomorphic as a `K`-algebra to `LaurentPolyY K` with rescaled `x`-weight and bracket. -/
abbrev LaurentPolyY (K : Type*) [CommRing K] := AddMonoidAlgebra K (ℤ × ℕ)

namespace LaurentPolyY

section BasicAndDerivations

variable {K : Type*} [CommRing K]

/-- Monomial `c · x^i · y^j` in `LaurentPolyY K` (`i ∈ ℤ`, `j ∈ ℕ`). -/
noncomputable def monom (i : ℤ) (j : ℕ) (c : K) : LaurentPolyY K :=
  AddMonoidAlgebra.single (i, j) c

/-- Coordinate `y = x^0 y^1` in `LaurentPolyY K`. -/
noncomputable def Y : LaurentPolyY K := monom 0 1 1

/-- Scalar constant `c · x^0 y^0` in `LaurentPolyY K`. -/
noncomputable def C (c : K) : LaurentPolyY K := algebraMap K (LaurentPolyY K) c

/-- Partial derivative `∂/∂x` on `LaurentPolyY K` as a `K`-linear map. -/
noncomputable def pderivX : LaurentPolyY K →ₗ[K] LaurentPolyY K :=
  (Finsupp.lsum K fun p : ℤ × ℕ =>
    (LinearMap.id : K →ₗ[K] K).smulRight (monom (p.1 - 1) p.2 (p.1 : K))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- Partial derivative `∂/∂y` on `LaurentPolyY K` as a `K`-linear map. -/
noncomputable def pderivY : LaurentPolyY K →ₗ[K] LaurentPolyY K :=
  (Finsupp.lsum K fun p : ℤ × ℕ =>
    (LinearMap.id : K →ₗ[K] K).smulRight
      (if p.2 = 0 then 0 else monom p.1 (p.2 - 1) (p.2 : K))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- The Laurent Jacobian bracket `[P, Q] = P_x Q_y - P_y Q_x` on `LaurentPolyY K`. -/
noncomputable def laurentBracket (P Q : LaurentPolyY K) : LaurentPolyY K :=
  pderivX P * pderivY Q - pderivY P * pderivX Q

/-- Predicate asserting that `P : LaurentPolyY K` has no negative powers of `x`, i.e., lies in
the image of `K[x, y]`. -/
def IsPolynomialSupport (P : LaurentPolyY K) : Prop :=
  ∀ p ∈ P.coeff.support, 0 ≤ p.1

end BasicAndDerivations

section WeightedGrading

variable {K : Type*} [CommRing K]

/-- Integer weight `ρ i + σ j` of an exponent `p = (i, j) ∈ ℤ × ℕ`. -/
def weight (ρ σ : ℤ) (p : ℤ × ℕ) : ℤ :=
  ρ * p.1 + σ * (p.2 : ℤ)

/-- Cross product `(ρ, σ) × (i, j) = ρ j - σ i` ordering points counterclockwise along any
`(ρ, σ)`-face (`[GGV1]`, Notation 1.6 and Remark 1.7). -/
def cross (ρ σ : ℤ) (p : ℤ × ℕ) : ℤ :=
  ρ * (p.2 : ℤ) - σ * p.1

/-- Maximum `(ρ, σ)`-weight `v_{ρ,σ}(P)` of `P`. The empty-support convention is
`vWeight ρ σ 0 = 0`, rather than a value of negative infinity; use the nonzero
hypotheses of the weighted multiplicativity theorems. -/
noncomputable def vWeight (ρ σ : ℤ) (P : LaurentPolyY K) : ℤ :=
  if h : P.coeff.support.Nonempty then P.coeff.support.sup' h (weight ρ σ) else 0

/-- Homogeneous component of `P` of exact `(ρ, σ)`-weight `d`. -/
noncomputable def homogPart (ρ σ d : ℤ) (P : LaurentPolyY K) : LaurentPolyY K :=
  ∑ p ∈ P.coeff.support.filter (fun p => weight ρ σ p = d), monom p.1 p.2 (P.coeff p)

/-- The `(ρ, σ)`-leading form `ℓ_{ρ,σ}(P)` of `P`. -/
noncomputable def leadForm (ρ σ : ℤ) (P : LaurentPolyY K) : LaurentPolyY K :=
  homogPart ρ σ (vWeight ρ σ P) P

/-- Predicate that `P` is `(ρ, σ)`-homogeneous of weight `d`. -/
def IsWeightedHomog (ρ σ d : ℤ) (P : LaurentPolyY K) : Prop :=
  ∀ p ∈ P.coeff.support, weight ρ σ p = d

end WeightedGrading

section FaceEndpoints

variable {K : Type*} [Field K]

/-- Proportional (collinear with origin) relation `u ∼ v` on `ℤ × ℤ`, defined by vanishing cross
product `u.1 * v.2 = u.2 * v.1`. -/
def CollinearOrigin (u v : ℤ × ℤ) : Prop :=
  u.1 * v.2 = u.2 * v.1

/-- `IsFaceEndpoints ρ σ P st en` asserts that `st` and `en` are the starting and ending lattice
points of the `(ρ, σ)`-leading face `ℓ_{ρ,σ}(P)`, ordered by `[GGV1]`'s cross product
`(ρ, σ) × (a, b) = ρ b - σ a` (Notation 1.6 and Remark 1.7 of `arXiv:1401.1784v3`). -/
def IsFaceEndpoints (ρ σ : ℤ) (P : LaurentPolyY K) (st en : ℤ × ℤ) : Prop :=
  ∃ p_st ∈ (leadForm ρ σ P).coeff.support,
    (p_st.1, (p_st.2 : ℤ)) = st ∧
    ∃ p_en ∈ (leadForm ρ σ P).coeff.support,
      (p_en.1, (p_en.2 : ℤ)) = en ∧
      ∀ p ∈ (leadForm ρ σ P).coeff.support,
        cross ρ σ p_st ≤ cross ρ σ p ∧ cross ρ σ p ≤ cross ρ σ p_en

end FaceEndpoints

end LaurentPolyY

section LaurentShearAndInversion

open TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

variable {K : Type*} [Field K]

/-- Polynomial-Laurent `K`-algebra endomorphism `φ_{k, α}(x, y) = (x, y + α x^{-k})` on the actual polynomial-Laurent algebra `LaurentPolyY K`. -/
noncomputable def shearAut (k : ℤ) (α : K) : LaurentPolyY K →+* LaurentPolyY K :=
  AddMonoidAlgebra.liftNCRingHom (algebraMap K (LaurentPolyY K))
    { toFun := fun m =>
        monom (Multiplicative.toAdd m).1 0 (1 : K) *
          (Y + monom (-k) 0 α) ^ (Multiplicative.toAdd m).2
      map_one' := by
        change monom 0 0 (1 : K) * (Y + monom (-k) 0 α) ^ 0 = 1
        rw [pow_zero, mul_one]
        rfl
      map_mul' := fun a b => by
        let qa := Multiplicative.toAdd a
        let qb := Multiplicative.toAdd b
        change monom (qa.1 + qb.1) 0 (1 : K) * (Y + monom (-k) 0 α) ^ (qa.2 + qb.2) =
          (monom qa.1 0 (1 : K) * (Y + monom (-k) 0 α) ^ qa.2) *
            (monom qb.1 0 (1 : K) * (Y + monom (-k) 0 α) ^ qb.2)
        have hm : monom (qa.1 + qb.1) 0 (1 : K) =
            monom qa.1 0 (1 : K) * monom qb.1 0 (1 : K) := by
          unfold monom
          rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, zero_add, mul_one]
        rw [hm, pow_add]
        ring }
    (fun _ _ => Commute.all _ _)

/-- Birational inversion-shear `K`-algebra automorphism `Φ_c(x, y) = (x^{-1}, x^c y)` on
`LaurentPolyY K` (`L^{(1)} = K[x^{±1}, y]`), sending `x^i y^j ↦ x^{c j - i} y^j`.
 -/
noncomputable def invPowAut (c : ℤ) : LaurentPolyY K →+* LaurentPolyY K :=
  AddMonoidAlgebra.liftNCRingHom (algebraMap K (LaurentPolyY K))
    { toFun := fun m =>
        monom (c * ((Multiplicative.toAdd m).2 : ℤ) - (Multiplicative.toAdd m).1)
          (Multiplicative.toAdd m).2 (1 : K)
      map_one' := by
        change monom (c * (0 : ℤ) - 0) 0 (1 : K) = 1
        have h0 : c * (0 : ℤ) - 0 = 0 := by ring
        rw [h0]
        rfl
      map_mul' := fun a b => by
        let qa := Multiplicative.toAdd a
        let qb := Multiplicative.toAdd b
        change monom (c * (((qa.2 + qb.2 : ℕ) : ℤ)) - (qa.1 + qb.1)) (qa.2 + qb.2) (1 : K) =
          monom (c * (qa.2 : ℤ) - qa.1) qa.2 (1 : K) *
            monom (c * (qb.2 : ℤ) - qb.1) qb.2 (1 : K)
        unfold monom
        rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one]
        have hi : c * (((qa.2 + qb.2 : ℕ) : ℤ)) - (qa.1 + qb.1) =
            (c * (qa.2 : ℤ) - qa.1) + (c * (qb.2 : ℤ) - qb.1) := by
          push_cast; ring
        rw [hi] }
    (fun _ _ => Commute.all _ _)

end LaurentShearAndInversion

end TruthMines.Core.Algebra.PlanarJacobian
