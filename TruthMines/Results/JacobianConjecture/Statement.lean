module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Tactic.FinCases

/-!
# Statements for the Planar Jacobian Conjecture at Degree Pair `(72, 108)`

Defines the bivariate polynomial and polynomial-Laurent (`L^{(1)} = K[x^{±1}, y]`) Jacobian
infrastructure, the reduced Newton polygons of GGHV Proposition 4.3, and the four settled
headline claims:

* `Claim.laurentJosephAndCentralTheoremUnconditional`
* `Claim.esquinaThreeDirectionUnconditional`
* `Claim.prop43PolynomialLaurentReductionAndPreInversionAbExclusion`
* `Claim.planarJacobianDegree72And108TwoCornerCaseOneExclusion`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.JacobianConjecture

open MvPolynomial

section MonomialsAndBracket

variable {R : Type*} [CommRing R]

/-- Bivariate exponent `(i, j) : Fin 2 →₀ ℕ` representing `x^i y^j`. -/
noncomputable def xyExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i, j]

/-- Coefficient of `x^i y^j` in `P : MvPolynomial (Fin 2) R`. -/
noncomputable def coeffXY (P : MvPolynomial (Fin 2) R) (i j : ℕ) : R :=
  P.coeff (xyExp i j)

/-- The planar Jacobian bracket `[P, Q] = P_x Q_y - P_y Q_x`. -/
noncomputable def jacobianBracket (P Q : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  pderiv (0 : Fin 2) P * pderiv (1 : Fin 2) Q - pderiv (1 : Fin 2) P * pderiv (0 : Fin 2) Q

/-- A pair `(P, Q)` of bivariate polynomials is a planar Keller pair if its Jacobian determinant is
an invertible constant. -/
def IsPlanarKellerPair (P Q : MvPolynomial (Fin 2) R) : Prop :=
  ∃ κ : Rˣ, jacobianBracket P Q = C (κ : R)

/-- Support containment of a bivariate polynomial inside a lattice region `S : ℕ → ℕ → Prop`. -/
def SupportedIn (S : ℕ → ℕ → Prop) (P : MvPolynomial (Fin 2) R) : Prop :=
  ∀ d ∈ P.support, S (d 0) (d 1)

end MonomialsAndBracket

/-- Lattice points of `conv{(0, 0), (1, 0), (8, 14), (8, 16), (0, 8)}` (Case 1 polygon `N(P)`,
61 lattice points). -/
def inCaseOnePolygonP (i j : ℕ) : Prop :=
  i ≤ 8 ∧ j ≤ i + 8 ∧ 2 * i ≤ j + 2

/-- Lattice points of `conv{(0, 0), (2, 1), (12, 21), (12, 24), (0, 12)}` (Case 1 polygon `N(Q)`,
125 lattice points). -/
def inCaseOnePolygonQ (i j : ℕ) : Prop :=
  i ≤ 12 ∧ j ≤ i + 12 ∧ 2 * i ≤ j + 3 ∧ i ≤ 2 * j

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
`(ρ, σ)`-face (`[GGV1]`, Notation 1.5 and Remark 1.6). -/
def cross (ρ σ : ℤ) (p : ℤ × ℕ) : ℤ :=
  ρ * (p.2 : ℤ) - σ * p.1

/-- Maximum `(ρ, σ)`-weight `v_{ρ,σ}(P)` of `P` (`0` when `P = 0`). -/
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
`(ρ, σ) × (a, b) = ρ b - σ a` (Notation 1.5 and Remark 1.6 of `arXiv:1401.1784`). -/
def IsFaceEndpoints (ρ σ : ℤ) (P : LaurentPolyY K) (st en : ℤ × ℤ) : Prop :=
  ∃ p_st ∈ (leadForm ρ σ P).coeff.support,
    (p_st.1, (p_st.2 : ℤ)) = st ∧
    ∃ p_en ∈ (leadForm ρ σ P).coeff.support,
      (p_en.1, (p_en.2 : ℤ)) = en ∧
      ∀ p ∈ (leadForm ρ σ P).coeff.support,
        cross ρ σ p_st ≤ cross ρ σ p ∧ cross ρ σ p ≤ cross ρ σ p_en

end FaceEndpoints

end LaurentPolyY

section LemaJosephDef

variable {K : Type*} [Field K]

/-- Recursive commutator sequence `G_0 := G`, `G_{i+1} := [G_i, P]`. -/
noncomputable def iteratedCommutator (P : LaurentPolyY K) : ℕ → LaurentPolyY K → LaurentPolyY K
  | 0, G => G
  | n + 1, G => LaurentPolyY.laurentBracket (iteratedCommutator P n G) P

end LemaJosephDef

/-- Primitive outward direction `dir(u, v) = (-v / gcd(u, v), u / gcd(u, v))` (`[GGV1]`, §1). -/
def primDir (v : ℤ × ℤ) : ℤ × ℤ :=
  (-v.2 / (Int.gcd v.1 v.2 : ℤ), v.1 / (Int.gcd v.1 v.2 : ℤ))

section LaurentShearAndInversion

open LaurentPolyY

variable {K : Type*} [Field K]

/-- Polynomial-Laurent `K`-algebra endomorphism `φ_{k, α}(x, y) = (x, y + α x^{-k})` on
`LaurentPolyY K` (`L^{(1)} = K[x^{±1}, y]`), realizing the negative-`x` shears `φ₂` and `φ₃` of
GGHV Proposition 4.3 at the actual Laurent-polynomial level. -/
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
At `c = 4`, `Φ_4(x, y) = (x^{-1}, x^4 y)` is the final Proposition 4.3 birational transformation
converting pre-inversion Laurent Keller pairs `[P₁, Q₁] = κ` into polynomial pairs `[P, Q] = -κ x^2`
(and at `c = 3`, `[Φ_3(P₁), Φ_3(Q₁)] = -κ x`), closing McCrary's open Laurent layer `R14`. -/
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

/-- Support containment of a Laurent polynomial `P : LaurentPolyY K` in `S : ℤ → ℕ → Prop`. -/
def LaurentSupportedIn {K : Type*} [Field K] (S : ℤ → ℕ → Prop) (P : LaurentPolyY K) : Prop :=
  ∀ p ∈ P.coeff.support, S p.1 p.2

/-- Exact lattice convex hull `conv{(-1, 0), (0, 0), (48, 14), (56, 16)}` of `N(P₁)` in `ℤ × ℕ`
for GGHV Proposition 4.3 Cases (a) and (b) prior to `Φ_4(x, y) = (x^{-1}, x^4 y)`. -/
def inPreInversionAbP (i : ℤ) (j : ℕ) : Prop :=
  4 * (j : ℤ) - i ≤ 8 ∧ 2 * i ≤ 7 * (j : ℤ) ∧ 7 * (j : ℤ) - 2 * i ≤ 2

/-- Exact lattice convex hull `conv{(0, 0), (2, 1), (72, 21), (84, 24)}` of `N(Q₁)` in `ℤ × ℕ`
for GGHV Proposition 4.3 Cases (a) and (b) prior to `Φ_4(x, y) = (x^{-1}, x^4 y)`. -/
def inPreInversionAbQ (i : ℤ) (j : ℕ) : Prop :=
  4 * (j : ℤ) - i ≤ 12 ∧ 2 * i ≤ 7 * (j : ℤ) ∧ 7 * (j : ℤ) - 2 * i ≤ 3 ∧ 2 * (j : ℤ) ≤ i

end TruthMines.JacobianConjecture

namespace TruthMines.Results.JacobianConjecture

open TruthMines.JacobianConjecture TruthMines.JacobianConjecture.LaurentPolyY

/-- **Unconditional Homogeneous Joseph (1975) Lemma 2.2 and `[GGV1]` Theorem 2.6 (`central`)**
(`arXiv:1401.1784`, Lemma 2.3 and Theorem 2.6; Joseph, *Amer. J. Math.* 97 (1975), Lemma 2.2;
discharging the open Wave 34–35 targets `Central26` and `JosephData` of McCrary,
`doi:10.5281/zenodo.24646113`):
over every characteristic-zero field `K` and every primitive `(ρ, σ) ∈ ℤ²` with `gcd(ρ, σ) = 1`
and `0 < ρ + σ`:
1. every Laurent Keller pair `[P, Q] = C c` (`c ≠ 0`) in `L^{(1)} = K[x^{±1}, y]` with
   `0 < v_{ρ,σ}(P)` admits `G₀ ∈ K[P, Q] \ {0}` and a nonzero `(ρ, σ)`-homogeneous `F ∈ L^{(1)}` of
   weight `ρ + σ` satisfying `[F, ℓ(P)] = ℓ(P)`, `[ℓ(G₀), ℓ(P)] * F = ℓ(G₀) * ℓ(P)`, polynomial
   preservation `F ∈ K[x, y]` whenever `P, Q ∈ K[x, y]`, endpoint alignment dichotomy (2)–(3),
   non-diagonal endpoints `st(P) ≁ (1, 1) ≁ en(P)` (4), and higher-commutator vanishing (5);
2. the positivity hypothesis `0 < v_{ρ,σ}(B)` in Homogeneous Joseph Lemma 2.2 is sharp (fails at
   `(ρ, σ) = (1, 1)` when `v_{1,1}(B) = -1 < 0`). -/
def Claim.laurentJosephAndCentralTheoremUnconditional : Prop :=
  (∀ (K : Type) [Field K] [CharZero K] (ρ σ : ℤ),
    Int.gcd ρ σ = 1 →
    0 < ρ + σ →
    ∀ (P Q : LaurentPolyY K) (c : K),
      0 < vWeight ρ σ P →
      c ≠ 0 →
      laurentBracket P Q = C c →
      ∃ G₀ ∈ Algebra.adjoin K ({P, Q} : Set (LaurentPolyY K)),
        G₀ ≠ 0 ∧
        ∃ F : LaurentPolyY K,
          F ≠ 0 ∧
          IsWeightedHomog ρ σ (ρ + σ) F ∧
          vWeight ρ σ F = ρ + σ ∧
          laurentBracket F (leadForm ρ σ P) = leadForm ρ σ P ∧
          laurentBracket (leadForm ρ σ G₀) (leadForm ρ σ P) * F =
            leadForm ρ σ G₀ * leadForm ρ σ P ∧
          (IsPolynomialSupport P → IsPolynomialSupport Q → IsPolynomialSupport F) ∧
          (∀ stP enP stF enF : ℤ × ℤ,
            IsFaceEndpoints ρ σ P stP enP → IsFaceEndpoints ρ σ F stF enF →
            (CollinearOrigin stP stF ∨ stF = (1, 1)) ∧
            (CollinearOrigin enP enF ∨ enF = (1, 1))) ∧
          (∀ stP enP : ℤ × ℤ, IsFaceEndpoints ρ σ P stP enP →
            stP.1 ≠ stP.2 ∧ enP.1 ≠ enP.2) ∧
          (∀ i : ℕ, 1 ≤ i →
            laurentBracket (leadForm ρ σ (iteratedCommutator P i G₀)) (leadForm ρ σ P) = 0)) ∧
  (∀ (K : Type) [Field K] [CharZero K],
    ∃ A B : LaurentPolyY K,
      A ≠ 0 ∧ B ≠ 0 ∧
      IsWeightedHomog 1 1 (-1) A ∧
      IsWeightedHomog 1 1 (-1) B ∧
      laurentBracket A B ≠ 0 ∧
      laurentBracket (laurentBracket A B) B = 0 ∧
      ¬ (laurentBracket A B ∣ A * B))

/-- **Unconditional `[GGV1]` Proposition 8.2(3) (`esquina(3)`) direction determination**
(`arXiv:1401.1784`, Proposition 8.2(3); discharging the carried `central(2)(3)(4)` and non-monomial
hypotheses of `esq3_dir_determination` in McCrary, `doi:10.5281/zenodo.24646113`):
over any characteristic-zero field `K`, for every Laurent Keller pair `[P, Q] = C c` (`c ≠ 0`) in
`L^{(1)} = K[x^{±1}, y]`, every integer `m ≥ 1`, and every `(a', b') ∈ ℤ²` with `0 ≤ b' < 3`,
`0 < 8 b' - 3 a'`, and `4 b' - a' < 4`, if `P` has face endpoints `(8 m, 3 m)` and `(m a', m b')`
in direction `primDir (8 - a', 3 - b')`, then `(a', b') ∈ {(5, 2), (2, 1), (-1, 0)}` and
`primDir (8 - a', 3 - b') = (-1, 3)`. -/
def Claim.esquinaThreeDirectionUnconditional : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (P Q : LaurentPolyY K) (c : K),
    c ≠ 0 →
    laurentBracket P Q = C c →
    ∀ (m a' b' : ℤ),
      1 ≤ m →
      0 ≤ b' →
      b' < 3 →
      0 < 8 * b' - 3 * a' →
      4 * b' - a' < 4 →
      IsFaceEndpoints (primDir (8 - a', 3 - b')).1 (primDir (8 - a', 3 - b')).2
        P (8 * m, 3 * m) (m * a', m * b') →
      (a' = 5 ∧ b' = 2 ∨ a' = 2 ∧ b' = 1 ∨ a' = -1 ∧ b' = 0) ∧
        primDir (8 - a', 3 - b') = (-1, 3)

/-- **Polynomial-Laurent GGHV Proposition 4.3 reduction and unconditional exclusion of
pre-inversion & pre-`φ₃` Cases (a)/(b) Laurent Keller pairs**
(`arXiv:2204.14178`, Proposition 4.3; closing the unformalized §4 polynomial-Laurent layer `R14`
and carried `k ≠ 2` premise of McCrary, `doi:10.5281/zenodo.24646113`):
over every characteristic-zero field `K`:
1. `Φ_c(x, y) = (x^{-1}, x^c y)` (`invPowAut c`) is an involutive `K`-algebra automorphism of
   `L^{(1)} = K[x^{±1}, y]` satisfying `[Φ_c(P₁), Φ_c(Q₁)] = -x^{c - 2} · Φ_c([P₁, Q₁])`;
2. for every Proposition 4.3 candidate `(a, b) ∈ {(24, 7), (17, 5), (10, 3), (3, 1)}`, primitive
   `(ρ, σ) ∈ 𝔙_{>0}`, and `k ≥ 1` with `{en(P₁), en(Q₁)} = {(-k, 0), (k + 1, 1)}`, shared-face
   orthogonality forces `k = 1`, `en(P₁) = (-1, 0)`, `en(Q₁) = (2, 1)`, and `(ρ, σ) = (-2, 7)`;
3. no Laurent Keller pair `[P₁, Q₁] = C κ` (`κ ≠ 0`) exists in the pre-inversion Cases (a)/(b)
   polygons `inPreInversionAbP/Q` with `P₁.coeff (48, 14) ≠ 0` and `P₁.coeff (56, 16) ≠ 0`, and no
   pre-`φ₃` Laurent Keller pair `[P₂, Q₂] = C κ` (`κ ≠ 0`) with `v_{-1,4}(P₂) = 8` and
   `ℓ_{-1,4}(P₂) = λ_P y^2 (x^4 y - α)^{14}` (`λ_P ≠ 0`, `α ≠ 0`) shears under `φ₃ = shearAut 4 α`
   into `inPreInversionAbP/Q`. -/
def Claim.prop43PolynomialLaurentReductionAndPreInversionAbExclusion : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    (∀ (c : ℤ) (P₁ Q₁ : LaurentPolyY K),
      invPowAut c (invPowAut c P₁) = P₁ ∧
      laurentBracket (invPowAut c P₁) (invPowAut c Q₁) =
        -monom (c - 2) 0 1 * invPowAut c (laurentBracket P₁ Q₁)) ∧
    (∀ (P₁ Q₁ : LaurentPolyY K) (ρ σ a b k : ℤ) (enP enQ : ℤ × ℤ),
      Int.gcd ρ σ = 1 →
      0 < ρ + σ →
      ((a, b) = (24, 7) ∨ (a, b) = (17, 5) ∨ (a, b) = (10, 3) ∨ (a, b) = (3, 1)) →
      1 ≤ k →
      ((enP = (-k, 0) ∧ enQ = (k + 1, 1)) ∨ (enP = (k + 1, 1) ∧ enQ = (-k, 0))) →
      IsFaceEndpoints ρ σ P₁ (2 * a, 2 * b) enP →
      IsFaceEndpoints ρ σ Q₁ (3 * a, 3 * b) enQ →
      k = 1 ∧ enP = (-1, 0) ∧ enQ = (2, 1) ∧ (ρ, σ) = (-2, 7)) ∧
    (¬ ∃ (P₁ Q₁ : LaurentPolyY K) (κ : K),
      κ ≠ 0 ∧
      LaurentSupportedIn inPreInversionAbP P₁ ∧
      LaurentSupportedIn inPreInversionAbQ Q₁ ∧
      P₁.coeff (48, 14) ≠ 0 ∧
      P₁.coeff (56, 16) ≠ 0 ∧
      laurentBracket P₁ Q₁ = C κ) ∧
    (¬ ∃ (P₂ Q₂ : LaurentPolyY K) (κ lamP α : K),
      κ ≠ 0 ∧
      lamP ≠ 0 ∧
      α ≠ 0 ∧
      laurentBracket P₂ Q₂ = C κ ∧
      vWeight (-1) 4 P₂ = 8 ∧
      leadForm (-1) 4 P₂ = C lamP * Y ^ 2 * (monom 4 1 1 - C α) ^ 14 ∧
      LaurentSupportedIn inPreInversionAbP (shearAut 4 α P₂) ∧
      LaurentSupportedIn inPreInversionAbQ (shearAut 4 α Q₂))

/-- **Two-corner Case 1 / pre-inversion Case (c) exclusion for `(72, 108)`**
(`arXiv:2204.14178`, Proposition 4.3, Case (1)): nonexistence over any characteristic-zero field
`K` of Case 1 solutions `[P, Q] = κ x^2` (`κ ≠ 0`) assuming only support containment in
`inCaseOnePolygonP/Q` and the two `φ₃`-forced right-edge corner conditions `coeffXY P 8 14 ≠ 0`
and `coeffXY P 8 16 ≠ 0` (equivalently, via `exists_preInversionC_laurentKeller_iff_caseOne`,
pre-inversion Case (c) Laurent Keller pairs in `L^{(1)}` without the unforced `(0, 0), (0, 8),
(0, 12)` vertex hypotheses of McCrary's 10-vertex `NewtonNFc`). -/
def Claim.planarJacobianDegree72And108TwoCornerCaseOneExclusion : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    ¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
        κ ≠ 0 ∧
        SupportedIn inCaseOnePolygonP P ∧
        SupportedIn inCaseOnePolygonQ Q ∧
        coeffXY P 8 14 ≠ 0 ∧
        coeffXY P 8 16 ≠ 0 ∧
        jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 ^ 2

end TruthMines.Results.JacobianConjecture
