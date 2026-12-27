module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Canonical Non-Split `(1, 3)` Smooth Quintic Del Pezzo Surfaces and Peyre's Constant

Every smooth quintic del Pezzo surface over `ℚ` of geometric blow-up type `(1, 3)` (Picard rank
`ρ(S) = 3`, blowing up `ℙ²_ℚ` at one `ℚ`-rational point `P₀` and one closed degree-3 point
`M₃ = {P₁, P₂, P₃}` in general linear position) admits a `ℚ`-rational conic bundle structure and is
isomorphic over `ℚ` via `PGL₃(ℚ) × PGL₂(ℚ)` to the explicit bidegree-`(2, 1)` normal form

`S_c : y₀ Q₀(x₀, x₁, x₂) + y₁ Q₁(c; x₀, x₁, x₂) = 0  ⊂  ℙ²_ℚ × ℙ¹_ℚ`,

where `Q₀(x) = x₁ x₂ - x₀²`, `Q₁(c; x) = x₀ x₂ + a₁ x₀² + a₂ x₀ x₁ + a₃ x₁²`, and
`f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³ ∈ ℤ[u, v]` (`c = (a₁, a₂, a₃)`) is an irreducible
monic binary cubic form over `ℚ` (`NoRatRoot c`), covering **both** cyclic cubic (`Gal = C₃`) and
non-abelian (`Gal = S₃`) splitting fields.

The projection `π₂ : S_c → ℙ²_ℚ` blows up the degree-4 finite étale subscheme `M = {Q₀ = Q₁ = 0}`
consisting of `P₀ = [0 : 0 : 1]` and `{[θ_i : 1 : θ_i²] : f_c(θ_i, 1) = 0}`, while `π₁ : S_c → ℙ¹_ℚ`
is a conic bundle with separable determinant binary cubic
`detCubic c (y₀, y₁) = 2 f_c(y₀, -y₁)`.

By Heath-Brown and Loughran (`arXiv:2506.02829`, Lemma 2.3(2)), the open complement `U_c ⊂ S_c` of
all ten geometric `(-1)`-curves is cut out by `(Q₀(x), Q₁(c; x)) ≠ (0, 0)` and `detCubic c y ≠ 0`.
Under `NoRatRoot c`, none of the nine geometric `(-1)`-curves other than `E₀ : x₀ = x₁ = 0` carries
any `ℚ`-rational point, and `offLines_iff_ne_zero` proves that `OffExceptional c x y` on `S_c(ℚ)`
is equivalent simply to `x₀ ≠ 0 ∨ x₁ ≠ 0`.
-/

open Finset Filter MeasureTheory
open scoped Topology Classical

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-- Integer coefficients `(a₁, a₂, a₃)` of the monic binary cubic form
`f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³`. -/
structure CubicCoeffs where
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  deriving DecidableEq

/-- Monic binary cubic form `f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³`. -/
def evalCubic (c : CubicCoeffs) (u v : ℤ) : ℤ :=
  u ^ 3 + c.a1 * u ^ 2 * v + c.a2 * u * v ^ 2 + c.a3 * v ^ 3

/-- Polynomial discriminant `Δ(f_c) = a₁² a₂² - 4 a₂³ - 4 a₁³ a₃ - 27 a₃² + 18 a₁ a₂ a₃`
of `f_c(t, 1) = t³ + a₁ t² + a₂ t + a₃`. -/
def discCubic (c : CubicCoeffs) : ℤ :=
  c.a1 ^ 2 * c.a2 ^ 2 - 4 * c.a2 ^ 3 - 4 * c.a1 ^ 3 * c.a3 -
    27 * c.a3 ^ 2 + 18 * c.a1 * c.a2 * c.a3

/-- Irreducibility over `ℚ` of the degree-3 binary form `f_c(u, v)`:
`f_c(u, v) ≠ 0` for every non-zero integer pair `(u, v) ∈ ℤ² \ {(0, 0)}`. -/
def NoRatRoot (c : CubicCoeffs) : Prop :=
  ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) → evalCubic c u v ≠ 0

/-- First quadratic form `Q₀(x₀, x₁, x₂) = x₁ x₂ - x₀²` defining the conic-bundle pencil on `ℙ²`. -/
def Q0 (x : ℤ × ℤ × ℤ) : ℤ :=
  x.2.1 * x.2.2 - x.1 ^ 2

/-- Second quadratic form `Q₁(c; x₀, x₁, x₂) = x₀ x₂ + a₁ x₀² + a₂ x₀ x₁ + a₃ x₁²` defining the
conic-bundle pencil on `ℙ²`. -/
def Q1 (c : CubicCoeffs) (x : ℤ × ℤ × ℤ) : ℤ :=
  x.1 * x.2.2 + c.a1 * x.1 ^ 2 + c.a2 * x.1 * x.2.1 + c.a3 * x.2.1 ^ 2

/-- Determinant binary cubic `C_c(y₀, y₁) = det(y₀ M₀ + y₁ M₁) = 2 f_c(y₀, -y₁)` of the `3 × 3`
symmetric Gram matrix of `2 (y₀ Q₀ + y₁ Q₁)`. -/
def detCubic (c : CubicCoeffs) (y : ℤ × ℤ) : ℤ :=
  2 * evalCubic c y.1 (-y.2)

/-- Primitivity of an integer triple `(x₀, x₁, x₂) ∈ ℤ³`. -/
def IsPrim3 (x : ℤ × ℤ × ℤ) : Prop :=
  Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) = 1

/-- Canonical sign normalization for projective points `[x₀ : x₁ : x₂] ∈ ℙ²(ℚ)`:
primitive in `ℤ³`, with the last nonzero coordinate strictly positive. -/
def IsCanon3 (x : ℤ × ℤ × ℤ) : Prop :=
  IsPrim3 x ∧ (0 < x.2.2 ∨ (x.2.2 = 0 ∧ (0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 < x.1))))

/-- Primitivity of an integer pair `(y₀, y₁) ∈ ℤ²`. -/
def IsPrim2 (y : ℤ × ℤ) : Prop :=
  Nat.gcd y.1.natAbs y.2.natAbs = 1

/-- Canonical sign normalization for projective points `[y₀ : y₁] ∈ ℙ¹(ℚ)`:
primitive in `ℤ²`, with the first nonzero coordinate strictly positive. -/
def IsCanon2 (y : ℤ × ℤ) : Prop :=
  IsPrim2 y ∧ (0 < y.1 ∨ (y.1 = 0 ∧ 0 < y.2))

/-- Projective `ℓ_∞` Weil height `H(x) = max(|x₀|, |x₁|, |x₂|)` on primitive triples. -/
def height3 (x : ℤ × ℤ × ℤ) : ℕ :=
  max x.1.natAbs (max x.2.1.natAbs x.2.2.natAbs)

/-- Projective `ℓ_∞` Weil height `H(y) = max(|y₀|, |y₁|)` on primitive pairs. -/
def height2 (y : ℤ × ℤ) : ℕ :=
  max y.1.natAbs y.2.natAbs

/-- Biprojective anticanonical height `H(x, y) = H(x) H(y)` on `S_c ⊂ ℙ² × ℙ¹`. -/
def biprojHeight (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)) : ℕ :=
  height3 p.1 * height2 p.2

/-- Defining bidegree-`(2, 1)` equation `y₀ Q₀(x) + y₁ Q₁(c; x) = 0` of `S_c`. -/
def OnSurface (c : CubicCoeffs) (x : ℤ × ℤ × ℤ) (y : ℤ × ℤ) : Prop :=
  y.1 * Q0 x + y.2 * Q1 c x = 0

/-- Open complement `U_c` of all ten geometric `(-1)`-curves on `S_c`
(Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.3(2)):
`(Q₀(x), Q₁(c; x)) ≠ (0, 0)` (off the 4 exceptional divisors above `M`) and `detCubic c y ≠ 0`
(off the 6 line components of the 3 singular conic fibers). -/
def OffExceptional (c : CubicCoeffs) (x : ℤ × ℤ × ℤ) (y : ℤ × ℤ) : Prop :=
  ¬ (Q0 x = 0 ∧ Q1 c x = 0) ∧ detCubic c y ≠ 0

/-- Enclosing integer box `[-N, N]³ × [-N, N]²` for `N = ⌊max 0 B⌋₊`. -/
def searchBox (B : ℝ) : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  let N : ℤ := Nat.floor (max 0 B)
  let I : Finset ℤ := Finset.Icc (-N) N
  (I ×ˢ (I ×ˢ I)) ×ˢ (I ×ˢ I)

/-- Rational points `([x], [y]) ∈ U_c(ℚ)` of anticanonical biprojective height `H(x) H(y) ≤ B`,
represented uniquely by canonical primitive pairs `(x, y)`. -/
def openPoints (c : CubicCoeffs) (B : ℝ) : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  (searchBox B).filter fun p =>
    IsCanon3 p.1 ∧ IsCanon2 p.2 ∧ OnSurface c p.1 p.2 ∧
      OffExceptional c p.1 p.2 ∧ (biprojHeight p : ℝ) ≤ B

/-- Peyre's effective-cone constant `α(S_c) = 5 / 24` for geometric blow-up type `(1, 3)`
(Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.6, noting their row-ordering correction to
Derenthal–Joyce–Teitler Table 8). -/
def alphaPeyre : ℝ :=
  5 / 24

/-- Real Tamagawa density `τ_∞(S_c)` on `S_c(ℝ)` with respect to the biprojective anticanonical
height `H(x) H(y)` (Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.9, equation (2.6)),
expressed on the affine chart `[u₀ : 1 : u₂] ∈ ℙ²(ℝ)` (`x₁ = 1`), where `Q₀(u₀, 1, u₂) = u₂ - u₀²`
and `Q₁(c; u₀, 1, u₂) = u₀ u₂ + a₁ u₀² + a₂ u₀ + a₃`. Both this `x₁ = 1` chart integral and
Heath-Brown and Loughran's `[1 : u₁ : u₂]` (`x₀ = 1`) chart integral `(2.6)` reduce by radial
integration to their chart-free surface integral `(1 / 2) ∫_{‖v‖_∞ ≤ 1} dv / h_Q(v)` (since
`{x₀ = 0}` and `{x₁ = 0}` have measure zero on `S_c(ℝ)`). -/
def tauInfty (c : CubicCoeffs) : ℝ :=
  ∫ u : ℝ × ℝ,
    (max (1 : ℝ) (max |u.1| |u.2|) *
      max |u.2 - u.1 ^ 2|
        |u.1 * u.2 + (c.a1 : ℝ) * u.1 ^ 2 + (c.a2 : ℝ) * u.1 + (c.a3 : ℝ)|)⁻¹

/-- Joint unimodularity (primitivity) in `(ℤ / mℤ)³`: `(x₀, x₁, x₂)` generates the unit ideal of
`ℤ / mℤ` (Heath-Brown and Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def UnimodularMod3 (m : ℕ) (x : ZMod m × ZMod m × ZMod m) : Prop :=
  ∃ a : ZMod m × ZMod m × ZMod m, a.1 * x.1 + a.2.1 * x.2.1 + a.2.2 * x.2.2 = 1

/-- Joint unimodularity (primitivity) in `(ℤ / mℤ)²`: `(y₀, y₁)` generates the unit ideal of
`ℤ / mℤ` (Heath-Brown and Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def UnimodularMod2 (m : ℕ) (y : ZMod m × ZMod m) : Prop :=
  ∃ a : ZMod m × ZMod m, a.1 * y.1 + a.2 * y.2 = 1

/-- Homogeneous jointly unimodular `(ℤ / mℤ)`-solutions on the integral model `𝒮_c ⊂ ℙ²_ℤ × ℙ¹_ℤ`
(Heath-Brown and Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def localSurfacePts (c : CubicCoeffs) (m : ℕ) :
    Finset ((ZMod m × ZMod m × ZMod m) × (ZMod m × ZMod m)) :=
  if hm : m = 0 then ∅
  else
    letI : NeZero m := ⟨hm⟩
    Finset.univ.filter fun p =>
      UnimodularMod3 m p.1 ∧ UnimodularMod2 m p.2 ∧
        p.2.1 * (p.1.2.1 * p.1.2.2 - p.1.1 ^ 2) +
          p.2.2 * (p.1.1 * p.1.2.2 + (c.a1 : ZMod m) * p.1.1 ^ 2 +
            (c.a2 : ZMod m) * p.1.1 * p.1.2.1 + (c.a3 : ZMod m) * p.1.2.1 ^ 2) = 0

/-- Projective point count `#𝒮_c(ℤ / mℤ) = φ(m)⁻² · #(localSurfacePts c m)` modulo `m`
(Heath-Brown and Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def fS (c : CubicCoeffs) (m : ℕ) : ℝ :=
  ((Nat.totient m : ℝ) ^ 2)⁻¹ * (#(localSurfacePts c m) : ℝ)

/-- `p`-adic Tamagawa factor `τ_p(S_c) = (1 - p⁻¹)³ lim_{k → ∞} f_S(p^k) p^{-2k}` with Artin
`L`-function convergence factor `(1 - p⁻¹)^{ρ(S_c)}` (`ρ(S_c) = 3`, Heath-Brown and Loughran,
`arXiv:2506.02829`, §2.4). -/
def tauAdic (c : CubicCoeffs) (p : ℕ) : ℝ :=
  limUnder atTop fun k : ℕ =>
    (1 - (p : ℝ)⁻¹) ^ 3 * (fS c (p ^ k) / ((p : ℝ) ^ (2 * k)))

/-- Ordered `p`-adic Tamagawa Euler product
`𝔖_{S_c} = lim_{N → ∞} ∏_{p ≤ N, p prime} τ_p(S_c)`.
(As classical geometric background not required by the Lean proof—see Heath-Brown and Loughran,
`arXiv:2506.02829`, §2.4—`S_c` is `ℚ`-rational, so `#H¹(ℚ, Pic S_{c,ℚ̄}) = 1` and
`Br(S_c)/Br(ℚ) = 0`, while `Pic(S_{c,ℚ̄}) ≅ ℤ² ⊕ ℤ[Hom_ℚ(K_c, ℚ̄)]` gives Artin `L`-function
`L(s, Pic S_{c,ℚ̄}) = ζ(s)² ζ_{K_c}(s)` for both `Gal(f_c) = C₃` and `Gal(f_c) = S₃`.) -/
def eulerProductAdic (c : CubicCoeffs) : ℝ :=
  limUnder atTop fun N : ℕ =>
    ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, tauAdic c p

/-- Peyre's Tamagawa leading constant
`c(S_c) = α(S_c) · τ_∞(S_c) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_c)`. -/
def peyreConstant (c : CubicCoeffs) : ℝ :=
  alphaPeyre * tauInfty c * eulerProductAdic c


/-- Involution on `IsCanon2` representing `[y₀ : y₁] ↦ [y₀ : -y₁]` in `ℙ¹(ℚ)`. -/
def canonNeg2 (y : ℤ × ℤ) : ℤ × ℤ :=
  if y.1 = 0 then (0, y.2) else (y.1, -y.2)

/-- Canonical `ℙ¹` sign normalization of any non-zero primitive pair `z ∈ ℤ²`. -/
def normalize2 (z : ℤ × ℤ) : ℤ × ℤ :=
  if 0 < z.1 ∨ (z.1 = 0 ∧ 0 < z.2) then z else (-z.1, -z.2)

/-- Canonical `ℙ²` sign normalization of any non-zero primitive triple `x ∈ ℤ³`. -/
def normalize3 (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if 0 < x.2.2 ∨ (x.2.2 = 0 ∧ (0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 < x.1))) then x
  else (-x.1, -x.2.1, -x.2.2)

/-- Homogeneous ternary quadratic form
`Q(x₀, x₁, x₂) = c₀₀ x₀² + c₁₁ x₁² + c₂₂ x₂² + c₀₁ x₀ x₁ + c₀₂ x₀ x₂ + c₁₂ x₁ x₂` over `ℚ`. -/
@[ext]
structure TernaryQuadRat where
  c00 : ℚ
  c11 : ℚ
  c22 : ℚ
  c01 : ℚ
  c02 : ℚ
  c12 : ℚ
  deriving DecidableEq

/-- Zero ternary quadratic form. -/
def TernaryQuadRat.zero : TernaryQuadRat :=
  ⟨0, 0, 0, 0, 0, 0⟩

/-- Linear combination `α Q_a + β Q_b` of two rational ternary quadratic forms. -/
def TernaryQuadRat.linComb (α : ℚ) (Q_a : TernaryQuadRat) (β : ℚ) (Q_b : TernaryQuadRat) :
    TernaryQuadRat where
  c00 := α * Q_a.c00 + β * Q_b.c00
  c11 := α * Q_a.c11 + β * Q_b.c11
  c22 := α * Q_a.c22 + β * Q_b.c22
  c01 := α * Q_a.c01 + β * Q_b.c01
  c02 := α * Q_a.c02 + β * Q_b.c02
  c12 := α * Q_a.c12 + β * Q_b.c12

/-- Evaluation of `Q : TernaryQuadRat` in any `ℚ`-algebra `R` (such as `ℚ` or a cubic field `K`). -/
def TernaryQuadRat.evalAlgebra (Q : TernaryQuadRat) {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : Fin 3 → R) : R :=
  algebraMap ℚ R Q.c00 * (x 0) ^ 2 +
    algebraMap ℚ R Q.c11 * (x 1) ^ 2 +
    algebraMap ℚ R Q.c22 * (x 2) ^ 2 +
    algebraMap ℚ R Q.c01 * (x 0) * (x 1) +
    algebraMap ℚ R Q.c02 * (x 0) * (x 2) +
    algebraMap ℚ R Q.c12 * (x 1) * (x 2)
/-- Symmetric `3 × 3` Gram matrix `G(Q)` satisfying `xᵀ G(Q) x = 2 Q(x)`. -/
def TernaryQuadRat.gramMatrix (Q : TernaryQuadRat) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2 * Q.c00, Q.c01, Q.c02;
     Q.c01, 2 * Q.c11, Q.c12;
     Q.c02, Q.c12, 2 * Q.c22]
/-- Canonical first quadratic form `Q₀(x) = x₁ x₂ - x₀²` over `ℚ`. -/
def canonicalQ0 : TernaryQuadRat :=
  ⟨-1, 0, 0, 0, 0, 1⟩

/-- Canonical second quadratic form `Q₁(c; x) = x₀ x₂ + a₁ x₀² + a₂ x₀ x₁ + a₃ x₁²` over `ℚ`. -/
def canonicalQ1 (c : CubicCoeffs) : TernaryQuadRat :=
  ⟨(c.a1 : ℚ), (c.a3 : ℚ), 0, (c.a2 : ℚ), 1, 0⟩

/-- Coercion of an integer triple `(x₀, x₁, x₂)` to `Fin 3 → ℚ`. -/
def intTripleToRat (x : ℤ × ℤ × ℤ) : Fin 3 → ℚ :=
  ![(x.1 : ℚ), (x.2.1 : ℚ), (x.2.2 : ℚ)]

/-- Coercion of an integer pair `(y₀, y₁)` to `Fin 2 → ℚ`. -/
def intPairToRat (y : ℤ × ℤ) : Fin 2 → ℚ :=
  ![(y.1 : ℚ), (y.2 : ℚ)]

/-- Determinant cubic `det(wy₀ G(Q_a) + wy₁ G(Q_b))` of a general rational conic pencil `(Q_a, Q_b)`. -/
def detPencil (Q_a Q_b : TernaryQuadRat) (wy : Fin 2 → ℚ) : ℚ :=
  (wy 0 • Q_a.gramMatrix + wy 1 • Q_b.gramMatrix).det

/-- Defining bidegree-`(2, 1)` surface equation `wy₀ Q_a(z) + wy₁ Q_b(z) = 0` in `ℙ²_ℚ × ℙ¹_ℚ`. -/
def OnPencilSurface (Q_a Q_b : TernaryQuadRat) (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ) : Prop :=
  wy 0 * Q_a.evalAlgebra z + wy 1 * Q_b.evalAlgebra z = 0

/-- Coordinate-independent open complement `U(Q_a, Q_b) ⊂ S(Q_a, Q_b)` of all ten geometric
`(-1)`-curves (Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.3(2)):
`(Q_a(z), Q_b(z)) ≠ (0, 0)` (off the four exceptional curves above the blown-up locus `M`) and
`detPencil Q_a Q_b wy ≠ 0` (off the six line components of the three singular conic fibers). -/
def OffPencilExceptional (Q_a Q_b : TernaryQuadRat) (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ) : Prop :=
  ¬ (Q_a.evalAlgebra z = 0 ∧ Q_b.evalAlgebra z = 0) ∧ detPencil Q_a Q_b wy ≠ 0
/-- A rational conic pencil `(Q_a, Q_b)` is of **non-split `(1, 3)` blow-up type** over a cubic
field `K / ℚ` (`Module.finrank ℚ K = 3`) with `ℚ`-rational base point `[v₀] ∈ ℙ²(ℚ)` and degree-`3`
closed point `[w] ∈ ℙ²(K)` when:
1. `v₀ ≠ 0` and `LinearIndependent ℚ w` (`[w]` lies on no `ℚ`-rational line in `ℙ²`, equivalently
   its three geometric conjugates in `ℙ²(ℚ̄)` are non-collinear and in general linear position with
   `[v₀]`);
2. `Q_a` and `Q_b` vanish at both `v₀` (over `ℚ`) and `w` (over `K`); and
3. `Q_a` and `Q_b` are `ℚ`-linearly independent (`α Q_a + β Q_b = 0 ⟹ α = β = 0`), so they span
   the `2`-dimensional pencil `H⁰(ℙ²_ℚ, ℐ_M(2))`. -/
structure IsOneThreePencil (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (v0 : Fin 3 → ℚ) (w : Fin 3 → K) (Q_a Q_b : TernaryQuadRat) : Prop where
  finrank_eq : Module.finrank ℚ K = 3
  v0_ne_zero : v0 ≠ 0
  w_linIndep : LinearIndependent ℚ w
  Qa_v0 : Q_a.evalAlgebra v0 = 0
  Qb_v0 : Q_b.evalAlgebra v0 = 0
  Qa_w : Q_a.evalAlgebra w = 0
  Qb_w : Q_b.evalAlgebra w = 0
  pencil_indep : ∀ α β : ℚ, TernaryQuadRat.linComb α Q_a β Q_b = TernaryQuadRat.zero →
    α = 0 ∧ β = 0
/-- Canonical primitive integer lift `(x₀, x₁, x₂) ∈ ℤ³` of a rational projective triple
`x : Fin 3 → ℚ`. -/
def ratToCanon3 (x : Fin 3 → ℚ) : ℤ × ℤ × ℤ :=
  let X0 : ℤ := (x 0).num * (((x 1).den * (x 2).den : ℕ) : ℤ)
  let X1 : ℤ := (x 1).num * (((x 0).den * (x 2).den : ℕ) : ℤ)
  let X2 : ℤ := (x 2).num * (((x 0).den * (x 1).den : ℕ) : ℤ)
  let g : ℤ := (Nat.gcd X0.natAbs (Nat.gcd X1.natAbs X2.natAbs) : ℤ)
  normalize3 (X0 / g, X1 / g, X2 / g)

/-- Canonical primitive integer lift `(y₀, y₁) ∈ ℤ²` of a rational projective pair
`y : Fin 2 → ℚ`. -/
def ratToCanon2 (y : Fin 2 → ℚ) : ℤ × ℤ :=
  let Y0 : ℤ := (y 0).num * ((y 1).den : ℤ)
  let Y1 : ℤ := (y 1).num * ((y 0).den : ℤ)
  let g : ℤ := (Nat.gcd Y0.natAbs Y1.natAbs : ℤ)
  normalize2 (Y0 / g, Y1 / g)

/-- Pulled-back normal-form `ℓ_∞` biprojective anticanonical height on a general `(1, 3)` pencil
under `(A, My) ∈ GL₃(ℚ) × GL₂(ℚ)`. -/
def pulledBackHeight (A : Matrix (Fin 3) (Fin 3) ℚ) (My : Matrix (Fin 2) (Fin 2) ℚ)
    (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ) : ℕ :=
  biprojHeight (ratToCanon3 (A.mulVec z), ratToCanon2 (My.mulVec wy))
/-- Canonical rational points on `U(Q_a, Q_b)(ℚ)` of pulled-back normal-form anticanonical height
`pulledBackHeight A My ≤ B`. -/
def openPencilSet (Q_a Q_b : TernaryQuadRat)
    (A : Matrix (Fin 3) (Fin 3) ℚ) (My : Matrix (Fin 2) (Fin 2) ℚ) (B : ℝ) :
    Set ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  {p | IsCanon3 p.1 ∧ IsCanon2 p.2 ∧
    OnPencilSurface Q_a Q_b (intTripleToRat p.1) (intPairToRat p.2) ∧
    OffPencilExceptional Q_a Q_b (intTripleToRat p.1) (intPairToRat p.2) ∧
    (pulledBackHeight A My (intTripleToRat p.1) (intPairToRat p.2) : ℝ) ≤ B}

/-- Concrete cyclic cubic (`Gal = C₃`, `Δ = 81 = 9²`) witness `f(u, v) = u³ - 3 u v² + v³`. -/
def exampleCyclicCubic : CubicCoeffs := ⟨0, -3, 1⟩

/-- Concrete non-abelian cubic (`Gal = S₃`, `Δ = -31`) witness `f(u, v) = u³ + u v² + v³`. -/
def exampleNonAbelianCubic : CubicCoeffs := ⟨0, 1, 1⟩

end QuinticDelPezzoOneThreeManin

namespace TruthMines.Results.QuinticDelPezzoOneThreeManin.Claim

open Filter Matrix _root_.QuinticDelPezzoOneThreeManin
open scoped Topology

/-- **Strict positivity of Peyre's Tamagawa constant**:
For every binary cubic coefficient triple `c` with `NoRatRoot c`, the real density `τ_∞(S_c)` and
the ordered prime-cutoff Euler product `lim_{N → ∞} ∏_{p ≤ N} τ_p(S_c)` (`eulerProductAdic c`)
converge unconditionally to strictly positive real numbers, so `0 < peyreConstant c`. -/
def peyreConstant_pos : Prop :=
  ∀ {c : CubicCoeffs} (_hc : NoRatRoot c), 0 < peyreConstant c

/-- **Quantitative Manin–Peyre asymptotic with `O_c(B (log B) log log B)` error term**
under the normal-form `ℓ_∞` biprojective anticanonical height:
For every binary cubic coefficient triple `c` with `NoRatRoot c`, there exists `C > 0` such that
for all `B ≥ 16`,
`|#(openPoints c B) - peyreConstant c · B · (log B)²| ≤ C · B · (log B) · log (log B)`. -/
def manin_peyre_error : Prop :=
  ∀ {c : CubicCoeffs} (_hc : NoRatRoot c),
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B →
      |(#(openPoints c B) : ℝ) - peyreConstant c * B * (Real.log B) ^ 2| ≤
        C * B * Real.log B * Real.log (Real.log B)

/-- **Manin–Peyre Conjecture for non-split `(1, 3)` smooth quintic del Pezzo surfaces `S_c`
under the normal-form `ℓ_∞` biprojective anticanonical height**:
For every binary cubic coefficient triple `c` with `NoRatRoot c`,
`#(openPoints c B) / (B (log B)²) → peyreConstant c` as `B → ∞`. -/
def manin_peyre_nonsplit_one_three_quintic_del_pezzo : Prop :=
  ∀ {c : CubicCoeffs} (_hc : NoRatRoot c),
    Tendsto (fun B : ℝ => (#(openPoints c B) : ℝ) / (B * (Real.log B) ^ 2))
      atTop (𝓝 (peyreConstant c))

/-- **Universal `(1, 3)` Conic-Bundle Pencil Manin–Peyre Theorem**. -/
def manin_peyre_general_one_three_pencil : Prop :=
  ∀
    {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {v0 : Fin 3 → ℚ} {w : Fin 3 → K} {Q_a Q_b : TernaryQuadRat}
    (_hp : IsOneThreePencil K v0 w Q_a Q_b),
    ∃ (c : CubicCoeffs) (θ : K) (A : Matrix (Fin 3) (Fin 3) ℚ) (My : Matrix (Fin 2) (Fin 2) ℚ)
      (C : ℝ),
      NoRatRoot c ∧
      0 < peyreConstant c ∧
      IsUnit A.det ∧
      IsUnit My.det ∧
      A.mulVec v0 = ![0, 0, 1] ∧
      (∃ μ : K, μ ≠ 0 ∧ (A.map (algebraMap ℚ K)).mulVec w = ![μ * θ, μ, μ * θ ^ 2]) ∧
      (∀ (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ),
        wy 0 * Q_a.evalAlgebra z + wy 1 * Q_b.evalAlgebra z =
          (My.mulVec wy) 0 * canonicalQ0.evalAlgebra (A.mulVec z) +
            (My.mulVec wy) 1 * (canonicalQ1 c).evalAlgebra (A.mulVec z)) ∧
      (∀ (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ),
        OffPencilExceptional Q_a Q_b z wy ↔
          OffPencilExceptional canonicalQ0 (canonicalQ1 c) (A.mulVec z) (My.mulVec wy)) ∧
      (∀ B : ℝ, (openPencilSet Q_a Q_b A My B).Finite) ∧
      0 < C ∧
      (∀ B : ℝ, 16 ≤ B →
        |((Nat.card (openPencilSet Q_a Q_b A My B) : ℕ) : ℝ) -
            peyreConstant c * B * (Real.log B) ^ 2| ≤
          C * B * Real.log B * Real.log (Real.log B)) ∧
      Tendsto (fun B : ℝ =>
          ((Nat.card (openPencilSet Q_a Q_b A My B) : ℕ) : ℝ) / (B * (Real.log B) ^ 2))
        atTop (𝓝 (peyreConstant c))

/-- Non-vacuity witness for a cyclic cubic (`Gal = C₃`, `Δ = 81 = 9²`). -/
def exampleCyclicCubic_manin_peyre : Prop :=
    discCubic exampleCyclicCubic = 9 ^ 2 ∧
    NoRatRoot exampleCyclicCubic ∧
    (∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K) (w : Fin 3 → K),
      IsOneThreePencil K (![0, 0, 1] : Fin 3 → ℚ) w
        canonicalQ0 (canonicalQ1 exampleCyclicCubic)) ∧
    0 < peyreConstant exampleCyclicCubic ∧
    Tendsto (fun B : ℝ =>
        (#(openPoints exampleCyclicCubic B) : ℝ) / (B * (Real.log B) ^ 2))
      atTop (𝓝 (peyreConstant exampleCyclicCubic))

/-- Non-vacuity witness for a non-abelian cubic (`Gal = S₃`, `Δ = -31`). -/
def exampleNonAbelianCubic_manin_peyre : Prop :=
    discCubic exampleNonAbelianCubic = -31 ∧
    ¬ IsSquare (discCubic exampleNonAbelianCubic) ∧
    NoRatRoot exampleNonAbelianCubic ∧
    (∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K) (w : Fin 3 → K),
      IsOneThreePencil K (![0, 0, 1] : Fin 3 → ℚ) w
        canonicalQ0 (canonicalQ1 exampleNonAbelianCubic)) ∧
    0 < peyreConstant exampleNonAbelianCubic ∧
    Tendsto (fun B : ℝ =>
        (#(openPoints exampleNonAbelianCubic B) : ℝ) / (B * (Real.log B) ^ 2))
      atTop (𝓝 (peyreConstant exampleNonAbelianCubic))

end TruthMines.Results.QuinticDelPezzoOneThreeManin.Claim
