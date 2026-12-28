module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Canonical Non-Split `(1, 1, 2)` Quintic Del Pezzo Surfaces and Peyre's Constant

For any non-square integer `d : ℤ` (`¬ IsSquare d`), let `S_d ⊂ ℙ²_ℚ × ℙ¹_ℚ` be the smooth
quintic del Pezzo surface of bidegree `(2, 1)` and blow-up type `(1, 1, 2)` (`ρ(S_d) = 4`) defined
by

`y₀ Q₀(x₀, x₁, x₂) + y₁ Q₁(x₀, x₁, x₂) = 0`,

where `Q₀(x) = x₀ x₁ - d x₂²` and `Q₁(x) = x₂ (x₀ - x₁)`. While Heath-Brown and Loughran
(`arXiv:2506.02829`, §2.1, Lemma 2.1) embed any smooth quintic del Pezzo surface admitting a conic
bundle structure as a general bidegree-`(2, 1)` divisor `y₀ Q₀(x) + y₁ Q₁(x) = 0` in `ℙ²_ℚ × ℙ¹_ℚ`,
`S_d` is the explicit `(1, 1, 2)` projective specialization obtained by moving the two `ℚ`-rational
blown-up points to `[1 : 0 : 0]` and `[0 : 1 : 0]` and the `ℚ(√d)`-conjugate pair to
`[±√d : ±√d : 1]`. The projection `π₂ : S_d → ℙ²_ℚ` blows up the degree-4 finite étale
subscheme `M = {Q₀ = Q₁ = 0}` consisting of `[1 : 0 : 0]`, `[0 : 1 : 0]`, and `[±√d : ±√d : 1]`,
while `π₁ : S_d → ℙ¹_ℚ` is a conic bundle with separable determinant cubic
`C(y₀, y₁) = 2 y₀ (d y₀² - y₁²)` (up to the fixed scalar factor from the `3 × 3` symmetric Gram
matrix).

By Heath-Brown and Loughran (`arXiv:2506.02829`, Lemma 2.3(2)), the open complement `U_d ⊂ S_d` of
all ten geometric `(-1)`-curves is cut out by `(Q₀(x), Q₁(x)) ≠ (0, 0)` and `C(y) ≠ 0`. On
canonical primitive integral projective representatives `([x₀ : x₁ : x₂], [y₀ : y₁])`, the
anticanonical height attached to `-K_{S_d} = O(1, 1)|_{S_d}` is the biprojective height
`H(x) H(y) = max(|x₀|, |x₁|, |x₂|) · max(|y₀|, |y₁|)`.

This module defines:
* `openPoints d B`: the finite set of canonical rational points in `U_d(ℚ)` of anticanonical
  biprojective height at most `B`, together with the arithmetic simplification
  `offLines_iff_pos_coords` showing that for `¬ IsSquare d` the open-complement condition on
  `S_d(ℚ)` is equivalent to `0 < x₂ ∧ 0 < y₀ ∧ x₀ ≠ x₁`.
* `alphaPeyre`, `tauInfty d`, `tauAdic d p`, `eulerProductAdic d`, and `peyreConstant d`: Peyre's
  effective-cone constant `α(S_d) = 1 / 24` (Heath-Brown–Loughran Lemma 2.6), the real Tamagawa
  density `τ_∞(S_d)` (Lemma 2.9), the `p`-adic Tamagawa factors
  `τ_p(S_d) = (1 - p⁻¹)⁴ lim_{k → ∞} f_S(p^k) p^{-2k}` (§2.4), and the full Peyre constant
  `c(S_d) = (1 / 24) τ_∞(S_d) lim_{N → ∞} ∏_{p ≤ N} τ_p(S_d)`.
-/

open Finset Filter MeasureTheory
open scoped Topology Classical

@[expose] public section

noncomputable section

namespace QuinticDelPezzoManin

/-- First quadratic form `Q₀(x₀, x₁, x₂) = x₀ x₁ - d x₂²` defining the pencil on `ℙ²`. -/
def Q0 (d : ℤ) (x : ℤ × ℤ × ℤ) : ℤ :=
  x.1 * x.2.1 - d * x.2.2 ^ 2

/-- Second quadratic form `Q₁(x₀, x₁, x₂) = x₂ (x₀ - x₁)` defining the pencil on `ℙ²`. -/
def Q1 (x : ℤ × ℤ × ℤ) : ℤ :=
  x.2.2 * (x.1 - x.2.1)

/-- Determinant binary cubic `C(y₀, y₁) = 2 y₀ (d y₀² - y₁²)` of the conic-bundle pencil
(its zero locus in `ℙ¹` is the singular-fiber locus). -/
def detCubic (d : ℤ) (y : ℤ × ℤ) : ℤ :=
  2 * y.1 * (d * y.1 ^ 2 - y.2 ^ 2)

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

/-- Biprojective anticanonical height `H(x, y) = H(x) H(y)` on `S_d ⊂ ℙ² × ℙ¹`. -/
def biprojHeight (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)) : ℕ :=
  height3 p.1 * height2 p.2

/-- Defining bidegree-`(2, 1)` equation `y₀ Q₀(x) + y₁ Q₁(x) = 0` of `S_d`. -/
def OnSurface (d : ℤ) (x : ℤ × ℤ × ℤ) (y : ℤ × ℤ) : Prop :=
  y.1 * Q0 d x + y.2 * Q1 x = 0

/-- Open complement `U_d` of all ten geometric `(-1)`-curves on `S_d`
(Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.3(2)):
`(Q₀(x), Q₁(x)) ≠ (0, 0)` (off the 4 exceptional divisors above `M`) and `detCubic d y ≠ 0`
(off the 6 components of the 3 singular conic fibers). -/
def OffExceptional (d : ℤ) (x : ℤ × ℤ × ℤ) (y : ℤ × ℤ) : Prop :=
  ¬ (Q0 d x = 0 ∧ Q1 x = 0) ∧ detCubic d y ≠ 0

/-- Enclosing integer box `[-N, N]³ × [-N, N]²` for `N = ⌊max 0 B⌋₊`. -/
def searchBox (B : ℝ) : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  let N : ℤ := Nat.floor (max 0 B)
  let I : Finset ℤ := Finset.Icc (-N) N
  (I ×ˢ (I ×ˢ I)) ×ˢ (I ×ˢ I)

/-- Rational points `([x], [y]) ∈ U_d(ℚ)` of anticanonical biprojective height `H(x) H(y) ≤ B`,
represented uniquely by canonical primitive pairs `(x, y)`. -/
def openPoints (d : ℤ) (B : ℝ) : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  (searchBox B).filter fun p =>
    IsCanon3 p.1 ∧ IsCanon2 p.2 ∧ OnSurface d p.1 p.2 ∧
      OffExceptional d p.1 p.2 ∧ (biprojHeight p : ℝ) ≤ B

/-- Peyre's effective-cone constant `α(S_d) = 1 / 24` for blow-up type `(1, 1, 2)`
(Derenthal–Joyce–Teitler Table 8; Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.6). -/
def alphaPeyre : ℝ :=
  1 / 24

/-- Real Tamagawa density `τ_∞(S_d)` on `S_d(ℝ)` with respect to the biprojective anticanonical
height `H(x) H(y)` (Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.9, equation (2.6),
in the affine chart `[u₀ : u₁ : 1] ∈ ℙ²(ℝ)` where `Q₀(u₀, u₁, 1) = u₀ u₁ - d` and
`Q₁(u₀, u₁, 1) = u₀ - u₁`). -/
def tauInfty (d : ℤ) : ℝ :=
  ∫ u : ℝ × ℝ,
    (max (1 : ℝ) (max |u.1| |u.2|) * max |u.1 * u.2 - (d : ℝ)| |u.1 - u.2|)⁻¹

/-- Joint unimodularity (primitivity) in `(ℤ / mℤ)³`: `(x₀, x₁, x₂)` generates the unit ideal of
`ℤ / mℤ` (equivalently `gcd(x₀, x₁, x₂, m) = 1`, Heath-Brown and Loughran, `arXiv:2506.02829`,
§2.4, equation (2.8)). -/
def UnimodularMod3 (m : ℕ) (x : ZMod m × ZMod m × ZMod m) : Prop :=
  ∃ a : ZMod m × ZMod m × ZMod m, a.1 * x.1 + a.2.1 * x.2.1 + a.2.2 * x.2.2 = 1

/-- Joint unimodularity (primitivity) in `(ℤ / mℤ)²`: `(y₀, y₁)` generates the unit ideal of
`ℤ / mℤ` (equivalently `gcd(y₀, y₁, m) = 1`, Heath-Brown and Loughran, `arXiv:2506.02829`,
§2.4, equation (2.8)). -/
def UnimodularMod2 (m : ℕ) (y : ZMod m × ZMod m) : Prop :=
  ∃ a : ZMod m × ZMod m, a.1 * y.1 + a.2 * y.2 = 1

/-- Coordinate-unit predicate in `(ℤ / mℤ)³` (equivalent to `UnimodularMod3 m x` whenever
`m = p^k` is a prime power with `k ≥ 1`). -/
def PrimMod3 (m : ℕ) (x : ZMod m × ZMod m × ZMod m) : Prop :=
  IsUnit x.1 ∨ IsUnit x.2.1 ∨ IsUnit x.2.2

/-- Coordinate-unit predicate in `(ℤ / mℤ)²` (equivalent to `UnimodularMod2 m y` whenever
`m = p^k` is a prime power with `k ≥ 1`). -/
def PrimMod2 (m : ℕ) (y : ZMod m × ZMod m) : Prop :=
  IsUnit y.1 ∨ IsUnit y.2

/-- Homogeneous jointly unimodular `(ℤ / mℤ)`-solutions on the integral model `𝒮_d ⊂ ℙ²_ℤ × ℙ¹_ℤ`
(Heath-Brown and Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def localSurfacePts (d : ℤ) (m : ℕ) :
    Finset ((ZMod m × ZMod m × ZMod m) × (ZMod m × ZMod m)) :=
  if hm : m = 0 then ∅
  else
    letI : NeZero m := ⟨hm⟩
    Finset.univ.filter fun p =>
      UnimodularMod3 m p.1 ∧ UnimodularMod2 m p.2 ∧
        p.2.1 * (p.1.1 * p.1.2.1 - (d : ZMod m) * p.1.2.2 ^ 2) +
          p.2.2 * (p.1.2.2 * (p.1.1 - p.1.2.1)) = 0

/-- Projective point count `#𝒮_d(ℤ / mℤ) = φ(m)⁻² · #(localSurfacePts d m)` modulo `m`
(for `m ≥ 1`, `(ℤ / mℤ)ˣ × (ℤ / mℤ)ˣ` acts freely on jointly unimodular pairs; Heath-Brown and
Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def fS (d : ℤ) (m : ℕ) : ℝ :=
  ((Nat.totient m : ℝ) ^ 2)⁻¹ * (#(localSurfacePts d m) : ℝ)

/-- `p`-adic Tamagawa factor `τ_p(S_d) = (1 - p⁻¹)⁴ lim_{k → ∞} f_S(p^k) p^{-2k}` with Artin
`L`-function convergence factor `(1 - p⁻¹)^{ρ(S_d)}` (`ρ(S_d) = 4`, Heath-Brown and Loughran,
`arXiv:2506.02829`, §2.4). -/
def tauAdic (d : ℤ) (p : ℕ) : ℝ :=
  limUnder atTop fun k : ℕ =>
    (1 - (p : ℝ)⁻¹) ^ 4 * (fS d (p ^ k) / ((p : ℝ) ^ (2 * k)))

/-- Ordered `p`-adic Tamagawa Euler product
`𝔖_{S_d} = lim_{N → ∞} ∏_{p ≤ N, p prime} τ_p(S_d)`
(Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.19). Let `χ_{K_d}` denote the primitive
quadratic Artin character of `K_d = ℚ(√d)` (`Pic(S_{d,ℚ̄}) ≅ ℤ³ ⊕ ℤ[Gal(K_d/ℚ)]`, so
`L(s, Pic S_{d,ℚ̄}) = ζ(s)⁴ L(s, χ_{K_d})` and `#H¹(ℚ, Pic S_{d,ℚ̄}) = 1`). The product is ordered by
increasing prime cutoff `N` because `τ_p(S_d) = 1 + χ_{K_d}(p) p⁻¹ + O(p⁻²)` for `p ∤ 4 |d|`
converges conditionally at `s = 1` via `L(1, χ_{K_d})`. With convergence factors `(1 - p⁻¹)⁴` inside
`τ_p(S_d)`, this ordered product absorbs `L(1, χ_{K_d})` across all primes (including `p ∣ 4 |d|`)
and equals Peyre's normalized Tamagawa product
`lim_{s → 1} (s - 1)⁴ L(s, Pic S_{d,ℚ̄}) · ∏_p L_p(1, Pic S_{d,ℚ̄})⁻¹ ω_p(S_d(ℚ_p))`.
(In `PadicDensity.lean`, conditional convergence is proved using the auxiliary modulus-`4 |d|`
Dirichlet character `χ_d`; since `tendsto_eulerProductAdic` multiplies and divides each prime factor
`τ_p(S_d)` by `(1 - χ_d(p) p⁻¹)`, the auxiliary factors cancel identically at every prime `p`, so
`eulerProductAdic d` is completely independent of the auxiliary modulus `4 |d|`.) -/
def eulerProductAdic (d : ℤ) : ℝ :=
  limUnder atTop fun N : ℕ =>
    ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, tauAdic d p

/-- Peyre's conjectural leading constant
`c(S_d) = α(S_d) · τ_∞(S_d) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_d)` (`Br(S_d) / Br(ℚ) = 0` by
`ℚ`-rationality of `S_d`). -/
def peyreConstant (d : ℤ) : ℝ :=
  alphaPeyre * tauInfty d * eulerProductAdic d

end QuinticDelPezzoManin

namespace TruthMines.Results.QuinticDelPezzoManin.Claim

open Filter _root_.QuinticDelPezzoManin
open scoped Topology

/-- **Strict positivity of Peyre's Tamagawa constant**:
For every non-square integer `d`, `0 < peyreConstant d`. -/
def peyreConstant_pos : Prop :=
  ∀ {d : ℤ} (_hd : ¬ IsSquare d), 0 < peyreConstant d

/-- **Quantitative Manin–Peyre asymptotic with `O_d(B (log B)² log log B)` error term**:
For every non-square integer `d`, there exists `C > 0` such that for all `B ≥ 16`,
`|#(openPoints d B) - peyreConstant d · B · (log B)³| ≤ C · B · (log B)² · log (log B)`. -/
def manin_peyre_error : Prop :=
  ∀ {d : ℤ} (_hd : ¬ IsSquare d),
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B →
      |(#(openPoints d B) : ℝ) - peyreConstant d * B * (Real.log B) ^ 3| ≤
        C * B * (Real.log B) ^ 2 * Real.log (Real.log B)

/-- **Manin–Peyre Conjecture for non-split `(1, 1, 2)` smooth quintic del Pezzo surfaces**:
For every non-square integer `d`,
`#(openPoints d B) / (B (log B)³) → peyreConstant d` as `B → ∞`. -/
def manin_peyre_nonsplit_quintic_del_pezzo : Prop :=
  ∀ {d : ℤ} (_hd : ¬ IsSquare d),
    Tendsto (fun B : ℝ => (#(openPoints d B) : ℝ) / (B * (Real.log B) ^ 3))
      atTop (𝓝 (peyreConstant d))

end TruthMines.Results.QuinticDelPezzoManin.Claim
