/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Ring

/-!
# Unconditional Lindelöf Second Moment and Chirality Inversion for Cubic Twists of Cuspidal $\mathrm{GL}_2$ $L$-Functions over $\mathbb{Q}(\sqrt{-3})$

Let $F = \mathbb{Q}(\sqrt{-3})$ with ring of Eisenstein integers $\mathcal{O}_F = \mathbb{Z}[\omega]$
($\omega = (-1 + i\sqrt{3})/2$, $\omega^2 + \omega + 1 = 0$), norm $N(a + b\omega) = a^2 - ab + b^2$,
primary elements $c \equiv 1 \pmod{3}$, cubic residue symbol $\chi_c(m) = (m / c)_3$, and normalized
cubic Gauss sum
$$G(c) = \gamma_2(c) = N(c)^{-1/2} \sum_{d \bmod c} \left(\frac{d}{c}\right)_3
  \exp\!\left(2\pi i \operatorname{Tr}_{F/\mathbb{Q}}\!\left(\frac{d}{c\sqrt{-3}}\right)\right).$$

In *Optimal large sieve for fixed order characters* (`arXiv:2610.04045v1`, 2 October 2026,
Theorems 1.1–1.3), De Faveri established the optimal cubic large sieve
$\Theta_3(A, B) \ll_\varepsilon (AB)^\varepsilon (A + B + (AB)^{2/3})$ (matching the unconditional
$\mathrm{GL}_1$ lower bound $\gg_\varepsilon (AB)^{-\varepsilon}(A + B + (AB)^{2/3})$ of
De Faveri–Dunn–Hoffstein, `arXiv:2607.07911v2`, Theorem 1.1) and proved the $\mathrm{GL}_1$ cubic
second moment $\sum_{Na \le A, Nb \le B} \mu^2(ab) |L(1/2, \psi \chi_{ab^2})|^2 \ll_{\psi,\varepsilon} (AB)^{1+\varepsilon}$
using approximate-functional-equation length $(AB)^{1/2}$. For a cuspidal $\mathrm{GL}_2$
representation $\pi$ over $F$, however, $L(s, \pi \otimes \chi_u)$ has degree $2$ and conductor
$\asymp N(u)^2$, so its approximate functional equation has column scale $C \asymp U$, where the
optimal cubic large sieve yields only $U^{4/3+\varepsilon}$. Meanwhile, in *Criteria for the
quasi-Riemann hypothesis for automorphic $L$-functions* (`arXiv:2612.41354v1`, 24 December 2026,
§5.3, Problem 5.1, and Appendix B.1), Sono formulated the mean-square problem for positive-chirality
Hecke-twisted cubic Gauss sums $S_+(Z)$ ($j = +1$).

Via a coupled two-dimensional Poisson transfer on $\mathbb{Z}[\omega]$ (mapping Gauss-sum chirality
$j \mapsto -j - 1 \pmod 3$, which couples the pure moment $P = \mathcal{S}_0$ with the conjugate
Gauss-sum moment $B = \mathcal{S}_{-1}$) combined with cuspidal $\mathrm{GL}_2$ functional-equation
shortening ($b_{k+1} = b_k / (1 + b_k)$, $b_k = 1/k \to 0$), this module specifies:

1. **`Claim.coupledCubicMoments`**: Uniform-in-$C$ Lindelöf bound
   $P(M, C; \xi, \mathfrak{l}) \ll_{\pi, V, \varepsilon} (M C Q N\mathfrak{l})^\varepsilon Q M$,
   chirality-inverted Gauss-sum bound
   $B(M, C; \xi, \mathfrak{l}) \ll_{\pi, V, \varepsilon} (M C Q N\mathfrak{l})^\varepsilon (M + C Q)$
   (in particular $M_2(Z) + S_-(Z) \ll_{\pi, V, \varepsilon} Z^{1+\varepsilon}$, breaking the
   $Z^{4/3}$ cubic large-sieve wall where $\mathrm{GL}_1$ has $S_-(Z) \asymp Z^{4/3}$), and
   unequal-length positive-chirality bound $S_+(M, C) \ll_{\pi, V, \varepsilon} (MC)^\varepsilon (M^2 + C)$
   (beating Sono's $C^{7/6}$ threshold throughout $M \le C^{7/12 - \delta}$); and
2. **`Claim.cubicTwistCentralSecondMoment`**: The unconditional sharp Lindelöf central second moment
   $$\sum_{\substack{0 < Nu \le U \\ u \equiv 1 \pmod 3,\ \mu^2(u) = 1,\ (u, 3\mathfrak{n}_\pi) = 1}}
     \big|L(1/2, \pi \otimes \chi_u)\big|^2 \ll_{\pi, \varepsilon} U^{1+\varepsilon}$$
   for primary squarefree cubic twists of every admissible cuspidal $\mathrm{GL}_2$ family over
   $F = \mathbb{Q}(\sqrt{-3})$, together with non-vacuity (`Claim.admissibleExists`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.CuspidalCubicTwistMoment

open Complex
open scoped Classical

noncomputable section

/-! ## 1. The Eisenstein Integer Ring $\mathbb{Z}[\omega]$ and Cubic Gauss Sums -/

/-- The ring $\mathbb{Z}[\omega]$ of Eisenstein integers $a + b\omega$, where
$\omega = (-1 + i\sqrt{3})/2$ satisfies $\omega^2 = -1 - \omega$. -/
@[ext]
structure EisensteinInt : Type where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace EisensteinInt

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg EisensteinInt := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub EisensteinInt := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩
instance : NatCast EisensteinInt := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
instance : IntCast EisensteinInt := ⟨fun n => ⟨n, 0⟩⟩

instance : CommRing EisensteinInt where
  add := (· + ·)
  add_assoc x y z := by
    ext
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring
  zero := 0
  zero_add x := by
    ext
    · change 0 + x.a = x.a; ring
    · change 0 + x.b = x.b; ring
  add_zero x := by
    ext
    · change x.a + 0 = x.a; ring
    · change x.b + 0 = x.b; ring
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg x y := by
    ext
    · change x.a - y.a = x.a + -y.a; ring
    · change x.b - y.b = x.b + -y.b; ring
  zsmul := zsmulRec
  neg_add_cancel x := by
    ext
    · change -x.a + x.a = 0; ring
    · change -x.b + x.b = 0; ring
  add_comm x y := by
    ext
    · change x.a + y.a = y.a + x.a; ring
    · change x.b + y.b = y.b + x.b; ring
  mul := (· * ·)
  left_distrib x y z := by
    ext
    · change x.a * (y.a + z.a) - x.b * (y.b + z.b) =
        (x.a * y.a - x.b * y.b) + (x.a * z.a - x.b * z.b); ring
    · change x.a * (y.b + z.b) + x.b * (y.a + z.a) - x.b * (y.b + z.b) =
        (x.a * y.b + x.b * y.a - x.b * y.b) + (x.a * z.b + x.b * z.a - x.b * z.b); ring
  right_distrib x y z := by
    ext
    · change (x.a + y.a) * z.a - (x.b + y.b) * z.b =
        (x.a * z.a - x.b * z.b) + (y.a * z.a - y.b * z.b); ring
    · change (x.a + y.a) * z.b + (x.b + y.b) * z.a - (x.b + y.b) * z.b =
        (x.a * z.b + x.b * z.a - x.b * z.b) + (y.a * z.b + y.b * z.a - y.b * z.b); ring
  zero_mul x := by
    ext
    · change 0 * x.a - 0 * x.b = 0; ring
    · change 0 * x.b + 0 * x.a - 0 * x.b = 0; ring
  mul_zero x := by
    ext
    · change x.a * 0 - x.b * 0 = 0; ring
    · change x.a * 0 + x.b * 0 - x.b * 0 = 0; ring
  mul_assoc x y z := by
    ext
    · change (x.a * y.a - x.b * y.b) * z.a - (x.a * y.b + x.b * y.a - x.b * y.b) * z.b =
        x.a * (y.a * z.a - y.b * z.b) - x.b * (y.a * z.b + y.b * z.a - y.b * z.b); ring
    · change (x.a * y.a - x.b * y.b) * z.b + (x.a * y.b + x.b * y.a - x.b * y.b) * z.a -
          (x.a * y.b + x.b * y.a - x.b * y.b) * z.b =
        x.a * (y.a * z.b + y.b * z.a - y.b * z.b) + x.b * (y.a * z.a - y.b * z.b) -
          x.b * (y.a * z.b + y.b * z.a - y.b * z.b); ring
  one := 1
  one_mul x := by
    ext
    · change 1 * x.a - 0 * x.b = x.a; ring
    · change 1 * x.b + 0 * x.a - 0 * x.b = x.b; ring
  mul_one x := by
    ext
    · change x.a * 1 - x.b * 0 = x.a; ring
    · change x.a * 0 + x.b * 1 - x.b * 0 = x.b; ring
  natCast n := ⟨(n : ℤ), 0⟩
  natCast_zero := by ext <;> rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; ring
    · rfl
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := by ext <;> rfl
  intCast_negSucc n := by ext <;> rfl
  mul_comm x y := by
    ext
    · change x.a * y.a - x.b * y.b = y.a * x.a - y.b * x.b; ring
    · change x.a * y.b + x.b * y.a - x.b * y.b = y.a * x.b + y.b * x.a - y.b * x.b; ring

/-- The primitive cube root of unity $\omega \in \mathbb{Z}[\omega]$. -/
def omega : EisensteinInt := ⟨0, 1⟩

/-- The complex cube root of unity $\omega = (-1 + i\sqrt{3})/2 \in \mathbb{C}$. -/
def omegaComplex : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Canonical embedding $\mathbb{Z}[\omega] \hookrightarrow \mathbb{C}$. -/
def toComplex (z : EisensteinInt) : ℂ :=
  (z.a : ℂ) + (z.b : ℂ) * omegaComplex

/-- Algebraic norm $N_{\mathbb{Q}(\sqrt{-3})/\mathbb{Q}}(a + b\omega) = a^2 - ab + b^2 \in \mathbb{N}$. -/
def norm (z : EisensteinInt) : ℕ :=
  (z.a ^ 2 - z.a * z.b + z.b ^ 2).natAbs

/-- Primary normalization $c \equiv 1 \pmod{3}$ in $\mathbb{Z}[\omega]$. Every ideal of
$\mathbb{Z}[\omega]$ coprime to $3$ admits a unique primary generator. -/
def IsPrimary (c : EisensteinInt) : Prop :=
  c.a ≡ 1 [ZMOD 3] ∧ c.b ≡ 0 [ZMOD 3]

/-- Exact valuation $\operatorname{ord}_{\varpi}(c)$ of an irreducible $\varpi \in \mathbb{Z}[\omega]$
in a nonzero $c \in \mathbb{Z}[\omega]$. -/
def valuation (ϖ c : EisensteinInt) : ℕ :=
  ((Finset.range c.norm).filter (fun k => ϖ ^ (k + 1) ∣ c)).card

/-- Cubic residue symbol $(m / \varpi)_3 \in \{0, 1, \omega, \omega^2\}$ at a primary irreducible
$\varpi \in \mathbb{Z}[\omega]$, characterized by $(m / \varpi)_3 \equiv m^{(N(\varpi)-1)/3} \pmod{\varpi}$
for $\varpi \nmid m$ and $0$ for $\varpi \mid m$. -/
def primeCubicSymbol (m ϖ : EisensteinInt) : ℂ :=
  if ϖ ∣ m then 0
  else if ϖ ∣ (m ^ ((ϖ.norm - 1) / 3) - 1) then 1
  else if ϖ ∣ (m ^ ((ϖ.norm - 1) / 3) - omega) then omegaComplex
  else omegaComplex ^ 2

/-- Multiplicative cubic residue symbol $\chi_c(m) = (m / c)_3 = \prod_{\varpi \mid c} (m / \varpi)_3^{\operatorname{ord}_\varpi(c)}$
for $c \in \mathbb{Z}[\omega]$ coprime to $3$. -/
def cubicSymbol (m c : EisensteinInt) : ℂ :=
  if c = 0 then 0
  else ∏ᶠ ϖ ∈ {p : EisensteinInt | Irreducible p ∧ IsPrimary p ∧ p ∣ c},
    primeCubicSymbol m ϖ ^ valuation ϖ c

/-- Unnormalized cubic Gauss sum
$g(c) = \sum_{d \bmod c} (d / c)_3 \exp(2\pi i \operatorname{Tr}_{F/\mathbb{Q}}(d / (c\sqrt{-3})))$
matching Sono (`arXiv:2612.41354v1`, Appendix B.1). -/
def cubicGaussSum (c : EisensteinInt) : ℂ :=
  if c = 0 then 0
  else ∑ᶠ q : (EisensteinInt ⧸ Ideal.span ({c} : Set EisensteinInt)),
    let d := Quotient.out q
    cubicSymbol d c *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((2 : ℝ) * (toComplex d / (toComplex c * (Complex.I * (Real.sqrt 3 : ℂ)))).re : ℝ) : ℂ))

/-- Normalized cubic Gauss sum $G(c) = \gamma_2(c) = g(c) / \sqrt{N(c)}$ (`|G(c)| = 1` for
primary squarefree $c$). -/
def cubicGaussNorm (c : EisensteinInt) : ℂ :=
  cubicGaussSum c / (Real.sqrt (c.norm : ℝ) : ℂ)

/-- Gauss-sum chirality factor $G(c)^j$ for $j \in \{-1, 0, 1\}$, where $j = 0$ gives the pure
twist weight $1$, $j = -1$ gives the conjugate Gauss sum $\overline{G(c)}$, and $j = +1$ gives
Sono's positive-chirality Gauss sum $G(c)$. -/
def gaussFactor (j : ℤ) (c : EisensteinInt) : ℂ :=
  if j = 0 then 1
  else if j = 1 then cubicGaussNorm c
  else if j = -1 then starRingEnd ℂ (cubicGaussNorm c)
  else cubicGaussNorm c ^ j

end EisensteinInt

/-! ## 2. Cubic Twists and Admissible Cuspidal $\mathrm{GL}_2$ Twist Families over $\mathbb{Q}(\sqrt{-3})$ -/

/-- Smooth test weights $V \in C^\infty(\mathbb{R}, \mathbb{C})$ supported below a finite upper
cutoff $R > 0$ (covering both dyadic weights in $C_c^\infty((0, \infty))$ and Sono's flat-top
weights in Appendix B.1 with $V = 1$ on $[0, 1]$ and $V = 0$ on $[2, \infty)$). -/
def SmoothCutoff (V : ℝ → ℂ) : Prop :=
  ContDiff ℝ ⊤ V ∧ ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ x → V x = 0

/-- Data of a multiplicative cubic character on primary elements of $\mathbb{Z}[\omega]$ modulo a
nonzero modulus `mod`. -/
structure CubicTwist : Type where
  mod : EisensteinInt
  χ : EisensteinInt → ℂ

/-- The trivial character on primary elements of $\mathbb{Z}[\omega]$ (`mod = 1`). -/
def CubicTwist.trivial : CubicTwist where
  mod := 1
  χ c := if c.IsPrimary then 1 else 0

/-- The Kummer cubic character $c \mapsto \chi_c(u) = (u / c)_3$ attached to $u \in \mathbb{Z}[\omega]$. -/
def kummerTwist (u : EisensteinInt) : CubicTwist where
  mod := u
  χ c := EisensteinInt.cubicSymbol u c

/-- Algebraic axioms of a cubic ray character on primary elements of $\mathbb{Z}[\omega]$ modulo
`ψ.mod` (corresponding bijectively to finite-order cubic Hecke characters of $\mathbb{Q}(\sqrt{-3})$
of trivial infinity type). -/
structure CubicTwist.Valid (ψ : CubicTwist) : Prop where
  mod_ne_zero : ψ.mod ≠ 0
  map_one : ψ.χ 1 = 1
  mul_primary : ∀ c₁ c₂ : EisensteinInt,
    c₁.IsPrimary → c₂.IsPrimary → ψ.χ (c₁ * c₂) = ψ.χ c₁ * ψ.χ c₂
  cubic_coprime : ∀ c : EisensteinInt, c.IsPrimary →
    IsRelPrime c ψ.mod → ψ.χ c ^ 3 = 1
  zero_noncoprime : ∀ c : EisensteinInt, c.IsPrimary →
    ¬ IsRelPrime c ψ.mod → ψ.χ c = 0
  periodic : ∀ c₁ c₂ : EisensteinInt,
    c₁.IsPrimary → c₂.IsPrimary → ψ.mod ∣ (c₁ - c₂) → ψ.χ c₁ = ψ.χ c₂

/-- Primitivity of a cubic character on primary elements: no strict divisor of `ψ.mod` is a period
on primary elements coprime to `ψ.mod`. -/
def CubicTwist.IsPrimitive (ψ : CubicTwist) : Prop :=
  ∀ d : EisensteinInt, d ∣ ψ.mod →
    (∀ c₁ c₂ : EisensteinInt, c₁.IsPrimary → c₂.IsPrimary →
      IsRelPrime c₁ ψ.mod → IsRelPrime c₂ ψ.mod →
      d ∣ (c₁ - c₂) → ψ.χ c₁ = ψ.χ c₂) →
    ψ.mod ∣ d

/-- Analytic and Euler-product data of a unitary cuspidal $\mathrm{GL}_2(\mathbb{A}_F)$ twist family
over $F = \mathbb{Q}(\sqrt{-3})$ across cubic ray characters (modeled in unitary normalization
following `TruthMines.Results.HybridDensity.Family`). -/
structure CuspidalCubicFamily : Type where
  level : EisensteinInt
  a : EisensteinInt → ℂ
  central : EisensteinInt → ℂ
  aTwist : CubicTwist → EisensteinInt → ℂ
  localThree : CubicTwist → Fin 2 → ℂ
  archShift : Fin 2 → ℂ
  conductor : CubicTwist → ℝ
  root : CubicTwist → ℂ
  Λ : CubicTwist → ℂ → ℂ

/-- Recover the standard global twisted $L$-function $L(s, \pi \otimes \psi)$ from its entire
completion $\Lambda(s, \pi \otimes \psi)$ at the single complex place of $\mathbb{Q}(\sqrt{-3})$. -/
def CuspidalCubicFamily.L (F : CuspidalCubicFamily) (ψ : CubicTwist) (s : ℂ) : ℂ :=
  F.Λ ψ s * (F.conductor ψ : ℂ) ^ (-s / 2) *
    ∏ j : Fin 2, (Complex.Gammaℂ (s + F.archShift j))⁻¹

/-- Standard $\mathrm{GL}_2$ Euler-product, Kim–Sarnak/Blomer–Brumley Satake bound ($\theta < 1/6$),
Rankin–Selberg prime-square log-log bound, entire completion, and unitary functional-equation
axioms for cubic twists over $F = \mathbb{Q}(\sqrt{-3})$. No Ramanujan–Petersson hypothesis,
zero-free hypothesis, or cubic-sieve input is assumed. -/
structure CuspidalCubicFamily.Admissible (F : CuspidalCubicFamily) : Prop where
  level_ne_zero : F.level ≠ 0
  a_one : F.a 1 = 1
  mult_a : ∀ c₁ c₂ : EisensteinInt,
    c₁.IsPrimary → c₂.IsPrimary → IsRelPrime c₁ c₂ → F.a (c₁ * c₂) = F.a c₁ * F.a c₂
  hecke_good : ∀ ϖ : EisensteinInt,
    Irreducible ϖ → ϖ.IsPrimary → IsRelPrime ϖ (3 * F.level) →
      ‖F.central ϖ‖ = 1 ∧
      ∀ r : ℕ, F.a (ϖ ^ (r + 2)) =
        F.a ϖ * F.a (ϖ ^ (r + 1)) - F.central ϖ * F.a (ϖ ^ r)
  satake_bound : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 / 6 ∧
    (∀ ϖ : EisensteinInt, Irreducible ϖ → ϖ.IsPrimary → IsRelPrime ϖ (3 * F.level) →
      ∃ α β : ℂ, α + β = F.a ϖ ∧ α * β = F.central ϖ ∧
        ‖α‖ ≤ (ϖ.norm : ℝ) ^ θ ∧ ‖β‖ ≤ (ϖ.norm : ℝ) ^ θ) ∧
    (∀ ψ : CubicTwist, ψ.Valid → ψ.IsPrimitive →
      (∀ j : Fin 2, ‖F.localThree ψ j‖ ≤ (3 : ℝ) ^ θ) ∧
      ∀ ϖ : EisensteinInt, Irreducible ϖ → ϖ.IsPrimary → ¬ IsRelPrime ϖ (3 * F.level) →
        ∃ α β : ℂ, ‖α‖ ≤ (ϖ.norm : ℝ) ^ θ ∧ ‖β‖ ≤ (ϖ.norm : ℝ) ^ θ ∧
          F.aTwist ψ ϖ = α + β ∧
          ∀ r : ℕ, F.aTwist ψ (ϖ ^ (r + 2)) =
            (α + β) * F.aTwist ψ (ϖ ^ (r + 1)) - (α * β) * F.aTwist ψ (ϖ ^ r))
  mean_square : ∃ (A₀ : ℝ) (m₀ : ℕ), 1 ≤ A₀ ∧
    ∀ X : ℝ, 2 ≤ X → ∀ S : Finset EisensteinInt,
      (∀ c ∈ S, c.IsPrimary ∧ (c.norm : ℝ) ≤ X) →
      (∑ c ∈ S, ‖F.a c‖ ^ 2) ≤ A₀ * X * (Real.log X) ^ m₀
  prime_square_loglog : ∃ B₀ : ℝ, 1 ≤ B₀ ∧
    ∀ X : ℝ, 3 ≤ X → ∀ S : Finset EisensteinInt,
      (∀ ϖ ∈ S, Irreducible ϖ ∧ ϖ.IsPrimary ∧ (ϖ.norm : ℝ) ≤ X) →
      (∑ ϖ ∈ S, ‖F.a ϖ‖ ^ 2 / (ϖ.norm : ℝ)) ≤ B₀ * (1 + Real.log (Real.log X))
  twist_one : ∀ ψ : CubicTwist, ψ.Valid → ψ.IsPrimitive → F.aTwist ψ 1 = 1
  twist_mult : ∀ ψ : CubicTwist, ψ.Valid → ψ.IsPrimitive →
    ∀ c₁ c₂ : EisensteinInt, c₁.IsPrimary → c₂.IsPrimary → IsRelPrime c₁ c₂ →
      F.aTwist ψ (c₁ * c₂) = F.aTwist ψ c₁ * F.aTwist ψ c₂
  twist_good : ∀ ψ : CubicTwist, ψ.Valid → ψ.IsPrimitive →
    ∀ c : EisensteinInt, c.IsPrimary → IsRelPrime c (3 * F.level) →
      F.aTwist ψ c = F.a c * ψ.χ c
  arch_bound : ∀ j : Fin 2, -1 / 2 < (F.archShift j).re
  conductor_bound : ∃ A₁ : ℝ, 1 ≤ A₁ ∧
    ∀ ψ : CubicTwist, ψ.Valid → ψ.IsPrimitive →
      1 ≤ F.conductor ψ ∧ F.conductor ψ ≤ A₁ * (ψ.mod.norm : ℝ) ^ 2
  entire : ∀ ψ : CubicTwist, ψ.Valid → ψ.IsPrimitive → Differentiable ℂ (F.Λ ψ)
  finiteOrder : ∀ ψ : CubicTwist, ψ.Valid → ψ.IsPrimitive →
    ∃ (b : ℝ) (m : ℕ), 0 < b ∧
      ∀ s : ℂ, ‖F.Λ ψ s‖ ≤ Real.exp (b * (1 + ‖s‖) ^ m)
  series : ∀ ψ : CubicTwist, ψ.Valid → ψ.IsPrimitive →
    ∀ s : ℂ, 1 < s.re →
      HasSum
        (fun c : {z : EisensteinInt // z.IsPrimary} =>
          F.aTwist ψ c.1 / ((c.1.norm : ℂ) ^ s))
        (F.L ψ s * ∏ j : Fin 2, (1 - F.localThree ψ j * (3 : ℂ) ^ (-s)))
  unit_root : ∀ ψ : CubicTwist, ψ.Valid → ψ.IsPrimitive → ‖F.root ψ‖ = 1
  reflection : ∀ ψ : CubicTwist, ψ.Valid → ψ.IsPrimitive →
    ∀ s : ℂ, F.Λ ψ s = F.root ψ * starRingEnd ℂ (F.Λ ψ (1 - starRingEnd ℂ s))

/-! ## 3. Bilinear Cubic-Twist Moments and Main Unconditional Claims -/

/-- Individual $m$-th row sum over primary squarefree moduli $c \equiv 1 \pmod 3$ coprime to
$3 \cdot \mathrm{level} \cdot \mathfrak{l}$ with Gauss-sum chirality $j \in \{-1, 0, 1\}$,
auxiliary cubic character $\xi$, and smooth weight $V(Nc / C)$:
$$\mathcal{R}_j(m; C, \xi, \mathfrak{l}) =
  \sum_{\substack{c \equiv 1 \pmod 3,\ \mu^2(c) = 1 \\ (c, 3\mathfrak{n}_\pi \mathfrak{l}) = 1}}
  \frac{\lambda_\pi(c)\, G(c)^j\, \xi(c)\, \chi_c(m)}{\sqrt{Nc}}\, V\!\left(\frac{Nc}{C}\right).$$ -/
def cubicRowSum (F : CuspidalCubicFamily) (j : ℤ) (V : ℝ → ℂ)
    (ξ : CubicTwist) (l : EisensteinInt) (C : ℝ) (m : EisensteinInt) : ℂ :=
  ∑' c : EisensteinInt,
    if c.IsPrimary ∧ Squarefree c ∧ IsRelPrime c (3 * F.level * l) then
      (F.a c * EisensteinInt.gaussFactor j c * ξ.χ c * EisensteinInt.cubicSymbol m c /
        (Real.sqrt (c.norm : ℝ) : ℂ)) * V ((c.norm : ℝ) / C)
    else 0

/-- Mean-square bilinear cubic-twist moment
$\mathcal{S}_j(M, C; \xi, \mathfrak{l}) = \sum_{0 < Nm \le M} |\mathcal{R}_j(m; C, \xi, \mathfrak{l})|^2$,
specializing at $j = 0$ to the pure moment $P(M, C; \xi, \mathfrak{l})$, at $j = -1$ to the
conjugate Gauss-sum moment $B(M, C; \xi, \mathfrak{l})$ ($S_-(Z) = B(Z, Z; 1, 1)$), and at
$j = +1, \xi = 1, \mathfrak{l} = 1$ to Sono's positive-chirality sum $S_+(M, C)$
(`arXiv:2612.41354v1`, Problem 5.1). -/
def cubicBilinearMoment (F : CuspidalCubicFamily) (j : ℤ) (V : ℝ → ℂ)
    (ξ : CubicTwist) (l : EisensteinInt) (M C : ℝ) : ℝ :=
  ∑' m : EisensteinInt,
    if 0 < m.norm ∧ (m.norm : ℝ) ≤ M then
      ‖cubicRowSum F j V ξ l C m‖ ^ 2
    else 0

/-- Satisfiability (non-vacuity) of `CuspidalCubicFamily.Admissible`. -/
def Claim.admissibleExists : Prop :=
  ∃ F : CuspidalCubicFamily, F.Admissible

/-- **Theorem 1 (Coupled $(P, B)$ Lindelöf Bilinear Moments, Chirality Inversion, and Unequal-Length
$S_+$ Bound)**: For every admissible cuspidal $\mathrm{GL}_2$ family $F$ over $\mathbb{Q}(\sqrt{-3})$,
every smooth cutoff $V$, and every $\varepsilon > 0$, there exists $K > 0$ such that for all
$M, C \ge 1$, every valid cubic character $\xi$ of modulus norm $Q = N(\xi.\mathrm{mod})$, and every
nonzero exclusion element $\mathfrak{l} \in \mathbb{Z}[\omega]$:
1. $P(M, C; \xi, \mathfrak{l}) \le K (M C Q N\mathfrak{l})^\varepsilon Q M$ uniformly in $C \ge 1$;
2. $B(M, C; \xi, \mathfrak{l}) \le K (M C Q N\mathfrak{l})^\varepsilon (M + C Q)$ (yielding
   $M_2(Z) + S_-(Z) \ll_{\pi, V, \varepsilon} Z^{1+\varepsilon}$ at $M = C = Z, \xi = 1, \mathfrak{l} = 1$);
3. $S_+(M, C) \le K (M C)^\varepsilon (M^2 + C)$ at $j = +1, \xi = 1, \mathfrak{l} = 1$. -/
def Claim.coupledCubicMoments : Prop :=
  ∀ (F : CuspidalCubicFamily), F.Admissible →
    ∀ (V : ℝ → ℂ), SmoothCutoff V →
      ∀ ε : ℝ, 0 < ε →
        ∃ K : ℝ, 0 < K ∧
          ∀ (M C : ℝ), 1 ≤ M → 1 ≤ C →
            (∀ (ξ : CubicTwist), ξ.Valid →
              ∀ (l : EisensteinInt), l ≠ 0 →
                let Q : ℝ := (ξ.mod.norm : ℝ)
                let Nl : ℝ := (l.norm : ℝ)
                cubicBilinearMoment F 0 V ξ l M C ≤
                  K * (M * C * Q * Nl) ^ ε * (Q * M) ∧
                cubicBilinearMoment F (-1) V ξ l M C ≤
                  K * (M * C * Q * Nl) ^ ε * (M + C * Q)) ∧
            cubicBilinearMoment F 1 V CubicTwist.trivial 1 M C ≤
              K * (M * C) ^ ε * (M ^ 2 + C)

/-- **Theorem 2 (Sharp Lindelöf Central Second Moment for Cubic Twists of Cuspidal $\mathrm{GL}_2$
over $\mathbb{Q}(\sqrt{-3})$)**: Extending De Faveri (`arXiv:2610.04045v1`, Theorems 1.2–1.3) from
$\mathrm{GL}_1$ Hecke characters to degree-$2$ cuspidal $\mathrm{GL}_2$ families (where approximate
functional equations require length $C \asymp U$ rather than $U^{1/2}$, overcoming the $U^{4/3}$
cubic large-sieve barrier):
$$\sum_{\substack{0 < Nu \le U \\ u \equiv 1 \pmod 3,\ \mu^2(u) = 1,\ (u, 3\mathfrak{n}_\pi) = 1}}
  \big|L(1/2, \pi \otimes \chi_u)\big|^2 \ll_{\pi, \varepsilon} U^{1+\varepsilon}.$$ -/
def Claim.cubicTwistCentralSecondMoment : Prop :=
  ∀ (F : CuspidalCubicFamily), F.Admissible →
    ∀ ε : ℝ, 0 < ε →
      ∃ K : ℝ, 0 < K ∧
        ∀ U : ℝ, 1 ≤ U →
          (∑' u : EisensteinInt,
            if u.IsPrimary ∧ Squarefree u ∧ IsRelPrime u (3 * F.level) ∧
                (u.norm : ℝ) ≤ U then
              ‖F.L (kummerTwist u) (1 / 2 : ℂ)‖ ^ 2
            else 0) ≤ K * U ^ (1 + ε)

end

end TruthMines.Results.CuspidalCubicTwistMoment
