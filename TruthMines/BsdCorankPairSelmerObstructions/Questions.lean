import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import TruthMines.Frontier
import TruthMines.BsdCorankPairSelmerObstructions.UnconditionalCorankPairShaAndClassRank

/-!
# Open Questions and Settled Refutations on BSD Selmer Obstructions

This module records:
1. Two **settled** `@[open_question]` refutations proved purely in Lean's kernel:
   - `twoSelmerCorankPairForcesFourCoveringLift_false`: Refutes the hypothesis that everywhere
     local solubility of the diagonal `2`-covering `(185, 185)` for `congruentCurve 25715`
     (`25715 = 185 * 139`) forces a bad-supported adelic Cassels tangent-plane lift under
     `FirstTangentLiftAt` and `GaussianTangentLiftAt` over `ℝ × ℚ_[2] × ℚ_[5] × ℚ_[37]`.
   - `dasDeMondalTheorem1_2ClassCongruence_false`: Refutes the arithmetic class-number
     congruence of Theorem 1.2 of Das–De–Mondal (`arXiv:2604.23482v1`, p. 3) via the `4`-prime
     congruent-number counterexample `t = 4`, `(p₁, p₂, p₃, p₄) = (5, 13, 101, 109)`
     (`P* = 715585`), `q* = 131` (`n* = 93741635`), machine-checking all prime, squarefree,
     `𝔽₂`-matrix-rank, Legendre-residue, congruent-number, genuine infinite-order rational point,
     and Gauss reduced-form class-number hypotheses (`h(-93741635) = 2336 ≡ 32 (mod 64)` vs.
     `h(-715585) = 480 ≡ 32 (mod 64)`). Theorem 1.2's remaining Galois-cohomological hypothesis (c),
     finiteness of `Sha(E_n/ℚ)[2]`, is not formalized as Galois cohomology in Mathlib and holds
     externally for every nonzero squarefree `n` because `Sha(E_n/ℚ)[2]` is a quotient of the
     finite `2`-Selmer group `Sel₂(E_n/ℚ)` (J. H. Silverman, *The Arithmetic of Elliptic Curves*,
     GTM 106, Ch. X, Theorem 4.2; D. R. Heath-Brown, *Invent. Math.* 111 (1993), Lemma 1, cited in
     Das–De–Mondal §2 Eq. (2.1)–(2.2)).
2. Open Birch–Swinnerton-Dyer and `Sha[2^∞]_div` frontier questions stated directly on
   `WeierstrassCurve.LSeries`, `(congruentCurve n).toAffine.Point`, and `AdelicTwoCoveringSoluble`.
-/

set_option autoImplicit false

namespace TruthMines.BsdCorankPairSelmerObstructions

open TruthMines WeierstrassCurve

/-- **Refuted Hypothesis**: Does everywhere local solubility of the diagonal `2`-covering
`(185, 185)` on `congruentCurve 25715` (`25715 = 185 * 139`) guarantee the existence of a
bad-supported adelic tangent-plane lift (`FirstTangentLiftAt` at `(1, 1, 18)` and
`GaussianTangentLiftAt` at `(-11, 8)` with `d₁, d₃` supported on `{±1, 2, 5, 37, 139}`) over
`ℝ × ℚ_[2] × ℚ_[5] × ℚ_[37]`? -/
@[open_question, search_keys "congruent number 25715" "Cassels second descent" "4-Selmer" "Das De Mondal"]
def twoSelmerCorankPairForcesFourCoveringLift : Prop :=
  ∀ [Fact (Nat.Prime 2)] [Fact (Nat.Prime 5)] [Fact (Nat.Prime 37)],
    AdelicTwoCoveringSoluble 25715 185 185 →
      ∃ (sgn₁ sgn₃ a₂ a₅ a₃₇ a₁₃₉ b₂ b₅ b₃₇ b₁₃₉ : Bool) (d₁ d₃ : ℤ),
        d₁ = (if sgn₁ then (1 : ℤ) else -1) *
          boolFactor a₂ 2 * boolFactor a₅ 5 * boolFactor a₃₇ 37 * boolFactor a₁₃₉ 139 ∧
        d₃ = (if sgn₃ then (1 : ℤ) else -1) *
          boolFactor b₂ 2 * boolFactor b₅ 5 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139 ∧
        (∃ x y z w : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
          (185 : ℝ) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
          (185 : ℝ) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
          FirstTangentLiftAt ℝ 185 139 1 1 18 d₁ x y z w ∧
          GaussianTangentLiftAt ℝ 185 139 (-11) 8 d₃ x y z w) ∧
        (∃ x y z w : ℚ_[2], (x ≠ 0 ∨ y ≠ 0) ∧
          (185 : ℚ_[2]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
          (185 : ℚ_[2]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
          FirstTangentLiftAt ℚ_[2] 185 139 1 1 18 d₁ x y z w ∧
          GaussianTangentLiftAt ℚ_[2] 185 139 (-11) 8 d₃ x y z w) ∧
        (∃ x y z w : ℚ_[5], (x ≠ 0 ∨ y ≠ 0) ∧
          (185 : ℚ_[5]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
          (185 : ℚ_[5]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
          FirstTangentLiftAt ℚ_[5] 185 139 1 1 18 d₁ x y z w ∧
          GaussianTangentLiftAt ℚ_[5] 185 139 (-11) 8 d₃ x y z w) ∧
        (∃ x y z w : ℚ_[37], (x ≠ 0 ∨ y ≠ 0) ∧
          (185 : ℚ_[37]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
          (185 : ℚ_[37]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
          FirstTangentLiftAt ℚ_[37] 185 139 1 1 18 d₁ x y z w ∧
          GaussianTangentLiftAt ℚ_[37] 185 139 (-11) 8 d₃ x y z w)

theorem twoSelmerCorankPairForcesFourCoveringLift_false :
    ¬ twoSelmerCorankPairForcesFourCoveringLift := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨_, hAdelic, hObs⟩ := twinCorankPair_secondDescent_separation
  rcases h hAdelic with ⟨sgn₁, sgn₃, a₂, a₅, a₃₇, a₁₃₉, b₂, b₅, b₃₇, b₁₃₉, d₁, d₃, hd₁, hd₃, hL⟩
  exact hObs d₁ d₃ hd₁ hd₃ hL

/-- **Refuted Claim (Das–De–Mondal Theorem 1.2 Arithmetic Class-Number Congruence,
`arXiv:2604.23482v1`, p. 3)**:
For every even `t ≥ 2`, pairwise distinct primes `p₁, …, p_t ≡ 5 (mod 8)`, and prime
`q ≡ 3 (mod 8)` distinct from `p_i` (`P = ∏ p_i`, `n = P q`, both squarefree so
`imagQuadFormClassNumber` equals the field ideal class number `h(ℚ(√(-m)))`) satisfying
(a) `rank_{𝔽₂}(A_P) = t - 1` and
(b) `(p_i / q) = 1` for all `i`,
does `n` being a congruent number (`IsCongruentNumber n`) imply
`h(-n) ≡ h(-P) + 2^(t + 1) (mod 2^(t + 2))`?
(Note: Theorem 1.2(c) in `arXiv:2604.23482v1` assumes finiteness of the Galois-cohomological group
`Sha(E_n/ℚ)[2]`, which is not formalized as Galois cohomology in Mathlib and holds unconditionally
for every nonzero squarefree `n` externally as a quotient of the finite `2`-Selmer group
`Sel₂(E_n/ℚ)` by Silverman, *The Arithmetic of Elliptic Curves*, GTM 106, Ch. X, Theorem 4.2, and
Heath-Brown, *Invent. Math.* 111 (1993), Lemma 1.) -/
@[open_question, search_keys "Das De Mondal" "2604.23482" "Theorem 1.2" "2-class group" "congruent number"]
def dasDeMondalTheorem1_2ClassCongruence : Prop :=
  ∀ (t : ℕ) (primes : Fin t → ℕ) (hp : ∀ i : Fin t, (primes i).Prime) (q : ℕ) (hq : q.Prime),
    Even t →
    2 ≤ t →
    Function.Injective primes →
    (∀ i : Fin t, primes i % 8 = 5) →
    q % 8 = 3 →
    (∀ i : Fin t, primes i ≠ q) →
    (dasDeMondalMatrix primes hp).rank = t - 1 →
    (∀ i : Fin t, @legendreSym q ⟨hq⟩ (primes i : ℤ) = 1) →
    let P : ℕ := (Finset.univ : Finset (Fin t)).prod primes
    let n : ℕ := P * q
    IsCongruentNumber n →
    imagQuadFormClassNumber n ≡ imagQuadFormClassNumber P + 2 ^ (t + 1) [MOD 2 ^ (t + 2)]

theorem dasDeMondalTheorem1_2ClassCongruence_false :
    ¬ dasDeMondalTheorem1_2ClassCongruence := by
  intro h
  rcases dasDeMondal_theorem1_2_counterexample_verified with
    ⟨ht_ev, ht_ge, hinj, hmod5, hq_p, hq_m, hne_q, _, _, hrank, hleg, hcong, _, hnot_cong⟩
  exact hnot_cong (h 4 minCounterexamplePrimes minCounterexamplePrimes_prime_and_mod8.1
    131 hq_p ht_ev ht_ge hinj hmod5 hq_m hne_q hrank hleg hcong)

/-- **Open Problem 1 (Unconditional Rank `0` for `E_{25715}`)**:
Every rational point on `congruentCurve 25715` is `2`-torsion, so the soluble adelic `2`-covering
`(185, 185)` represents a non-trivial `2`-covering `Sha[2]` torsor class. -/
@[open_question, search_keys "congruent number 25715" "Birch Swinnerton-Dyer" "Tate-Shafarevich" "4-Selmer"]
def congruentCurve25715RankZero : Prop :=
  ∀ pt : (congruentCurve 25715).toAffine.Point, IsTwoTorsionPoint pt

/-- **Open Problem 2 (Analytic BSD Non-Vanishing for `E_{25715}`)**:
The Hasse–Weil `L`-series of `congruentCurve 25715` does not vanish at `s = 1`, matching its
bad-supported tangent-plane lift obstruction. -/
@[open_question, search_keys "WeierstrassCurve.LSeries" "25715" "Birch and Swinnerton-Dyer conjecture"]
def congruentCurve25715LSeriesNonzero : Prop :=
  (congruentCurve 25715).LSeries 1 ≠ 0

/-- **Open Problem 3 (Unconditional Rank `0` for `E_{414859355}`)**:
Every rational point on `congruentCurve 414859355` is `2`-torsion, so its everywhere locally
soluble diagonal `2`-covering `(284345, 284345)` defines a non-trivial `Sha[2]` torsor class. -/
@[open_question, search_keys "414859355" "2-class group" "8-rank" "congruent number" "Tate-Shafarevich"]
def congruentCurve414859355RankZero : Prop :=
  ∀ pt : (congruentCurve 414859355).toAffine.Point, IsTwoTorsionPoint pt

/-- **Open Problem 4 (BSD Order-of-Vanishing Equality for `congruentCurve n`)**:
For every positive squarefree integer `n`, `WeierstrassCurve.LSeries (congruentCurve n) 1 = 0`
if and only if `congruentCurve n` has an infinite-order rational point (`¬ IsTwoTorsionPoint pt`),
and in particular no infinite divisible `2`-primary Tate–Shafarevich group `Sha(E_n)[2^∞]_div` exists. -/
@[open_question, search_keys "Birch and Swinnerton-Dyer conjecture" "Tate-Shafarevich group finiteness" "congruent number"]
def congruentCurveBsdRankZeroEquiv : Prop :=
  ∀ n : ℤ, 0 < n →
    ((congruentCurve n).LSeries 1 = 0 ↔
      ∃ pt : (congruentCurve n).toAffine.Point, ¬ IsTwoTorsionPoint pt)

end TruthMines.BsdCorankPairSelmerObstructions
