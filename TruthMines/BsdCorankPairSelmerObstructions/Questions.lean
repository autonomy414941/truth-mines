import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import TruthMines.BsdCorankPairSelmerObstructions.UnconditionalCorankPairShaAndClassRank

/-!
# The arithmetic refutation and open BSD questions

The counterexample uses n = 93741635. Its two reduced-form counts disagree
with the predicted congruence. The open questions concern rational points
and values of L-series.
-/

set_option autoImplicit false

namespace TruthMines.BsdCorankPairSelmerObstructions

open TruthMines WeierstrassCurve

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
  exact hnot_cong (h 4 dasDeMondalCounterexamplePrimes dasDeMondalCounterexamplePrimes_prime_and_mod8.1
    131 hq_p ht_ev ht_ge hinj hmod5 hq_m hne_q hrank hleg hcong)

/-- **Unconditional Rank `0` Conjecture for `E_{25715}`**:
Is every rational point on `congruentCurve 25715` killed by doubling? -/
def congruentCurve25715RankZero : Prop :=
  ∀ pt : (congruentCurve 25715).toAffine.Point, IsTwoTorsionPoint pt

/-- **Analytic BSD Non-Vanishing Conjecture for `E_{25715}`**:
Does the L-series of `congruentCurve 25715` have nonzero value at one? -/
def congruentCurve25715LSeriesNonzero : Prop :=
  (congruentCurve 25715).LSeries 1 ≠ 0

/-- **Unconditional Rank `0` Conjecture for `E_{414859355}`**:
Is every rational point on `congruentCurve 414859355` killed by doubling? -/
def congruentCurve414859355RankZero : Prop :=
  ∀ pt : (congruentCurve 414859355).toAffine.Point, IsTwoTorsionPoint pt

/-- **BSD Order-of-Vanishing Equivalence for `congruentCurve n`**:
For each positive integer n, does the L-series vanish at one exactly when there is
a rational point outside the two-torsion subgroup? -/
def congruentCurveBsdRankZeroEquiv : Prop :=
  ∀ n : ℤ, 0 < n →
    ((congruentCurve n).LSeries 1 = 0 ↔
      ∃ pt : (congruentCurve n).toAffine.Point, ¬ IsTwoTorsionPoint pt)

end TruthMines.BsdCorankPairSelmerObstructions
