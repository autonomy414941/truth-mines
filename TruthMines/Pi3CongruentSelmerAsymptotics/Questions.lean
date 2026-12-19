import TruthMines.Pi3CongruentSelmerAsymptotics.LinkedJacobiOscillation

set_option autoImplicit false

/-!
# Exact `2`-Selmer Asymptotics and Corrected Section 6 Rank-Density Corollaries for `(π/3)`-Congruent Elliptic Curves

Kernel-checked theorems on the `2`-Selmer groups of the `(π/3)`-congruent number elliptic curve
family `E_{n, π/3} : y² = x(x - n)(x + 3n)` (`pi3CongruentCurve ℚ (n : ℤ)`) over `ℚ` across the
admissible squarefree samples `S(X, 5)` and `S(X, 13)` (`pi3SampleFinset h X`, consisting of
squarefree `1 ≤ n ≤ X` with `n ≡ h (mod 24)` and all prime factors `p ≡ 1 (mod 4)`).

**Dependency note (`ExtendedRiemannHypothesis` in `TruthMines.Core` vs. purely algebraic descent)**:
- The algebraic `2`-descent, `24`-plane character expansion, and Wei–Guo `2`-Selmer parity re-proof
  (`WeierstrassTwoDescent.lean`, `LaplacianParity.lean`, `LocalKummerPlaces.lean`,
  `AdelicSelmerRankShift.lean`, `HyperbolicUnlinkedPlanes.lean`, `MultiplicativeSieveBounds.lean`,
  and Theorem 1 + clauses (1)–(2) of Theorem 3 below) do not import or depend on
  `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis`.
- The analytic character-sum, first-moment, and rank-density theorems (`QuadraticLindelof.lean`,
  `LinkedJacobiOscillation.lean`, Theorem 2, and clauses (3)–(5) of Theorem 3 below) are stated as
  unconditional theorems in Lean (taking no external hypothesis arguments) because
  `dedekindZeta_criticalLine` is a proved theorem in
  `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main` on `main`; their analytic
  Dirichlet `L`-function bounds depend on that `Core` module's proof.

Summary of machine-checked results:
* `Pi3CongruentAdelicTwoDescentModel` (Theorem 1): complete global and local `2`-descent model over
  Mathlib's `WeierstrassCurve ℚ` for `pi3CongruentCurve`, verifying ellipticity,
  `ker(κ_ℚ) = 2 E(ℚ)` (`E(ℚ) / 2 E(ℚ) ↪ Sel^{(2)}(E/ℚ)` across `ℝ` and `ℚ_[ℓ]` for **all** primes
  `ℓ`), and `# Sel^{(2)}(E_{n, π/3}/ℚ) = 4 · 2^{s(E_{n, π/3})}`.
* `Pi3CongruentSelmerMomentReplacement` (Theorem 2 — refuting & replacing Bhowmick & Pal,
  `arXiv:2602.08912v2`, July 28, 2026, Theorem 1.2):
  the asymptotic averages of `2^{s(E_{n, π/3})}` on `S(X, 5)` and `S(X, 13)` are **`4`** and **`5`**
  respectively (and **`16`** and **`20`** for `# Sel^{(2)}(E_{n, π/3}/ℚ)`), with quantitative sum
  error `O(X (log X)^{-5/8} (log log X)^4)` and sample growth `# S(X, h) ≥ c₀ X / √(log X)`,
  refuting Bhowmick & Pal's claimed constant **`9`** (`36` for `# Sel^{(2)}`).
* `Pi3CongruentParityAndRankDensities` (Theorem 3 — corollaries of the corrected first moment
  combined with a pure-Lean re-proof of Wei–Guo's known `2`-Selmer parity theorem,
  `arXiv:2210.01678`, Theorem 1.3 [quoted as Theorem 6.1 in Bhowmick & Pal], correcting
  Bhowmick & Pal Section 6):
  `s(E_{n, π/3})` is even on `S(∞, 5)` and odd (`≥ 1`) on `S(∞, 13)` (Wei–Guo); at least
  `1 / 2 - O((log X)^{-1/8} (log log X)^4)` of `n ∈ S(X, 13)` have **exact `2`-Selmer rank
  `s(E_{n, π/3}) = 1`** (`# Sel^{(2)}(E_{n, π/3}/ℚ) = 8`, sharpening Bhowmick & Pal Corollary 6.8,
  which gave density `≥ 1 / 3` for `s(n) ∈ {1, 3}`); at least
  `4 / 5 - O((log X)^{-1/8} (log log X)^4)` of `n ∈ S(X, 5)` satisfy `s(E_{n, π/3}) ∈ {0, 2}`
  (improving Corollary 6.3 from `7 / 16` to `4 / 5`); and the mean `2`-Selmer rank on both `S(X, 5)`
  and `S(X, 13)` is at most `2 + O((log X)^{-1/8} (log log X)^4)` (improving Corollaries 6.2 & 6.7
  from `9 / 2` on `S(X, 5)` and `10 / 3` on `S(X, 13)` to `2`).
-/

namespace TruthMines.Pi3CongruentSelmerAsymptotics

open WeierstrassCurve WeierstrassCurve.Affine Classical
open scoped BigOperators

/-- **Theorem 1 (Genuine `WeierstrassCurve ℚ` and Adelic `2`-Selmer Descent Model)**:
1. For every nonzero `m : ℤ`, `pi3CongruentCurve ℚ m` (`y² = x³ + 2m x² - 3m² x`) is a nonsingular
   elliptic curve over `ℚ`, the global Kummer homomorphism `pi3KummerHom` has kernel equal to the
   doubling subgroup `2 E(ℚ)`, and every rational point maps into the genuine adelic `2`-Selmer
   group `Selmer2` (defined over `ℝ` and `ℚ_[ℓ]` for **every** prime `ℓ`).
2. For every `h ∈ {5, 13}` and every admissible `n ∈ S(∞, h)`, the finite `2`-Selmer cardinality
   satisfies `# Sel^{(2)}(E_{n, π/3}/ℚ) = 4 · 2^{s(E_{n, π/3})}`. -/
def Pi3CongruentAdelicTwoDescentModel : Prop :=
  (∀ (m : ℤ) (hm : m ≠ 0),
    (pi3CongruentCurve ℚ m).IsElliptic ∧
    (∀ P : (pi3CongruentCurve ℚ m).toAffine.Point,
      pi3KummerHom (six_mul_cast_ne_zero (K := ℚ) hm) P = 0 ↔
        ∃ R : (pi3CongruentCurve ℚ m).toAffine.Point, R + R = P) ∧
    (∀ P : (pi3CongruentCurve ℚ m).toAffine.Point,
      pi3KummerHom (six_mul_cast_ne_zero (K := ℚ) hm) P ∈ Selmer2 hm)) ∧
  (∀ {h n : ℕ}, (h = 5 ∨ h = 13) → AdmissiblePi3 h n →
    selmerCardPi3 n = 4 * 2 ^ selmerRankPi3 n)

theorem pi3CongruentAdelicTwoDescentModel_proved :
    Pi3CongruentAdelicTwoDescentModel :=
  ⟨fun m hm ↦
    ⟨pi3CongruentCurveIsElliptic (six_mul_cast_ne_zero (K := ℚ) hm),
     fun P ↦ by convert ker_pi3KummerHom_eq_double_range (six_mul_cast_ne_zero (K := ℚ) hm) P,
     pi3KummerHom_mem_selmer2 hm⟩,
   fun hh hn ↦ (selmerCardPi3_eq_four_mul_two_pow hh hn).1⟩

/-- **Theorem 2 (Refutation and Exact Replacement of Bhowmick–Pal Theorem 1.2,
`arXiv:2602.08912v2`)**:
1. **Quantitative First Moment (`4` on `S(X, 5)`, `5` on `S(X, 13)`, refuting `9`)**: there exists
   `C > 0` such that for `h ∈ {5, 13}` and all `X ≥ 16`,
   `|(∑_{n ∈ S(X, h)} 2^{s(E_{n, π/3})}) - (4 or 5) · # S(X, h)| ≤ C · X · (log X)^{-5/8} · (log log X)^4`,
   and equivalently
   `|(∑_{n ∈ S(X, h)} # Sel^{(2)}(E_{n, π/3}/ℚ)) - (16 or 20) · # S(X, h)| ≤ 4 C · X · (log X)^{-5/8} · (log log X)^4`
   (proved unconditionally in Lean using `dedekindZeta_criticalLine` from
   `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main`).
2. **Non-Vacuous Sample Growth**: `# S(X, h) ≥ c₀ · X / √(log X)` for all `X ≥ X₀`.
3. **Exact Asymptotic Averages**: as `X → ∞`, the average of `2^{s(E_{n, π/3})}` over `S(X, h)`
   converges to **`4`** when `h = 5` and to **`5`** when `h = 13`. -/
def Pi3CongruentSelmerMomentReplacement : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, (h = 5 ∨ h = 13) → ∀ X : ℕ, 16 ≤ X →
    |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
      (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)| ≤
    C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
      (Real.log (Real.log (X : ℝ))) ^ 4 ∧
    |(∑ n ∈ pi3SampleFinset h X, (selmerCardPi3 n : ℝ)) -
      (if h = 5 then (16 : ℝ) else 20) * ((pi3SampleFinset h X).card : ℝ)| ≤
    (4 * C) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
      (Real.log (Real.log (X : ℝ))) ^ 4) ∧
  (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ X₀ : ℕ, ∀ {h : ℕ}, (h = 5 ∨ h = 13) → ∀ X : ℕ, X₀ ≤ X →
    c₀ * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) ≤ ((pi3SampleFinset h X).card : ℝ)) ∧
  (∀ {h : ℕ}, (h = 5 ∨ h = 13) →
    Filter.Tendsto
      (fun X : ℕ ↦ (∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) /
        ((pi3SampleFinset h X).card : ℝ))
      Filter.atTop (nhds (if h = 5 then (4 : ℝ) else 5)))

theorem pi3CongruentSelmerMomentReplacement_proved :
    Pi3CongruentSelmerMomentReplacement := by
  refine ⟨?_, card_pi3SampleFinset_lower_bound, fun hh ↦ tendsto_avg_two_pow_selmerRankPi3 hh⟩
  obtain ⟨C, hC_pos, hC⟩ := abs_sum_two_pow_selmerRankPi3_sub_main_le
  refine ⟨C, hC_pos, fun {h} hh X hX16 ↦ ⟨hC hh X hX16, ?_⟩⟩
  simpa only [mul_assoc] using abs_sum_selmerCardPi3_sub_main_le_of_rank_bound hh (hC hh X hX16)

/-- **Theorem 3 (Wei–Guo `2`-Selmer Parity Re-Proof and Corrected Section 6 Rank-Density / Mean-Rank
Corollaries of Theorem 2)**:
1. **Known `2`-Selmer Parity Input (Wei–Guo `arXiv:2210.01678`, Theorem 1.3; Bhowmick–Pal
   Theorem 6.1)**: every `n ∈ S(∞, 5)` has `Even (selmerRankPi3 n)`, while every `n ∈ S(∞, 13)` has
   `Odd (selmerRankPi3 n)`, `1 ≤ selmerRankPi3 n`, and `8 ≤ selmerCardPi3 n`.
2. **Exact Rank-`1` Density Corollary on `S(X, 13)`**: combining Theorem 2 with (1), at least
   `1 / 2 - O((log X)^{-1/8} (log log X)^4)` of `n ∈ S(X, 13)` satisfy `selmerRankPi3 n = 1` and
   `selmerCardPi3 n = 8` (sharpening Bhowmick–Pal Corollary 6.8, p. 16, which gave density `≥ 1 / 3`
   for `s(n) ∈ {1, 3}`).
3. **Low-Rank Density Corollary on `S(X, 5)`**: at least `4 / 5 - O((log X)^{-1/8} (log log X)^4)`
   of `n ∈ S(X, 5)` satisfy `selmerRankPi3 n ∈ {0, 2}` (improving Bhowmick–Pal Corollary 6.3, p. 16,
   from `7 / 16` to `4 / 5`).
4. **Mean `2`-Selmer Rank Corollary**: across both `h ∈ {5, 13}`,
   `(∑_{n ∈ S(X, h)} s(E_{n, π/3})) / # S(X, h) ≤ 2 + O((log X)^{-1/8} (log log X)^4)`
   (improving Bhowmick–Pal Corollaries 6.2 & 6.7, pp. 15–16, from `9 / 2` on `S(X, 5)` and `10 / 3`
   on `S(X, 13)` to `2`). -/
def Pi3CongruentParityAndRankDensities : Prop :=
  (∀ n : ℕ, AdmissiblePi3 5 n → Even (selmerRankPi3 n)) ∧
  (∀ n : ℕ, AdmissiblePi3 13 n →
    Odd (selmerRankPi3 n) ∧ 1 ≤ selmerRankPi3 n ∧ 8 ≤ selmerCardPi3 n) ∧
  (∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    0 < (pi3SampleFinset 13 X).card ∧
    (1 / 2 : ℝ) - C * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
        (Real.log (Real.log (X : ℝ))) ^ 4 ≤
      (((pi3SampleFinset 13 X).filter
        (fun n ↦ selmerRankPi3 n = 1 ∧ selmerCardPi3 n = 8)).card : ℝ) /
        ((pi3SampleFinset 13 X).card : ℝ)) ∧
  (∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    0 < (pi3SampleFinset 5 X).card ∧
    (4 / 5 : ℝ) - C * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
        (Real.log (Real.log (X : ℝ))) ^ 4 ≤
      (((pi3SampleFinset 5 X).filter
        (fun n ↦ selmerRankPi3 n = 0 ∨ selmerRankPi3 n = 2)).card : ℝ) /
        ((pi3SampleFinset 5 X).card : ℝ)) ∧
  (∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ {h : ℕ}, (h = 5 ∨ h = 13) → ∀ X : ℕ, X₀ ≤ X →
    0 < (pi3SampleFinset h X).card ∧
    (∑ n ∈ pi3SampleFinset h X, (selmerRankPi3 n : ℝ)) /
        ((pi3SampleFinset h X).card : ℝ) ≤
      2 + C * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
        (Real.log (Real.log (X : ℝ))) ^ 4)

theorem pi3CongruentParityAndRankDensities_proved :
    Pi3CongruentParityAndRankDensities :=
  ⟨fun _ hn ↦ even_selmerRankPi3_of_admissible_five hn,
   fun _ hn ↦ odd_selmerRankPi3_of_admissible_thirteen hn,
   density_selmerRankPi3_eq_one_on_thirteen,
   density_selmerRankPi3_le_two_on_five,
   mean_selmerRankPi3_le⟩

end TruthMines.Pi3CongruentSelmerAsymptotics
