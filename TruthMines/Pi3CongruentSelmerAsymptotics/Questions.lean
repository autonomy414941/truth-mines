import TruthMines.Pi3CongruentSelmerAsymptotics.LinkedJacobiOscillation

set_option autoImplicit false

/-!
# Exact `2`-Selmer Asymptotics and Positive-Density Rank Bounds for `(π/3)`- and `(2π/3)`-Congruent Elliptic Curves

Kernel-checked theorems and open frontier questions on the `2`-Selmer groups of the `(π/3)`- and
`(2π/3)`-congruent number elliptic curve families
`E_{n, π/3} : y² = x(x - n)(x + 3n)` (`pi3CongruentCurve ℚ (n : ℤ)`) and
`E_{n, 2π/3} : y² = x(x + n)(x - 3n)` (`twoPi3CongruentCurve ℚ n = pi3CongruentCurve ℚ (-(n : ℤ))`)
over `ℚ` across the admissible squarefree families `S(X, 5)` and `S(X, 13)` (`pi3SampleFinset h X`,
consisting of squarefree `1 ≤ n ≤ X` with `n ≡ h (mod 24)` and all prime factors `p ≡ 1 (mod 4)`):

* `Pi3CongruentAdelicTwoDescentModel` (settled): complete global and local `2`-descent model over
  Mathlib's `WeierstrassCurve ℚ`, verifying ellipticity, `ker(κ_ℚ) = 2 E(ℚ)`
  (`E(ℚ) / 2 E(ℚ) ↪ Sel^{(2)}(E/ℚ)` across `ℝ` and `ℚ_[ℓ]` for **all** primes `ℓ`), and
  `# Sel^{(2)} = 4 · 2^s` on both `E_{n, π/3}` and `E_{n, 2π/3}`.
* `Pi3CongruentSelmerMomentReplacement` (settled — refuting & replacing Bhowmick & Pal,
  `arXiv:2602.08912v2`, July 28, 2026, Theorem 1.2, Remark 1.3, Lemmas 2.3, 2.7 & 4.3):
  the true asymptotic averages of `2^{s(E_{n, π/3})}` on `S(X, 5)` and `S(X, 13)` are **`4`** and
  **`5`** respectively (and **`16`** and **`20`** for `# Sel^{(2)}(E_{n, π/3}/ℚ)`), with quantitative
  error `O(X (log X)^{-5/8} (log log X)^4)` and sample growth `# S(X, h) ≥ c₀ X / √(log X)`,
  refuting Bhowmick & Pal's claimed constant **`9`** (`36` for `# Sel^{(2)}`).
* `TwoPi3CongruentSelmerDoublingAndMoments` (settled — advancing Bhowmick,
  *Proc. Math. Sci.* 136, Article 61, Dec 7, 2026):
  unconditional pointwise doubling `# Sel^{(2)}(E_{n, 2π/3}/ℚ) = 2 · # Sel^{(2)}(E_{n, π/3}/ℚ)`
  (`s(E_{n, 2π/3}) = s(E_{n, π/3}) + 1`) for every `n ∈ S(∞, 5) ∪ S(∞, 13)`, yielding exact
  asymptotic averages **`8`** on `S(X, 5)` and **`10`** on `S(X, 13)` for `2^{s(E_{n, 2π/3})}`.
* `Pi3CongruentParityAndRankDensities` (settled — new positive-density rank-`1` theorem on
  `S(X, 13)` and sharp density/mean upgrades of Bhowmick & Pal Corollaries 6.2, 6.3, 6.5, 6.7, 6.8):
  `s(E_{n, π/3})` is always even on `S(∞, 5)` and always odd (`≥ 1`) on `S(∞, 13)`; at least
  `1 / 2 - O((log X)^{-1/8} (log log X)^4)` of `n ∈ S(X, 13)` have **exact `2`-Selmer rank
  `s(E_{n, π/3}) = 1`** (`# Sel^{(2)}(E_{n, π/3}/ℚ) = 8`, unattainable from `9 > 8`); at least
  `4 / 5 - O((log X)^{-1/8} (log log X)^4)` of `n ∈ S(X, 5)` satisfy `s(E_{n, π/3}) ∈ {0, 2}`
  (improving `7 / 16` to `4 / 5`); and the mean `2`-Selmer rank on both `S(X, 5)` and `S(X, 13)` is
  at most `2 + O((log X)^{-1/8} (log log X)^4)` (improving `log₂ 9 ≈ 3.17` to `2`).
* `Pi3CongruentMordellWeilRankOneDensityConjecture` (open BSD frontier on `S(X, 13)`): whether a
  positive proportion (`≥ 1 / 2 - o(1)`) of `n ∈ S(X, 13)` realize Mordell–Weil rank `1`
  (supplying an infinite-order rational point on `(pi3CongruentCurve ℚ (n : ℤ)).toAffine.Point`
  whenever `selmerRankPi3 n = 1`).
-/

namespace TruthMines.Pi3CongruentSelmerAsymptotics

open WeierstrassCurve WeierstrassCurve.Affine Classical
open scoped BigOperators

/-- **Theorem 1 (Genuine `WeierstrassCurve ℚ` and Adelic `2`-Selmer Descent Model)**:
1. For every nonzero `m : ℤ`, `pi3CongruentCurve ℚ m` (`y² = x³ + 2m x² - 3m² x`) is a nonsingular
   elliptic curve over `ℚ`, its global Kummer homomorphism `pi3KummerHom` has kernel equal to the
   doubling subgroup `2 E(ℚ)`, and every rational point maps into the genuine adelic `2`-Selmer
   group `Selmer2` (defined over `ℝ` and `ℚ_[ℓ]` for **every** prime `ℓ`).
2. For every `h ∈ {5, 13}` and every admissible `n ∈ S(∞, h)`, the finite `2`-Selmer cardinalities
   satisfy `# Sel^{(2)}(E_{n, π/3}/ℚ) = 4 · 2^{s(E_{n, π/3})}` and
   `# Sel^{(2)}(E_{n, 2π/3}/ℚ) = 4 · 2^{s(E_{n, 2π/3})}`. -/
def Pi3CongruentAdelicTwoDescentModel : Prop :=
  (∀ (m : ℤ) (hm : m ≠ 0),
    (pi3CongruentCurve ℚ m).IsElliptic ∧
    (∀ P : (pi3CongruentCurve ℚ m).toAffine.Point,
      pi3KummerHom (six_mul_cast_ne_zero (K := ℚ) hm) P = 0 ↔
        ∃ R : (pi3CongruentCurve ℚ m).toAffine.Point, R + R = P) ∧
    (∀ P : (pi3CongruentCurve ℚ m).toAffine.Point,
      pi3KummerHom (six_mul_cast_ne_zero (K := ℚ) hm) P ∈ Selmer2 hm)) ∧
  (∀ {h n : ℕ}, (h = 5 ∨ h = 13) → AdmissiblePi3 h n →
    selmerCardPi3 n = 4 * 2 ^ selmerRankPi3 n ∧
    selmerCardTwoPi3 n = 4 * 2 ^ selmerRankTwoPi3 n)

theorem pi3CongruentAdelicTwoDescentModel_proved :
    Pi3CongruentAdelicTwoDescentModel :=
  ⟨fun m hm ↦
    ⟨pi3CongruentCurveIsElliptic (six_mul_cast_ne_zero (K := ℚ) hm),
     fun P ↦ by convert ker_pi3KummerHom_eq_double_range (six_mul_cast_ne_zero (K := ℚ) hm) P,
     pi3KummerHom_mem_selmer2 hm⟩,
   fun hh hn ↦
    ⟨(selmerCardPi3_eq_four_mul_two_pow hh hn).1,
     (selmerCardTwoPi3_eq_four_mul_two_pow hh hn).1⟩⟩

/-- **Theorem 2 (Refutation and Exact Replacement of Bhowmick–Pal Theorem 1.2 & Lemma 4.3,
`arXiv:2602.08912v2`)**:
1. **Quantitative First Moment (`4` on `S(X, 5)`, `5` on `S(X, 13)`, refuting `9`)**: there exists
   `C > 0` such that for `h ∈ {5, 13}` and all `X ≥ 16`,
   `|(∑_{n ∈ S(X, h)} 2^{s(E_{n, π/3})}) - (4 or 5) · # S(X, h)| ≤ C · X · (log X)^{-5/8} · (log log X)^4`,
   and equivalently `|(∑_{n ∈ S(X, h)} # Sel^{(2)}(E_{n, π/3}/ℚ)) - (16 or 20) · # S(X, h)| ≤ 4 C · X · (log X)^{-5/8} · (log log X)^4`.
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
  have hrew :
      (∑ n ∈ pi3SampleFinset h X, (selmerCardPi3 n : ℝ)) -
        (if h = 5 then (16 : ℝ) else 20) * ((pi3SampleFinset h X).card : ℝ) =
      4 * ((∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
        (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)) := by
    have hpt : ∀ n ∈ pi3SampleFinset h X,
        (selmerCardPi3 n : ℝ) = 4 * (2 : ℝ) ^ selmerRankPi3 n := fun n hn ↦ by
      exact_mod_cast (selmerCardPi3_eq_four_mul_two_pow hh (mem_pi3SampleFinset_iff.mp hn).2.2).1
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    split_ifs <;> ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc 4 * |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
          (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)|
      ≤ 4 * (C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
          (Real.log (Real.log (X : ℝ))) ^ 4) :=
        mul_le_mul_of_nonneg_left (hC hh X hX16) (by norm_num)
    _ = (4 * C) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
          (Real.log (Real.log (X : ℝ))) ^ 4 := by ring

/-- **Theorem 3 (Exact `2`-Selmer Doubling and Asymptotic Moments `8` and `10` for `(2π/3)`-Congruent
Elliptic Curves, Advancing Bhowmick, *Proc. Math. Sci.* 136:61, Dec 2026)**:
1. For every `h ∈ {5, 13}` and every admissible `n ∈ S(∞, h)`,
   `# Sel^{(2)}(E_{n, 2π/3}/ℚ) = 2 · # Sel^{(2)}(E_{n, π/3}/ℚ)` and
   `s(E_{n, 2π/3}) = s(E_{n, π/3}) + 1`.
2. Unconditionally across `S(X, 5)` and `S(X, 13)`, the average of `2^{s(E_{n, 2π/3})}` converges to
   **`8`** (`h = 5`) and **`10`** (`h = 13`) with quantitative sum error
   `O(X (log X)^{-5/8} (log log X)^4)`. -/
def TwoPi3CongruentSelmerDoublingAndMoments : Prop :=
  (∀ {h n : ℕ}, (h = 5 ∨ h = 13) → AdmissiblePi3 h n →
    selmerCardTwoPi3 n = 2 * selmerCardPi3 n ∧
    selmerRankTwoPi3 n = selmerRankPi3 n + 1) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, (h = 5 ∨ h = 13) → ∀ X : ℕ, 16 ≤ X →
    |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankTwoPi3 n) -
      (if h = 5 then (8 : ℝ) else 10) * ((pi3SampleFinset h X).card : ℝ)| ≤
    C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
      (Real.log (Real.log (X : ℝ))) ^ 4) ∧
  (∀ {h : ℕ}, (h = 5 ∨ h = 13) →
    Filter.Tendsto
      (fun X : ℕ ↦ (∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankTwoPi3 n) /
        ((pi3SampleFinset h X).card : ℝ))
      Filter.atTop (nhds (if h = 5 then (8 : ℝ) else 10)))

theorem twoPi3CongruentSelmerDoublingAndMoments_proved :
    TwoPi3CongruentSelmerDoublingAndMoments :=
  ⟨fun hh hn ↦ ⟨selmerCardTwoPi3_eq_two_mul_selmerCardPi3 hh hn, selmerRankTwoPi3_eq_succ hh hn⟩,
   abs_sum_two_pow_selmerRankTwoPi3_sub_main_le,
   fun hh ↦ tendsto_avg_two_pow_selmerRankTwoPi3 hh⟩

/-- **Theorem 4 (Unconditional `2`-Selmer Parity, Positive-Density Exact Rank `1` on `S(X, 13)`,
`≥ 4 / 5` Low-Rank Density on `S(X, 5)`, and Mean Rank `≤ 2 + o(1)`)**:
1. Every `n ∈ S(∞, 5)` has `Even (selmerRankPi3 n)`, while every `n ∈ S(∞, 13)` has
   `Odd (selmerRankPi3 n)`, `1 ≤ selmerRankPi3 n`, and `8 ≤ selmerCardPi3 n`.
2. At least `1 / 2 - O((log X)^{-1/8} (log log X)^4)` of `n ∈ S(X, 13)` satisfy
   `selmerRankPi3 n = 1` and `selmerCardPi3 n = 8`.
3. At least `4 / 5 - O((log X)^{-1/8} (log log X)^4)` of `n ∈ S(X, 5)` satisfy
   `selmerRankPi3 n ∈ {0, 2}`.
4. Across both `h ∈ {5, 13}`, the average `2`-Selmer rank on `S(X, h)` satisfies
   `(∑_{n ∈ S(X, h)} s(E_{n, π/3})) / # S(X, h) ≤ 2 + O((log X)^{-1/8} (log log X)^4)`. -/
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

/-! ### Open BSD Frontier Conjecture -/

/-- **Open Frontier — Positive-Proportion Rational-Point Realization on `S(X, 13)`**:
under the `p = 2` parity / Shafarevich–Tate finiteness prediction of the Birch and Swinnerton-Dyer
conjecture, every `n ∈ S(∞, 13)` with `selmerRankPi3 n = 1` (`# Sel^{(2)}(E_{n, π/3}/ℚ) = 8`) must
possess a rational point of infinite order (equivalently, a point on `E_{n, π/3}(ℚ)` outside the
kernel `2 E_{n, π/3}(ℚ)` and outside the `4`-element `2`-torsion subgroup, i.e., a non-torsion
rational point, so `#(E_{n, π/3}(ℚ) / 2 E_{n, π/3}(ℚ)) = 8`). Combining this prediction with
Theorem 4 (`density_selmerRankPi3_eq_one_on_thirteen`) conjectures that at least `1 / 2 - o(1)` of
`n ∈ S(X, 13)` are `(π/3)`-congruent numbers with `E_{n, π/3}(ℚ)` infinite. -/
def Pi3CongruentMordellWeilRankOneDensityConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c ≤ (((pi3SampleFinset 13 X).filter
      (fun n : ℕ ↦ Infinite (pi3CongruentCurve ℚ (n : ℤ)).toAffine.Point)).card : ℝ) /
      ((pi3SampleFinset 13 X).card : ℝ)

end TruthMines.Pi3CongruentSelmerAsymptotics
