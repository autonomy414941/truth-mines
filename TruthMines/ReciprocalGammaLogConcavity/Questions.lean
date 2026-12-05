import TruthMines.Frontier
import TruthMines.ReciprocalGammaLogConcavity.SubcriticalAndLogConcavity

/-!
# Named Question and Frontier for Reciprocal Gamma Turánians and Sharp Log-Concavity

This module bundles and registers the Lean 4 formalization of the sharp positive-parameter
classification for reciprocal gamma Turánians and sharp log-concavity half-line from
`experiments/reciprocal-gamma-log-concavity/README.md`, addressing the positive-parameter
(`a > 0`) case of **Kalmykov–Karp (arXiv:1206.4814, 2012, Conjecture 1)** and **Liu's `d < 1`
refutation**:

* `ReciprocalGammaTuranianClassification`:
  1. **Exact series and Cauchy-product link** (`hasSum_turanCoeff`): for all `a, α, β > 0`, every
     admissible sequence `h` (`IsAdmissibleSeq h`: nonzero, nonnegative, interval positive support,
     log-concave), and every `x : ℝ`, the Turánian `D_h(x) = F_{a+α}(x) F_{a+β}(x) - F_a(x) F_{a+α+β}(x)`
     of the true reciprocal gamma series `F_u(x) = ∑' k, h k * x^k / Real.Gamma (k + u)` is the
     convergent sum of `turanCoeff a α β h m * x ^ m`.
  2. **Three-way classification equivalence** (`turanian_three_way_equiv`): for all `a, α, β > 0`
     with `d = a + α + β`, the following are equivalent:
     - `1 ≤ d`;
     - every admissible `h` has `0 ≤ [x^m] D_h` for all `m : ℕ`;
     - every admissible `h` has `0 ≤ D_h(x)` for all real `x ≥ 0`.
  3. **Exact strict-positivity support criterion for `d ≥ 1`** (`turanCoeff_pos_iff_of_one_le_d`,
     `turanian_pos_of_one_le_d`): when `1 ≤ a + α + β`, every admissible `h` has
     `0 < [x^m] D_h ↔ ∃ k ≤ m, 0 < h k * h (m - k)` (and `[x^m] D_h = 0` otherwise), and
     `0 < D_h(x)` for every `x > 0`.
  4. **Subcritical (`d < 1`) unit-weight single sign change and unique simple positive zero**
     (`turanCoeff_unit_singleSignChange_of_d_lt_one`, `turanian_unit_unique_simple_pos_zero`):
     when `a + α + β < 1` and `h = unitSeq` (`h k = 1`), the Taylor coefficients `[x^m] D` satisfy
     `HasSinglePosToNegSignChange` (strictly positive for `m < m₀`, nonpositive at `m₀ > 0`,
     strictly negative for `m > m₀`, strengthening "exactly one sign change with zeros omitted"),
     and `D(x)` has a unique positive real zero `x₀ > 0`, which is simple (`deriv D x₀ < 0`).
  5. **Sharp log-concavity half-line `u₀ ≥ 1`** (`logConcavity_halfline_iff`,
     `reciprocalGammaSeries_mulLogConcave_of_one_le`): for `u₀ > 0`, `1 ≤ u₀` iff `u ↦ log F_u(x)`
     is concave (equivalently, strictly concave) on `[u₀, ∞)` for every admissible `h` and `x > 0`;
     moreover, for `1 ≤ u₀`, multiplicative log-concavity
     `F_{u₁}(x)^(1 - t) * F_{u₂}(x)^t ≤ F_{(1 - t) u₁ + t u₂}(x)` holds for all `x ≥ 0`
     (including `x = 0` even when `h 0 = 0`).

Attribution & scope note:
- Kalmykov and Karp (arXiv:1206.4814, 2012, Theorem 2) proved the discrete-shift inequality and
  posed arbitrary positive shifts in Conjecture 1; Liu refuted both the unrestricted function and
  coefficient assertions throughout `d < 1` for unit weights. The matching sufficiency theorem for
  all `d ≥ 1` (including the mixed region `0 < a < 1 ≤ d`), the exact coefficient support criterion,
  the `d < 1` single sign-change / unique simple positive zero theorem, and the sharp `u₀ ≥ 1`
  log-concavity half-line are formalized here.
- As noted in `experiments/reciprocal-gamma-log-concavity/README.md`, Kalmykov–Karp's originally
  printed coefficient clause also permitted negative base parameters; this classification covers
  strictly positive base parameters `a > 0`.
- For `d < 1`, the exact leading-constant asymptotic formulas `[x^m] D ~ 1 / (Γ(d-1) Γ(m+a+1))`
  and `D(x) ~ e^x x^{-a} / Γ(d-1)` of Liu are not separately stated; their sign consequences
  (`L(1 + s) ≤ -c₀ s^{a-1}` near `0⁺`, eventual negativity of `[x^m] D` and `D(x)`, and failure
  of log-concavity for `0 < u₀ < 1`) are proved directly from the exact triangle-integral
  representation `Equation (1)`.
-/

namespace TruthMines.ReciprocalGammaLogConcavity

/-- Complete bundled statement of the sharp positive-parameter (`a > 0`) classification of
reciprocal gamma Turánians (Kalmykov–Karp, arXiv:1206.4814, 2012, Conjecture 1, and Liu's `d < 1`
refutation), including the exact `HasSum` Taylor expansion, three-way equivalence at `d ≥ 1`, exact
support criterion for strict positivity, `d < 1` unit-weight single sign change and unique simple
positive real zero, and the sharp log-concavity half-line `u₀ ≥ 1`. -/
def ReciprocalGammaTuranianClassificationStatement : Prop :=
  -- (1) Exact Taylor series expansion of the Turánian
  (∀ (a α β : ℝ), 0 < a → 0 < α → 0 < β →
    ∀ (h : ℕ → ℝ), IsAdmissibleSeq h → ∀ (x : ℝ),
      HasSum (fun m : ℕ ↦ turanCoeff a α β h m * x ^ m) (turanian a α β h x)) ∧
  -- (2) Three-way equivalence at the sharp boundary d = a + α + β ≥ 1
  (∀ (a α β : ℝ), 0 < a → 0 < α → 0 < β →
    (1 ≤ a + α + β ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ m : ℕ, 0 ≤ turanCoeff a α β h m) ∧
    ((∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ m : ℕ, 0 ≤ turanCoeff a α β h m) ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 ≤ x → 0 ≤ turanian a α β h x)) ∧
  -- (3) Exact strict-positivity support criterion (and zero off support) and strict function positivity for d ≥ 1
  (∀ (a α β : ℝ), 0 < a → 0 < α → 0 < β → 1 ≤ a + α + β →
    ∀ (h : ℕ → ℝ), IsAdmissibleSeq h →
      (∀ m : ℕ, 0 < turanCoeff a α β h m ↔ ∃ k ≤ m, 0 < h k * h (m - k)) ∧
      (∀ m : ℕ, (¬ ∃ k ≤ m, 0 < h k * h (m - k)) → turanCoeff a α β h m = 0) ∧
      (∀ x : ℝ, 0 < x → 0 < turanian a α β h x)) ∧
  -- (4) Subcritical (d < 1) unit-weight single sign change and unique simple positive real zero
  (∀ (a α β : ℝ), 0 < a → 0 < α → 0 < β → a + α + β < 1 →
    HasSinglePosToNegSignChange (turanCoeff a α β unitSeq) ∧
    (∃! x₀ : ℝ, 0 < x₀ ∧ turanian a α β unitSeq x₀ = 0) ∧
    (∀ x₀ : ℝ, 0 < x₀ → turanian a α β unitSeq x₀ = 0 →
      deriv (turanian a α β unitSeq) x₀ < 0)) ∧
  -- (5) Sharp log-concavity half-line u₀ ≥ 1 (strict log-concavity on x > 0 and multiplicative on x ≥ 0)
  (∀ (u₀ : ℝ), 0 < u₀ →
    (1 ≤ u₀ ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 < x →
        ConcaveOn ℝ (Set.Ici u₀) (fun u ↦ Real.log (reciprocalGammaSeries h u x))) ∧
    (1 ≤ u₀ ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 < x →
        StrictConcaveOn ℝ (Set.Ici u₀) (fun u ↦ Real.log (reciprocalGammaSeries h u x)))) ∧
  (∀ (u₀ : ℝ), 1 ≤ u₀ →
    ∀ (h : ℕ → ℝ), IsAdmissibleSeq h → ∀ (x : ℝ), 0 ≤ x →
      ∀ (u₁ u₂ t : ℝ), u₀ ≤ u₁ → u₀ ≤ u₂ → 0 ≤ t → t ≤ 1 →
        reciprocalGammaSeries h u₁ x ^ (1 - t) * reciprocalGammaSeries h u₂ x ^ t ≤
          reciprocalGammaSeries h ((1 - t) * u₁ + t * u₂) x)

/-- Complete proof of `ReciprocalGammaTuranianClassificationStatement`. -/
theorem reciprocalGammaTuranian_classification :
    ReciprocalGammaTuranianClassificationStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a α β ha hα hβ h hh x
    exact hasSum_turanCoeff ha hα hβ hh x
  · intro a α β ha hα hβ
    exact turanian_three_way_equiv ha hα hβ
  · intro a α β ha hα hβ hd h hh
    refine ⟨fun m ↦ turanCoeff_pos_iff_of_one_le_d ha hα hβ hd hh m, fun m hnone ↦ ?_,
      fun x hx ↦ turanian_pos_of_one_le_d ha hα hβ hd hh hx⟩
    exact le_antisymm
      (not_lt.mp (mt (turanCoeff_pos_iff_of_one_le_d ha hα hβ hd hh m).mp hnone))
      (turanCoeff_nonneg_of_one_le_d ha hα hβ hd hh m)
  · intro a α β ha hα hβ hd
    have hz := turanian_unit_unique_simple_pos_zero ha hα hβ hd
    exact ⟨turanCoeff_unit_singleSignChange_of_d_lt_one ha hα hβ hd, hz.1, hz.2⟩
  · intro u₀ hu₀
    exact logConcavity_halfline_iff hu₀
  · intro u₀ hu₀ h hh x hx u₁ u₂ t hu₁ hu₂ ht0 ht1
    exact reciprocalGammaSeries_mulLogConcave_of_one_le hu₀ hh hx hu₁ hu₂ ht0 ht1

/-! ## Settled questions -/

/-- **Sharp Positive-Parameter Classification of Reciprocal Gamma Turánians and Log-Concavity
Half-Line (Kalmykov–Karp, arXiv:1206.4814, 2012, Conjecture 1, `a > 0`, and Liu's `d < 1`
Refutation)**:
for positive parameters `a, α, β > 0` (`d = a + α + β`), `d ≥ 1` is equivalent both to
nonnegativity of all Taylor coefficients `[x^m] D_h` and to nonnegativity of `D_h(x)` on `x ≥ 0`
across all admissible log-concave interval-supported weight sequences `h`; when `d ≥ 1`,
`[x^m] D_h > 0` iff `h k * h (m - k) > 0` for some `k ≤ m` (and `[x^m] D_h = 0` otherwise); when
`d < 1`, unit weights give a single positive-to-negative coefficient sign change (at most one zero,
at the pivot) and a unique simple positive real zero of `D(x)`; and `u₀ ≥ 1` is the sharp half-line
on which `u ↦ F_u(x)` is log-concave (strictly on `x > 0`, multiplicatively on all `x ≥ 0`) for all
admissible `h`.
Settled by `reciprocalGammaTuranian_classification`. -/
@[open_question, search_keys "reciprocal gamma" "Turanian" "Kalmykov Karp" "log-concavity" "Mittag-Leffler" "hypergeometric" "sign change" "gamma function"]
def ReciprocalGammaTuranianClassification : Prop :=
  ReciprocalGammaTuranianClassificationStatement

/-- Proof of `ReciprocalGammaTuranianClassification` from `reciprocalGammaTuranian_classification`. -/
theorem reciprocalGammaTuranianClassification_proved :
    ReciprocalGammaTuranianClassification :=
  reciprocalGammaTuranian_classification

end TruthMines.ReciprocalGammaLogConcavity
