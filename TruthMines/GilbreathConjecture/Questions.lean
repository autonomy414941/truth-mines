import TruthMines.Frontier
import TruthMines.GilbreathConjecture.Core
import TruthMines.GilbreathConjecture.CroftBoundedGapPhaseTransition
import TruthMines.GilbreathConjecture.TowerEnumerationAndFailureBound
import TruthMines.GilbreathConjecture.LinearThresholdSharpness
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Frontier Registrations for Gilbreath's Conjecture

Registers three genuinely new settled mathematical advances alongside two open frontier
conjectures in `TruthMines.GilbreathConjecture` (without tagging classical prior-art translations):

1. **`ChaseHunterTaoLinearThresholdSharpness`** (*settled*): resolves the linear-growth threshold
   sharpness problem posed by Zachary Chase, Zach Hunter, and Terence Tao (*Gilbreath's
   conjecture: a Cramér random model and a deterministic analysis*, `arXiv:2607.08712v1`, July
   2026, §1.2, Remark 1.5, Remark 4.5), collapsing their breakdown upper bound from `2^{n+1}` down
   to `(1/2 + o(1)) n` (`⌊n/2⌋ + 2⌊√n⌋ + 3`) across the entire maximal non-degenerate `2`-separated
   anti-concentration range `ε ∈ (0, 1/2)`.
2. **`CroftBoundedGapSixEightPhaseTransition`** (*settled*): establishes the exact constant-gap
   phase transition `G = 6` vs. `G = 8` for Hallard Croft's bounded-gap Gilbreath problem (Gardner
   1980; Eppstein 2011) on strictly increasing odd continuations of `(2, 3, 5, 7, 11, ...)`:
   every gap-`≤ 6` continuation satisfies `gilbreathEntry p r 0 = 1` for all `r ≥ 1`, whereas a
   single gap of `8` followed by constant gap `2` forever (`2, 3, 5, 7, 11, 19, 21, 23, 25, ...`)
   locks into a period-`4` limit cycle with `gilbreathEntry p (4 * m + 7) 0 = 3` for all `m : ℕ`.
3. **`ImprovedGilbreathTowerEntropyAndFailureBound`** (*settled*): strictly sharpens Chase, Hunter,
   and Tao's Lemma 4.4 spatial-tower entropy bound and Proposition 4.1 probabilistic failure bound
   (`arXiv:2607.08712v1`, §4) for all `3 ≤ D` and `2 ≤ n` via constructive stars-and-bars
   injections retaining root anchoring `j_l(I_0) = 0` and parent containment (whose first branch
   `C(n + 2k - 3, 2k - 2)` achieves fixed-`m`, `n → ∞` ratio `1 / C(2m, m) ~ √(π m) / 4^m` as
   `m = k - 1 → ∞`, while the second branch `2^{k-1} C(n + k - 2, 2k - 2)` yields universal finite
   strict dominance for all `2 ≤ k ≤ n`).
4. **`GilbreathPrimeDiagonalConjecture`** (*open*): Proth (1878) and Gilbreath (1958) conjecture
   that every iterated absolute-difference row of the sequence of prime numbers begins with `1`.
5. **`ChaseHunterTaoContinuousGilbreathDecayQuestion`** (*open*): Chase, Hunter, and Tao's
   continuous exponential-gap Gilbreath expectation decay conjecture `c_r → 0` as `r → ∞`
   (`arXiv:2607.08712v1`, §1.2 and Remark 1.5; OEIS A397880 / A395556).
-/

set_option autoImplicit false

namespace TruthMines.GilbreathConjecture

open scoped BigOperators Classical
open MeasureTheory ProbabilityTheory

/-- **Linear-Growth Threshold Sharpness for Chase–Hunter–Tao's Random Gilbreath Theorem**
(`arXiv:2607.08712v1`, §1.2, Remark 1.5, Remark 4.5):
No probability measure on `ℕ` satisfies `2`-separated anti-concentration `≤ 1 - ε` for `ε > 1/2`,
and for every `ε ∈ (0, 1/2)` there exists an explicit product probability measure `μ` on
`ℕ → Fin 3` and mutually independent random variables `X : ℕ → (ℕ → Fin 3) → ℕ` such that:
- `X i ω ≤ (i + 1) / 2 + 2 * Nat.sqrt (i + 1) + 3` for all `i` and `ω` (collapsing CHT's `2^{n+1}`
  breakdown rate to `(1/2 + o(1)) (i + 1)`);
- `(μ {ω | X i ω ∈ A}).toReal ≤ 1 - ε` for all `i` and all `2`-separated `A ⊆ ℕ`;
- with `μ`-probability `1`, `gilbreathEntry (fun k => X k ω) n 0 ≥ 3` infinitely often. -/
@[open_question, search_keys "Gilbreath's conjecture" "2607.08712"
  "Chase Hunter Tao" "Remark 4.5" "linear threshold"]
def ChaseHunterTaoLinearThresholdSharpness : Prop :=
  (∀ (ν : Measure ℕ), IsProbabilityMeasure ν → ∀ ε : ℝ,
    (∀ A : Set ℕ, IsTwoSeparated A → (ν A).toReal ≤ 1 - ε) → ε ≤ 1 / 2) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ (μ : Measure (ℕ → Fin 3)) (X : ℕ → (ℕ → Fin 3) → ℕ),
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun X μ ∧
      (∀ (i : ℕ) (ω : ℕ → Fin 3), X i ω ≤ (i + 1) / 2 + 2 * Nat.sqrt (i + 1) + 3) ∧
      (∀ (i : ℕ) (A : Set ℕ), IsTwoSeparated A → (μ {ω | X i ω ∈ A}).toReal ≤ 1 - ε) ∧
      μ {ω | ∀ N : ℕ, ∃ n ≥ N, 3 ≤ gilbreathEntry (fun k => X k ω) n 0} = 1)

theorem chaseHunterTaoLinearThresholdSharpness_proved :
    ChaseHunterTaoLinearThresholdSharpness := by
  refine ⟨fun ν hν ε hsep => @two_separated_eps_le_half ν hν ε hsep, ?_⟩
  intro ε hε_pos hε_lt
  refine ⟨gilbreathLinearMeasure hε_pos hε_lt, fun i ω => spikeValMap i (ω i), ?_⟩
  exact chase_hunter_tao_linear_threshold_sharpness hε_pos hε_lt

/-- **Exact `G = 6` vs. `G = 8` Constant-Gap Phase Transition for Croft's Gilbreath Problem**:
1. Every strictly increasing odd continuation `p : ℕ → ℕ` of `(2, 3, 5, ...)` (`p 0 = 2`,
   `p 1 = 3`, `p 2 = 5`) with consecutive gaps `≤ 6` in which at least one gap of `4` precedes any
   gap of `6` — and in particular **every** strictly increasing odd continuation of the first five
   primes `(2, 3, 5, 7, 11)` with gaps `≤ 6` — satisfies `gilbreathEntry p r 0 = 1` for all
   `r ≥ 1`.
2. At gap bound `G = 8`, there exists a strictly increasing sequence `p : ℕ → ℕ` agreeing with the
   first five primes `(2, 3, 5, 7, 11)`, consisting of odd integers for `n ≥ 1`, having all gaps
   `≤ 8` and constant minimal even gap `2` for all `n ≥ 5`, such that
   `gilbreathEntry p (4 * m + 7) 0 = 3 ≠ 1` for every `m : ℕ`. -/
@[open_question, search_keys "Gilbreath's conjecture" "Hallard Croft"
  "Anti-Gilbreath sequences" "bounded gaps" "2607.08712"]
def CroftBoundedGapSixEightPhaseTransition : Prop :=
  (∀ (p : ℕ → ℕ), p 0 = 2 → p 1 = 3 → p 2 = 5 →
    (∀ k : ℕ, p (k + 2) = p (k + 1) + 2 ∨ p (k + 2) = p (k + 1) + 4 ∨ p (k + 2) = p (k + 1) + 6) →
    (∃ k₀ : ℕ, p (k₀ + 2) = p (k₀ + 1) + 4 ∧ ∀ j < k₀, p (j + 2) ≤ p (j + 1) + 4) →
    ∀ r ≥ 1, gilbreathEntry p r 0 = 1) ∧
  (∀ (p : ℕ → ℕ), p 0 = 2 → p 1 = 3 → p 2 = 5 → p 3 = 7 → p 4 = 11 →
    (∀ k : ℕ, p (k + 2) = p (k + 1) + 2 ∨ p (k + 2) = p (k + 1) + 4 ∨ p (k + 2) = p (k + 1) + 6) →
    ∀ r ≥ 1, gilbreathEntry p r 0 = 1) ∧
  (∃ (p : ℕ → ℕ),
    StrictMono p ∧
    p 0 = 2 ∧ p 1 = 3 ∧ p 2 = 5 ∧ p 3 = 7 ∧ p 4 = 11 ∧
    (∀ k < 5, Nat.Prime (p k)) ∧
    (∀ k ≥ 1, p k % 2 = 1) ∧
    (∀ k ≥ 1, p (k + 1) - p k ∈ ({2, 4, 8} : Set ℕ)) ∧
    (∀ k ≥ 5, p (k + 1) - p k = 2) ∧
    (∀ m : ℕ, gilbreathEntry p (4 * m + 7) 0 = 3))

theorem croftBoundedGapSixEightPhaseTransition_proved :
    CroftBoundedGapSixEightPhaseTransition := by
  refine ⟨fun _ hp0 hp1 hp2 hodd hfour =>
      croft_gap_six_absorbing_wall hp0 hp1 hp2 hodd hfour,
    fun _ hp0 hp1 hp2 hp3 hp4 hodd =>
      croft_gap_six_from_first_five_primes hp0 hp1 hp2 hp3 hp4 hodd,
    ⟨croftGapEightSeq,
      croftGapEightSeq_strictMono_and_gaps.1,
      rfl, rfl, rfl, rfl, rfl,
      ?_,
      croftGapEightSeq_strictMono_and_gaps.2.1,
      croftGapEightSeq_strictMono_and_gaps.2.2.1,
      croftGapEightSeq_strictMono_and_gaps.2.2.2,
      croft_gap_eight_eventual_two_counterexample.1⟩⟩
  intro k hk
  interval_cases k
  · exact croftGapEightSeq_first_five_primes.2.1
  · exact croftGapEightSeq_first_five_primes.2.2.2.1
  · exact croftGapEightSeq_first_five_primes.2.2.2.2.2.1
  · exact croftGapEightSeq_first_five_primes.2.2.2.2.2.2.2.1
  · exact croftGapEightSeq_first_five_primes.2.2.2.2.2.2.2.2.2

/-- **Sharpening of Chase–Hunter–Tao's Spatial-Tower Entropy and Failure Bound**
(strictly improving Lemma 4.4 and Proposition 4.1 of `arXiv:2607.08712v1`; putting `m = k - 1`,
as `n → ∞` at fixed `m` the first branch `C(n + 2m - 1, 2m)` has limit ratio `1 / C(2m, m) ~
√(π m) / 4^m` as `m → ∞`, while the second branch gives finite strict dominance for all `2 ≤ k ≤ n`):
1. For all `2 ≤ k ≤ n`, `|spatialTowers n k| ≤ C(n + 2k - 3, 2k - 2)` and
   `|spatialTowers n k| ≤ 2^{k - 1} C(n + k - 2, 2k - 2) < C(n - 1, k - 1) C(n + k - 1, k - 1)`.
2. For all `n ≥ 2` and `D ≥ 3`, `improvedTowerPrefactor n D < chaseHunterTaoTowerPrefactor n D`.
3. For all `n ≥ 1`, `D : ℕ`, and independent distributions `p : Fin n → Fin (D + 1) → ℝ` with
   `2`-separated upper bounds `ρ : Fin n → ℝ`,
   `P(2 ≤ a_{(n - 1, 0)})^2 ≤ (improvedTowerPrefactor n D)^2 ∏_{i < n} ρ_i`. -/
@[open_question, search_keys "Gilbreath's conjecture" "2607.08712"
  "spatial towers" "Proposition 4.1" "Lemma 4.4"]
def ImprovedGilbreathTowerEntropyAndFailureBound : Prop :=
  (∀ {n k : ℕ}, 2 ≤ k → k ≤ n →
    (spatialTowers n k).card ≤ (n + 2 * k - 3).choose (2 * k - 2) ∧
    (spatialTowers n k).card ≤ 2 ^ (k - 1) * (n + k - 2).choose (2 * k - 2) ∧
    2 ^ (k - 1) * (n + k - 2).choose (2 * k - 2) <
      (n - 1).choose (k - 1) * (n + k - 1).choose (k - 1)) ∧
  (∀ {n D : ℕ}, 2 ≤ n → 3 ≤ D →
    improvedTowerPrefactor n D < chaseHunterTaoTowerPrefactor n D) ∧
  (∀ {n D : ℕ}, 1 ≤ n →
    ∀ (p : Fin n → Fin (D + 1) → ℝ),
      (∀ i x, 0 ≤ p i x) →
      (∀ i, ∑ x : Fin (D + 1), p i x = 1) →
      ∀ (ρ : Fin n → ℝ),
        (∀ i, 0 ≤ ρ i) → (∀ i, ρ i ≤ 1) →
        (∀ (i : Fin n) (A : Set ℕ), IsTwoSeparated A →
          (∑ x : Fin (D + 1), if x.1 ∈ A then p i x else 0) ≤ ρ i) →
        (prodEventProb p (fun a => 2 ≤ gilbreathEntry (extendBoundedAssign a) (n - 1) 0)) ^ (2 : ℕ) ≤
          (improvedTowerPrefactor n D : ℝ) ^ (2 : ℕ) * ∏ i : Fin n, ρ i)

theorem improvedGilbreathTowerEntropyAndFailureBound_proved :
    ImprovedGilbreathTowerEntropyAndFailureBound :=
  ⟨fun {n k} hk2 hkn =>
    ⟨spatialTowers_card_le_choose_two_mul (by omega) (by omega),
     (spatialTowers_card_lt_chase_hunter_tao hk2 hkn).1,
     (spatialTowers_card_lt_chase_hunter_tao hk2 hkn).2⟩,
   fun hn2 hD3 => improvedTowerPrefactor_lt_chaseHunterTao hn2 hD3,
   fun hn p hp_nn hp_sum ρ hρ_nn hρ_le1 hρ_sep =>
     gilbreath_failure_prob_sq_le_improved hn p hp_nn hp_sum ρ hρ_nn hρ_le1 hρ_sep⟩

/-- **Gilbreath's Conjecture on Prime Differences** (F. Proth 1878; N. L. Gilbreath 1958;
A. M. Odlyzko 1993, verified to `p_n < 10^{13}`):
Does every positive row `r ≥ 1` of the iterated absolute-difference triangle generated by the
prime numbers `(2, 3, 5, 7, 11, 13, ...)` begin with `1`? -/
@[open_question, search_keys "Gilbreath's conjecture" "Norman Gilbreath"
  "Francois Proth" "OEIS A036262" "prime differences"]
def GilbreathPrimeDiagonalConjecture : Prop :=
  GilbreathPrimeConjecture

/-- Real-valued iterated absolute difference on `(r + 1)` inputs `x : Fin (r + 1) → ℝ`. -/
def gilbreathRealVec : {r : ℕ} → (Fin (r + 1) → ℝ) → ℝ
  | 0, x => x 0
  | _ + 1, x => gilbreathRealVec (fun i => |x i.succ - x i.castSucc|)

/-- Continuous i.i.d. `Exp(1)` Gilbreath expectation `c_r = E[a_{(r, 0)}]` (with `c_0 = 1` and
`c_1 = E|X_1 - X_0| = 1` for independent `Exp(1)` inputs) studied by Chase, Hunter, and Tao
(`arXiv:2607.08712v1`, §1.2 and Remark 1.5; OEIS A397880 / A395556). -/
noncomputable def continuousGilbreathMean (r : ℕ) : ℝ :=
  ∫ x : Fin (r + 1) → ℝ in Set.pi Set.univ (fun _ => Set.Ici (0 : ℝ)),
    gilbreathRealVec x * Real.exp (- ∑ i : Fin (r + 1), x i)

/-- **Chase–Hunter–Tao Continuous Exponential-Model Decay Conjecture**
(`arXiv:2607.08712v1`, §1.2 and Remark 1.5; OEIS A397880 / A395556):
Does the expected `r`-th iterated absolute difference `c_r = continuousGilbreathMean r` of `r + 1`
i.i.d. `Exp(1)` random variables converge to `0` as `r → ∞`? -/
@[open_question, search_keys "Gilbreath's conjecture" "2607.08712"
  "OEIS A397880" "OEIS A395556" "Remark 1.5"]
def ChaseHunterTaoContinuousGilbreathDecayQuestion : Prop :=
  Filter.Tendsto continuousGilbreathMean Filter.atTop (nhds 0)

end TruthMines.GilbreathConjecture
