import TruthMines.Frontier
import TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers.PiltzDivisorLSeriesAndLaurentContinuation
import TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers.MultilinearHyperbolaAndPhaseBlindBarriers
import TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers.SquarefreeTensorAndAllOrderSecondMoments

/-!
# Named Questions and Frontier for the Piltz Divisor Problem, Lindelöf Reduction, and Multilinear Hyperbola Barriers

Registers:
- the settled Dirichlet-series identity `L(d_k, s) = ζ(s)^k`, exact Laplace–Mellin pole integrals,
  parametric Bochner–Abel Laurent continuation, unconditional leading-coefficient uniqueness
  `P.coeff (k - 1) = 1 / (k - 1)!`, and the unconditional Hardy–Littlewood–Titchmarsh reduction
  `PiltzDivisorConjecture → LindelofHypothesis` (`PiltzLaurentUniquenessAndLindelofReduction`),
- the settled summatory hyperbola recursions, all-order two-sided logarithmic envelopes
  `c_k N (log N)^{k - 1} ≤ D_k(N) ≤ N (1 + log N)^{k - 1}`, and the all-`k` (`k ≥ 2`) phase-blind
  multilinear hyperbola scale barrier `(k / 2) N^{(k - 1)/k} ≤ phaseBlindHyperbolaBound A` with
  unique symmetric saddle `A_i = N^{1/k}` (`PiltzMultilinearHyperbolaPhaseBlindScaleBarrier`),
- the settled squarefree tensor collapse `d_k(n) d_l(n) = d_{k l}(n)` vs. exact prime-square
  deficit `(k (k - 1) / 2)^2`, Fréchet–Northwest-Corner matrix coupling and greedy anti-diagonal
  minor elimination, and the two-sided all-order Ramanujan–Wilson second-moment theorem
  `c_k N (log N)^{k^2 - 1} ≤ ∑_{n=1}^N d_k(n)^2 ≤ N (1 + log N)^{k^2 - 1}` with unbounded
  `(log N)^{(k - 1)^2}` amplification over the Cauchy–Schwarz floor
  (`PiltzSquarefreeTensorAndRamanujanWilsonSecondMoments`), and
- the open analytic number theory conjectures `PiltzGeneralDivisorConjecture` and
  `RiemannZetaLindelofHypothesis`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers

open MeasureTheory Set

/-! ## Settled reductions, two-sided moment theorems, and methodological barriers -/

/-- **Unconditional `ζ(s)^k` Laurent continuation, leading-coefficient uniqueness, and the
Hardy–Littlewood–Titchmarsh reduction of the Lindelöf Hypothesis to Piltz's Divisor Conjecture**:
1. `L(d_k, s) = ζ(s)^k` on `1 < s.re` for all `k : ℕ`;
2. `∫_{t > 1} (log t)^j t^{-s} dt = j! / (s - 1)^{j + 1}` on `1 < s.re` for all `j : ℕ`;
3. Any polynomial `P : ℝ[X]` of degree `≤ k - 1` (`k ≥ 1`) satisfying `|Δ_{k, P}(N)| ≤ C N^β`
   (`0 < β < 1`) necessarily has `P.coeff (k - 1) = 1 / (k - 1)!`;
4. `PiltzDivisorConjecture → LindelofHypothesis`. -/
@[open_question, search_keys "Piltz divisor problem" "Lindelof hypothesis reduction" "piltz_conjecture_implies_lindelofHypothesis"]
def PiltzLaurentUniquenessAndLindelofReduction : Prop :=
  (∀ (k : ℕ) (s : ℂ), 1 < s.re →
    LSeries (fun n : ℕ => (piltzDivisor k n : ℂ)) s = (riemannZeta s) ^ k) ∧
  (∀ (j : ℕ) (s : ℂ), 1 < s.re →
    (∫ t : ℝ in Ioi (1 : ℝ), ((Real.log t : ℂ)) ^ j * (t : ℂ) ^ (-s)) =
      (j.factorial : ℂ) / (s - 1) ^ (j + 1)) ∧
  (∀ (k : ℕ), 1 ≤ k → ∀ (P : Polynomial ℝ), P.natDegree ≤ k - 1 →
    ∀ (β C : ℝ), 0 < β → β < 1 → 0 ≤ C →
      (∀ N : ℕ, 1 ≤ N → |piltzDiscreteRemainder k P N| ≤ C * (N : ℝ) ^ β) →
      P.coeff (k - 1) = 1 / ((k - 1).factorial : ℝ)) ∧
  (PiltzDivisorConjecture → LindelofHypothesis)

theorem piltzLaurentUniquenessAndLindelofReduction_proved :
    PiltzLaurentUniquenessAndLindelofReduction :=
  ⟨fun k _ hs => piltzDivisor_LSeries_eq_riemannZeta_pow k hs,
   fun j _ hs => integral_Ioi_log_pow_mul_neg_cpow j hs,
   fun _ hk _ hdeg _ _ hβ0 hβ1 hC hdisc =>
     piltz_leading_coeff_eq_inv_factorial hk hdeg hβ0 hβ1 hC hdisc,
   piltz_conjecture_implies_lindelofHypothesis⟩

/-- **All-order two-sided Piltz summatory envelopes and the all-`k` phase-blind multilinear
hyperbola scale barrier**:
1. `D_{k+1}(N) = ∑_{b=1}^N D_k(N / b)` for all `k, N : ℕ`, and for all `k ≥ 1`, `N ≥ 1`,
   `piltzLowerConst (k - 1) * N * (log N)^{k - 1} ≤ D_k(N) ≤ N * (1 + log N)^{k - 1}`
   with `0 < piltzLowerConst (k - 1)`;
2. For all `k ≥ 2`, `N > 0`, and positive scale cuts `A : Fin k → ℝ` with `N ≤ ∏ i, A i`,
   `(k / 2) N^{(k - 1)/k} ≤ phaseBlindHyperbolaBound A`, with equality iff `∀ i, A i = N^{1/k}`,
   doubling Piltz's conjectural exponent `(k - 1)/(2k)` and satisfying `2 / 3 ≤ (k - 1)/k` for
   all `k ≥ 3`. -/
@[open_question, search_keys "Dirichlet hyperbola method" "Piltz divisor barrier" "multilinear_hyperbola_phase_blind_barrier"]
def PiltzMultilinearHyperbolaPhaseBlindScaleBarrier : Prop :=
  (∀ k N : ℕ, piltzSummatory (k + 1) N = ∑ b ∈ Finset.Icc 1 N, piltzSummatory k (N / b)) ∧
  (∀ k : ℕ, 1 ≤ k → 0 < piltzLowerConst (k - 1) ∧
    ∀ N : ℕ, 1 ≤ N →
      piltzLowerConst (k - 1) * (N : ℝ) * (Real.log (N : ℝ)) ^ (k - 1) ≤ piltzSummatory k N ∧
        piltzSummatory k N ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k - 1)) ∧
  (∀ k : ℕ, 2 ≤ k → ∀ N : ℝ, 0 < N → ∀ A : Fin k → ℝ,
    (∀ i : Fin k, 0 < A i) → N ≤ ∏ i : Fin k, A i →
      (((k : ℝ) / 2) * N ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ phaseBlindHyperbolaBound A) ∧
      ((((k : ℝ) / 2) * N ^ (((k : ℝ) - 1) / (k : ℝ)) = phaseBlindHyperbolaBound A) ↔
        ∀ i : Fin k, A i = N ^ (1 / (k : ℝ))) ∧
      ((((k : ℝ) - 1) / (k : ℝ)) = 2 * (((k : ℝ) - 1) / (2 * (k : ℝ))) ∧
        (1 / 4 : ℝ) ≤ (((k : ℝ) - 1) / (k : ℝ)) - (((k : ℝ) - 1) / (2 * (k : ℝ))) ∧
        (3 ≤ k → (2 / 3 : ℝ) ≤ (((k : ℝ) - 1) / (k : ℝ)))))

theorem piltzMultilinearHyperbolaPhaseBlindScaleBarrier_proved :
    PiltzMultilinearHyperbolaPhaseBlindScaleBarrier :=
  ⟨piltzSummatory_succ_eq_sum_div,
   fun k hk =>
    ⟨piltzLowerConst_pos (k - 1),
     fun _ hN => ⟨piltzSummatory_ge_mul_log_pow hk hN, piltzSummatory_le_mul_one_add_log_pow hk hN⟩⟩,
   fun _ hk _ hN _ hA hcov => multilinear_hyperbola_phase_blind_barrier hk hN hA hcov⟩

/-- **Exact squarefree tensor collapse, prime-square deficit, Fréchet–Northwest-Corner dominance,
and the two-sided all-order Ramanujan–Wilson second-moment theorem**:
1. `d_k(n) * d_l(n) = d_{k * l}(n)` for every non-zero squarefree `n` and all `k, l : ℕ`, whereas
   at every prime square `p^2`, `d_{k^2}(p^2) = d_k(p^2)^2 + (k * (k - 1) / 2)^2` (strictly larger
   for `k ≥ 2`);
2. `d_k(n)^2 ≤ d_{k^2}(n)` for all `k, n : ℕ`;
3. For every `k ≥ 1`, there exists `c_k > 0` such that for all `N ≥ 1`,
   `c_k N (log N)^{k^2 - 1} ≤ ∑_{n=1}^N d_k(n)^2 ≤ N (1 + log N)^{k^2 - 1}`;
4. For every `k ≥ 2`, `∑_{n=1}^N d_k(n)^2` exceeds the Cauchy–Schwarz floor `D_k(N)^2 / N`
   by at least `(c_k / 4^{k - 1}) (log N)^{(k - 1)^2}` for all `N ≥ 4`. -/
@[open_question, search_keys "Ramanujan Wilson divisor second moment" "piltz_second_moment_two_sided_ramanujan_wilson" "piltzDivisor_mul_eq_of_squarefree"]
def PiltzSquarefreeTensorAndRamanujanWilsonSecondMoments : Prop :=
  (∀ n : ℕ, n ≠ 0 → Squarefree n → ∀ k l : ℕ,
    piltzDivisor k n * piltzDivisor l n = piltzDivisor (k * l) n) ∧
  (∀ p : ℕ, p.Prime → ∀ k : ℕ,
    piltzDivisor (k * k) (p ^ 2) =
      (piltzDivisor k (p ^ 2)) ^ 2 + (k * (k - 1) / 2) ^ 2 ∧
      (2 ≤ k → (piltzDivisor k (p ^ 2)) ^ 2 < piltzDivisor (k * k) (p ^ 2))) ∧
  (∀ k n : ℕ, (piltzDivisor k n) ^ 2 ≤ piltzDivisor (k * k) n) ∧
  (∀ k : ℕ, 1 ≤ k →
    ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, 1 ≤ N →
        c * (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1) ≤ piltzSecondMoment k N ∧
          piltzSecondMoment k N ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k * k - 1)) ∧
  (∀ k : ℕ, 2 ≤ k →
    ∃ c : ℝ, 0 < c ∧
      (∀ N : ℕ, 1 ≤ N → (piltzSummatory k N) ^ 2 / (N : ℝ) ≤ piltzSecondMoment k N) ∧
      (∀ N : ℕ, 4 ≤ N →
        (piltzSummatory k N) ^ 2 / (N : ℝ) ≤
          ((4 : ℝ) ^ (k - 1)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * (k - 1)) ∧
        c * ((Real.log (N : ℝ)) ^ ((k - 1) ^ 2)) *
            ((piltzSummatory k N) ^ 2 / (N : ℝ)) ≤
          ((4 : ℝ) ^ (k - 1)) * piltzSecondMoment k N))

theorem piltzSquarefreeTensorAndRamanujanWilsonSecondMoments_proved :
    PiltzSquarefreeTensorAndRamanujanWilsonSecondMoments :=
  ⟨fun _ hn0 hsq k l => piltzDivisor_mul_eq_of_squarefree hn0 hsq k l,
   fun _ hp k => piltzDivisor_prime_sq_deficit hp k,
   piltzDivisor_sq_le_sq_order,
   fun _ hk => piltz_second_moment_two_sided_ramanujan_wilson hk,
   fun _ hk => piltz_second_moment_exceeds_cauchy_schwarz hk⟩

/-! ## Open analytic number theory conjectures -/

/-- **Piltz's General `k`-Fold Divisor Conjecture (1881)**:
For every `k ≥ 2`, there exists a polynomial `P` of degree `≤ k - 1` such that for every `ε > 0`,
`|∑_{n=1}^N d_k(n) - N P(log N)| = O_{k, ε}(N^{(k - 1)/(2k) + ε})`. -/
@[open_question, search_keys "Piltz divisor problem" "PiltzDivisorConjecture" "piltzDiscreteRemainder"]
def PiltzGeneralDivisorConjecture : Prop :=
  PiltzDivisorConjecture

/-- **The Lindelöf Hypothesis (1908)** for the Riemann zeta function on the critical line:
`‖ζ(1/2 + i t)‖ = O_ε(|t|^ε)` for every `ε > 0` and all `|t| ≥ 1`. -/
@[open_question, search_keys "Lindelof hypothesis" "LindelofHypothesis" "riemannZeta critical line"]
def RiemannZetaLindelofHypothesis : Prop :=
  LindelofHypothesis

end TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers
