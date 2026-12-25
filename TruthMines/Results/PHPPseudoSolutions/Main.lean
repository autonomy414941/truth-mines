module

public import TruthMines.Results.PHPPseudoSolutions.ConflictAndRestrictedOmega

/-!
# Negative Resolution of Krajíček's Problem 4.4 (Question 1) for Odd Primes

Main theorems analyzing the candidate pigeonhole pseudo-solution family $\Omega_{n, \epsilon}$ of
Jan Krajíček, *Extended Nullstellensatz proof systems*, Proceedings of the American Mathematical
Society 152(11) (2024), 4881–4892 (`arXiv:2301.10617v3`, which fixes base-2 logarithms
$\log = \log_2$ on p. 3), **Problem 4.4** (and its **Definition 4.2** candidate family with respect
to **Problem 3.5** and the $(d_0, (2p + 1)\log_2 S, S^{-1})$-pseudo-solution hypothesis of
**Theorem 3.2**; in `arXiv:2609.35927v2`, Section 4, Krajíček notes that "candidate
pseudo-solutions were defined already in [8, Sec.4] but we left it there as an open [8, Problem 4.4]
to show that they are indeed pseudo-solutions with the required properties").

## Context and closest prior results

- In `TruthMines/Results/PvsNPBarriers/KrajicekLemma4Obstructions.lean`,
  `lemma5_1ExpectedError_readOnceColumnTree_ge` shows that the `readOnceColumnTree` family incurs
  Lemma 5.1 design-sampling error at least $((n - m) / n)(1 - (m + 1)m / (n(n - 1)))$, and
  `lemma4HoleSumTree_lemma5_1ExpectedError_ge` shows that `lemma4HoleSumTree` incurs error at least
  $(n - m) / n$.
- Externally, the rank-obstruction record `gcy-p92-krajicek-rank-obstruction-v1-r3-3` reports a
  conditional large-prime obstruction for Problem 3.5 while leaving small primes and the explicit
  restriction family $\Omega_{n, \epsilon}$ of Problem 4.4 open.

## Summary of main theorems

- **Finite-`n` conflict-tree thresholds on `OmegaRestrictedWithHoles`**:
  - `not_isPseudoSolution_omegaRestrictedWithHoles_all_primes`: For **all primes $p \ge 2$**
    (including $p = 2$), `2 ≤ d₀ ≤ d`, `2 * d ≤ m ≤ n`, and `1 ≤ S`, rules out
    `(d₀, e, 1 / S)`-pseudo-solutions whenever `Nat.clog 2 S + 3 ≤ m` and
    `Nat.clog 2 S + Nat.clog 2 n + 3 ≤ e`.
  - `not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime`: For **all odd primes $p \ge 3$**,
    rules out `(d₀, e, 1 / S)`-pseudo-solutions across the strictly wider range
    `2 * Nat.clog 2 S + 10 ≤ 3 * m` and `2 * Nat.clog 2 S + 3 * Nat.clog 2 n + 10 ≤ 3 * e`.
- **Asymptotic consequences for Problem 4.4 and the Theorem 3.2 pseudo-solution hypothesis**:
  - `refute_krajicek_2024_problem_4_4_odd_prime`: Negatively resolves **Problem 4.4 Question 1**
    (whether $\Omega_{n, \epsilon}$ solves **Problem 3.5** for every constant $r \ge 1$) for **all
    odd primes $p \ge 3$** and arbitrary even or odd remaining-hole schedules $m(n)$ with
    $2 d(n) \le m(n) \le n$ and $d(n) / \lceil \log_2 n \rceil \to \infty$. Specifically, for all
    integers $r \ge r_0 = 200$ (which suffices to refute the universal-$\forall r \ge 1$ statement
    of Problem 3.5; note that $(\frac{2}{3}r + 1)\log_2 n < r \log_2 n$ holds for $r \ge 4$ and
    $(\frac{2}{3}r + 1)\log_2 n < r \ln n$ holds once $r > (\ln 2 - 2/3)^{-1} \approx 37.76$, i.e.
    $r \ge 38$) and every height schedule `e n ≥ (69 * r * Nat.log 2 n) / 100` (covering both the
    published base-2 height $r \lfloor \log_2 n \rfloor$ and natural-log $\lfloor r \ln n \rfloor$),
    `OmegaRestrictedWithHoles` is eventually not a `(d₀ n, e n, 1 / n^r)`-pseudo-solution. (For a
    schedule such as $d_0(n) = \lceil (\log_2 n)^r \rceil$ satisfying $d_0(n) \le d(n)$ eventually,
    passing `fun n => min (d₀ n) (d n)` satisfies `hdd` for all `n` and agrees with `d₀ n` for all
    sufficiently large `n`.)
  - `refute_krajicek_2024_question_2_equal_exponent_odd_prime`: Rules out **Problem 4.4 Question 2**
    in the unit-constant equal-or-smaller exponent sub-regime over **all odd primes $p \ge 3$**:
    whenever `L n ≤ m n`, `L n ≤ e n`, and `3 * Nat.clog 2 n + 10 ≤ L n` eventually (covering
    $L(n) = \lfloor n^{\delta_3} \rfloor \le e(n)$ and $m(n) = \lfloor n^\epsilon \rfloor$ for
    any $0 < \delta_3 \le \min(\delta_2, \epsilon)$), `OmegaRestrictedWithHoles` is eventually not a
    `(d₀ n, e n, 1 / 2^(L n))`-pseudo-solution.
  - `not_isPseudoSolution_ens_and_subexp_all_primes`: For **all primes $p \ge 2$** (including
    $p = 2$), shows that `OmegaRestrictedWithHoles` is eventually not a `(d₀ n, e n, 1 / S n)`-pseudo-solution
    whenever `Nat.clog 2 (S n) + 3 ≤ m n` and `Nat.clog 2 (S n) + Nat.clog 2 n + 3 ≤ e n`
    eventually. In particular, $\Omega_{n, \epsilon}$ cannot serve as the
    $(d_0(n), (2p + 1)\log_2 S(n), S(n)^{-1})$-pseudo-solution required by Theorem 3.2 for any
    schedule $S(n) \ge n^2$ satisfying this all-primes remaining-hole bound
    $\lceil \log_2 S(n) \rceil + 3 \le m(n) \le n$ (and likewise fails Problem 4.4 Question 2 across
    all strict-exponent triples $0 < \delta_3 < \min(\delta_2, \epsilon)$).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PHPPseudoSolutions

open scoped BigOperators Classical

/-- **Exact Finite-`n` All-Primes Pseudo-Solution Threshold on `OmegaRestrictedWithHoles`**:
For **every** prime `p ≥ 2` (including `p = 2`), `2 ≤ d₀ ≤ d`, `2 * d ≤ m ≤ n`, and `1 ≤ S`,
whenever `Nat.clog 2 S + 3 ≤ m` and `Nat.clog 2 S + Nat.clog 2 n + 3 ≤ e`,
`OmegaRestrictedWithHoles n p m d₀ d hd` is **not** a `(d₀, e, 1 / S)`-pseudo-solution of
`negPHPSystem n p` (a degree-2 tree of height `≤ e` achieves failure probability `≤ 2 / (3 * S) < 1 / S`). -/
theorem not_isPseudoSolution_omegaRestrictedWithHoles_all_primes_aux
    (n p m d₀ d e S : ℕ) [Fact p.Prime]
    (hd2 : 2 ≤ d₀) (hd : d₀ ≤ d) (hdm : 2 * d ≤ m) (hmn : m ≤ n) (hS : 1 ≤ S)
    (hm_S : Nat.clog 2 S + 3 ≤ m)
    (he_S : Nat.clog 2 S + Nat.clog 2 n + 3 ≤ e) :
    (OmegaRestrictedWithHoles n p m d₀ d hd).Nonempty ∧
    (∀ ω ∈ OmegaRestrictedWithHoles n p m d₀ d hd, IsDesign (negPHPSystem n p) d₀ ω) ∧
    ¬ IsPseudoSolution (negPHPSystem n p) d₀ e ((1 : ℚ) / (S : ℚ))
        (OmegaRestrictedWithHoles n p m d₀ d hd) := by
  have hne_des := omegaRestrictedWithHoles_nonempty_and_designs n p m d₀ d
    (by omega) hd (by omega) hmn
  refine ⟨hne_des.1, hne_des.2, ?_⟩
  let t := Nat.clog 2 S + 3
  rcases exists_conflict_tree_omegaRestrictedWithHoles_le n p m d₀ d t hd2 hd hdm hmn with
    ⟨T, hT_height, hT_fail⟩
  intro hps
  have hT_le_e : T.height ≤ e := hT_height.trans (by dsimp [t]; omega)
  have hge := hps.2.2 T hT_le_e
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h8S_le_pt : 8 * S ≤ p ^ t := by
    have hS_pow : S ≤ 2 ^ (Nat.clog 2 S) := Nat.le_pow_clog (by norm_num : 1 < 2) S
    calc 8 * S
      _ ≤ 8 * 2 ^ (Nat.clog 2 S) := Nat.mul_le_mul_left 8 hS_pow
      _ = 2 ^ t := by dsimp [t]; rw [pow_add]; ring
      _ ≤ p ^ t := Nat.pow_le_pow_left hp2 t
  have h8S_le_pm : 8 * S ≤ p ^ m :=
    h8S_le_pt.trans (Nat.pow_le_pow_right (by omega) hm_S)
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast (by omega : 0 < S)
  have h8S_pos : (0 : ℚ) < 8 * (S : ℚ) := by linarith
  have hpt_pos : (0 : ℚ) < (p : ℚ) ^ t :=
    pow_pos (by exact_mod_cast (by omega : 0 < p)) t
  have hpm_pos : (0 : ℚ) < (p : ℚ) ^ m :=
    pow_pos (by exact_mod_cast (by omega : 0 < p)) m
  have h1_pt : (1 : ℚ) / ((p : ℚ) ^ t) ≤ (1 : ℚ) / (8 * (S : ℚ)) := by
    rw [div_le_div_iff₀ hpt_pos h8S_pos, one_mul, one_mul]
    exact_mod_cast h8S_le_pt
  have h1_pm : (1 : ℚ) / ((p : ℚ) ^ m) ≤ (1 : ℚ) / (8 * (S : ℚ)) := by
    rw [div_le_div_iff₀ hpm_pos h8S_pos, one_mul, one_mul]
    exact_mod_cast h8S_le_pm
  have hfail_lt :
      conflictFailProb (OmegaRestrictedWithHoles n p m d₀ d hd) T < (1 : ℚ) / (S : ℚ) := by
    have hle : conflictFailProb (OmegaRestrictedWithHoles n p m d₀ d hd) T ≤
        (2 : ℚ) / (3 * (S : ℚ)) := by
      have halg : (8 / 3 : ℚ) * ((1 : ℚ) / (8 * (S : ℚ)) + (1 : ℚ) / (8 * (S : ℚ))) =
          (2 : ℚ) / (3 * (S : ℚ)) := by ring
      linarith
    have hlt : (2 : ℚ) / (3 * (S : ℚ)) < (1 : ℚ) / (S : ℚ) := by
      rw [div_lt_div_iff₀ (by linarith) hS_pos]
      linarith
    exact lt_of_le_of_lt hle hlt
  linarith

/-- **Exact Finite-`n` Odd-Prime Pseudo-Solution Threshold on `OmegaRestrictedWithHoles`**:
For **every** odd prime `p ≥ 3`, `2 ≤ d₀ ≤ d`, `2 * d ≤ m ≤ n`, and `1 ≤ S`, whenever
`2 * Nat.clog 2 S + 10 ≤ 3 * m` and `2 * Nat.clog 2 S + 3 * Nat.clog 2 n + 10 ≤ 3 * e`,
`OmegaRestrictedWithHoles n p m d₀ d hd` is **not** a `(d₀, e, 1 / S)`-pseudo-solution of
`negPHPSystem n p` (since $p^2 \ge 9 > 8 = 2^3$, a degree-2 tree of height `≤ e` achieves
failure probability `≤ 16 / (27 * S) < 1 / S`). -/
theorem not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime_aux
    (n p m d₀ d e S : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (hd2 : 2 ≤ d₀) (hd : d₀ ≤ d) (hdm : 2 * d ≤ m) (hmn : m ≤ n) (hS : 1 ≤ S)
    (hm_S : 2 * Nat.clog 2 S + 10 ≤ 3 * m)
    (he_S : 2 * Nat.clog 2 S + 3 * Nat.clog 2 n + 10 ≤ 3 * e) :
    (OmegaRestrictedWithHoles n p m d₀ d hd).Nonempty ∧
    (∀ ω ∈ OmegaRestrictedWithHoles n p m d₀ d hd, IsDesign (negPHPSystem n p) d₀ ω) ∧
    ¬ IsPseudoSolution (negPHPSystem n p) d₀ e ((1 : ℚ) / (S : ℚ))
        (OmegaRestrictedWithHoles n p m d₀ d hd) := by
  have hne_des := omegaRestrictedWithHoles_nonempty_and_designs n p m d₀ d
    (by omega) hd (by omega) hmn
  refine ⟨hne_des.1, hne_des.2, ?_⟩
  let k := (Nat.clog 2 S + 2) / 3
  let t := 2 * k + 2
  have hk_ge : Nat.clog 2 S ≤ 3 * k := by dsimp [k]; omega
  have h3t_le : 3 * t ≤ 2 * Nat.clog 2 S + 10 := by dsimp [t, k]; omega
  have htm : t ≤ m := by omega
  have hte : Nat.clog 2 n + t ≤ e := by omega
  rcases exists_conflict_tree_omegaRestrictedWithHoles_le n p m d₀ d t hd2 hd hdm hmn with
    ⟨T, hT_height, hT_fail⟩
  intro hps
  have hT_le_e : T.height ≤ e := hT_height.trans hte
  have hge := hps.2.2 T hT_le_e
  have h9S_le_pt : 9 * S ≤ p ^ t := by
    have hS_pow : S ≤ 2 ^ (3 * k) :=
      (Nat.le_pow_clog (by norm_num : 1 < 2) S).trans
        (Nat.pow_le_pow_right (by norm_num) hk_ge)
    have h8_9 : 2 ^ (3 * k) ≤ 3 ^ (2 * k) := by
      calc 2 ^ (3 * k)
        _ = (2 ^ 3) ^ k := pow_mul 2 3 k
        _ ≤ (3 ^ 2) ^ k := Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 3 ^ 2) k
        _ = 3 ^ (2 * k) := (pow_mul 3 2 k).symm
    calc 9 * S
      _ ≤ 9 * 2 ^ (3 * k) := Nat.mul_le_mul_left 9 hS_pow
      _ ≤ 9 * 3 ^ (2 * k) := Nat.mul_le_mul_left 9 h8_9
      _ = 3 ^ t := by dsimp [t]; rw [pow_add]; ring
      _ ≤ p ^ t := Nat.pow_le_pow_left hp t
  have h9S_le_pm : 9 * S ≤ p ^ m :=
    h9S_le_pt.trans (Nat.pow_le_pow_right (by omega) htm)
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast (by omega : 0 < S)
  have h9S_pos : (0 : ℚ) < 9 * (S : ℚ) := by linarith
  have hpt_pos : (0 : ℚ) < (p : ℚ) ^ t :=
    pow_pos (by exact_mod_cast (by omega : 0 < p)) t
  have hpm_pos : (0 : ℚ) < (p : ℚ) ^ m :=
    pow_pos (by exact_mod_cast (by omega : 0 < p)) m
  have h1_pt : (1 : ℚ) / ((p : ℚ) ^ t) ≤ (1 : ℚ) / (9 * (S : ℚ)) := by
    rw [div_le_div_iff₀ hpt_pos h9S_pos, one_mul, one_mul]
    exact_mod_cast h9S_le_pt
  have h1_pm : (1 : ℚ) / ((p : ℚ) ^ m) ≤ (1 : ℚ) / (9 * (S : ℚ)) := by
    rw [div_le_div_iff₀ hpm_pos h9S_pos, one_mul, one_mul]
    exact_mod_cast h9S_le_pm
  have hfail_lt :
      conflictFailProb (OmegaRestrictedWithHoles n p m d₀ d hd) T < (1 : ℚ) / (S : ℚ) := by
    have hle : conflictFailProb (OmegaRestrictedWithHoles n p m d₀ d hd) T ≤
        (16 : ℚ) / (27 * (S : ℚ)) := by
      have halg : (8 / 3 : ℚ) * ((1 : ℚ) / (9 * (S : ℚ)) + (1 : ℚ) / (9 * (S : ℚ))) =
          (16 : ℚ) / (27 * (S : ℚ)) := by ring
      linarith
    have hlt : (16 : ℚ) / (27 * (S : ℚ)) < (1 : ℚ) / (S : ℚ) := by
      rw [div_lt_div_iff₀ (by linarith) hS_pos]
      linarith
    exact lt_of_le_of_lt hle hlt
  linarith

/-- **Negative Resolution of Krajíček's *Proc. AMS* 2024 Problem 4.4 (Question 1, Odd Primes)**:
For every odd prime `p ≥ 3` and every remaining-hole and degree schedule `m d : ℕ → ℕ` with
`2 * d n ≤ m n ≤ n` eventually and `d n / Nat.clog 2 n → ∞` (covering arbitrary even or odd
$m(n) = \lfloor n^\epsilon \rfloor$ with $d(n) = m(n) / 2$ in Definition 4.2), there exists
`r₀ = 200 ≥ 1` such that for every integer `r ≥ r₀`, every query-degree schedule `d₀` with
`hdd : ∀ n, d₀ n ≤ d n` and `2 ≤ d₀ n` eventually (for any schedule such as
$d_0(n) = \lceil (\log_2 n)^r \rceil$ satisfying $d_0(n) \le d(n)$ eventually — e.g. when
$d(n) = \lfloor \lfloor n^\epsilon \rfloor / 2 \rfloor$ as in Definition 4.2 — passing
`fun n => min (d₀ n) (d n)` satisfies `hdd` everywhere and equals `d₀ n` for all sufficiently large
`n`), and every height schedule `e n ≥ (69 * r * Nat.log 2 n) / 100` (covering both the published
base-2 logarithm $r \lfloor \log_2 n \rfloor$ and natural logarithm $\lfloor r \ln n \rfloor$, since
$\ln 2 > 0.6931 > 69 / 100$), for all sufficiently large `n`,
`OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)` is **not** a
`(d₀ n, e n, 1 / n^r)`-pseudo-solution of `negPHPSystem n p`. -/
theorem refute_krajicek_2024_problem_4_4_odd_prime_aux
    (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (m d : ℕ → ℕ)
    (hm_range : ∃ N₀, ∀ n ≥ N₀, 2 * d n ≤ m n ∧ m n ≤ n)
    (hd_superlog : ∀ M : ℕ, ∃ N₀, ∀ n ≥ N₀, M * Nat.clog 2 n ≤ d n) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
      ∀ (d₀ e : ℕ → ℕ) (hdd : ∀ n, d₀ n ≤ d n),
        (∃ N₀, ∀ n ≥ N₀, 2 ≤ d₀ n) →
        (∃ N₀, ∀ n ≥ N₀, (69 * r * Nat.log 2 n) / 100 ≤ e n) →
        ∃ N₀ : ℕ, ∀ n ≥ N₀,
          (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)).Nonempty ∧
          (∀ ω ∈ OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n),
            IsDesign (negPHPSystem n p) (d₀ n) ω) ∧
          ¬ IsPseudoSolution (negPHPSystem n p) (d₀ n) (e n)
              ((1 : ℚ) / ((n : ℚ) ^ r))
              (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)) := by
  refine ⟨200, by norm_num, ?_⟩
  intro r hr d₀ e hdd hd₀_ge2 he_ge
  rcases hm_range with ⟨N₁, hN₁⟩
  rcases hd_superlog (r + 5) with ⟨N₂, hN₂⟩
  rcases hd₀_ge2 with ⟨N₃, hN₃⟩
  rcases he_ge with ⟨N₄, hN₄⟩
  let N₀ := max (max N₁ N₂) (max (max N₃ N₄) (2 ^ 40))
  refine ⟨N₀, ?_⟩
  intro n hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : N₃ ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hn4 : N₄ ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hn_pow40 : 2 ^ 40 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  rcases hN₁ n hn1 with ⟨hdm, hmn⟩
  have hd_M : (r + 5) * Nat.clog 2 n ≤ d n := hN₂ n hn2
  have hd₀_2 : 2 ≤ d₀ n := hN₃ n hn3
  have he_low : (69 * r * Nat.log 2 n) / 100 ≤ e n := hN₄ n hn4
  have hlog_ge40 : 40 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn_pow40
  have hclog_le : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)
  have hclog_nr : Nat.clog 2 (n ^ r) ≤ r * Nat.clog 2 n := by
    refine Nat.clog_le_of_le_pow ?_
    calc n ^ r
      _ ≤ (2 ^ (Nat.clog 2 n)) ^ r :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num : 1 < 2) n) r
      _ = 2 ^ (r * Nat.clog 2 n) := by rw [← pow_mul, Nat.mul_comm]
  have hm_S : 2 * Nat.clog 2 (n ^ r) + 10 ≤ 3 * m n := by
    have hclog_pos : 1 ≤ Nat.clog 2 n :=
      Nat.clog_pos (by norm_num : 1 < 2) (by omega)
    nlinarith
  have he_S : 2 * Nat.clog 2 (n ^ r) + 3 * Nat.clog 2 n + 10 ≤ 3 * e n := by
    have hdiv : 69 * r * Nat.log 2 n ≤ 100 * ((69 * r * Nat.log 2 n) / 100) + 99 := by omega
    have h1 : 2 * Nat.clog 2 (n ^ r) + 3 * Nat.clog 2 n + 10 ≤
        2 * r * (Nat.log 2 n + 1) + 3 * (Nat.log 2 n + 1) + 10 := by
      nlinarith
    have h2 : 100 * (2 * r * (Nat.log 2 n + 1) + 3 * (Nat.log 2 n + 1) + 10) + 297 ≤
        3 * (69 * r * Nat.log 2 n) := by
      nlinarith
    have h3 : 2 * r * (Nat.log 2 n + 1) + 3 * (Nat.log 2 n + 1) + 10 ≤
        3 * ((69 * r * Nat.log 2 n) / 100) := by
      omega
    exact h1.trans (h3.trans (Nat.mul_le_mul_left 3 he_low))
  have hcast_pow : ((1 : ℚ) / ((n : ℚ) ^ r)) = (1 : ℚ) / ((n ^ r : ℕ) : ℚ) := by
    push_cast; rfl
  rw [hcast_pow]
  exact not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime_aux
    n p (m n) (d₀ n) (d n) (e n) (n ^ r) hp hd₀_2 (hdd n) hdm hmn
    (Nat.one_le_pow r n (by omega)) hm_S he_S

/-- **Unit-Constant Equal-Exponent Question 2 Obstruction for Odd Primes (*Proc. AMS* 2024,
Problem 4.4)**:
For every odd prime `p ≥ 3` and schedules `L m d₀ d e : ℕ → ℕ` with `2 ≤ d₀ n ≤ d n`,
`2 * d n ≤ m n ≤ n`, `L n ≤ m n`, `L n ≤ e n`, and `3 * Nat.clog 2 n + 10 ≤ L n` eventually
(covering unit-constant subexponential schedules $L(n) = \lfloor n^{\delta_3} \rfloor$,
$e(n) = \lfloor n^{\delta_2} \rfloor$, and $m(n) = \lfloor n^\epsilon \rfloor$ across the entire
equal-or-smaller exponent regime $0 < \delta_3 \le \min(\delta_2, \epsilon)$), for all sufficiently
large `n`, `OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)` is **not** a
`(d₀ n, e n, 1 / 2^(L n))`-pseudo-solution of `negPHPSystem n p`. -/
theorem refute_krajicek_2024_question_2_equal_exponent_odd_prime_aux
    (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (L m d₀ d e : ℕ → ℕ) (hdd : ∀ n, d₀ n ≤ d n)
    (hm_range : ∃ N₀, ∀ n ≥ N₀, 2 ≤ d₀ n ∧ 2 * d n ≤ m n ∧ m n ≤ n)
    (hL_le_m : ∃ N₀, ∀ n ≥ N₀, L n ≤ m n)
    (hL_le_e : ∃ N₀, ∀ n ≥ N₀, L n ≤ e n)
    (hL_dom : ∃ N₀, ∀ n ≥ N₀, 3 * Nat.clog 2 n + 10 ≤ L n) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)).Nonempty ∧
      (∀ ω ∈ OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n),
        IsDesign (negPHPSystem n p) (d₀ n) ω) ∧
      ¬ IsPseudoSolution (negPHPSystem n p) (d₀ n) (e n)
          ((1 : ℚ) / ((2 : ℚ) ^ (L n)))
          (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)) := by
  rcases hm_range with ⟨N₁, hN₁⟩
  rcases hL_le_m with ⟨N₂, hN₂⟩
  rcases hL_le_e with ⟨N₃, hN₃⟩
  rcases hL_dom with ⟨N₄, hN₄⟩
  let N₀ := max (max N₁ N₂) (max N₃ N₄)
  refine ⟨N₀, ?_⟩
  intro n hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : N₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn4 : N₄ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  rcases hN₁ n hn1 with ⟨hd₀_2, hdm, hmn⟩
  have hLm : L n ≤ m n := hN₂ n hn2
  have hLe : L n ≤ e n := hN₃ n hn3
  have hLlog : 3 * Nat.clog 2 n + 10 ≤ L n := hN₄ n hn4
  have hclog_pow : Nat.clog 2 (2 ^ (L n)) ≤ L n :=
    Nat.clog_le_of_le_pow (le_refl _)
  have hm_S : 2 * Nat.clog 2 (2 ^ (L n)) + 10 ≤ 3 * m n := by omega
  have he_S : 2 * Nat.clog 2 (2 ^ (L n)) + 3 * Nat.clog 2 n + 10 ≤ 3 * e n := by omega
  have hcast_pow : ((1 : ℚ) / ((2 : ℚ) ^ (L n))) = (1 : ℚ) / ((2 ^ (L n) : ℕ) : ℚ) := by
    push_cast; rfl
  rw [hcast_pow]
  exact not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime_aux
    n p (m n) (d₀ n) (d n) (e n) (2 ^ (L n)) hp hd₀_2 (hdd n) hdm hmn
    (Nat.one_le_pow (L n) 2 (by norm_num)) hm_S he_S

/-- **All-Primes Obstruction on $\Omega_{n, \epsilon}$ in the Remaining-Hole-Bounded Theorem 3.2
ENS and Strict-Exponent Question 2 Regimes (*Proc. AMS* 2024)**:
For **every** prime `p ≥ 2` (including `p = 2`), any size schedule `S : ℕ → ℕ` with `1 ≤ S n`
eventually, any remaining-hole and degree schedules `m d₀ d : ℕ → ℕ` with `2 ≤ d₀ n ≤ d n`,
`2 * d n ≤ m n ≤ n` (handling both even and odd $m(n)$), `Nat.clog 2 (S n) + 3 ≤ m n` eventually,
and any tree-height schedule `e n ≥ Nat.clog 2 (S n) + Nat.clog 2 n + 3` eventually, for all
sufficiently large `n`, `OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)` is **not** a
`(d₀ n, e n, 1 / S n)`-pseudo-solution of `negPHPSystem n p`. In particular, $\Omega_{n, \epsilon}$
cannot serve as the $(d_0(n), (2p + 1)\log_2 S(n), S(n)^{-1})$-pseudo-solution required by
Theorem 3.2 for schedules $S(n) \ge n^2$ satisfying the all-primes remaining-hole bound
$\lceil \log_2 S(n) \rceil + 3 \le m(n) \le n$ (note that for odd primes $p \ge 3$,
`not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime` covers the wider range
$2\lceil \log_2 S(n) \rceil + 10 \le 3 m(n)$), and fails Problem 4.4 Question 2 across all
strict-exponent triples $0 < \delta_3 < \min(\delta_2, \epsilon)$. -/
theorem not_isPseudoSolution_ens_and_subexp_all_primes_aux
    (p : ℕ) [Fact p.Prime]
    (S m d₀ d e : ℕ → ℕ) (hdd : ∀ n, d₀ n ≤ d n)
    (hS_pos : ∃ N₀, ∀ n ≥ N₀, 1 ≤ S n)
    (hm_range : ∃ N₀, ∀ n ≥ N₀, 2 ≤ d₀ n ∧ 2 * d n ≤ m n ∧ m n ≤ n)
    (hm_dom : ∃ N₀, ∀ n ≥ N₀, Nat.clog 2 (S n) + 3 ≤ m n)
    (he_dom : ∃ N₀, ∀ n ≥ N₀, Nat.clog 2 (S n) + Nat.clog 2 n + 3 ≤ e n) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)).Nonempty ∧
      (∀ ω ∈ OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n),
        IsDesign (negPHPSystem n p) (d₀ n) ω) ∧
      ¬ IsPseudoSolution (negPHPSystem n p) (d₀ n) (e n)
          ((1 : ℚ) / (S n : ℚ))
          (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)) := by
  rcases hS_pos with ⟨N₁, hN₁⟩
  rcases hm_range with ⟨N₂, hN₂⟩
  rcases hm_dom with ⟨N₃, hN₃⟩
  rcases he_dom with ⟨N₄, hN₄⟩
  let N₀ := max (max N₁ N₂) (max N₃ N₄)
  refine ⟨N₀, ?_⟩
  intro n hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : N₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn4 : N₄ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  rcases hN₂ n hn2 with ⟨hd₀_2, hdm, hmn⟩
  exact not_isPseudoSolution_omegaRestrictedWithHoles_all_primes_aux
    n p (m n) (d₀ n) (d n) (e n) (S n) hd₀_2 (hdd n) hdm hmn
    (hN₁ n hn1) (hN₃ n hn3) (hN₄ n hn4)

end TruthMines.Results.PHPPseudoSolutions
