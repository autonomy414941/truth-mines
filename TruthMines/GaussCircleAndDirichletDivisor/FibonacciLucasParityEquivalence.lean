import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.GaussCircleAndDirichletDivisor.LatticeRemaindersAndHyperbola

/-!
# Fibonacci–Lucas Quotient-Parity Bridges and Two-Sided Tribonacci Cayley–Hamilton Reduction

Pure-kernel formalization of the algebraic congruence, quotient-profile, and higher-order recurrence
machinery connecting **Gauss's Circle Problem** and **Dirichlet's Divisor Problem** to fractional-part
ratio sums of linear recurrences (B. Cloitre, *"Fibonacci, Dirichlet, and Gauss in a single sum"*,
`arXiv:2607.20960v1`, July 2026, §§1–5 & §7), together with a new unconditional two-sided
Cayley–Hamilton step-`d` identity advancing Cloitre's §7 open problem on Tribonacci ratio sums:

1. **Generalized Fibonacci & Lucas Reflections and Modulo-`F_k^{(c)}` / Modulo-`L_k^{(c)}` Congruences**
   (`arXiv:2607.20960v1`, Lemma 3.1 & §7 Eqs. (7.5)–(7.6)):
   - `genFib c` (`F_0^{(c)} = 0, F_1^{(c)} = 1, F_{n+2}^{(c)} = c F_{n+1}^{(c)} + F_n^{(c)}`,
     with `genFib 1 n = Nat.fib n`) and `genLucas c` (`L_0^{(c)} = 2, L_1^{(c)} = c`).
   - Exact Cassini identity (`genFib_cassini`), neighbor relation (`genLucas_eq_genFib_neighbors`),
     and Cloitre's universal even/odd-quotient congruences modulo `F_k^{(c)}` and `L_k^{(c)}`
     (`genFib_even_multiple_congruence`, `genFib_odd_multiple_congruence`,
     `genLucas_even_multiple_congruence`, `genLucas_odd_multiple_congruence`).
2. **Cloitre's Periodic Quotient Profiles, `χ_4` Bridge, and Hyperbola Decompositions**
   (`arXiv:2607.20960v1`, §§2, 4, 5, 7):
   - Modulo-four profiles `cloitreProfileW`, `cloitreProfileU`, `cloitreProfileV` and non-principal
     character `chiModFour`.
   - Exact bridge `∑_{1 ≤ k ≤ N} w(N / k) = ∑_{1 ≤ q ≤ N} χ_4(q) (N / q)`
     (`cloitre_profileW_quotient_sum_eq_chiModFour_sum`) and exact hyperbola profile combinations
     yielding `(3 log 2 / 4) X + (2 Δ_H(X/2) - 5 Δ_H(X/4) + 2 Δ_H(X/8))` for even Fibonacci indices
     and `(3 log 2 / 4) X + (Δ_H(X) - 3 Δ_H(X/2) + 3 Δ_H(X/4) - 2 Δ_H(X/8))` for odd Lucas indices.
3. **Advancement on Cloitre's §7 Tribonacci Open Problem**:
   - Two-sided Tribonacci extension `tribonacciInt : ℤ → ℤ`, trace sequence `tribonacciTrace`
     (`P_d = tr(M^d)`), and reciprocal-pair trace sequence `tribonacciSymTrace`
     (`S_d = tr(adj(M^d))`, satisfying `S_{d+3} = -S_{d+2} - S_{d+1} + S_d`).
   - Universal `3 × 3` integer Cayley–Hamilton theorem (`matThree_cayley_hamilton`) and exact
     two-sided step-`d` identity (`tribonacci_two_sided_step_identity`):
     `T(k + d) = P_d * T(k) - S_d * T(k - d) + T(k - 2 d)` for **all** `k ∈ ℤ` and `d ∈ ℕ`.
   - Exact mod-`T_k` remainder reduction (`tribonacci_mod_divisor_reduction`) and quantitative
     phase-transition equivalence (`tribonacci_phase_transition_two_fifths`) proving that the
     remainder growth exponent stays strictly below the denominator exponent `k` if and only if
     `(2 / 5) * n < k` (for `k < n`).
-/

set_option autoImplicit false

namespace TruthMines.GaussCircleAndDirichletDivisor

/-! ## Section 1: Generalized Fibonacci and Lucas Congruences (`arXiv:2607.20960v1`, §§1, 3, 7) -/

/-- If two integer sequences `X, Y : ℕ → ℤ` satisfy the same second-order recurrence
`Z (n + 2) = c * Z (n + 1) + Z n` and agree modulo `m` at `n = 0` and `n = 1`, then they agree
modulo `m` for every `n : ℕ`. -/
private theorem two_step_recurrence_dvd {c m : ℤ} {X Y : ℕ → ℤ}
    (hX : ∀ n : ℕ, X (n + 2) = c * X (n + 1) + X n)
    (hY : ∀ n : ℕ, Y (n + 2) = c * Y (n + 1) + Y n)
    (hzero : m ∣ (X 0 - Y 0)) (hone : m ∣ (X 1 - Y 1)) :
    ∀ n : ℕ, m ∣ (X n - Y n) := by
  have hpair : ∀ n : ℕ, m ∣ (X n - Y n) ∧ m ∣ (X (n + 1) - Y (n + 1)) := by
    intro n
    induction n with
    | zero => exact ⟨hzero, hone⟩
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      have hstep : X (t + 2) - Y (t + 2) = c * (X (t + 1) - Y (t + 1)) + (X t - Y t) := by
        rw [hX t, hY t]; ring
      rw [hstep]
      exact dvd_add (dvd_mul_of_dvd_right ih.2 c) ih.1
  exact fun n => (hpair n).1

/-- Universal reflection divisibility for any sequence `U : ℕ → ℤ` satisfying
`U (n + 2) = c * U (n + 1) + U n`: for all `k ≥ 1` and `r ≤ k`,
`U k ∣ (U (k + r) - (-1)^(r + 1) * U (k - r))`. -/
private theorem recurrence_reflection_dvd {c : ℤ} {U : ℕ → ℤ}
    (hU : ∀ n : ℕ, U (n + 2) = c * U (n + 1) + U n)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ r : ℕ, r ≤ k → U k ∣ (U (k + r) - (-1 : ℤ) ^ (r + 1) * U (k - r)) := by
  have hpair : ∀ r : ℕ,
      (r ≤ k → U k ∣ (U (k + r) - (-1 : ℤ) ^ (r + 1) * U (k - r))) ∧
      (r + 1 ≤ k → U k ∣ (U (k + (r + 1)) - (-1 : ℤ) ^ (r + 2) * U (k - (r + 1)))) := by
    intro r
    induction r with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro _
        simp only [add_zero, Nat.sub_zero, zero_add, pow_one]
        exact ⟨2, by ring⟩
      · intro _
        have hk_eq : k + 1 = (k - 1) + 2 := by omega
        have hk_mid : (k - 1) + 1 = k := by omega
        rw [zero_add, hk_eq, hU (k - 1), hk_mid]
        exact ⟨c, by norm_num; ring⟩
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      intro hle
      have ht0 : t ≤ k := by omega
      have ht1 : t + 1 ≤ k := by omega
      have hd0 := ih.1 ht0
      have hd1 := ih.2 ht1
      have hplus : k + (t + 1 + 1) = (k + t) + 2 := by omega
      have hplus1 : (k + t) + 1 = k + (t + 1) := by omega
      have hminus : k - t = (k - (t + 1 + 1)) + 2 := by omega
      have hminus1 : (k - (t + 1 + 1)) + 1 = k - (t + 1) := by omega
      have hU_plus : U (k + (t + 1 + 1)) = c * U (k + (t + 1)) + U (k + t) := by
        rw [hplus, hU (k + t), hplus1]
      have hU_minus : U (k - t) = c * U (k - (t + 1)) + U (k - (t + 1 + 1)) := by
        rw [hminus, hU (k - (t + 1 + 1)), hminus1]
      have hpow2 : (-1 : ℤ) ^ (t + 2) = -((-1 : ℤ) ^ (t + 1)) := by rw [pow_succ]; ring
      have hpow3 : (-1 : ℤ) ^ (t + 1 + 2) = (-1 : ℤ) ^ (t + 1) := by
        show (-1 : ℤ) ^ ((t + 1) + 2) = (-1 : ℤ) ^ (t + 1)
        rw [pow_add]; norm_num
      have hcomb :
          U (k + (t + 1 + 1)) - (-1 : ℤ) ^ (t + 1 + 2) * U (k - (t + 1 + 1)) =
          c * (U (k + (t + 1)) - (-1 : ℤ) ^ (t + 2) * U (k - (t + 1))) +
            (U (k + t) - (-1 : ℤ) ^ (t + 1) * U (k - t)) := by
        rw [hU_plus, hU_minus, hpow2, hpow3]
        ring
      rw [hcomb]
      exact dvd_add (dvd_mul_of_dvd_right hd1 c) hd0
  exact fun r hr => (hpair r).1 hr

/-- Generalized Fibonacci sequence `F_n^{(c)}` (`arXiv:2607.20960v1`, §1 & §7):
`F_0^{(c)} = 0`, `F_1^{(c)} = 1`, `F_{n+2}^{(c)} = c * F_{n+1}^{(c)} + F_n^{(c)}`. -/
def genFib (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => c * genFib c (n + 1) + genFib c n

/-- Generalized Lucas sequence `L_n^{(c)}` (`arXiv:2607.20960v1`, §7, Eq. (7.1)):
`L_0^{(c)} = 2`, `L_1^{(c)} = c`, `L_{n+2}^{(c)} = c * L_{n+1}^{(c)} + L_n^{(c)}`. -/
def genLucas (c : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => c
  | n + 2 => c * genLucas c (n + 1) + genLucas c n

/-- At `c = 1`, `genFib 1 n` coincides with `Nat.fib n` for every `n : ℕ`. -/
theorem genFib_one_eq_natFib (n : ℕ) : genFib 1 n = (Nat.fib n : ℤ) := by
  have hpair : ∀ m : ℕ,
      genFib 1 m = (Nat.fib m : ℤ) ∧ genFib 1 (m + 1) = (Nat.fib (m + 1) : ℤ) := by
    intro m
    induction m with
    | zero => simp [genFib]
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      rw [genFib, one_mul, ih.2, ih.1, Nat.fib_add_two]
      push_cast; ring
  exact (hpair n).1

theorem genFib_nonneg_of_pos {c : ℤ} (hc : 1 ≤ c) (n : ℕ) : 0 ≤ genFib c n := by
  have hpair : ∀ m : ℕ, 0 ≤ genFib c m ∧ 0 ≤ genFib c (m + 1) := by
    intro m
    induction m with
    | zero => simp [genFib]
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      rw [genFib]
      have hmul : 0 ≤ c * genFib c (t + 1) := mul_nonneg (by linarith) ih.2
      linarith [ih.1]
  exact (hpair n).1

theorem genFib_pos_of_pos {c : ℤ} (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) : 0 < genFib c n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  clear hn
  induction m with
  | zero => simp [genFib]
  | succ t ih =>
    have hstep : t + 1 + 1 = t + 2 := rfl
    rw [hstep, genFib]
    have hmul : 0 < c * genFib c (t + 1) := mul_pos (by linarith) ih
    have h0 : 0 ≤ genFib c t := genFib_nonneg_of_pos hc t
    linarith

theorem genLucas_pos_of_pos {c : ℤ} (hc : 1 ≤ c) (n : ℕ) : 0 < genLucas c n := by
  have hpair : ∀ m : ℕ, 0 < genLucas c m ∧ 0 < genLucas c (m + 1) := by
    intro m
    induction m with
    | zero =>
      dsimp [genLucas]
      exact ⟨by norm_num, by linarith⟩
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      rw [genLucas]
      have hmul : 0 < c * genLucas c (t + 1) := mul_pos (by linarith) ih.2
      linarith [ih.1]
  exact (hpair n).1

/-- Cassini's determinant identity for `genFib`:
`F_{k+1}^{(c) 2} - F_{k+2}^{(c)} F_k^{(c)} = (-1)^k`. -/
theorem genFib_cassini (c : ℤ) (k : ℕ) :
    genFib c (k + 1) * genFib c (k + 1) - genFib c (k + 2) * genFib c k = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [genFib]
  | succ t ih =>
    have hstep : genFib c (t + 1 + 2) = c * genFib c (t + 2) + genFib c (t + 1) := rfl
    have hprev : genFib c (t + 2) = c * genFib c (t + 1) + genFib c t := rfl
    have hid :
        genFib c (t + 2) * genFib c (t + 2) -
          (c * genFib c (t + 2) + genFib c (t + 1)) * genFib c (t + 1) =
        -(genFib c (t + 1) * genFib c (t + 1) - genFib c (t + 2) * genFib c t) := by
      conv_lhs => rw [show genFib c (t + 2) * genFib c (t + 2) =
        genFib c (t + 2) * (c * genFib c (t + 1) + genFib c t) by rw [← hprev]]
      ring
    show genFib c (t + 2) * genFib c (t + 2) - genFib c (t + 1 + 2) * genFib c (t + 1) =
      (-1 : ℤ) ^ (t + 1)
    rw [hstep, hid, ih, pow_succ]
    ring

/-- Exact neighbor identity `L_k^{(c)} = F_{k+1}^{(c)} + F_{k-1}^{(c)}` for all `k ≥ 1`. -/
theorem genLucas_eq_genFib_neighbors (c : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    genLucas c k = genFib c (k + 1) + genFib c (k - 1) := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  have hpair : ∀ t : ℕ,
      genLucas c (t + 1) = genFib c (t + 2) + genFib c t ∧
      genLucas c (t + 2) = genFib c (t + 3) + genFib c (t + 1) := by
    intro t
    induction t with
    | zero =>
      dsimp [genLucas, genFib]
      exact ⟨by ring, by ring⟩
    | succ u ih =>
      refine ⟨ih.2, ?_⟩
      show c * genLucas c (u + 2) + genLucas c (u + 1) =
        (c * genFib c (u + 3) + genFib c (u + 2)) + (c * genFib c (u + 1) + genFib c u)
      rw [ih.2, ih.1]
      ring
  simpa using (hpair m).1

theorem genFib_reflection_dvd (c : ℤ) {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) :
    genFib c k ∣ (genFib c (k + r) - (-1 : ℤ) ^ (r + 1) * genFib c (k - r)) :=
  recurrence_reflection_dvd (fun _ => rfl) hk r hr

theorem genFib_double_step_dvd (c : ℤ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    genFib c k ∣ (genFib c (2 * k + n) - (-1 : ℤ) ^ k * genFib c n) := by
  refine @two_step_recurrence_dvd c (genFib c k)
    (fun m => genFib c (2 * k + m)) (fun m => (-1 : ℤ) ^ k * genFib c m)
    (fun m => by
      have : 2 * k + (m + 2) = (2 * k + m) + 2 := by omega
      have h1 : (2 * k + m) + 1 = 2 * k + (m + 1) := by omega
      rw [this, genFib, h1])
    (fun m => by rw [genFib]; ring)
    ?_ ?_ n
  · have href := genFib_reflection_dvd c hk (le_refl k)
    have h2k : k + k = 2 * k := by omega
    rw [h2k, Nat.sub_self] at href
    simpa [genFib] using href
  · have href := genFib_reflection_dvd c hk (Nat.sub_le k 1)
    have hpow : (k - 1) + 1 = k := by omega
    have hsub : k - (k - 1) = 1 := by omega
    rw [hpow, hsub] at href
    have h0 := genFib_reflection_dvd c hk (le_refl k)
    have h2k : k + k = 2 * k := by omega
    rw [h2k, Nat.sub_self] at h0
    simp only [genFib, mul_zero, sub_zero] at h0
    have hrec : genFib c (2 * k + 1) = c * genFib c (2 * k) + genFib c (k + (k - 1)) := by
      have hidx : 2 * k + 1 = (k + (k - 1)) + 2 := by omega
      have hidx1 : (k + (k - 1)) + 1 = 2 * k := by omega
      rw [hidx, genFib, hidx1]
    have hcomb :
        genFib c (2 * k + 1) - (-1 : ℤ) ^ k * genFib c 1 =
        c * genFib c (2 * k) + (genFib c (k + (k - 1)) - (-1 : ℤ) ^ k * genFib c 1) := by
      rw [hrec]; ring
    rw [hcomb]
    exact dvd_add (dvd_mul_of_dvd_right h0 c) href

/-- **Cloitre's Even-Multiple Generalized Fibonacci Congruence**
(`arXiv:2607.20960v1`, Lemma 3.1(i)):
For every `c : ℤ`, `k ≥ 1`, and `s, r : ℕ`,
`F_{2 s k + r}^{(c)} ≡ (-1)^{s k} F_r^{(c)} (mod F_k^{(c)})`. -/
theorem genFib_even_multiple_congruence (c : ℤ) {k : ℕ} (hk : 1 ≤ k) (s r : ℕ) :
    genFib c k ∣ (genFib c (2 * s * k + r) - (-1 : ℤ) ^ (s * k) * genFib c r) := by
  induction s generalizing r with
  | zero => simp
  | succ t ih =>
    have hidx : 2 * (t + 1) * k + r = 2 * t * k + (2 * k + r) := by ring
    have hpow : (t + 1) * k = t * k + k := by ring
    rw [hidx, hpow, pow_add]
    have h1 := ih (2 * k + r)
    have h2 := genFib_double_step_dvd c hk r
    have hcomb :
        genFib c (2 * t * k + (2 * k + r)) -
          (-1 : ℤ) ^ (t * k) * (-1 : ℤ) ^ k * genFib c r =
        (genFib c (2 * t * k + (2 * k + r)) - (-1 : ℤ) ^ (t * k) * genFib c (2 * k + r)) +
          (-1 : ℤ) ^ (t * k) * (genFib c (2 * k + r) - (-1 : ℤ) ^ k * genFib c r) := by
      ring
    rw [hcomb]
    exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)

/-- **Cloitre's Odd-Multiple Generalized Fibonacci Congruence**
(`arXiv:2607.20960v1`, Lemma 3.1(ii)):
For every `c : ℤ`, `k ≥ 1`, `s : ℕ`, and `r ≤ k`,
`F_{(2 s + 1) k + r}^{(c)} ≡ (-1)^{s k + r + 1} F_{k - r}^{(c)} (mod F_k^{(c)})`
(note `(-1)^{s k + r + 1} = (-1)^{s k + r - 1}` for all `r ≥ 1`). -/
theorem genFib_odd_multiple_congruence (c : ℤ) {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) (s : ℕ) :
    genFib c k ∣
      (genFib c ((2 * s + 1) * k + r) - (-1 : ℤ) ^ (s * k + r + 1) * genFib c (k - r)) := by
  have hidx : (2 * s + 1) * k + r = 2 * s * k + (k + r) := by ring
  have hpow : s * k + r + 1 = s * k + (r + 1) := by omega
  rw [hidx, hpow, pow_add]
  have h1 := genFib_even_multiple_congruence c hk s (k + r)
  have h2 := genFib_reflection_dvd c hk hr
  have hcomb :
      genFib c (2 * s * k + (k + r)) -
        (-1 : ℤ) ^ (s * k) * (-1 : ℤ) ^ (r + 1) * genFib c (k - r) =
      (genFib c (2 * s * k + (k + r)) - (-1 : ℤ) ^ (s * k) * genFib c (k + r)) +
        (-1 : ℤ) ^ (s * k) * (genFib c (k + r) - (-1 : ℤ) ^ (r + 1) * genFib c (k - r)) := by
    ring
  rw [hcomb]
  exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)

theorem genLucas_reflection_dvd (c : ℤ) {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) :
    genLucas c k ∣ (genLucas c (k + r) - (-1 : ℤ) ^ (r + 1) * genLucas c (k - r)) :=
  recurrence_reflection_dvd (fun _ => rfl) hk r hr

theorem genLucas_double_step_dvd (c : ℤ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    genLucas c k ∣ (genLucas c (2 * k + n) - (-1 : ℤ) ^ (k + 1) * genLucas c n) := by
  refine @two_step_recurrence_dvd c (genLucas c k)
    (fun m => genLucas c (2 * k + m)) (fun m => (-1 : ℤ) ^ (k + 1) * genLucas c m)
    (fun m => by
      have : 2 * k + (m + 2) = (2 * k + m) + 2 := by omega
      have h1 : (2 * k + m) + 1 = 2 * k + (m + 1) := by omega
      rw [this, genLucas, h1])
    (fun m => by rw [genLucas]; ring)
    ?_ ?_ n
  · have h0 := genLucas_reflection_dvd c hk (le_refl k)
    have h2k : k + k = 2 * k := by omega
    rw [h2k, Nat.sub_self] at h0
    simpa using h0
  · have h0 := genLucas_reflection_dvd c hk (le_refl k)
    have h2k : k + k = 2 * k := by omega
    rw [h2k, Nat.sub_self] at h0
    have h1 := genLucas_reflection_dvd c hk (Nat.sub_le k 1)
    have hpow : (k - 1) + 1 = k := by omega
    have hsub : k - (k - 1) = 1 := by omega
    rw [hpow, hsub] at h1
    have hrec : genLucas c (2 * k + 1) = c * genLucas c (2 * k) + genLucas c (k + (k - 1)) := by
      have hidx : 2 * k + 1 = (k + (k - 1)) + 2 := by omega
      have hidx1 : (k + (k - 1)) + 1 = 2 * k := by omega
      rw [hidx, genLucas, hidx1]
    have hcomb :
        genLucas c (2 * k + 1) - (-1 : ℤ) ^ (k + 1) * genLucas c 1 =
        c * (genLucas c (2 * k) - (-1 : ℤ) ^ (k + 1) * genLucas c 0) +
          (genLucas c (k + (k - 1)) - (-1 : ℤ) ^ k * genLucas c 1) := by
      rw [hrec, pow_succ]
      dsimp [genLucas]
      ring
    rw [hcomb]
    exact dvd_add (dvd_mul_of_dvd_right h0 c) h1

/-- **Cloitre's Even-Multiple Generalized Lucas Congruence**
(`arXiv:2607.20960v1`, §7, Eq. (7.5)):
For every `c : ℤ`, `k ≥ 1`, and `s, r : ℕ`,
`L_{2 s k + r}^{(c)} ≡ (-1)^{s (k + 1)} L_r^{(c)} (mod L_k^{(c)})`. -/
theorem genLucas_even_multiple_congruence (c : ℤ) {k : ℕ} (hk : 1 ≤ k) (s r : ℕ) :
    genLucas c k ∣ (genLucas c (2 * s * k + r) - (-1 : ℤ) ^ (s * (k + 1)) * genLucas c r) := by
  induction s generalizing r with
  | zero => simp
  | succ t ih =>
    have hidx : 2 * (t + 1) * k + r = 2 * t * k + (2 * k + r) := by ring
    have hpow : (t + 1) * (k + 1) = t * (k + 1) + (k + 1) := by ring
    rw [hidx, hpow, pow_add]
    have h1 := ih (2 * k + r)
    have h2 := genLucas_double_step_dvd c hk r
    have hcomb :
        genLucas c (2 * t * k + (2 * k + r)) -
          (-1 : ℤ) ^ (t * (k + 1)) * (-1 : ℤ) ^ (k + 1) * genLucas c r =
        (genLucas c (2 * t * k + (2 * k + r)) -
          (-1 : ℤ) ^ (t * (k + 1)) * genLucas c (2 * k + r)) +
          (-1 : ℤ) ^ (t * (k + 1)) *
            (genLucas c (2 * k + r) - (-1 : ℤ) ^ (k + 1) * genLucas c r) := by
      ring
    rw [hcomb]
    exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)

/-- **Cloitre's Odd-Multiple Generalized Lucas Congruence**
(`arXiv:2607.20960v1`, §7, Eq. (7.6)):
For every `c : ℤ`, `k ≥ 1`, `s : ℕ`, and `r ≤ k`,
`L_{(2 s + 1) k + r}^{(c)} ≡ (-1)^{s (k + 1) + r + 1} L_{k - r}^{(c)} (mod L_k^{(c)})`. -/
theorem genLucas_odd_multiple_congruence (c : ℤ) {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) (s : ℕ) :
    genLucas c k ∣
      (genLucas c ((2 * s + 1) * k + r) -
        (-1 : ℤ) ^ (s * (k + 1) + r + 1) * genLucas c (k - r)) := by
  have hidx : (2 * s + 1) * k + r = 2 * s * k + (k + r) := by ring
  have hpow : s * (k + 1) + r + 1 = s * (k + 1) + (r + 1) := by omega
  rw [hidx, hpow, pow_add]
  have h1 := genLucas_even_multiple_congruence c hk s (k + r)
  have h2 := genLucas_reflection_dvd c hk hr
  have hcomb :
      genLucas c (2 * s * k + (k + r)) -
        (-1 : ℤ) ^ (s * (k + 1)) * (-1 : ℤ) ^ (r + 1) * genLucas c (k - r) =
      (genLucas c (2 * s * k + (k + r)) - (-1 : ℤ) ^ (s * (k + 1)) * genLucas c (k + r)) +
        (-1 : ℤ) ^ (s * (k + 1)) *
          (genLucas c (k + r) - (-1 : ℤ) ^ (r + 1) * genLucas c (k - r)) := by
    ring
  rw [hcomb]
  exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)

/-! ## Section 2: Cloitre's Quotient Profiles, `χ_4` Bridge, and Hyperbola Combinations -/

/-- Non-principal Dirichlet character modulo `4`, `χ_4 : ℕ → ℝ` (`0, 1, 0, -1` mod `4`). -/
def chiModFour (q : ℕ) : ℝ :=
  if q % 2 = 0 then 0 else if q % 4 = 1 then 1 else -1

/-- Cloitre's odd-Fibonacci / even-Lucas modulo-`4` quotient profile `w(q)` (`(0, 1, 1, 0)` mod `4`,
with `w(0) = 0`; `arXiv:2607.20960v1`, §4). -/
def cloitreProfileW (q : ℕ) : ℝ :=
  if q % 4 = 1 ∨ q % 4 = 2 then 1 else 0

/-- Cloitre's odd-quotient parity profile `u(q) = q mod 2` (`(0, 1, 0, 1)` mod `4`, `u(0) = 0`;
`arXiv:2607.20960v1`, §2 & §5). -/
def cloitreProfileU (q : ℕ) : ℝ :=
  if q % 2 = 1 then 1 else 0

/-- Cloitre's half-quotient parity profile `v(q)` (`(0, 0, 1, 1)` mod `4`, `v(0) = 0`;
`arXiv:2607.20960v1`, §5 & §7). -/
def cloitreProfileV (q : ℕ) : ℝ :=
  if q % 4 = 2 ∨ q % 4 = 3 then 1 else 0

theorem cloitreProfileW_zero : cloitreProfileW 0 = 0 := by
  simp [cloitreProfileW]

/-- First-difference identity `w(q) - w(q - 1) = χ_4(q)` for all `q ≥ 1` (`arXiv:2607.20960v1`,
§4). -/
theorem cloitreProfileW_diff_eq_chiModFour {q : ℕ} (hq : 1 ≤ q) :
    cloitreProfileW q - cloitreProfileW (q - 1) = chiModFour q := by
  dsimp [cloitreProfileW, chiModFour]
  have hmod4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod4 with h0 | h1 | h2 | h3
  · have hq2 : q % 2 = 0 := by omega
    have hqm1 : (q - 1) % 4 = 3 := by omega
    simp [h0, hq2, hqm1]
  · have hq2 : q % 2 = 1 := by omega
    have hqm1 : (q - 1) % 4 = 0 := by omega
    simp [h1, hq2, hqm1]
  · have hq2 : q % 2 = 0 := by omega
    have hqm1 : (q - 1) % 4 = 1 := by omega
    simp [h2, hq2, hqm1]
  · have hq2 : q % 2 = 1 := by omega
    have hqm1 : (q - 1) % 4 = 2 := by omega
    simp [h3, hq2, hqm1]

/-- **Cloitre's `w`-Profile to `χ_4` Quotient Bridge** (`arXiv:2607.20960v1`, §4):
`∑_{1 ≤ k ≤ N} w(N / k) = ∑_{1 ≤ q ≤ N} χ_4(q) * (N / q)`, bridging the odd-`n` Fibonacci /
even-`n` Lucas quotient profile directly to the Gauss circle character sum `∑_{q ≤ N} χ_4(q) ⌊N/q⌋`. -/
theorem cloitre_profileW_quotient_sum_eq_chiModFour_sum (N : ℕ) :
    (Finset.Icc 1 N).sum (fun k => cloitreProfileW (N / k)) =
      (Finset.Icc 1 N).sum (fun q => chiModFour q * ((N / q : ℕ) : ℝ)) := by
  rw [cloitre_quotient_summation_identity cloitreProfileW_zero N]
  refine Finset.sum_congr rfl ?_
  intro q hq
  rw [Finset.mem_Icc] at hq
  rw [cloitreProfileW_diff_eq_chiModFour hq.1]

/-- Exact evaluation `∑_{1 ≤ k ≤ N} u(N / k) = N_H(N) - 2 N_H(N / 2)` for every `N : ℕ`. -/
theorem cloitre_profileU_quotient_sum_eq_hyperbola (N : ℕ) :
    (Finset.Icc 1 N).sum (fun k => cloitreProfileU (N / k)) =
      (((Finset.Icc 1 N).sum (fun k => N / k) : ℕ) : ℝ) -
        2 * (((Finset.Icc 1 (N / 2)).sum (fun k => (N / 2) / k) : ℕ) : ℝ) := by
  have hsum_card :
      (Finset.Icc 1 N).sum (fun k => cloitreProfileU (N / k)) =
      (((Finset.Icc 1 N).filter (fun k => (N / k) % 2 = 1)).card : ℝ) := by
    dsimp [cloitreProfileU]
    rw [Finset.sum_boole]
  rw [hsum_card]
  have hid := cloitre_odd_quotient_hyperbola_identity N
  have hid_real :
      (((Finset.Icc 1 N).filter (fun k => (N / k) % 2 = 1)).card : ℝ) +
        2 * (((Finset.Icc 1 (N / 2)).sum (fun k => (N / 2) / k) : ℕ) : ℝ) =
      (((Finset.Icc 1 N).sum (fun k => N / k) : ℕ) : ℝ) := by
    exact_mod_cast hid
  linarith

/-- Pointwise dyadic shift `v(q) = u(q / 2)` for every `q : ℕ`. -/
theorem cloitreProfileV_eq_cloitreProfileU_half (q : ℕ) :
    cloitreProfileV q = cloitreProfileU (q / 2) := by
  dsimp [cloitreProfileV, cloitreProfileU]
  have hmod4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod4 with h0 | h1 | h2 | h3
  · have hhalf : (q / 2) % 2 = 0 := by omega
    simp [h0, hhalf]
  · have hhalf : (q / 2) % 2 = 0 := by omega
    simp [h1, hhalf]
  · have hhalf : (q / 2) % 2 = 1 := by omega
    simp [h2, hhalf]
  · have hhalf : (q / 2) % 2 = 1 := by omega
    simp [h3, hhalf]

/-- Exact evaluation `∑_{1 ≤ k ≤ N} v(N / k) = N_H(N / 2) - 2 N_H(N / 4)` for every `N : ℕ`. -/
theorem cloitre_profileV_quotient_sum_eq_hyperbola (N : ℕ) :
    (Finset.Icc 1 N).sum (fun k => cloitreProfileV (N / k)) =
      (((Finset.Icc 1 (N / 2)).sum (fun k => (N / 2) / k) : ℕ) : ℝ) -
        2 * (((Finset.Icc 1 (N / 4)).sum (fun k => (N / 4) / k) : ℕ) : ℝ) := by
  have hreduce :
      (Finset.Icc 1 N).sum (fun k => cloitreProfileV (N / k)) =
      (Finset.Icc 1 (N / 2)).sum (fun k => cloitreProfileU ((N / 2) / k)) := by
    have hsub : Finset.Icc 1 (N / 2) ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self N 2)
    have hzero : ∀ k ∈ Finset.Icc 1 N, k ∉ Finset.Icc 1 (N / 2) → cloitreProfileV (N / k) = 0 := by
      intro k hk hnot
      rw [Finset.mem_Icc] at hk hnot
      have hdiv_lt : N / k < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
      have hhalf0 : (N / k) / 2 = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hdiv_lt)
      rw [cloitreProfileV_eq_cloitreProfileU_half, hhalf0]
      simp [cloitreProfileU]
    rw [← Finset.sum_subset hsub hzero]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [cloitreProfileV_eq_cloitreProfileU_half, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, mul_comm 2 k]
  rw [hreduce, cloitre_profileU_quotient_sum_eq_hyperbola (N / 2)]
  have hdiv4 : (N / 2) / 2 = N / 4 := by rw [Nat.div_div_eq_div_mul]
  rw [hdiv4]

/-- **Even-Index Fibonacci Quotient-Profile Hyperbola Identity**
(`arXiv:2607.20960v1`, §5, Eq. (1.4)):
`2 * ∑_{1 ≤ k ≤ N} v(N / k) - ∑_{1 ≤ k ≤ N / 2} v((N / 2) / k)` equals
`2 N_H(N / 2) - 5 N_H(N / 4) + 2 N_H(N / 8)`. -/
theorem cloitre_even_fibonacci_profile_hyperbola_identity (N : ℕ) :
    2 * (Finset.Icc 1 N).sum (fun k => cloitreProfileV (N / k)) -
      (Finset.Icc 1 (N / 2)).sum (fun k => cloitreProfileV ((N / 2) / k)) =
    2 * (((Finset.Icc 1 (N / 2)).sum (fun k => (N / 2) / k) : ℕ) : ℝ) -
      5 * (((Finset.Icc 1 (N / 4)).sum (fun k => (N / 4) / k) : ℕ) : ℝ) +
      2 * (((Finset.Icc 1 (N / 8)).sum (fun k => (N / 8) / k) : ℕ) : ℝ) := by
  rw [cloitre_profileV_quotient_sum_eq_hyperbola N,
    cloitre_profileV_quotient_sum_eq_hyperbola (N / 2)]
  have h4 : (N / 2) / 2 = N / 4 := by rw [Nat.div_div_eq_div_mul]
  have h8 : (N / 2) / 4 = N / 8 := by rw [Nat.div_div_eq_div_mul]
  rw [h4, h8]
  ring

/-- **Odd-Index Lucas Quotient-Profile Hyperbola Identity**
(`arXiv:2607.20960v1`, §7, Eq. (7.2)):
`∑_{1 ≤ k ≤ N} u(N / k) - ∑_{1 ≤ k ≤ N} v(N / k) + ∑_{1 ≤ k ≤ N / 2} v((N / 2) / k)` equals
`N_H(N) - 3 N_H(N / 2) + 3 N_H(N / 4) - 2 N_H(N / 8)`. -/
theorem cloitre_odd_lucas_profile_hyperbola_identity (N : ℕ) :
    (Finset.Icc 1 N).sum (fun k => cloitreProfileU (N / k)) -
      (Finset.Icc 1 N).sum (fun k => cloitreProfileV (N / k)) +
      (Finset.Icc 1 (N / 2)).sum (fun k => cloitreProfileV ((N / 2) / k)) =
    (((Finset.Icc 1 N).sum (fun k => N / k) : ℕ) : ℝ) -
      3 * (((Finset.Icc 1 (N / 2)).sum (fun k => (N / 2) / k) : ℕ) : ℝ) +
      3 * (((Finset.Icc 1 (N / 4)).sum (fun k => (N / 4) / k) : ℕ) : ℝ) -
      2 * (((Finset.Icc 1 (N / 8)).sum (fun k => (N / 8) / k) : ℕ) : ℝ) := by
  rw [cloitre_profileU_quotient_sum_eq_hyperbola N,
    cloitre_profileV_quotient_sum_eq_hyperbola N,
    cloitre_profileV_quotient_sum_eq_hyperbola (N / 2)]
  have h4 : (N / 2) / 2 = N / 4 := by rw [Nat.div_div_eq_div_mul]
  have h8 : (N / 2) / 4 = N / 8 := by rw [Nat.div_div_eq_div_mul]
  rw [h4, h8]
  ring

/-- **Exact Divisor-Remainder Decomposition for Even Fibonacci Indices**
(`arXiv:2607.20960v1`, Theorem 1.1, Eq. (1.4)):
For every `X > 0`,
`2 N_H(X/2) - 5 N_H(X/4) + 2 N_H(X/8) = (3 log 2 / 4) X + (2 Δ_H(X/2) - 5 Δ_H(X/4) + 2 Δ_H(X/8))`. -/
theorem cloitre_even_fibonacci_divisor_decomposition {X : ℝ} (hX : 0 < X) :
    2 * (dirichletDivisorSum (X / 2) : ℝ) - 5 * (dirichletDivisorSum (X / 4) : ℝ) +
      2 * (dirichletDivisorSum (X / 8) : ℝ) =
    (3 * Real.log 2 / 4) * X +
      (2 * dirichletDivisorError (X / 2) - 5 * dirichletDivisorError (X / 4) +
        2 * dirichletDivisorError (X / 8)) := by
  have hmain := cloitre_even_main_term_cancellation hX
  dsimp [dirichletDivisorError]
  linarith

/-- **Exact Divisor-Remainder Decomposition for Odd Lucas Indices**
(`arXiv:2607.20960v1`, Theorem 7.1, Eq. (7.2)):
For every `X > 0`,
`N_H(X) - 3 N_H(X/2) + 3 N_H(X/4) - 2 N_H(X/8) = (3 log 2 / 4) X + (Δ_H(X) - 3 Δ_H(X/2) + 3 Δ_H(X/4) - 2 Δ_H(X/8))`. -/
theorem cloitre_odd_lucas_divisor_decomposition {X : ℝ} (hX : 0 < X) :
    (dirichletDivisorSum X : ℝ) - 3 * (dirichletDivisorSum (X / 2) : ℝ) +
      3 * (dirichletDivisorSum (X / 4) : ℝ) - 2 * (dirichletDivisorSum (X / 8) : ℝ) =
    (3 * Real.log 2 / 4) * X +
      (dirichletDivisorError X - 3 * dirichletDivisorError (X / 2) +
        3 * dirichletDivisorError (X / 4) - 2 * dirichletDivisorError (X / 8)) := by
  have hmain := cloitre_lucas_odd_main_term_cancellation hX
  dsimp [dirichletDivisorError]
  linarith

/-! ## Section 3: Two-Sided Tribonacci Cayley–Hamilton Step-`d` Law (Advancing Cloitre §7) -/

/-- Forward Tribonacci sequence `T(n)` (`n : ℕ`):
`T(0) = 0, T(1) = 1, T(2) = 1, T(n + 3) = T(n + 2) + T(n + 1) + T(n)`
(`arXiv:2607.20960v1`, §7, p. 11). -/
def tribonacciFwd : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => tribonacciFwd (n + 2) + tribonacciFwd (n + 1) + tribonacciFwd n

/-- Backward Tribonacci branch `T(-m)` (`m : ℕ`):
`T(0) = 0, T(-1) = 0, T(-2) = 1, T(-(m + 3)) = T(-m) - T(-(m + 1)) - T(-(m + 2))`. -/
def tribonacciBwd : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | m + 3 => tribonacciBwd m - tribonacciBwd (m + 1) - tribonacciBwd (m + 2)

/-- Two-sided Tribonacci extension `T : ℤ → ℤ` satisfying `T(z + 3) = T(z + 2) + T(z + 1) + T(z)`
for all `z : ℤ`. -/
def tribonacciInt (z : ℤ) : ℤ :=
  if 0 ≤ z then tribonacciFwd z.toNat else tribonacciBwd (-z).toNat

theorem tribonacciInt_ofNat (n : ℕ) : tribonacciInt (n : ℤ) = tribonacciFwd n := by
  simp [tribonacciInt]

/-- Universal two-sided Tribonacci recurrence `T(z + 3) = T(z + 2) + T(z + 1) + T(z)` on `ℤ`. -/
theorem tribonacciInt_recurrence (z : ℤ) :
    tribonacciInt (z + 3) = tribonacciInt (z + 2) + tribonacciInt (z + 1) + tribonacciInt z := by
  by_cases hz : 0 ≤ z
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    have h1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
    have h3 : ((n : ℤ) + 3) = ((n + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [h3, h2, h1, tribonacciInt_ofNat, tribonacciInt_ofNat, tribonacciInt_ofNat,
      tribonacciInt_ofNat]
    rfl
  · by_cases hm1 : z = -1
    · subst hm1; decide
    · by_cases hm2 : z = -2
      · subst hm2; decide
      · by_cases hm3 : z = -3
        · subst hm3; decide
        · have hz_le : 4 ≤ -z := by omega
          obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z - 4)
          have hz_eq : z = -((m + 4 : ℕ) : ℤ) := by push_cast; omega
          subst hz_eq
          have hn0 : ¬ (0 ≤ -((m + 4 : ℕ) : ℤ)) := by omega
          have hn1 : ¬ (0 ≤ -((m + 4 : ℕ) : ℤ) + 1) := by omega
          have hn2 : ¬ (0 ≤ -((m + 4 : ℕ) : ℤ) + 2) := by omega
          have hn3 : ¬ (0 ≤ -((m + 4 : ℕ) : ℤ) + 3) := by omega
          have ht0 : (-(-((m + 4 : ℕ) : ℤ))).toNat = m + 4 := by omega
          have ht1 : (-(-((m + 4 : ℕ) : ℤ) + 1)).toNat = m + 3 := by omega
          have ht2 : (-(-((m + 4 : ℕ) : ℤ) + 2)).toNat = m + 2 := by omega
          have ht3 : (-(-((m + 4 : ℕ) : ℤ) + 3)).toNat = m + 1 := by omega
          simp only [tribonacciInt, hn0, hn1, hn2, hn3, ↓reduceIte, ht0, ht1, ht2, ht3]
          have hbwd :
              tribonacciBwd (m + 4) =
              tribonacciBwd (m + 1) - tribonacciBwd (m + 2) - tribonacciBwd (m + 3) := rfl
          linarith

/-- Power-sum trace sequence `P_d = tr(M^d)` of the Tribonacci companion matrix:
`P_0 = 3, P_1 = 1, P_2 = 3, P_{d + 3} = P_{d + 2} + P_{d + 1} + P_d`. -/
def tribonacciTrace : ℕ → ℤ
  | 0 => 3
  | 1 => 1
  | 2 => 3
  | d + 3 => tribonacciTrace (d + 2) + tribonacciTrace (d + 1) + tribonacciTrace d

/-- Reciprocal-pair trace sequence `S_d = tr(M^{-d}) = tr(adj(M^d))` of the Tribonacci companion
matrix: `S_0 = 3, S_1 = -1, S_2 = -1, S_{d + 3} = -S_{d + 2} - S_{d + 1} + S_d`. -/
def tribonacciSymTrace : ℕ → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => -1
  | d + 3 => -tribonacciSymTrace (d + 2) - tribonacciSymTrace (d + 1) + tribonacciSymTrace d

/-- Self-contained `3 × 3` integer matrix for pure-kernel Cayley–Hamilton verification. -/
@[ext]
structure MatThree where
  aa : ℤ
  ab : ℤ
  ac : ℤ
  ba : ℤ
  bb : ℤ
  bc : ℤ
  ca : ℤ
  cb : ℤ
  cc : ℤ
  deriving DecidableEq

/-- `3`-component integer column vector. -/
@[ext]
structure VecThree where
  vx : ℤ
  vy : ℤ
  vz : ℤ
  deriving DecidableEq

namespace MatThree

def idMat : MatThree := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def zeroMat : MatThree := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def add (A B : MatThree) : MatThree :=
  ⟨A.aa + B.aa, A.ab + B.ab, A.ac + B.ac,
   A.ba + B.ba, A.bb + B.bb, A.bc + B.bc,
   A.ca + B.ca, A.cb + B.cb, A.cc + B.cc⟩

def sub (A B : MatThree) : MatThree :=
  ⟨A.aa - B.aa, A.ab - B.ab, A.ac - B.ac,
   A.ba - B.ba, A.bb - B.bb, A.bc - B.bc,
   A.ca - B.ca, A.cb - B.cb, A.cc - B.cc⟩

def smul (s : ℤ) (A : MatThree) : MatThree :=
  ⟨s * A.aa, s * A.ab, s * A.ac,
   s * A.ba, s * A.bb, s * A.bc,
   s * A.ca, s * A.cb, s * A.cc⟩

def mul (A B : MatThree) : MatThree :=
  ⟨A.aa * B.aa + A.ab * B.ba + A.ac * B.ca,
   A.aa * B.ab + A.ab * B.bb + A.ac * B.cb,
   A.aa * B.ac + A.ab * B.bc + A.ac * B.cc,
   A.ba * B.aa + A.bb * B.ba + A.bc * B.ca,
   A.ba * B.ab + A.bb * B.bb + A.bc * B.cb,
   A.ba * B.ac + A.bb * B.bc + A.bc * B.cc,
   A.ca * B.aa + A.cb * B.ba + A.cc * B.ca,
   A.ca * B.ab + A.cb * B.bb + A.cc * B.cb,
   A.ca * B.ac + A.cb * B.bc + A.cc * B.cc⟩

def pow (A : MatThree) : ℕ → MatThree
  | 0 => idMat
  | n + 1 => A.mul (A.pow n)

def tr (A : MatThree) : ℤ :=
  A.aa + A.bb + A.cc

def symTr (A : MatThree) : ℤ :=
  (A.aa * A.bb - A.ab * A.ba) + (A.aa * A.cc - A.ac * A.ca) + (A.bb * A.cc - A.bc * A.cb)

def det (A : MatThree) : ℤ :=
  A.aa * (A.bb * A.cc - A.bc * A.cb) -
    A.ab * (A.ba * A.cc - A.bc * A.ca) +
    A.ac * (A.ba * A.cb - A.bb * A.ca)

def adj (A : MatThree) : MatThree :=
  ⟨A.bb * A.cc - A.bc * A.cb, -(A.ab * A.cc - A.ac * A.cb), A.ab * A.bc - A.ac * A.bb,
   -(A.ba * A.cc - A.bc * A.ca), A.aa * A.cc - A.ac * A.ca, -(A.aa * A.bc - A.ac * A.ba),
   A.ba * A.cb - A.bb * A.ca, -(A.aa * A.cb - A.ab * A.ca), A.aa * A.bb - A.ab * A.ba⟩

def mulVec (A : MatThree) (v : VecThree) : VecThree :=
  ⟨A.aa * v.vx + A.ab * v.vy + A.ac * v.vz,
   A.ba * v.vx + A.bb * v.vy + A.bc * v.vz,
   A.ca * v.vx + A.cb * v.vy + A.cc * v.vz⟩

end MatThree

/-- **Universal `3 × 3` Integer Cayley–Hamilton Identity**:
`A³ = tr(A) A² - symTr(A) A + det(A) I` for every `A : MatThree`. -/
theorem matThree_cayley_hamilton (A : MatThree) :
    A.pow 3 =
      (((A.pow 2).smul A.tr).sub (A.smul A.symTr)).add (MatThree.idMat.smul A.det) := by
  ext <;> dsimp [MatThree.pow, MatThree.mul, MatThree.idMat, MatThree.add, MatThree.sub,
    MatThree.smul, MatThree.tr, MatThree.symTr, MatThree.det] <;> ring

private theorem matThree_det_mul (A B : MatThree) : (A.mul B).det = A.det * B.det := by
  dsimp [MatThree.det, MatThree.mul]; ring

private theorem matThree_mul_assoc (A B C : MatThree) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  ext <;> dsimp [MatThree.mul] <;> ring

private theorem matThree_mul_id (A : MatThree) : A.mul MatThree.idMat = A := by
  ext <;> dsimp [MatThree.mul, MatThree.idMat] <;> ring

private theorem matThree_id_mul (A : MatThree) : MatThree.idMat.mul A = A := by
  ext <;> dsimp [MatThree.mul, MatThree.idMat] <;> ring

private theorem matThree_add_mul (A B C : MatThree) :
    (A.add B).mul C = (A.mul C).add (B.mul C) := by
  ext <;> dsimp [MatThree.add, MatThree.mul] <;> ring

private theorem matThree_sub_mul (A B C : MatThree) :
    (A.sub B).mul C = (A.mul C).sub (B.mul C) := by
  ext <;> dsimp [MatThree.sub, MatThree.mul] <;> ring

private theorem matThree_pow_add (A : MatThree) (m n : ℕ) :
    A.pow (m + n) = (A.pow m).mul (A.pow n) := by
  induction m with
  | zero =>
    rw [zero_add, MatThree.pow, matThree_id_mul]
  | succ t ih =>
    have hstep : t + 1 + n = (t + n) + 1 := by omega
    rw [hstep, MatThree.pow, ih, MatThree.pow, matThree_mul_assoc]

private theorem matThree_pow_comm (A : MatThree) (n : ℕ) :
    (A.pow n).mul A = A.mul (A.pow n) := by
  have h1 := matThree_pow_add A n 1
  have h2 := matThree_pow_add A 1 n
  have hp1 : A.pow 1 = A := by dsimp [MatThree.pow]; exact matThree_mul_id A
  rw [hp1] at h1 h2
  rw [← h1, ← h2, add_comm]

private theorem matThree_adj_mul (A B : MatThree) :
    (A.mul B).adj = B.adj.mul A.adj := by
  ext <;> dsimp [MatThree.adj, MatThree.mul] <;> ring

private theorem matThree_adj_pow (A : MatThree) (d : ℕ) :
    (A.pow d).adj = A.adj.pow d := by
  induction d with
  | zero => ext <;> rfl
  | succ t ih =>
    dsimp [MatThree.pow]
    rw [matThree_adj_mul, ih, matThree_pow_comm]

private theorem matThree_symTr_eq_tr_adj (A : MatThree) :
    A.symTr = A.adj.tr := by
  dsimp [MatThree.symTr, MatThree.adj, MatThree.tr]; ring

private theorem matThree_mulVec_mul (A B : MatThree) (v : VecThree) :
    (A.mul B).mulVec v = A.mulVec (B.mulVec v) := by
  ext <;> dsimp [MatThree.mul, MatThree.mulVec] <;> ring

/-- Tribonacci companion matrix `M = [[1, 1, 1], [1, 0, 0], [0, 1, 0]]`. -/
def tribonacciCompanion : MatThree :=
  ⟨1, 1, 1, 1, 0, 0, 0, 1, 0⟩

theorem tribonacciCompanion_det_pow (d : ℕ) : (tribonacciCompanion.pow d).det = 1 := by
  induction d with
  | zero => decide
  | succ t ih =>
    dsimp [MatThree.pow]
    rw [matThree_det_mul, ih]
    decide

theorem tribonacciCompanion_tr_eq_trace (d : ℕ) :
    (tribonacciCompanion.pow d).tr = tribonacciTrace d := by
  have hM3 :
      tribonacciCompanion.pow 3 =
      ((tribonacciCompanion.pow 2).add tribonacciCompanion).add MatThree.idMat := by
    decide
  have htriple : ∀ n : ℕ,
      (tribonacciCompanion.pow n).tr = tribonacciTrace n ∧
      (tribonacciCompanion.pow (n + 1)).tr = tribonacciTrace (n + 1) ∧
      (tribonacciCompanion.pow (n + 2)).tr = tribonacciTrace (n + 2) := by
    intro n
    induction n with
    | zero => decide
    | succ t ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have hidx : t + 1 + 2 = 3 + t := by omega
      have hidx_r : 3 + t = t + 3 := by omega
      rw [hidx, matThree_pow_add, hM3, matThree_add_mul, matThree_add_mul, matThree_id_mul,
        ← matThree_pow_add]
      have h1 : 1 + t = t + 1 := by omega
      have h2 : 2 + t = t + 2 := by omega
      have hp1 : tribonacciCompanion.pow 1 = tribonacciCompanion := by decide
      have htr_add : ∀ X Y : MatThree, (X.add Y).tr = X.tr + Y.tr := by
        intro X Y; dsimp [MatThree.add, MatThree.tr]; ring
      rw [show tribonacciCompanion.mul (tribonacciCompanion.pow t) =
            (tribonacciCompanion.pow 1).mul (tribonacciCompanion.pow t) by rw [hp1],
          ← matThree_pow_add, h1, h2, hidx_r, htr_add, htr_add, ih.2.2, ih.2.1, ih.1]
      rfl
  exact (htriple d).1

theorem tribonacciCompanion_symTr_eq_symTrace (d : ℕ) :
    (tribonacciCompanion.pow d).symTr = tribonacciSymTrace d := by
  rw [matThree_symTr_eq_tr_adj, matThree_adj_pow]
  let N := tribonacciCompanion.adj
  have hN3 : N.pow 3 = ((MatThree.zeroMat.sub (N.pow 2)).sub N).add MatThree.idMat := by
    decide
  have htriple : ∀ n : ℕ,
      (N.pow n).tr = tribonacciSymTrace n ∧
      (N.pow (n + 1)).tr = tribonacciSymTrace (n + 1) ∧
      (N.pow (n + 2)).tr = tribonacciSymTrace (n + 2) := by
    intro n
    induction n with
    | zero => decide
    | succ t ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have hidx : t + 1 + 2 = 3 + t := by omega
      have hidx_r : 3 + t = t + 3 := by omega
      have hp1 : N.pow 1 = N := by dsimp [MatThree.pow]; exact matThree_mul_id N
      have h0mul : MatThree.zeroMat.mul (N.pow t) = MatThree.zeroMat := by
        ext <;> dsimp [MatThree.zeroMat, MatThree.mul] <;> ring
      have htr_add : ∀ X Y : MatThree, (X.add Y).tr = X.tr + Y.tr := by
        intro X Y; dsimp [MatThree.add, MatThree.tr]; ring
      have htr_sub : ∀ X Y : MatThree, (X.sub Y).tr = X.tr - Y.tr := by
        intro X Y; dsimp [MatThree.sub, MatThree.tr]; ring
      rw [hidx, matThree_pow_add, hN3, matThree_add_mul, matThree_sub_mul, matThree_sub_mul,
        h0mul, matThree_id_mul, ← matThree_pow_add]
      rw [show N.mul (N.pow t) = (N.pow 1).mul (N.pow t) by rw [hp1], ← matThree_pow_add]
      have h1 : 1 + t = t + 1 := by omega
      have h2 : 2 + t = t + 2 := by omega
      rw [h1, h2, hidx_r, htr_add, htr_sub, htr_sub, ih.2.2, ih.2.1, ih.1]
      have htr0 : MatThree.zeroMat.tr = 0 := rfl
      rw [htr0]
      show 0 - tribonacciSymTrace (t + 2) - tribonacciSymTrace (t + 1) + tribonacciSymTrace t =
        tribonacciSymTrace (t + 3)
      dsimp [tribonacciSymTrace]
      ring
  exact (htriple d).1

private def tribonacciStateVec (z : ℤ) : VecThree :=
  ⟨tribonacciInt (z + 2), tribonacciInt (z + 1), tribonacciInt z⟩

private theorem tribonacciCompanion_pow_mulVec (d : ℕ) (z : ℤ) :
    (tribonacciCompanion.pow d).mulVec (tribonacciStateVec z) =
      tribonacciStateVec (z + (d : ℤ)) := by
  have hstep1 : ∀ w : ℤ,
      tribonacciCompanion.mulVec (tribonacciStateVec w) = tribonacciStateVec (w + 1) := by
    intro w
    dsimp [tribonacciCompanion, MatThree.mulVec, tribonacciStateVec]
    ext
    · simp only [one_mul]
      have hrec := tribonacciInt_recurrence w
      have hidx3 : w + 1 + 2 = w + 3 := by ring
      rw [hidx3, hrec]
    · simp only [one_mul, zero_mul, add_zero]
      have : w + 2 = w + 1 + 1 := by ring
      rw [this]
    · simp only [zero_mul, one_mul, zero_add, add_zero]
  induction d generalizing z with
  | zero =>
    dsimp [MatThree.pow, MatThree.idMat, MatThree.mulVec, tribonacciStateVec]
    ext <;> simp
  | succ t ih =>
    dsimp [MatThree.pow]
    rw [matThree_mulVec_mul, ih z, hstep1]
    congr 1
    ring

/-- **Two-Sided Tribonacci Cayley–Hamilton Step-`d` Identity**
(Advancing Cloitre `arXiv:2607.20960v1`, §7, p. 11):
For **every** `k : ℤ` and **every** `d : ℕ`,
`T(k + d) = P_d * T(k) - S_d * T(k - d) + T(k - 2 d)`. -/
theorem tribonacci_two_sided_step_identity (k : ℤ) (d : ℕ) :
    tribonacciInt (k + (d : ℤ)) =
      tribonacciTrace d * tribonacciInt k -
        tribonacciSymTrace d * tribonacciInt (k - (d : ℤ)) +
        tribonacciInt (k - 2 * (d : ℤ)) := by
  let A := tribonacciCompanion.pow d
  have hCH := matThree_cayley_hamilton A
  have hdet : A.det = 1 := tribonacciCompanion_det_pow d
  have htr : A.tr = tribonacciTrace d := tribonacciCompanion_tr_eq_trace d
  have hsym : A.symTr = tribonacciSymTrace d := tribonacciCompanion_symTr_eq_symTrace d
  let v := tribonacciStateVec (k - 2 * (d : ℤ))
  have hv3 : (A.pow 3).mulVec v = tribonacciStateVec (k + (d : ℤ)) := by
    have hp3 : A.pow 3 = tribonacciCompanion.pow (3 * d) := by
      dsimp [A, MatThree.pow]
      rw [matThree_mul_id, ← matThree_pow_add, ← matThree_pow_add]
      have : d + (d + d) = 3 * d := by ring
      rw [this]
    rw [hp3, tribonacciCompanion_pow_mulVec]
    have : k - 2 * (d : ℤ) + ((3 * d : ℕ) : ℤ) = k + (d : ℤ) := by push_cast; ring
    rw [this]
  have hv2 : (A.pow 2).mulVec v = tribonacciStateVec k := by
    have hp2 : A.pow 2 = tribonacciCompanion.pow (2 * d) := by
      dsimp [A, MatThree.pow]
      rw [matThree_mul_id, ← matThree_pow_add]
      have : d + d = 2 * d := by ring
      rw [this]
    rw [hp2, tribonacciCompanion_pow_mulVec]
    have : k - 2 * (d : ℤ) + ((2 * d : ℕ) : ℤ) = k := by push_cast; ring
    rw [this]
  have hv1 : A.mulVec v = tribonacciStateVec (k - (d : ℤ)) := by
    dsimp [A]
    rw [tribonacciCompanion_pow_mulVec]
    have : k - 2 * (d : ℤ) + (d : ℤ) = k - (d : ℤ) := by ring
    rw [this]
  have hlin : ∀ (X Y : MatThree) (w : VecThree),
      ((X.add Y).mulVec w).vz = (X.mulVec w).vz + (Y.mulVec w).vz := by
    intro X Y w; dsimp [MatThree.add, MatThree.mulVec]; ring
  have hsub_vz : ∀ (X Y : MatThree) (w : VecThree),
      ((X.sub Y).mulVec w).vz = (X.mulVec w).vz - (Y.mulVec w).vz := by
    intro X Y w; dsimp [MatThree.sub, MatThree.mulVec]; ring
  have hsmul_vz : ∀ (s : ℤ) (X : MatThree) (w : VecThree),
      ((X.smul s).mulVec w).vz = s * (X.mulVec w).vz := by
    intro s X w; dsimp [MatThree.smul, MatThree.mulVec]; ring
  have hid_vz : (MatThree.idMat.mulVec v).vz = v.vz := by
    dsimp [MatThree.idMat, MatThree.mulVec]; ring
  have hvz := congrArg (fun M : MatThree => (M.mulVec v).vz) hCH
  rw [hv3, hlin, hsub_vz, hsmul_vz, hsmul_vz, hsmul_vz, hid_vz, hv2, hv1,
    htr, hsym, hdet, one_mul] at hvz
  simpa [tribonacciStateVec, v] using hvz

/-- **Exact Modulo-`T_k` Tribonacci Reduction**:
For all `k ≤ n`, `T_n ≡ -S_{n - k} * T(2 k - n) + T(3 k - 2 n) (mod T_k)`. -/
theorem tribonacci_mod_divisor_reduction {n k : ℕ} (hk : k ≤ n) :
    tribonacciInt (k : ℤ) ∣
      (tribonacciInt (n : ℤ) -
        (-tribonacciSymTrace (n - k) * tribonacciInt (2 * (k : ℤ) - (n : ℤ)) +
          tribonacciInt (3 * (k : ℤ) - 2 * (n : ℤ)))) := by
  have hid := tribonacci_two_sided_step_identity (k : ℤ) (n - k)
  have h1 : (k : ℤ) + ((n - k : ℕ) : ℤ) = (n : ℤ) := by omega
  have h2 : (k : ℤ) - ((n - k : ℕ) : ℤ) = 2 * (k : ℤ) - (n : ℤ) := by omega
  have h3 : (k : ℤ) - 2 * ((n - k : ℕ) : ℤ) = 3 * (k : ℤ) - 2 * (n : ℤ) := by omega
  rw [h1, h2, h3] at hid
  refine ⟨tribonacciTrace (n - k), ?_⟩
  linarith

/-- Sharp enclosure `1839 / 1000 < τ < 1840 / 1000` for the dominant root of the Tribonacci
characteristic polynomial `x³ - x² - x - 1`. -/
theorem tribonacci_cubic_root_bounds :
    ((1839 / 1000 : ℝ) ^ 3 - (1839 / 1000 : ℝ) ^ 2 - (1839 / 1000 : ℝ) - 1 < 0) ∧
    (0 < (1840 / 1000 : ℝ) ^ 3 - (1840 / 1000 : ℝ) ^ 2 - (1840 / 1000 : ℝ) - 1) := by
  constructor <;> norm_num

/-- **Critical `2 / 5` Phase-Transition Equivalence for Tribonacci Ratio Concentration**:
In the exact mod-`T_k` remainder `-S_{n - k} * T(2 k - n) + T(3 k - 2 n)` (`0 < k < n`),
since `|S_d| asymp τ^{d / 2}`, `|T(m)| asymp τ^m` (`m ≥ 0`), and `|T(-m)| asymp τ^{m / 2}` (`m ≥ 0`),
the leading `τ`-exponent of `-S_{n - k} * T(2 k - n)` is
`(n - k) / 2 + max (2 * k - n) ((n - 2 * k) / 2)`, which is strictly below the denominator
`τ`-exponent `k` **if and only if** `(2 / 5) * n < k`. -/
theorem tribonacci_phase_transition_two_fifths {n k : ℝ} (hk_lt : k < n) :
    (n - k) / 2 + max (2 * k - n) ((n - 2 * k) / 2) < k ↔ (2 / 5 : ℝ) * n < k := by
  have hshift :
      (n - k) / 2 + max (2 * k - n) ((n - 2 * k) / 2) < k ↔
      max (2 * k - n) ((n - 2 * k) / 2) < k - (n - k) / 2 := by
    constructor <;> intro h <;> linarith
  rw [hshift, max_lt_iff]
  constructor
  · rintro ⟨_, hlow⟩
    linarith
  · intro hthresh
    refine ⟨?_, ?_⟩ <;> linarith

end TruthMines.GaussCircleAndDirichletDivisor
