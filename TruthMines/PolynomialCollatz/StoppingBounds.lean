import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import TruthMines.PolynomialCollatz.CantorOrbit

/-!
# Superlinear Stopping-Time Lower Bounds for the Polynomial Collatz Map over `𝔽_p[X]`

This file establishes superlinear stopping-time lower bounds for **Alon, Behajaina, and Paran
(2024), Question 4.3** (*Finite Fields Appl.* 99 (2024) 102473, `arXiv:2401.03210`, Section 4)
across every odd prime $p \ge 3$, and proves an asymptotic exponent separation above $d^{3/2}$
over $\mathbb{F}_3[X]$:

1. **Explicit Witness Family (`witnessPoly p s`):**
   For every prime $p$ and $s \ge 1$,
   $$f_{p, s}(X) = \sum_{i=0}^{p^{s-1}-1} X^i + X^{2 p^{s-1} - 1} \in \mathbb{F}_p[X]$$
   is monic of degree $2 p^{s-1} - 1$.
2. **Power-Law Lower Bound for All Odd Primes (`stoppingTime_witnessPoly_ge`):**
   For every odd prime $p \ge 3$ and every $s \ge 1$, $\operatorname{stoppingTime}(f_{p, s}) \ge (2p)^s - 2$,
   and for every degree $d \ge 1$ the shifted monic polynomial `witnessPolyOfDeg p d` of exact
   degree $d$ achieves superlinear stopping time ($\Omega_p(d^{1 + \log_p 2})$).
3. **Exact Closed-Form Stopping Time at `p = 3` (`stoppingTime_witnessPoly_three_eq`):**
   Over $\mathbb{F}_3[X]$, for every $s \ge 1$,
   $T^{6^s - 3}(f_{3, s}) = X^2$, $T^{6^s - 2}(f_{3, s}) = X$, and
   $\operatorname{stoppingTime}(f_{3, s}) = 6^s - 2$.
4. **Strict Separation Above $O(d^{3/2})$ (`eventually_three_stoppingTime_gt_three_halves`):**
   Unlike $\mathbb{F}_2[X]$, where Alon, Behajaina, and Paran proved
   $\operatorname{stoppingTime}(f) \le (2 \deg f)^{3/2} + \deg f$ for all $f \neq 0$, over
   $\mathbb{F}_3[X]$ for every constant $C \in \mathbb{R}$ and every sufficiently large degree $d$
   there exists a monic degree-$d$ polynomial $g$ with $\operatorname{stoppingTime}(g) > C d^{3/2}$.
-/

namespace TruthMines.PolynomialCollatz

open Polynomial

/-- Explicit monic polynomial family `f_{p, s}(X) = ∑_{i < p^(s - 1)} X^i + X^(2 p^(s - 1) - 1)`
in `(ZMod p)[X]` of degree `2 p^(s - 1) - 1`. -/
noncomputable def witnessPoly (p s : ℕ) : (ZMod p)[X] :=
  (∑ i ∈ Finset.range (p ^ (s - 1)), X ^ i) + X ^ (2 * p ^ (s - 1) - 1)

theorem witnessPoly_eq_revAtDeg_blockPoly {p : ℕ} [Fact (Nat.Prime p)] (s : ℕ) :
    witnessPoly p s =
      revAtDeg (2 * p ^ (s - 1) - 1) (blockPoly (p ^ (s - 1)) (p ^ (s - 1) - 1) (0 : ZMod p)) := by
  let Q := p ^ (s - 1)
  have hQ : 1 ≤ Q := Nat.one_le_pow (s - 1) p (Nat.Prime.pos Fact.out)
  change (∑ j ∈ Finset.range Q, (X : (ZMod p)[X]) ^ j) + X ^ (2 * Q - 1) =
    revAtDeg (2 * Q - 1) (blockPoly Q (Q - 1) (0 : ZMod p))
  have hsum : ∀ i, (∑ j ∈ Finset.range Q, (X : (ZMod p)[X]) ^ j).coeff i =
      if i < Q then 1 else 0 := by
    intro i
    rw [finsetSum_coeff]
    by_cases hi : i < Q
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro b _ hbi
        simp [coeff_X_pow, Ne.symm hbi]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hi) hnot
    · simp only [hi, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b hb
      have hbi : i ≠ b := by
        have := Finset.mem_range.mp hb
        omega
      simp [coeff_X_pow, hbi]
  ext i
  rw [coeff_add, hsum, coeff_X_pow, coeff_revAtDeg]
  by_cases hid : i ≤ 2 * Q - 1
  · simp only [hid, ↓reduceIte]
    rw [coeff_blockPoly hQ]
    by_cases hitop : i = 2 * Q - 1
    · subst hitop
      have hnot : ¬ (2 * Q - 1 < Q) := by omega
      simp [hnot]
    · simp only [hitop, ↓reduceIte, add_zero]
      have hnz : 2 * Q - 1 - i ≠ 0 := by omega
      simp only [hnz, ↓reduceIte]
      by_cases hiQ : i < Q
      · simp only [hiQ, ↓reduceIte]
        by_cases heqQ : 2 * Q - 1 - i = Q
        · simp [heqQ]
        · have hgt : Q < 2 * Q - 1 - i := by omega
          have hle : 2 * Q - 1 - i ≤ Q + (Q - 1) := by omega
          simp [heqQ, hgt, hle]
      · have hneQ : 2 * Q - 1 - i ≠ Q := by omega
        have hnotgt : ¬ Q < 2 * Q - 1 - i := by omega
        simp [hiQ, hneQ, hnotgt]
  · have hnot1 : ¬ i < Q := by omega
    have hnot2 : i ≠ 2 * Q - 1 := by omega
    simp [hid, hnot1, hnot2]

theorem witnessPoly_monic {p : ℕ} [Fact (Nat.Prime p)] (s : ℕ) :
    (witnessPoly p s).Monic := by
  rw [witnessPoly_eq_revAtDeg_blockPoly]
  have hQ : 1 ≤ p ^ (s - 1) := Nat.one_le_pow (s - 1) p (Nat.Prime.pos Fact.out)
  exact monic_revAtDeg (coeff_zero_blockPoly hQ _ _) _

theorem witnessPoly_natDegree {p : ℕ} [Fact (Nat.Prime p)] (s : ℕ) :
    (witnessPoly p s).natDegree = 2 * p ^ (s - 1) - 1 := by
  rw [witnessPoly_eq_revAtDeg_blockPoly]
  have hQ : 1 ≤ p ^ (s - 1) := Nat.one_le_pow (s - 1) p (Nat.Prime.pos Fact.out)
  have h0 : (blockPoly (p ^ (s - 1)) (p ^ (s - 1) - 1) (0 : ZMod p)).coeff 0 ≠ 0 := by
    rw [coeff_zero_blockPoly hQ]
    exact one_ne_zero
  exact natDegree_revAtDeg_eq h0 _

theorem zero_ne_neg_one_zmod {p : ℕ} [Fact (Nat.Prime p)] : (0 : ZMod p) ≠ -1 := by
  intro h
  exact one_ne_zero (neg_eq_zero.mp h.symm)

/-- For every odd prime `p ≥ 3` and every `s ≥ 1`, `witnessPoly p s` reaches the period-2 cycle
`(X, 1)` via `X^2 ↦ X` and has stopping time at least `(2 * p)^s - 2`. -/
theorem stoppingTime_witnessPoly_ge {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) {s : ℕ}
    (hs : 1 ≤ s) :
    (2 * p) ^ s - 2 ≤ stoppingTime (witnessPoly p s) := by
  let k := s - 1
  have hs_eq : s = k + 1 := (Nat.sub_add_cancel hs).symm
  let Q := p ^ k
  have hQ : 1 ≤ Q := Nat.one_le_pow k p (Nat.Prime.pos Fact.out)
  have hp3 : 3 ≤ p := three_le_of_prime_ne_two hp
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  obtain ⟨q, hq_pos, hq_end, hq_min⟩ :=
    exists_macroOrbit_eq_zero_neg_one hp k (Q - 1) (by omega) (0 : ZMod p)
      (fun _ => zero_ne_neg_one_zmod)
  have hq_ge : p * 2 ^ k - 1 ≤ q := by
    by_contra hlt
    exact macroOrbit_ne_zero_neg_one_of_lt hp k (by omega : q < p * 2 ^ k - 1) hq_end
  have ⟨hs3_end, hs3_prev⟩ := s3Step_termination_of_macroOrbit k hq_pos hq_end hq_min
  let F₀ := blockPoly Q (Q - 1) (0 : ZMod p)
  have hF0_coeff : F₀.coeff 0 = 1 := coeff_zero_blockPoly hQ _ _
  have hF0_deg : F₀.natDegree = 2 * Q - 1 := by
    have hd : F₀.natDegree = Q + (Q - 1) :=
      natDegree_blockPoly hQ (fun _ => zero_ne_neg_one_zmod)
    rw [hd]
    omega
  have hJ_pos : 1 ≤ q * Q := Nat.mul_pos hq_pos hQ
  have hrev := hasStoppingTime_revAtDeg_of_s3Step_eq_one hF0_coeff hJ_pos hs3_prev hs3_end
  rw [witnessPoly_eq_revAtDeg_blockPoly]
  change (2 * p) ^ s - 2 ≤ stoppingTime (revAtDeg (2 * Q - 1) F₀)
  rw [← hF0_deg, hrev.2.2.stoppingTime_eq, hF0_deg]
  have hmul_ge : (p * 2 ^ k - 1) * Q ≤ q * Q := Nat.mul_le_mul_right Q hq_ge
  have halg : 2 * ((p * 2 ^ k - 1) * Q) + (2 * Q - 1) - 1 = (2 * p) ^ s - 2 := by
    have hprod : 2 * (p * 2 ^ k * Q) = (2 * p) ^ s := by
      dsimp [Q]
      rw [hs_eq]
      ring
    have h1 : Q ≤ p * 2 ^ k * Q := by
      have : 1 ≤ p * 2 ^ k := Nat.mul_pos (by omega) h2k
      exact Nat.le_mul_of_pos_left Q this
    have h2 : (p * 2 ^ k - 1) * Q + Q = p * 2 ^ k * Q := by
      calc
        (p * 2 ^ k - 1) * Q + Q = (p * 2 ^ k - 1 + 1) * Q := by ring
        _ = p * 2 ^ k * Q := by
          have : 1 ≤ p * 2 ^ k := Nat.mul_pos (by omega) h2k
          rw [Nat.sub_add_cancel this]
    omega
  omega

/-- Exact closed-form orbit and stopping time `6^s - 2` over `𝔽_3[X]` for every `s ≥ 1`. -/
theorem stoppingTime_witnessPoly_three_eq [Fact (Nat.Prime 3)] {s : ℕ} (hs : 1 ≤ s) :
    collatzStep^[6 ^ s - 3] (witnessPoly 3 s) = (X ^ 2 : (ZMod 3)[X]) ∧
      collatzStep^[6 ^ s - 2] (witnessPoly 3 s) = (X : (ZMod 3)[X]) ∧
      HasStoppingTime (witnessPoly 3 s) (6 ^ s - 2) ∧
      stoppingTime (witnessPoly 3 s) = 6 ^ s - 2 := by
  let k := s - 1
  have hs_eq : s = k + 1 := (Nat.sub_add_cancel hs).symm
  let Q := 3 ^ k
  have hQ : 1 ≤ Q := Nat.one_le_pow k 3 (by omega)
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  let q := 3 * 2 ^ k - 1
  have hq_pos : 1 ≤ q := by omega
  have ⟨hq_end, hq_min⟩ := macroOrbit_three_exact k
  have ⟨hs3_end, hs3_prev⟩ := s3Step_termination_of_macroOrbit k hq_pos hq_end hq_min
  let F₀ := blockPoly Q (Q - 1) (0 : ZMod 3)
  have hF0_coeff : F₀.coeff 0 = 1 := coeff_zero_blockPoly hQ _ _
  have hF0_deg : F₀.natDegree = 2 * Q - 1 := by
    have hd : F₀.natDegree = Q + (Q - 1) :=
      natDegree_blockPoly hQ (fun _ => zero_ne_neg_one_zmod)
    rw [hd]
    omega
  have hJ_pos : 1 ≤ q * Q := Nat.mul_pos hq_pos hQ
  have hrev := hasStoppingTime_revAtDeg_of_s3Step_eq_one hF0_coeff hJ_pos hs3_prev hs3_end
  have htime : 2 * (q * Q) + F₀.natDegree - 1 = 6 ^ s - 2 := by
    rw [hF0_deg]
    have hprod : 2 * (3 * 2 ^ k * Q) = 6 ^ s := by
      dsimp [Q]
      rw [hs_eq]
      calc
        2 * (3 * 2 ^ k * 3 ^ k) = 2 ^ (k + 1) * 3 ^ (k + 1) := by ring
        _ = (2 * 3) ^ (k + 1) := (Nat.mul_pow 2 3 (k + 1)).symm
        _ = 6 ^ (k + 1) := rfl
    have h2 : q * Q + Q = 3 * 2 ^ k * Q := by
      dsimp [q]
      calc
        (3 * 2 ^ k - 1) * Q + Q = (3 * 2 ^ k - 1 + 1) * Q := by ring
        _ = 3 * 2 ^ k * Q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 3 * 2 ^ k)]
    omega
  have htime2 : 2 * (q * Q) + F₀.natDegree - 2 = 6 ^ s - 3 := by omega
  have hw_eq : witnessPoly 3 s = revAtDeg F₀.natDegree F₀ := by
    rw [hF0_deg]
    exact witnessPoly_eq_revAtDeg_blockPoly s
  rw [hw_eq]
  rw [htime2] at hrev
  rw [htime] at hrev
  exact ⟨hrev.1, hrev.2.1, hrev.2.2, hrev.2.2.stoppingTime_eq⟩

/-- Explicit monic polynomial of arbitrary degree `d ≥ 1` in `(ZMod p)[X]`, obtained by shifting
`witnessPoly p s` with `s = ⌊log_p ⌊(d + 1) / 2⌋⌋ + 1`. -/
noncomputable def witnessPolyOfDeg (p d : ℕ) : (ZMod p)[X] :=
  let s := Nat.log p ((d + 1) / 2) + 1
  X ^ (d - (2 * p ^ (s - 1) - 1)) * witnessPoly p s

theorem witnessPolyOfDeg_bounds {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) :
    let k := Nat.log p ((d + 1) / 2)
    2 * p ^ k - 1 ≤ d ∧ d < 2 * p ^ (k + 1) := by
  dsimp
  have hdiv_ne : (d + 1) / 2 ≠ 0 := by omega
  have hle : p ^ Nat.log p ((d + 1) / 2) ≤ (d + 1) / 2 := Nat.pow_log_le_self p hdiv_ne
  have hlt : (d + 1) / 2 < p ^ (Nat.log p ((d + 1) / 2) + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < p) ((d + 1) / 2)
  omega

theorem witnessPolyOfDeg_monic_and_natDegree {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ} (hd : 1 ≤ d) :
    (witnessPolyOfDeg p d).Monic ∧ (witnessPolyOfDeg p d).natDegree = d := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have ⟨hle, _⟩ := witnessPolyOfDeg_bounds hp2 hd
  change 2 * p ^ Nat.log p ((d + 1) / 2) - 1 ≤ d at hle
  unfold witnessPolyOfDeg
  dsimp
  have hmon : (X ^ (d - (2 * p ^ Nat.log p ((d + 1) / 2) - 1)) *
      witnessPoly p (Nat.log p ((d + 1) / 2) + 1)).Monic :=
    (monic_X_pow _).mul (witnessPoly_monic _)
  refine ⟨hmon, ?_⟩
  rw [(monic_X_pow _).natDegree_mul (witnessPoly_monic _), natDegree_X_pow,
    witnessPoly_natDegree, Nat.add_sub_cancel, Nat.sub_add_cancel hle]

theorem stoppingTime_witnessPolyOfDeg_ge {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) (d : ℕ) :
    let k := Nat.log p ((d + 1) / 2)
    (2 * p) ^ (k + 1) - 2 + (d - (2 * p ^ k - 1)) ≤ stoppingTime (witnessPolyOfDeg p d) := by
  dsimp
  set k := Nat.log p ((d + 1) / 2)
  have hp3 : 3 ≤ p := three_le_of_prime_ne_two hp
  have hst := stoppingTime_witnessPoly_ge hp (s := k + 1) (by omega)
  have hpos : 0 < stoppingTime (witnessPoly p (k + 1)) := by
    have : 6 ≤ (2 * p) ^ (k + 1) := by
      rw [pow_succ']
      have : 1 ≤ (2 * p) ^ k := Nat.one_le_pow k (2 * p) (by omega)
      nlinarith
    omega
  have hnot_per : ¬ IsPeriodic (witnessPoly p (k + 1)) := by
    intro hper
    have h0 : stoppingTime (witnessPoly p (k + 1)) = 0 :=
      (HasStoppingTime.stoppingTime_eq ⟨by simpa using hper, fun _ hj => by omega⟩)
    omega
  unfold witnessPolyOfDeg
  dsimp
  change (2 * p) ^ (k + 1) - 2 + (d - (2 * p ^ k - 1)) ≤
    stoppingTime (X ^ (d - (2 * p ^ k - 1)) * witnessPoly p (k + 1))
  rw [stoppingTime_X_pow_mul hnot_per]
  omega

/-- Superlinear growth of maximal Collatz stopping times over `𝔽_p[X]` for every odd prime `p ≥ 3`
(Alon–Behajaina–Paran Question 4.3): for every slope `M : ℕ`, every sufficiently large degree `d`
admits a monic degree-`d` polynomial with stopping time strictly exceeding `M * d`. -/
theorem eventually_stoppingTime_gt_linear {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) (M : ℕ) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∃ g : (ZMod p)[X],
      g.Monic ∧ g.natDegree = d ∧ M * d < stoppingTime g := by
  have hp3 : 3 ≤ p := three_le_of_prime_ne_two hp
  let K := 2 * M + 3
  refine ⟨2 * p ^ K, ?_⟩
  intro d hd
  have hd1 : 1 ≤ d := by
    have : 1 ≤ p ^ K := Nat.one_le_pow K p (by omega)
    omega
  refine ⟨witnessPolyOfDeg p d, (witnessPolyOfDeg_monic_and_natDegree hd1).1,
    (witnessPolyOfDeg_monic_and_natDegree hd1).2, ?_⟩
  have ⟨_, hd_lt⟩ := witnessPolyOfDeg_bounds (by omega : 2 ≤ p) hd1
  have hst := stoppingTime_witnessPolyOfDeg_ge hp d
  dsimp at hd_lt hst
  set k := Nat.log p ((d + 1) / 2)
  have hk_ge : K ≤ k := by
    apply Nat.le_log_of_pow_le (by omega : 1 < p)
    omega
  have h2pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have h2k1 : 2 * M + 4 ≤ 2 ^ (k + 1) := by
    have := h2pow (k + 1)
    omega
  have hpk1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p (by omega)
  have hprod : (2 * p) ^ (k + 1) = 2 ^ (k + 1) * p ^ (k + 1) := Nat.mul_pow 2 p (k + 1)
  have hbig : 2 * (M * p ^ (k + 1)) + 4 * p ^ (k + 1) ≤ (2 * p) ^ (k + 1) := by
    have : (2 * M + 4) * p ^ (k + 1) ≤ (2 * p) ^ (k + 1) := by
      rw [hprod]
      exact Nat.mul_le_mul_right _ h2k1
    linarith
  have hMd : M * d ≤ 2 * (M * p ^ (k + 1)) := by
    have : M * d ≤ M * (2 * p ^ (k + 1)) := Nat.mul_le_mul_left M (le_of_lt hd_lt)
    linarith
  omega

private theorem pow27_mul_le_three_mul_pow36 (s : ℕ) :
    27 ^ s * (s + 3) ≤ 3 * 36 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : 27 * (s + 4) ≤ 36 * (s + 3) := by omega
    calc
      27 ^ (s + 1) * (s + 4) = 27 ^ s * (27 * (s + 4)) := by ring
      _ ≤ 27 ^ s * (36 * (s + 3)) := Nat.mul_le_mul_left _ hstep
      _ = 36 * (27 ^ s * (s + 3)) := by ring
      _ ≤ 36 * (3 * 36 ^ s) := Nat.mul_le_mul_left 36 ih
      _ = 3 * 36 ^ (s + 1) := by ring

/-- Integer-polynomial separation above `O(d^{3/2})` over `𝔽_3[X]`: for every `M : ℕ`, every
sufficiently large degree `d` admits a monic degree-`d` polynomial `g ∈ (ZMod 3)[X]` satisfying
`M * d^3 < (stoppingTime g)^2`. -/
theorem eventually_three_stoppingTime_sq_gt_cube [Fact (Nat.Prime 3)] (M : ℕ) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∃ g : (ZMod 3)[X],
      g.Monic ∧ g.natDegree = d ∧ M * d ^ 3 < (stoppingTime g) ^ 2 := by
  let K := 54 * M + 3
  refine ⟨2 * 3 ^ K, ?_⟩
  intro d hd
  have hd1 : 1 ≤ d := by
    have : 1 ≤ 3 ^ K := Nat.one_le_pow K 3 (by omega)
    omega
  refine ⟨witnessPolyOfDeg 3 d, (witnessPolyOfDeg_monic_and_natDegree hd1).1,
    (witnessPolyOfDeg_monic_and_natDegree hd1).2, ?_⟩
  have ⟨_, hd_lt⟩ := witnessPolyOfDeg_bounds (by omega : 2 ≤ 3) hd1
  have hst := stoppingTime_witnessPolyOfDeg_ge (p := 3) (by omega) d
  dsimp at hd_lt hst
  set k := Nat.log 3 ((d + 1) / 2)
  have hk_ge : K ≤ k := by
    apply Nat.le_log_of_pow_le (by omega : 1 < 3)
    omega
  let s := k + 1
  have hs_ge : 54 * M + 4 ≤ s := by omega
  have h6s : 6 ≤ 6 ^ s := by
    have : 1 ≤ 6 ^ k := Nat.one_le_pow k 6 (by omega)
    dsimp [s]
    rw [pow_succ']
    omega
  have h6_eq : (2 * 3) ^ (k + 1) = 6 ^ s := rfl
  have hst_base : 6 ^ s - 2 ≤ stoppingTime (witnessPolyOfDeg 3 d) := by
    rw [h6_eq] at hst
    omega
  have hst_ge : 2 * 6 ^ s ≤ 3 * stoppingTime (witnessPolyOfDeg 3 d) := by omega
  have hsq_ge : 4 * 36 ^ s ≤ 9 * (stoppingTime (witnessPolyOfDeg 3 d)) ^ 2 := by
    have h36 : (2 * 6 ^ s) ^ 2 = 4 * 36 ^ s := by
      have : (6 ^ s) ^ 2 = 36 ^ s := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      nlinarith
    have hmul : (2 * 6 ^ s) ^ 2 ≤ (3 * stoppingTime (witnessPolyOfDeg 3 d)) ^ 2 :=
      Nat.pow_le_pow_left hst_ge 2
    nlinarith
  have hd3_lt : d ^ 3 < 8 * 27 ^ s := by
    have h27 : (2 * 3 ^ s) ^ 3 = 8 * 27 ^ s := by
      have : (3 ^ s) ^ 3 = 27 ^ s := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      nlinarith
    have hpow : d ^ 3 < (2 * 3 ^ s) ^ 3 := Nat.pow_lt_pow_left hd_lt (by omega : 3 ≠ 0)
    omega
  have h27_pos : 1 ≤ 27 ^ s := Nat.one_le_pow s 27 (by omega)
  have hgrowth := pow27_mul_le_three_mul_pow36 s
  have hchain : (72 * M + 9) * 27 ^ s ≤ 4 * 36 ^ s := by
    have h1 : (54 * M + 7) ≤ s + 3 := by omega
    have h2 : 27 ^ s * (54 * M + 7) ≤ 3 * 36 ^ s :=
      (Nat.mul_le_mul_left (27 ^ s) h1).trans hgrowth
    nlinarith
  have h9Md3 : 9 * (M * d ^ 3) < (72 * M + 9) * 27 ^ s := by
    have : M * d ^ 3 ≤ M * (8 * 27 ^ s) := Nat.mul_le_mul_left M (le_of_lt hd3_lt)
    nlinarith
  nlinarith

/-- Qualitative exponent separation between `𝔽_2[X]` (`O(d^{3/2})`, Alon–Behajaina–Paran 2024)
and `𝔽_3[X]`: for every `C : ℝ`, all sufficiently large degrees `d` admit a monic polynomial
`g ∈ (ZMod 3)[X]` of exact degree `d` with `C * d^(3/2) < stoppingTime g`. -/
theorem eventually_three_stoppingTime_gt_three_halves [Fact (Nat.Prime 3)] (C : ℝ) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∃ g : (ZMod 3)[X],
      g.Monic ∧ g.natDegree = d ∧
        C * (d : ℝ) ^ ((3 : ℝ) / 2) < (stoppingTime g : ℝ) := by
  let c0 : ℝ := max C (0 : ℝ)
  let M : ℕ := Nat.ceil (c0 ^ 2) + 1
  obtain ⟨D₀, hD₀⟩ := eventually_three_stoppingTime_sq_gt_cube M
  refine ⟨max D₀ 1, ?_⟩
  intro d hd
  obtain ⟨g, hmon, hdeg, hsq⟩ := hD₀ d (le_trans (le_max_left _ _) hd)
  refine ⟨g, hmon, hdeg, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 1 ≤ d := le_trans (le_max_right _ _) hd
    exact Nat.cast_pos.mpr (by omega)
  by_cases hC : C ≤ 0
  · have hrpow_pos : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hd_pos _
    have hprod_nonpos : C * (d : ℝ) ^ ((3 : ℝ) / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC (le_of_lt hrpow_pos)
    have hst_pos : (0 : ℝ) < (stoppingTime g : ℝ) := by
      have : 0 < (stoppingTime g) ^ 2 := lt_of_le_of_lt (Nat.zero_le _) hsq
      have : 0 < stoppingTime g := by nlinarith
      exact Nat.cast_pos.mpr this
    linarith
  · push Not at hC
    have hC2_lt_M : C ^ 2 < (M : ℝ) := by
      have hmax : c0 = C := max_eq_left (le_of_lt hC)
      have hle : C ^ 2 ≤ (Nat.ceil (c0 ^ 2) : ℝ) := by
        rw [← hmax]
        exact Nat.le_ceil _
      dsimp [M]
      push_cast
      linarith
    have hrpow_sq : ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (d : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((d : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (le_of_lt hd_pos)]
      norm_num
    have hd3_pos : 0 < (d : ℝ) ^ 3 := pow_pos hd_pos 3
    have hcast_sq : (M : ℝ) * (d : ℝ) ^ 3 < ((stoppingTime g : ℝ)) ^ 2 := by
      exact_mod_cast hsq
    have hgoal_sq : (C * (d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < ((stoppingTime g : ℝ)) ^ 2 := by
      calc
        (C * (d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = C ^ 2 * ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by ring
        _ = C ^ 2 * (d : ℝ) ^ 3 := by rw [hrpow_sq]
        _ < (M : ℝ) * (d : ℝ) ^ 3 := mul_lt_mul_of_pos_right hC2_lt_M hd3_pos
        _ < ((stoppingTime g : ℝ)) ^ 2 := hcast_sq
    have hst_nonneg : 0 ≤ (stoppingTime g : ℝ) := Nat.cast_nonneg _
    nlinarith [Real.rpow_pos_of_pos hd_pos ((3 : ℝ) / 2)]

end TruthMines.PolynomialCollatz
