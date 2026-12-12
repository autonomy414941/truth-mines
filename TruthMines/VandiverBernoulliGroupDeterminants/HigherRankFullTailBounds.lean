import TruthMines.VandiverBernoulliGroupDeterminants.PanraksaRank2AdmissibleWitness

/-!
# Sub-Transfer Full-Tail Upper Bounds for Higher-Rank Elementary Abelian `p`-Groups `C_p^n`

This module combines the universal augmentation-matched block-circulant transfer
(`higherRank_full_tail_from_rank2_witness`) with:
1. the explicit augmentation-matched `C_5^2` witness (`exists_rank2_augmentation_matched_witness_five`), and
2. Panraksa's Proposition 4.8 augmentation-matched `C_p^2` witnesses for all primes `p ≥ 7`
   (`exists_rank2_augmentation_matched_witness_ge_7`, discharging `2 r_p + 1 ≤ p - 2` via
   `admissibleThreshold_bernoulli_two_mul_add_one_le`),

establishing unconditional higher-rank full-tail realizations across **every prime `p ≥ 5` and every
rank `n ≥ 3`** that strictly beat the cyclotomic-transfer upper bound
`2 (p^{n-1} + ⋯ + p^2) + p + 3 + 2 r_p` derived from Mossinghoff–Pinner (`arXiv:2609.21224v1`,
Theorem 2.3) and Panraksa (`arXiv:2610.15262v2`, Proposition 4.8 & §9, p. 27), and affirmatively
settling the registered rank-3 sub-transfer full-tail question for all primes `p ≥ 5`.
-/

set_option autoImplicit false

namespace TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Prime `p = 5`: `5^{9 · 5^{n - 2} + (5^{n - 2} - 1) / 2} ℤ ⊆ S(C_5^n)` for All `n ≥ 3` -/

/-- Full-tail exponent `9 * 5^{n - 2} + (5^{n - 2} - 1) / 2` for `C_5^n` (`n ≥ 3`). -/
def prime5HigherRankExponent (n : ℕ) : ℕ :=
  9 * 5 ^ (n - 2) + (5 ^ (n - 2) - 1) / 2

private theorem two_mul_five_pow_sub_one_div_four :
    ∀ m : ℕ, 2 * ((5 ^ m - 1) / 4) = (5 ^ m - 1) / 2 := by
  intro m
  have hdvd : ∀ k : ℕ, 4 ∣ 5 ^ k - 1 := by
    intro k
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      rcases ih with ⟨q, hq⟩
      refine ⟨5 * q + 1, ?_⟩
      have hpos : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by decide)
      rw [pow_succ']
      omega
  rcases hdvd m with ⟨q, hq⟩
  rw [hq, show 4 * q = 2 * (2 * q) by ring,
    show 2 * (2 * q) / 4 = q by omega,
    show 2 * (2 * q) / 2 = 2 * q by omega]

/-- **Higher-Rank Full-Tail Theorem for `C_5^n` (`n ≥ 3`)**:
For every rank `n ≥ 3` and every integer `k : ℤ`,
`5^{9 · 5^{n - 2} + (5^{n - 2} - 1) / 2} * k ∈ S(C_5^n)`. -/
theorem higher_rank_full_tail_prime_5 {n : ℕ} (hn : 3 ≤ n) (k : ℤ) :
    ((5 : ℤ) ^ prime5HigherRankExponent n * k) ∈ groupDetSet (ElemAbelianGroup 5 n) := by
  have hp5 : Nat.Prime 5 := by decide
  obtain ⟨v₅, hsum₅, hdet₅⟩ := exists_rank2_augmentation_matched_witness_five
  have hmem := higherRank_full_tail_from_rank2_witness hp5 (by decide) v₅ hsum₅ hdet₅ hn k
  have hexp : 5 ^ (n - 2) * 9 + 2 * ((5 ^ (n - 2) - 1) / (5 - 1)) =
      prime5HigherRankExponent n := by
    unfold prime5HigherRankExponent
    rw [show 5 - 1 = 4 from rfl, two_mul_five_pow_sub_one_div_four (n - 2),
      Nat.mul_comm _ 9]
  rwa [hexp] at hmem

/-- **Rank-3 Full-Tail Realization for `C_5^3` (`5^{47} ℤ ⊆ S(C_5^3)`)**:
Improves by `11` powers of `5` upon the `5^{58} ℤ ⊆ S(C_5^3)` bound derived by applying
Mossinghoff–Pinner's cyclotomic transfer (`arXiv:2609.21224v1`, Theorem 2.3) to `5^8 ℤ ⊆ S(C_5^2)`
(`2 · 5^2 + 8 = 58`). -/
theorem rank3_full_tail_prime_5 (k : ℤ) :
    ((5 : ℤ) ^ 47 * k) ∈ groupDetSet (ElemAbelianGroup 5 3) :=
  higher_rank_full_tail_prime_5 (n := 3) (by decide) k

/-! ## General Primes `p ≥ 7` and All Ranks `n ≥ 3` -/

/-- Augmentation-matched higher-rank full-tail exponent for `C_p^n` (`p ≥ 7`, `n ≥ 3`):
`E_n(p) = p^{n - 2} (p + 3 + 2 r_p) + 2 · (p^{n - 2} - 1) / (p - 1)`. -/
def panraksaHigherRankExponent (p n : ℕ) : ℕ :=
  p ^ (n - 2) * (p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p)) +
    2 * ((p ^ (n - 2) - 1) / (p - 1))

/-- Prior cyclotomic-transfer higher-rank full-tail benchmark (`Mossinghoff–Pinner Theorem 2.3`
applied inductively to Panraksa's rank-2 bound `p + 3 + 2 r_p`):
`2 p^2 · (p^{n - 2} - 1) / (p - 1) + p + 3 + 2 r_p = 2 (p^{n - 1} + ⋯ + p^2) + p + 3 + 2 r_p`. -/
def cyclotomicTransferHigherRankExponent (p n : ℕ) : ℕ :=
  2 * p ^ 2 * ((p ^ (n - 2) - 1) / (p - 1)) +
    (p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p))

private theorem pred_mul_geom_quot_and_pos {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ m : ℕ, 1 ≤ m →
      (p - 1) * ((p ^ m - 1) / (p - 1)) + 1 = p ^ m ∧
      1 ≤ (p ^ m - 1) / (p - 1) := by
  intro m hm
  have hdvd : ∀ k : ℕ, (p - 1) ∣ (p ^ k - 1) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      rcases ih with ⟨q, hq⟩
      refine ⟨p * q + 1, ?_⟩
      have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      have hp_le : p ≤ p * p ^ k := by
        calc
          p = p * 1 := (Nat.mul_one p).symm
          _ ≤ p * p ^ k := Nat.mul_le_mul_left p hpos
      calc
        p ^ (k + 1) - 1 = p * (p ^ k - 1) + (p - 1) := by
          rw [pow_succ', Nat.mul_sub_left_distrib, Nat.mul_one]
          omega
        _ = p * ((p - 1) * q) + (p - 1) := by rw [hq]
        _ = (p - 1) * (p * q + 1) := by ring
  have hpm_ge_p : p ≤ p ^ m := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  have heq := Nat.mul_div_cancel' (hdvd m)
  refine ⟨by omega, ?_⟩
  have hsub_ge : p - 1 ≤ p ^ m - 1 := by omega
  exact Nat.div_pos hsub_ge (by omega)

/-- **Universal Higher-Rank Full-Tail Theorem (`p ≥ 7`, `n ≥ 3`)**:
For every prime `p ≥ 7`, every rank `n ≥ 3`, and every integer `k : ℤ`,
`p^{p^{n - 2} (p + 3 + 2 r_p) + 2 ((p^{n - 2} - 1) / (p - 1))} * k ∈ S(C_p^n)`. -/
theorem higher_rank_full_tail_ge_7 {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp7 : 7 ≤ p) (hn : 3 ≤ n) (k : ℤ) :
    ((p : ℤ) ^ panraksaHigherRankExponent p n * k) ∈ groupDetSet (ElemAbelianGroup p n) := by
  obtain ⟨v₂, hsum₂, hdet₂⟩ := exists_rank2_augmentation_matched_witness_ge_7 hp hp7
  exact higherRank_full_tail_from_rank2_witness hp (by omega) v₂ hsum₂ hdet₂ hn k

/-- **Strict Sub-Transfer Improvement Across All Primes `p ≥ 7` and All Ranks `n ≥ 3`**:
`panraksaHigherRankExponent p n` is strictly smaller than `cyclotomicTransferHigherRankExponent p n`
by at least `(2 p - 2) * ((p^{n - 2} - 1) / (p - 1))` for every prime `p ≥ 7` and every `n ≥ 3`. -/
theorem panraksaHigherRankExponent_lt_cyclotomicTransfer {p n : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hn : 3 ≤ n) :
    panraksaHigherRankExponent p n + (2 * p - 2) * ((p ^ (n - 2) - 1) / (p - 1)) ≤
      cyclotomicTransferHigherRankExponent p n ∧
    panraksaHigherRankExponent p n < cyclotomicTransferHigherRankExponent p n := by
  obtain ⟨hpm_eq, hq_pos⟩ := pred_mul_geom_quot_and_pos (p := p) (by omega) (n - 2) (by omega)
  let q := (p ^ (n - 2) - 1) / (p - 1)
  let e₂ := p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p)
  have h2r := admissibleThreshold_bernoulli_two_mul_add_one_le hp hp7
  have he₂_le : e₂ ≤ 2 * p := by dsimp only [e₂]; omega
  have hstep_le : ((p - 1) * e₂ + 2) + (2 * p - 2) ≤ 2 * p ^ 2 := by
    have hmul : (p - 1) * e₂ ≤ (p - 1) * (2 * p) := Nat.mul_le_mul_left (p - 1) he₂_le
    have hquad : (p - 1) * (2 * p) + 2 + (2 * p - 2) = 2 * p ^ 2 := by
      rw [Nat.sub_mul, Nat.one_mul, show p * (2 * p) = 2 * p ^ 2 by ring]
      have h2p_le : 2 * p ≤ 2 * p ^ 2 := by
        rw [pow_two]
        calc
          2 * p = 2 * p * 1 := (Nat.mul_one _).symm
          _ ≤ 2 * p * p := Nat.mul_le_mul_left (2 * p) (by omega)
          _ = 2 * (p * p) := by ring
      omega
    omega
  have hlhs : panraksaHigherRankExponent p n + (2 * p - 2) * q =
      (((p - 1) * e₂ + 2) + (2 * p - 2)) * q + e₂ := by
    unfold panraksaHigherRankExponent
    change p ^ (n - 2) * e₂ + 2 * q + (2 * p - 2) * q =
      (((p - 1) * e₂ + 2) + (2 * p - 2)) * q + e₂
    have hpm' : p ^ (n - 2) = (p - 1) * q + 1 := hpm_eq.symm
    rw [hpm']
    ring
  have hrhs : cyclotomicTransferHigherRankExponent p n = (2 * p ^ 2) * q + e₂ := by
    unfold cyclotomicTransferHigherRankExponent
    rfl
  have hle : panraksaHigherRankExponent p n + (2 * p - 2) * q ≤
      cyclotomicTransferHigherRankExponent p n := by
    rw [hlhs, hrhs]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right q hstep_le) e₂
  have hgap_pos : 1 ≤ (2 * p - 2) * q := by
    calc
      1 ≤ 1 * 1 := le_rfl
      _ ≤ (2 * p - 2) * q := Nat.mul_le_mul (by omega) hq_pos
  exact ⟨hle, by omega⟩

/-- **Unconditional Settlement of the Rank-3 Sub-Transfer Full-Tail Open Question (`p ≥ 5`)**:
For every prime `p ≥ 5`, `S(C_p^3)` admits an explicit full-tail exponent `e` (`e = 47` at `p = 5`,
and `e = p^2 + (2 r_p + 3) p + 2` for `p ≥ 7`) strictly smaller than
`2 p^2 + p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p)`. -/
theorem rank3_subquadratic_full_tail_all_primes_ge_5 :
    ∀ (p : ℕ) [NeZero p], p.Prime → 5 ≤ p →
      ∃ e : ℕ, e < 2 * p ^ 2 + p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p) ∧
        ∀ k : ℤ, ((p : ℤ) ^ e * k) ∈ groupDetSet (ElemAbelianGroup p 3) := by
  intro p _ hp hp5
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    refine ⟨47, by omega, rank3_full_tail_prime_5⟩
  · have hp7 : 7 ≤ p := by
      by_contra hlt
      have hp6 : p = 6 := by omega
      subst hp6
      exact (by decide : ¬ Nat.Prime 6) hp
    refine ⟨panraksaHigherRankExponent p 3, ?_,
      higher_rank_full_tail_ge_7 hp hp7 (by decide)⟩
    have hlt := (panraksaHigherRankExponent_lt_cyclotomicTransfer hp hp7 (n := 3) (by decide)).2
    have hcyc3 : cyclotomicTransferHigherRankExponent p 3 =
        2 * p ^ 2 + p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p) := by
      unfold cyclotomicTransferHigherRankExponent
      have hdiv1 : (p ^ (3 - 2) - 1) / (p - 1) = 1 := by
        rw [show 3 - 2 = 1 from rfl, pow_one, Nat.div_self (by omega)]
      rw [hdiv1]
      omega
    rwa [hcyc3] at hlt

end TruthMines.VandiverBernoulliGroupDeterminants
