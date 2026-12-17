import TruthMines.RuskaiAudenaert.Balance

/-!
# A linear bound on the number of equal-weight low-rank channels

For input dimension `m`, a channel of Choi rank `r` is an equal mixture of
`2^k` channels of Choi rank at most `m` whenever `2^k > r-m`.
In particular at most `max 1 (2 * (r-m))` terms suffice.

Compare Kumar and Wolf, *The Ruskai-Audenaert conjecture & equipartitions of
positive operators*, arXiv:2607.23066, Conjecture 1 and Theorem 5.
The conjectured number of terms is the output dimension `n`.
-/
noncomputable section

namespace TruthMines.RuskaiAudenaert

open Matrix Set Module
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder


variable {m n : ℕ} {P : Choi m n}

/-- Equal weights, with each summand itself in the normalized Choi section. -/
def Mixture (P : Choi m n) (N : ℕ) : Prop :=
  ∃ Q : Fin N → Choi m n,
    (∀ i, (Q i).PosSemidef ∧ marginal (Q i) = 1 ∧ (Q i).rank ≤ m) ∧
    ∑ i, Q i = (N : ℝ) • P

private theorem join_mixtures {X Y : Choi m n} {N : ℕ}
    (hx : Mixture X N) (hy : Mixture Y N) (he : X+Y = (2:ℝ) • P) :
    Mixture P (N+N) := by
  obtain ⟨Q, hq, eq⟩ := hx
  obtain ⟨R, hr, er⟩ := hy
  refine ⟨Fin.append Q R, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      rw [Fin.append_left]
      exact hq a
    · intro b
      rw [Fin.append_right]
      exact hr b
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, eq, er, ← smul_add, he, Nat.cast_add]
    module

theorem dyadic_decomposition (hm : 0 < m) (hp : P.PosSemidef) (ht : marginal P = 1)
    (k : ℕ) (h : P.rank < m + 2^k) : Mixture P (2^k) := by
  induction k generalizing P with
  | zero =>
    rw [pow_zero] at h ⊢
    exact ⟨fun _ => P, fun _ => ⟨hp, ht, Nat.le_of_lt_succ h⟩, by simp⟩
  | succ k ih =>
    rw [pow_succ, Nat.mul_two] at h ⊢
    obtain ⟨X, hx, hr, hr'⟩ := balanced_split hm hp
    have child (Y : Choi m n) (hy : Y ∈ splits P) (le : Y.rank ≤ (P.rank + m)/2) :
        Mixture ((2:ℝ) • Y) (2^k) := by
      apply ih (hy.1.smul (by norm_num : (0:ℝ) ≤ 2))
      · rw [map_smul, hy.2.2, smul_smul, ht]
        norm_num
      · have hle : ((2:ℝ) • Y).rank ≤ Y.rank :=
          rank_of_null_le (null_scale (by norm_num : (2:ℝ) ≠ 0)).ge
        omega
    exact join_mixtures (child X hx hr) (child _ (split_symm hx) hr') (by module)

/-- Every trace-preserving positive semidefinite Choi matrix admits an exact
equal-weight representation with a number of terms linear in excess rank.
The only size restriction on the input and output is positive input dimension. -/
theorem linear_equal_weight_bound (hm : 0 < m) (hp : P.PosSemidef)
    (ht : marginal P = 1) :
    ∃ N : ℕ, 0 < N ∧ N ≤ max 1 (2 * (P.rank - m)) ∧ Mixture P N := by
  by_cases h : P.rank ≤ m
  · exact ⟨2^0, by decide, by simp, dyadic_decomposition hm hp ht 0 (by omega)⟩
  let k := (P.rank - m).log2
  have lower : 2^k ≤ P.rank - m := Nat.log2_self_le (by omega)
  have upper : P.rank - m < 2^(k+1) := Nat.lt_log2_self
  refine ⟨2^(k+1), by positivity, ?_, dyadic_decomposition hm hp ht _ (by omega)⟩
  rw [pow_succ]
  omega

end TruthMines.RuskaiAudenaert
