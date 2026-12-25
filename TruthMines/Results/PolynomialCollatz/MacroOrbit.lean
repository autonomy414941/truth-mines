module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Data.Nat.Choose.Sum
public import TruthMines.Results.PolynomialCollatz.Reversal

/-!
# Frobenius Two-Scale Macro-Step Reduction for `1 + X^Q (c + ∑_{j ≤ m} X^j)`

For an odd prime $p$ and $Q = p^k$, we study the `s3Step` evolution of the two-parameter block
polynomials
$$H_Q(m, c) = 1 + X^Q \left(c + \sum_{j=0}^m X^j\right) \in \mathbb{F}_p[X] \qquad (0 \le m < Q,\; (m, c) \neq (0, -1)).$$

Using Frobenius $(1 + X)^Q = 1 + X^Q$, we prove:
1. During steps $0 \le r < Q$, $\deg(S_3^r(H_Q(m, c))) = Q + \operatorname{dropRun}(c, r, m) \ge Q$,
   governed by the binomial partial-sum weights
   $W(c, r, \ell) = c \binom{r}{\ell} + \sum_{i=0}^\ell \binom{r}{i} \in \mathbb{F}_p$.
2. At step $r = Q$, $S_3^Q(H_Q(m, c)) = H_Q(\Phi_Q(c, m), c + 1)$, which equals $1$ when
   $(\Phi_Q(c, m), c) = (0, -2)$ and remains a valid block state otherwise.
3. The weight function obeys the exact two-scale Lucas identity
   $W(c, r_1 p^k + r_0, \ell_1 p^k + \ell_0) = 2^{r_0} \sum_{i < \ell_1} \binom{r_1}{i} + \binom{r_1}{\ell_1} W(c, r_0, \ell_0)$.
4. Because $\binom{Q - 1}{i} = (-1)^i$ in $\mathbb{F}_p$, no positive height $m \ge 1$ can survive
   $p$ consecutive macro-steps without strictly decreasing, so every valid initial state terminates
   at $1$ in an exact multiple $q \cdot Q$ of `s3Step` iterations.
-/

@[expose] public section

namespace TruthMines.Results.PolynomialCollatz

open Polynomial

/-- Binomial partial-sum weight governing degree drops of `blockPoly`:
`W(c, r, ℓ) = c * binom(r, ℓ) + ∑_{i ≤ ℓ} binom(r, i)` in `ZMod p`. -/
def weightVal {p : ℕ} (c : ZMod p) (r ℓ : ℕ) : ZMod p :=
  c * (r.choose ℓ : ZMod p) + ∑ i ∈ Finset.range (ℓ + 1), (r.choose i : ZMod p)

/-- The block polynomial `1 + X^Q * (C c + ∑_{j ≤ m} X^j) ∈ (ZMod p)[X]`. -/
noncomputable def blockPoly {p : ℕ} (Q m : ℕ) (c : ZMod p) : (ZMod p)[X] :=
  1 + X ^ Q * (C c + ∑ j ∈ Finset.range (m + 1), X ^ j)

@[simp]
theorem blockPoly_zero_neg_one {p : ℕ} (Q : ℕ) :
    blockPoly Q 0 (-1 : ZMod p) = 1 := by
  simp [blockPoly]

theorem coeff_blockPoly {p : ℕ} {Q : ℕ} (hQ : 1 ≤ Q) (m : ℕ) (c : ZMod p) (i : ℕ) :
    (blockPoly Q m c).coeff i =
      if i = 0 then 1
      else if i = Q then c + 1
      else if Q < i ∧ i ≤ Q + m then 1
      else 0 := by
  unfold blockPoly
  rw [coeff_add, coeff_one, coeff_X_pow_mul']
  have hsum : ∀ k, (∑ j ∈ Finset.range (m + 1), (X : (ZMod p)[X]) ^ j).coeff k =
      if k ≤ m then 1 else 0 := by
    intro k
    rw [finsetSum_coeff]
    by_cases hk : k ≤ m
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro b _ hbk
        simp [coeff_X_pow, Ne.symm hbk]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
    · simp only [hk, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b hb
      have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hbk : k ≠ b := by omega
      simp [coeff_X_pow, hbk]
  by_cases hi0 : i = 0
  · subst hi0
    have hnot : ¬ Q ≤ 0 := by omega
    simp [hnot]
  · simp only [hi0, ↓reduceIte, zero_add]
    by_cases hiQ : Q ≤ i
    · simp only [hiQ, ↓reduceIte, coeff_add, coeff_C, hsum]
      by_cases heq : i = Q
      · subst heq
        simp
      · have hsub0 : i - Q ≠ 0 := by omega
        have hgt : Q < i := by omega
        by_cases hle : i ≤ Q + m
        · have hsub_le : i - Q ≤ m := by omega
          simp [heq, hsub0, hgt, hle, hsub_le]
        · have hsub_not : ¬ i - Q ≤ m := by omega
          simp [heq, hsub0, hgt, hle, hsub_not]
    · have heq : i ≠ Q := by omega
      have hgt : ¬ Q < i := by omega
      simp [hiQ, heq, hgt]

@[simp]
theorem coeff_zero_blockPoly {p : ℕ} {Q : ℕ} (hQ : 1 ≤ Q) (m : ℕ) (c : ZMod p) :
    (blockPoly Q m c).coeff 0 = 1 := by
  rw [coeff_blockPoly hQ]
  simp

theorem natDegree_blockPoly {p : ℕ} [Fact (Nat.Prime p)] {Q : ℕ} (hQ : 1 ≤ Q) {m : ℕ}
    {c : ZMod p} (hv : m = 0 → c ≠ -1) :
    (blockPoly Q m c).natDegree = Q + m := by
  have hQ0 : Q ≠ 0 := by omega
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_blockPoly hQ]
    have h1 : i ≠ 0 := by omega
    have h2 : i ≠ Q := by omega
    have h3 : ¬ i ≤ Q + m := by omega
    simp [h1, h2, h3]
  · apply le_natDegree_of_ne_zero
    rw [coeff_blockPoly hQ]
    by_cases hm : m = 0
    · subst hm
      simp only [Nat.add_zero, hQ0, ↓reduceIte]
      intro hcz
      apply hv rfl
      linear_combination hcz
    · have h2 : Q < Q + m := by omega
      simp [hm, h2]

theorem coeff_one_add_X_pow {R : Type*} [CommSemiring R] (n i : ℕ) :
    ((1 + X : R[X]) ^ n).coeff i = (n.choose i : R) := by
  rw [add_comm (1 : R[X]) X, add_pow, finsetSum_coeff]
  by_cases hi : i ≤ n
  · rw [Finset.sum_eq_single i]
    · simp [coeff_X_pow]
    · intro b _ hbi
      have hib : i ≠ b := Ne.symm hbi
      simp [coeff_X_pow, hib]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hbi : i ≠ b := by omega
    simp [coeff_X_pow, hbi]

theorem coeff_pow_mul_blockPoly {p : ℕ} {Q m r ℓ : ℕ} (hr : r < Q) (hℓ : ℓ ≤ m) (c : ZMod p) :
    (((1 + X) ^ r * blockPoly Q m c).coeff (Q + ℓ)) = weightVal c r ℓ := by
  unfold blockPoly
  rw [mul_add, mul_one, coeff_add]
  have h1 : ((1 + X : (ZMod p)[X]) ^ r).coeff (Q + ℓ) = 0 := by
    rw [coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [h1, zero_add]
  have hcomm : (1 + X : (ZMod p)[X]) ^ r * (X ^ Q * (C c + ∑ j ∈ Finset.range (m + 1), X ^ j)) =
      X ^ Q * ((1 + X) ^ r * (C c + ∑ j ∈ Finset.range (m + 1), X ^ j)) := by ring
  rw [hcomm, coeff_X_pow_mul']
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [mul_add, coeff_add]
  have hc_part : ((1 + X : (ZMod p)[X]) ^ r * C c).coeff ℓ = c * (r.choose ℓ : ZMod p) := by
    rw [mul_comm, coeff_C_mul, coeff_one_add_X_pow]
  have hsum_part :
      ((1 + X : (ZMod p)[X]) ^ r * ∑ j ∈ Finset.range (m + 1), X ^ j).coeff ℓ =
        ∑ i ∈ Finset.range (ℓ + 1), (r.choose i : ZMod p) := by
    rw [Finset.mul_sum, finsetSum_coeff]
    have hsplit : m + 1 = (ℓ + 1) + (m - ℓ) := by omega
    rw [hsplit, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range (m - ℓ),
        ((1 + X : (ZMod p)[X]) ^ r * X ^ (ℓ + 1 + x)).coeff ℓ = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [mul_comm, coeff_X_pow_mul']
      have hnot : ¬ ℓ + 1 + x ≤ ℓ := by omega
      simp [hnot]
    rw [htail, add_zero]
    calc
      ∑ x ∈ Finset.range (ℓ + 1), ((1 + X : (ZMod p)[X]) ^ r * X ^ x).coeff ℓ
          = ∑ x ∈ Finset.range (ℓ + 1), (r.choose (ℓ - x) : ZMod p) := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxle : x ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
            rw [mul_comm, coeff_X_pow_mul']
            simp [hxle, coeff_one_add_X_pow]
      _ = ∑ i ∈ Finset.range (ℓ + 1), (r.choose i : ZMod p) := by
            simpa using Finset.sum_range_reflect (fun i => (r.choose i : ZMod p)) (ℓ + 1)
  rw [hc_part, hsum_part]
  rfl

/-- Single-step height drop: largest `ℓ ≤ cur` with `weightVal c r ℓ ≠ 0` (or `0` at the bottom). -/
def dropStep {p : ℕ} [DecidableEq (ZMod p)] (c : ZMod p) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if weightVal c r (m + 1) ≠ 0 then m + 1 else dropStep c r m

theorem dropStep_le {p : ℕ} [DecidableEq (ZMod p)] (c : ZMod p) (r m : ℕ) :
    dropStep c r m ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    unfold dropStep
    split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.le_succ m)

theorem weightVal_eq_zero_of_gt_dropStep {p : ℕ} [DecidableEq (ZMod p)] (c : ZMod p) (r m : ℕ)
    {ℓ : ℕ} (hgt : dropStep c r m < ℓ) (hle : ℓ ≤ m) :
    weightVal c r ℓ = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases htop : weightVal c r (m + 1) = 0
    · have hds : dropStep c r (m + 1) = dropStep c r m := by simp [dropStep, htop]
      rw [hds] at hgt
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact htop
      · exact ih hgt (Nat.lt_succ_iff.mp hlt)
    · have hds : dropStep c r (m + 1) = m + 1 := by simp [dropStep, htop]
      rw [hds] at hgt
      omega

theorem weightVal_dropStep_ne_zero {p : ℕ} [DecidableEq (ZMod p)] (c : ZMod p) (r m : ℕ)
    {ℓ : ℕ} (hle : ℓ ≤ m) (hnz : weightVal c r ℓ ≠ 0) :
    weightVal c r (dropStep c r m) ≠ 0 ∧ ℓ ≤ dropStep c r m := by
  induction m with
  | zero =>
    have h0 : ℓ = 0 := by omega
    subst h0
    exact ⟨hnz, le_rfl⟩
  | succ m ih =>
    by_cases htop : weightVal c r (m + 1) = 0
    · have hds : dropStep c r (m + 1) = dropStep c r m := by simp [dropStep, htop]
      rw [hds]
      have hlt : ℓ ≤ m := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact absurd htop hnz
        · exact Nat.lt_succ_iff.mp hlt
      exact ih hlt
    · have hds : dropStep c r (m + 1) = m + 1 := by simp [dropStep, htop]
      rw [hds]
      exact ⟨htop, hle⟩

theorem dropStep_mono {p : ℕ} [DecidableEq (ZMod p)] (c : ZMod p) (r : ℕ) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) : dropStep c r m₁ ≤ dropStep c r m₂ := by
  induction m₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hstep : dropStep c r k ≤ dropStep c r (k + 1) := by
      by_cases htop : weightVal c r (k + 1) = 0
      · simp [dropStep, htop]
      · simp [dropStep, htop]
        exact (dropStep_le c r k).trans (Nat.le_succ k)
    exact ih.trans hstep

/-- Cumulative height drop across `r` micro-steps `1, 2, ..., r`. -/
def dropRun {p : ℕ} [DecidableEq (ZMod p)] (c : ZMod p) : ℕ → ℕ → ℕ
  | 0, m => m
  | r + 1, m => dropStep c (r + 1) (dropRun c r m)

/-- The macro-step height operator `Φ_Q(c, m) = dropRun c (Q - 1) m`. -/
def macroPhi {p : ℕ} [DecidableEq (ZMod p)] (Q : ℕ) (c : ZMod p) (m : ℕ) : ℕ :=
  dropRun c (Q - 1) m

theorem dropRun_le {p : ℕ} [DecidableEq (ZMod p)] (c : ZMod p) (r m : ℕ) :
    dropRun c r m ≤ m := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (dropStep_le c (r + 1) _).trans ih

theorem dropRun_mono {p : ℕ} [DecidableEq (ZMod p)] (c : ZMod p) (r : ℕ) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) : dropRun c r m₁ ≤ dropRun c r m₂ := by
  induction r with
  | zero => exact h
  | succ r ih => exact dropStep_mono c (r + 1) ih

theorem macroPhi_le {p : ℕ} [DecidableEq (ZMod p)] (Q : ℕ) (c : ZMod p) (m : ℕ) :
    macroPhi Q c m ≤ m :=
  dropRun_le c (Q - 1) m

theorem macroPhi_mono {p : ℕ} [DecidableEq (ZMod p)] (Q : ℕ) (c : ZMod p) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) : macroPhi Q c m₁ ≤ macroPhi Q c m₂ :=
  dropRun_mono c (Q - 1) h

theorem weightVal_zero_ell {p : ℕ} (c : ZMod p) (r : ℕ) :
    weightVal c r 0 = c + 1 := by
  simp [weightVal]

theorem weightVal_neg_one_one {p : ℕ} (r : ℕ) :
    weightVal (-1 : ZMod p) r 1 = 1 := by
  simp [weightVal, Finset.sum_range_succ]

theorem dropRun_pos_of_neg_one {p : ℕ} [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    1 ≤ dropRun (-1 : ZMod p) r m := by
  induction r with
  | zero => exact hm
  | succ r ih =>
    unfold dropRun
    exact (weightVal_dropStep_ne_zero (-1 : ZMod p) (r + 1) (dropRun (-1) r m) ih
      (by rw [weightVal_neg_one_one]; exact one_ne_zero)).2

theorem natDegree_s3Step_iterate_blockPoly {p : ℕ} [Fact (Nat.Prime p)] {Q m : ℕ}
    (hQ : 1 ≤ Q) {c : ZMod p} (hv : m = 0 → c ≠ -1) :
    ∀ {r : ℕ}, r < Q →
      (s3Step^[r] (blockPoly Q m c)).natDegree = Q + dropRun c r m := by
  intro r
  induction r with
  | zero =>
    intro _
    simpa [dropRun] using natDegree_blockPoly hQ hv
  | succ r ih =>
    intro hr1
    have hr : r < Q := Nat.lt_of_succ_lt hr1
    rw [s3Step_iterate_succ_eq_truncLe_prev, ih hr]
    let cur := dropRun c r m
    let nxt := dropStep c (r + 1) cur
    change (truncLe (Q + cur) ((1 + X) ^ (r + 1) * blockPoly Q m c)).natDegree = Q + nxt
    have hcur_le : cur ≤ m := dropRun_le c r m
    have hnxt_le : nxt ≤ cur := dropStep_le c (r + 1) cur
    have hwitness : ∃ ℓ ≤ cur, weightVal c (r + 1) ℓ ≠ 0 := by
      by_cases hc : c = -1
      · subst hc
        have hm1 : 1 ≤ m := by
          by_contra h0
          exact hv (by omega) rfl
        refine ⟨1, dropRun_pos_of_neg_one hm1 r, ?_⟩
        rw [weightVal_neg_one_one]
        exact one_ne_zero
      · refine ⟨0, Nat.zero_le cur, ?_⟩
        rw [weightVal_zero_ell]
        intro hcz
        apply hc
        linear_combination hcz
    obtain ⟨ℓ₀, hℓ₀_le, hℓ₀_nz⟩ := hwitness
    have hnxt_nz : weightVal c (r + 1) nxt ≠ 0 :=
      (weightVal_dropStep_ne_zero c (r + 1) cur hℓ₀_le hℓ₀_nz).1
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_truncLe]
      by_cases hile : i ≤ Q + cur
      · simp only [hile, ↓reduceIte]
        have hQi : Q ≤ i := by omega
        have hsub_le : i - Q ≤ cur := by omega
        have hsub_m : i - Q ≤ m := hsub_le.trans hcur_le
        have hsub_gt : nxt < i - Q := by omega
        have heq : i = Q + (i - Q) := (Nat.add_sub_of_le hQi).symm
        rw [heq, coeff_pow_mul_blockPoly hr1 hsub_m]
        exact weightVal_eq_zero_of_gt_dropStep c (r + 1) cur hsub_gt hsub_le
      · simp [hile]
    · apply le_natDegree_of_ne_zero
      rw [coeff_truncLe]
      have hle : Q + nxt ≤ Q + cur := Nat.add_le_add_left hnxt_le Q
      simp only [hle, ↓reduceIte]
      rw [coeff_pow_mul_blockPoly hr1 (hnxt_le.trans hcur_le)]
      exact hnxt_nz

theorem s3Step_iterate_pow_blockPoly {p : ℕ} [Fact (Nat.Prime p)] (k : ℕ) {m : ℕ}
    (hm : m < p ^ k) {c : ZMod p} (hv : m = 0 → c ≠ -1) :
    s3Step^[p ^ k] (blockPoly (p ^ k) m c) =
      blockPoly (p ^ k) (macroPhi (p ^ k) c m) (c + 1) := by
  let Q := p ^ k
  have hQ_def : p ^ k = Q := rfl
  have hQ : 1 ≤ Q := Nat.one_le_pow k p (Nat.Prime.pos Fact.out)
  have hdeg_prev : (s3Step^[Q - 1] (blockPoly Q m c)).natDegree = Q + macroPhi Q c m :=
    natDegree_s3Step_iterate_blockPoly hQ hv (by omega : Q - 1 < Q)
  have hiter := s3Step_iterate_succ_eq_truncLe_prev (blockPoly Q m c) (Q - 1)
  rw [Nat.sub_add_cancel hQ, hdeg_prev] at hiter
  rw [hQ_def, hiter]
  have hfrob : (1 + X : (ZMod p)[X]) ^ Q = 1 + X ^ Q := by
    simpa [Q] using add_pow_char_pow (1 : (ZMod p)[X]) X p k
  rw [hfrob]
  set m' := macroPhi Q c m
  have hm'_le : m' ≤ m := macroPhi_le Q c m
  have hm'_lt : m' < Q := lt_of_le_of_lt hm'_le hm
  have hexpand : (1 + X ^ Q) * blockPoly Q m c =
      blockPoly Q m (c + 1) + X ^ (2 * Q) * (C c + ∑ j ∈ Finset.range (m + 1), X ^ j) := by
    unfold blockPoly
    rw [C_add, C_1]
    ring
  rw [hexpand]
  ext i
  rw [coeff_truncLe]
  by_cases hi : i ≤ Q + m'
  · simp only [hi, ↓reduceIte, coeff_add, coeff_X_pow_mul']
    have hnot2Q : ¬ 2 * Q ≤ i := by omega
    simp only [hnot2Q, ↓reduceIte, add_zero]
    rw [coeff_blockPoly hQ, coeff_blockPoly hQ]
    by_cases hi0 : i = 0
    · simp [hi0]
    · by_cases hiQ : i = Q
      · simp [hiQ]
      · have hiff : (Q < i ∧ i ≤ Q + m) ↔ (Q < i ∧ i ≤ Q + m') := by omega
        simp [hi0, hiQ, hiff]
  · simp only [hi, ↓reduceIte]
    rw [coeff_blockPoly hQ]
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ Q := by omega
    have h2 : ¬ (Q < i ∧ i ≤ Q + m') := by omega
    simp [h0, h1, h2]

theorem choose_two_scale_zmod {p : ℕ} [Fact (Nat.Prime p)] (k r₁ ℓ₁ : ℕ) {r₀ ℓ₀ : ℕ}
    (hr₀ : r₀ < p ^ k) (hℓ₀ : ℓ₀ < p ^ k) :
    (((r₁ * p ^ k + r₀).choose (ℓ₁ * p ^ k + ℓ₀) : ℕ) : ZMod p) =
      (r₁.choose ℓ₁ : ZMod p) * (r₀.choose ℓ₀ : ZMod p) := by
  let Q := p ^ k
  have hQ_def : p ^ k = Q := rfl
  rw [hQ_def] at hr₀ hℓ₀ ⊢
  rw [← coeff_one_add_X_pow (R := ZMod p), mul_comm r₁ Q, pow_add, pow_mul]
  have hfrob : (1 + X : (ZMod p)[X]) ^ Q = 1 + X ^ Q := by
    simpa [Q] using add_pow_char_pow (1 : (ZMod p)[X]) X p k
  rw [hfrob]
  have hexp1 : (1 + X ^ Q : (ZMod p)[X]) ^ r₁ =
      ∑ a ∈ Finset.range (r₁ + 1), C (r₁.choose a : ZMod p) * X ^ (a * Q) := by
    rw [add_comm (1 : (ZMod p)[X]) (X ^ Q), add_pow]
    apply Finset.sum_congr rfl
    intro a _
    rw [one_pow, mul_one, ← pow_mul, mul_comm Q a, mul_comm]
    simp
  rw [hexp1, Finset.sum_mul, finsetSum_coeff]
  have hsingle : ∀ a ∈ Finset.range (r₁ + 1), a ≠ ℓ₁ →
      (C (r₁.choose a : ZMod p) * X ^ (a * Q) * (1 + X) ^ r₀).coeff (ℓ₁ * Q + ℓ₀) = 0 := by
    intro a _ ha
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases hle : a * Q ≤ ℓ₁ * Q + ℓ₀
    · simp only [hle, ↓reduceIte, coeff_one_add_X_pow]
      have hgt : r₀ < ℓ₁ * Q + ℓ₀ - a * Q := by
        have halt : a + 1 ≤ ℓ₁ := by
          by_contra hnot
          have hge : ℓ₁ ≤ a := by omega
          have : ℓ₁ * Q + Q ≤ a * Q := by
            have : (ℓ₁ + 1) * Q ≤ a * Q := Nat.mul_le_mul_right Q (by omega)
            linarith
          omega
        have : (a + 1) * Q ≤ ℓ₁ * Q := Nat.mul_le_mul_right Q halt
        have : a * Q + Q ≤ ℓ₁ * Q := by linarith
        omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    · simp [hle]
  by_cases hℓ₁ : ℓ₁ ≤ r₁
  · rw [Finset.sum_eq_single ℓ₁]
    · rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      have hle : ℓ₁ * Q ≤ ℓ₁ * Q + ℓ₀ := Nat.le_add_right _ _
      simp [hle, coeff_one_add_X_pow]
    · intro a ha hne
      exact hsingle a ha hne
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ₁)) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro a ha
    have har : a ≤ r₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    exact hsingle a ha (by omega)

theorem sum_choose_range_eq_two_pow_zmod {p : ℕ} {r₀ M : ℕ} (hr : r₀ < M) :
    (∑ b ∈ Finset.range M, (r₀.choose b : ZMod p)) = (2 : ZMod p) ^ r₀ := by
  have hsplit : M = (r₀ + 1) + (M - (r₀ + 1)) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ x ∈ Finset.range (M - (r₀ + 1)), (r₀.choose (r₀ + 1 + x) : ZMod p) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [hzero, add_zero]
  have hnat : (∑ x ∈ Finset.range (r₀ + 1), (r₀.choose x : ZMod p)) =
      ((∑ x ∈ Finset.range (r₀ + 1), r₀.choose x : ℕ) : ZMod p) := by
    push_cast
    rfl
  rw [hnat, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

theorem sum_range_mul_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a Q : ℕ) :
    ∑ i ∈ Finset.range (a * Q), f i =
      ∑ u ∈ Finset.range a, ∑ v ∈ Finset.range Q, f (u * Q + v) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hmul : (a + 1) * Q = a * Q + Q := Nat.succ_mul a Q
    rw [hmul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem weightVal_two_scale {p : ℕ} [Fact (Nat.Prime p)] (k : ℕ) (c : ZMod p) (r₁ ℓ₁ : ℕ)
    {r₀ ℓ₀ : ℕ} (hr₀ : r₀ < p ^ k) (hℓ₀ : ℓ₀ < p ^ k) :
    weightVal c (r₁ * p ^ k + r₀) (ℓ₁ * p ^ k + ℓ₀) =
      (2 : ZMod p) ^ r₀ * (∑ i ∈ Finset.range ℓ₁, (r₁.choose i : ZMod p)) +
        (r₁.choose ℓ₁ : ZMod p) * weightVal c r₀ ℓ₀ := by
  set Q := p ^ k
  unfold weightVal
  rw [choose_two_scale_zmod k r₁ ℓ₁ hr₀ hℓ₀]
  have hsplit : ℓ₁ * Q + ℓ₀ + 1 = ℓ₁ * Q + (ℓ₀ + 1) := by omega
  rw [hsplit, Finset.sum_range_add, sum_range_mul_add _ ℓ₁ Q]
  have hblock1 : (∑ u ∈ Finset.range ℓ₁, ∑ v ∈ Finset.range Q,
      (((r₁ * Q + r₀).choose (u * Q + v) : ℕ) : ZMod p)) =
        (2 : ZMod p) ^ r₀ * ∑ u ∈ Finset.range ℓ₁, (r₁.choose u : ZMod p) := by
    calc
      (∑ u ∈ Finset.range ℓ₁, ∑ v ∈ Finset.range Q,
          (((r₁ * Q + r₀).choose (u * Q + v) : ℕ) : ZMod p))
          = ∑ u ∈ Finset.range ℓ₁,
              (r₁.choose u : ZMod p) * ∑ v ∈ Finset.range Q, (r₀.choose v : ZMod p) := by
            apply Finset.sum_congr rfl
            intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v hv
            exact choose_two_scale_zmod k r₁ u hr₀ (Finset.mem_range.mp hv)
      _ = ∑ u ∈ Finset.range ℓ₁, (r₁.choose u : ZMod p) * (2 : ZMod p) ^ r₀ := by
            apply Finset.sum_congr rfl
            intro u _
            rw [sum_choose_range_eq_two_pow_zmod hr₀]
      _ = (2 : ZMod p) ^ r₀ * ∑ u ∈ Finset.range ℓ₁, (r₁.choose u : ZMod p) := by
            rw [← Finset.sum_mul, mul_comm]
  have hblock2 : (∑ v ∈ Finset.range (ℓ₀ + 1),
      (((r₁ * Q + r₀).choose (ℓ₁ * Q + v) : ℕ) : ZMod p)) =
        (r₁.choose ℓ₁ : ZMod p) * ∑ v ∈ Finset.range (ℓ₀ + 1), (r₀.choose v : ZMod p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    have hvlt : v < Q := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)) hℓ₀
    exact choose_two_scale_zmod k r₁ ℓ₁ hr₀ hvlt
  rw [hblock1, hblock2]
  ring

theorem choose_pow_sub_one_zmod {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) (k : ℕ) {i : ℕ}
    (hi : i < p ^ k) :
    (((p ^ k - 1).choose i : ℕ) : ZMod p) = (-1 : ZMod p) ^ i := by
  let Q := p ^ k
  have hQ_def : p ^ k = Q := rfl
  rw [hQ_def] at hi ⊢
  have hQ : 1 ≤ Q := Nat.one_le_pow k p (Nat.Prime.pos Fact.out)
  have hp_odd : Odd p := Nat.Prime.odd_of_ne_two Fact.out hp
  have hQ_odd : Odd Q := Odd.pow hp_odd
  have hnegQ : (-1 : ZMod p) ^ Q = -1 := hQ_odd.neg_one_pow
  let S : (ZMod p)[X] := ∑ j ∈ Finset.range Q, monomial j ((-1 : ZMod p) ^ j)
  have hgeom : (1 + X) * S = 1 + X ^ Q := by
    have htel : ∀ n : ℕ, (1 + X : (ZMod p)[X]) *
        (∑ j ∈ Finset.range n, monomial j ((-1 : ZMod p) ^ j)) =
          1 - C ((-1 : ZMod p) ^ n) * X ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, ← C_mul_X_pow_eq_monomial,
          pow_succ, C_mul, C_neg, C_1]
        ring
    have hQ_eq := htel Q
    rw [hnegQ, C_neg, C_1] at hQ_eq
    linear_combination hQ_eq
  have hfrob : (1 + X : (ZMod p)[X]) ^ Q = 1 + X ^ Q := by
    simpa [Q] using add_pow_char_pow (1 : (ZMod p)[X]) X p k
  have hpow_split : (1 + X : (ZMod p)[X]) * (1 + X) ^ (Q - 1) = (1 + X) ^ Q := by
    rw [← pow_succ', Nat.sub_add_cancel hQ]
  have h1X_ne : (1 + X : (ZMod p)[X]) ≠ 0 := by
    have hdeg : (1 + X : (ZMod p)[X]).natDegree = 1 := by
      rw [add_comm]
      simp
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have heqS : (1 + X : (ZMod p)[X]) ^ (Q - 1) = S := by
    apply mul_left_cancel₀ h1X_ne
    rw [hpow_split, hfrob, hgeom]
  rw [← coeff_one_add_X_pow (R := ZMod p), heqS]
  dsimp [S]
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    simp [coeff_monomial, hbi]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hi) hnot

theorem alt_sum_neg_one_pow {R : Type*} [CommRing R] (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (-1 : R) ^ i) = if Even m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hm : Even m
    · have hnot : ¬ Even (m + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hm
      have hodd : Odd (m + 1) := Nat.not_even_iff_odd.mp hnot
      simp only [hm, hnot, ↓reduceIte, hodd.neg_one_pow]
      ring
    · have hev : Even (m + 1) := Nat.even_add_one.mpr hm
      simp only [hm, hev, ↓reduceIte, hev.neg_one_pow]
      ring

theorem weightVal_pow_sub_one_zero_or_neg_one {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) (k : ℕ)
    {m : ℕ} (hmQ : m < p ^ k) :
    weightVal (if Even m then (-1 : ZMod p) else 0) (p ^ k - 1) m = 0 := by
  unfold weightVal
  rw [choose_pow_sub_one_zmod hp k hmQ]
  have hsum : (∑ i ∈ Finset.range (m + 1), (((p ^ k - 1).choose i : ℕ) : ZMod p)) =
      ∑ i ∈ Finset.range (m + 1), (-1 : ZMod p) ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact choose_pow_sub_one_zmod hp k (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hmQ)
  rw [hsum, alt_sum_neg_one_pow]
  by_cases hev : Even m
  · simp [hev, hev.neg_one_pow]
  · simp [hev]

/-- Iterate the macro-step `(m, c) ↦ (macroPhi Q c m, c + 1)`. -/
def macroOrbit {p : ℕ} [DecidableEq (ZMod p)] (Q : ℕ) : ℕ → ℕ × ZMod p → ℕ × ZMod p
  | 0, sc => sc
  | t + 1, sc =>
    let cur := macroOrbit Q t sc
    (macroPhi Q cur.2 cur.1, cur.2 + 1)

theorem macroOrbit_add {p : ℕ} [DecidableEq (ZMod p)] (Q a b : ℕ) (sc : ℕ × ZMod p) :
    macroOrbit Q (a + b) sc = macroOrbit Q a (macroOrbit Q b sc) := by
  induction a with
  | zero => simp [macroOrbit]
  | succ a ih => simp [Nat.succ_add, macroOrbit, ih]

theorem macroOrbit_snd {p : ℕ} [DecidableEq (ZMod p)] (Q t : ℕ) (m : ℕ) (c : ZMod p) :
    (macroOrbit Q t (m, c)).2 = c + (t : ZMod p) := by
  induction t with
  | zero => simp [macroOrbit]
  | succ t ih =>
    simp only [macroOrbit, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem macroOrbit_fst_mono {p : ℕ} [DecidableEq (ZMod p)] (Q : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (sc : ℕ × ZMod p) :
    (macroOrbit Q t₂ sc).1 ≤ (macroOrbit Q t₁ sc).1 := by
  induction t₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    exact (macroPhi_le Q _ _).trans ih

theorem macroPhi_lt_of_weightVal_zero {p : ℕ} [DecidableEq (ZMod p)] {Q m r : ℕ}
    (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hrQ : r < Q) {c : ZMod p} (hw : weightVal c r m = 0) :
    macroPhi Q c m < m := by
  have hr_le : r ≤ Q - 1 := by omega
  have h1 : macroPhi Q c m ≤ dropRun c r m := by
    have hsplit : Q - 1 = (Q - 1 - r) + r := (Nat.sub_add_cancel hr_le).symm
    unfold macroPhi
    rw [hsplit]
    clear hsplit hr_le hrQ
    induction (Q - 1 - r) with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_add]
      exact (dropStep_le c _ _).trans ih
  have h2 : dropRun c r m < m := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    unfold dropRun
    have hle_prev : dropRun c r' m ≤ m := dropRun_le c r' m
    rcases lt_or_eq_of_le hle_prev with hlt | heq
    · exact (dropStep_le c (r' + 1) _).trans_lt hlt
    · rw [heq]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      unfold dropStep
      simp only [hw, ne_eq, not_true_eq_false, ↓reduceIte]
      exact Nat.lt_succ_of_le (dropStep_le c (r' + 1) m')
  exact h1.trans_lt h2

theorem exists_macroOrbit_eq_zero_neg_one {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) (k : ℕ) :
    ∀ m < p ^ k, ∀ c : ZMod p, (m = 0 → c ≠ -1) →
      ∃ q ≥ 1, macroOrbit (p ^ k) q (m, c) = (0, -1) ∧
        ∀ t < q, macroOrbit (p ^ k) t (m, c) ≠ (0, -1) := by
  let Q := p ^ k
  suffices hreach : ∀ m < Q, ∀ c : ZMod p, ∃ q, macroOrbit Q q (m, c) = (0, -1) by
    intro m hm c hv
    classical
    have hex := hreach m hm c
    let q := Nat.find hex
    have hq_spec : macroOrbit Q q (m, c) = (0, -1) := Nat.find_spec hex
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, macroOrbit] at hq_spec
      injection hq_spec with hm0 hc0
      exact hv hm0 hc0
    exact ⟨q, hq_pos, hq_spec, fun t ht => Nat.find_min hex ht⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm c
    by_cases hm0 : m = 0
    · subst hm0
      let q := (-1 - c).val
      refine ⟨q, ?_⟩
      have hm_zero : (macroOrbit Q q (0, c)).1 = 0 :=
        Nat.eq_zero_of_le_zero (macroOrbit_fst_mono Q (Nat.zero_le q) (0, c))
      have hc_eq : (macroOrbit Q q (0, c)).2 = -1 := by
        rw [macroOrbit_snd, ZMod.natCast_zmod_val]
        ring
      exact Prod.ext hm_zero hc_eq
    · have hm1 : 1 ≤ m := by omega
      let target_c : ZMod p := if Even m then -1 else 0
      let δ := (target_c - c).val
      have hle_δ : (macroOrbit Q δ (m, c)).1 ≤ m :=
        macroOrbit_fst_mono Q (Nat.zero_le δ) (m, c)
      rcases lt_or_eq_of_le hle_δ with hlt | heq
      · obtain ⟨q', hq'⟩ := ih _ hlt (lt_trans hlt hm) (macroOrbit Q δ (m, c)).2
        refine ⟨q' + δ, ?_⟩
        rw [macroOrbit_add]
        simpa using hq'
      · have hc_δ : (macroOrbit Q δ (m, c)).2 = target_c := by
          rw [macroOrbit_snd, ZMod.natCast_zmod_val]
          ring
        have hw0 : weightVal target_c (Q - 1) m = 0 :=
          weightVal_pow_sub_one_zero_or_neg_one hp k hm
        have hdrop : (macroOrbit Q (δ + 1) (m, c)).1 < m := by
          simp only [macroOrbit, heq, hc_δ]
          exact macroPhi_lt_of_weightVal_zero hm1 (by omega : 1 ≤ Q - 1) (by omega : Q - 1 < Q) hw0
        obtain ⟨q', hq'⟩ := ih _ hdrop (lt_trans hdrop hm) (macroOrbit Q (δ + 1) (m, c)).2
        refine ⟨q' + (δ + 1), ?_⟩
        rw [macroOrbit_add]
        simpa using hq'

theorem s3Step_iterate_mul_pow_eq_macroOrbit {p : ℕ} [Fact (Nat.Prime p)] (k : ℕ) {m : ℕ}
    (hm : m < p ^ k) {c : ZMod p} {q : ℕ}
    (hvalid : ∀ t < q, macroOrbit (p ^ k) t (m, c) ≠ (0, -1)) :
    s3Step^[q * p ^ k] (blockPoly (p ^ k) m c) =
      blockPoly (p ^ k) (macroOrbit (p ^ k) q (m, c)).1 (macroOrbit (p ^ k) q (m, c)).2 := by
  induction q with
  | zero => simp [macroOrbit]
  | succ q ih =>
    have hprev_valid : ∀ t < q, macroOrbit (p ^ k) t (m, c) ≠ (0, -1) :=
      fun t ht => hvalid t (Nat.lt_succ_of_lt ht)
    have hcur_ne : macroOrbit (p ^ k) q (m, c) ≠ (0, -1) := hvalid q (Nat.lt_succ_self q)
    have hcur_lt : (macroOrbit (p ^ k) q (m, c)).1 < p ^ k :=
      lt_of_le_of_lt (macroOrbit_fst_mono (p ^ k) (Nat.zero_le q) (m, c)) hm
    have hcur_hv : (macroOrbit (p ^ k) q (m, c)).1 = 0 →
        (macroOrbit (p ^ k) q (m, c)).2 ≠ -1 := by
      intro h1 h2
      exact hcur_ne (Prod.ext h1 h2)
    have hmul : (q + 1) * p ^ k = p ^ k + q * p ^ k := by ring
    rw [hmul, Function.iterate_add_apply, ih hprev_valid,
      s3Step_iterate_pow_blockPoly k hcur_lt hcur_hv]
    rfl

/-- Master Macro-Termination Theorem: if `macroOrbit (p^k) q (p^k - 1, 0) = (0, -1)` minimally,
then `S₃^(q * p^k)` sends `blockPoly (p^k) (p^k - 1) 0` to `1` with positive degree one step prior. -/
theorem s3Step_termination_of_macroOrbit {p : ℕ} [Fact (Nat.Prime p)] (k : ℕ) {q : ℕ}
    (hq_pos : 1 ≤ q) (hq_end : macroOrbit (p ^ k) q (p ^ k - 1, (0 : ZMod p)) = (0, -1))
    (hq_min : ∀ t < q, macroOrbit (p ^ k) t (p ^ k - 1, (0 : ZMod p)) ≠ (0, -1)) :
    s3Step^[q * p ^ k] (blockPoly (p ^ k) (p ^ k - 1) (0 : ZMod p)) = 1 ∧
      1 ≤ (s3Step^[q * p ^ k - 1] (blockPoly (p ^ k) (p ^ k - 1) (0 : ZMod p))).natDegree := by
  let Q := p ^ k
  have hQ : 1 ≤ Q := Nat.one_le_pow k p (Nat.Prime.pos Fact.out)
  have hm_lt : Q - 1 < Q := by omega
  have hend : s3Step^[q * Q] (blockPoly Q (Q - 1) (0 : ZMod p)) = 1 := by
    rw [s3Step_iterate_mul_pow_eq_macroOrbit k hm_lt hq_min, hq_end, blockPoly_zero_neg_one]
  refine ⟨hend, ?_⟩
  have hprev_valid : ∀ t < q - 1, macroOrbit Q t (Q - 1, (0 : ZMod p)) ≠ (0, -1) :=
    fun t ht => hq_min t (by omega)
  have hprev_eq := s3Step_iterate_mul_pow_eq_macroOrbit k hm_lt hprev_valid
  let cur := macroOrbit Q (q - 1) (Q - 1, (0 : ZMod p))
  have hcur_ne : cur ≠ (0, -1) := hq_min (q - 1) (by omega)
  have hcur_hv : cur.1 = 0 → cur.2 ≠ -1 := fun h1 h2 => hcur_ne (Prod.ext h1 h2)
  have hsplit : q * Q - 1 = (Q - 1) + (q - 1) * Q := by
    have hmul : q * Q = Q + (q - 1) * Q := by
      conv_lhs => rw [← Nat.sub_add_cancel hq_pos]
      ring
    omega
  rw [hsplit, Function.iterate_add_apply, hprev_eq,
    natDegree_s3Step_iterate_blockPoly hQ hcur_hv (by omega : Q - 1 < Q)]
  omega

end TruthMines.Results.PolynomialCollatz
