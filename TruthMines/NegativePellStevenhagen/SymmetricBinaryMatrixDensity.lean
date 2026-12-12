import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import TruthMines.NegativePellStevenhagen.RedeiMatrixAndFourRankObstruction

/-!
# Symmetric Binary Matrix Density, Euler's Odd-Distinct Identity, and Stevenhagen's Constant

This module formalizes the exact finite-field and analytic-product structures governing
the `4`-rank distribution and Stevenhagen's negative Pell density constant:
- `symInvertibleRatio n`: the MacWilliams / Carlitz–Hodges full-rank ratio
  `∏_{j=0}^{⌊(n-1)/2⌋} (1 - 2^{-(2j+1)})` for symmetric `n × n` matrices over `𝔽₂`,
  together with exact small-dimension invertible matrix counts (`1/2`, `4/8`, `28/64`).
- `euler_odd_distinct_finite_identity`: exact finite algebraic identity linking
  `∏_{j=1}^{2M} (1 + q^j)⁻¹` to `∏_{m=0}^{M-1} (1 - q^{2m+1}) / ∏_{k=M+1}^{2M} (1 - q^{2k})`.
- Weierstrass product tail bound and uniform rational sandwich for `α_FK` and Stevenhagen's
  constant `α_Stev = 1 - α_FK ∈ (58057/100000, 58058/100000)`.
- Strict comparison hierarchy separating `α_FK` (`r_4 = 0`), Fouvry–Klüners (`5/4 · α_FK > 0.524`),
  Chan–Koymans–Milovic–Pagano (`> 0.538`), and Stevenhagen / Koymans–Pagano (`> 0.58057`).
-/

namespace TruthMines.NegativePellStevenhagen

open BigOperators

/-- Full-rank ratio `∏_{j=0}^{⌊(n-1)/2⌋} (1 - 2^{-(2j+1)})` for symmetric `n × n` matrices over `𝔽₂`. -/
def symInvertibleRatio (n : ℕ) : ℚ :=
  ∏ j ∈ Finset.range ((n + 1) / 2), (1 - (1 / 2 : ℚ) ^ (2 * j + 1))

theorem symInvertibleRatio_zero : symInvertibleRatio 0 = 1 := by
  simp [symInvertibleRatio]

theorem symInvertibleRatio_odd (k : ℕ) :
    symInvertibleRatio (2 * k + 1) =
      symInvertibleRatio (2 * k) * (1 - (1 / 2 : ℚ) ^ (2 * k + 1)) := by
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [symInvertibleRatio, h1, h2, Finset.prod_range_succ]

theorem symInvertibleRatio_even_succ (k : ℕ) :
    symInvertibleRatio (2 * k + 2) = symInvertibleRatio (2 * k + 1) := by
  have h1 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [symInvertibleRatio, h1, h2]

/-- Symmetric `2 × 2` matrix over `𝔽₂` parameterized by `(a, b, c) : (ZMod 2)^3`. -/
def symTwoMat (a b c : ZMod 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![a, b; b, c]

/-- Symmetric `3 × 3` matrix over `𝔽₂` parameterized by `6` bits. -/
def symThreeMat (a b c d e f : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![a, b, c; b, d, e; c, e, f]

/-- Exact count of invertible symmetric `2 × 2` matrices over `𝔽₂`: `4` out of `8`. -/
theorem symTwo_invertible_count :
    (Finset.univ.filter (fun t : ZMod 2 × ZMod 2 × ZMod 2 =>
      (symTwoMat t.1 t.2.1 t.2.2).det ≠ 0)).card = 4 := by
  decide

/-- Exact count of invertible symmetric `3 × 3` matrices over `𝔽₂`: `28` out of `64`. -/
theorem symThree_invertible_count :
    (Finset.univ.filter (fun t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 =>
      (symThreeMat t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).det ≠ 0)).card = 28 := by
  decide

theorem symTwo_ratio_matches :
    (4 : ℚ) / 8 = symInvertibleRatio 2 := by
  norm_num [symInvertibleRatio]

theorem symThree_ratio_matches :
    (28 : ℚ) / 64 = symInvertibleRatio 3 := by
  norm_num [symInvertibleRatio, Finset.prod_range_succ]

/-- Partial product `∏_{m=0}^{M-1} (1 - q^{2m+1})`. -/
def oddMinusPartial (M : ℕ) (q : ℚ) : ℚ :=
  ∏ m ∈ Finset.range M, (1 - q ^ (2 * m + 1))

/-- Partial inverse product `(∏_{j=1}^{N} (1 + q^j))⁻¹`. -/
def onePlusInvPartial (N : ℕ) (q : ℚ) : ℚ :=
  (∏ j ∈ Finset.range N, (1 + q ^ (j + 1)))⁻¹

/-- Tail product `∏_{k=0}^{M-1} (1 - q^{2(M+k+1)})`. -/
def evenTailPartial (M : ℕ) (q : ℚ) : ℚ :=
  ∏ k ∈ Finset.range M, (1 - q ^ (2 * (M + k + 1)))

private lemma evenTailPartial_succ (M : ℕ) (q : ℚ) :
    evenTailPartial (M + 1) q * (1 - q ^ (2 * M + 2)) =
      evenTailPartial M q * ((1 - q ^ (4 * M + 2)) * (1 - q ^ (4 * M + 4))) := by
  unfold evenTailPartial
  rw [Finset.prod_range_succ]
  have h1 : (∏ x ∈ Finset.range M, (1 - q ^ (2 * (M + 1 + x + 1)))) * (1 - q ^ (2 * M + 2)) =
      ∏ k ∈ Finset.range (M + 1), (1 - q ^ (2 * (M + k + 1))) := by
    rw [Finset.prod_range_succ']
    have h0 : 2 * (M + 0 + 1) = 2 * M + 2 := by ring
    rw [h0]
    have hshift : ∏ x ∈ Finset.range M, (1 - q ^ (2 * (M + 1 + x + 1))) =
        ∏ x ∈ Finset.range M, (1 - q ^ (2 * (M + (x + 1) + 1))) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      ring_nf
    rw [hshift]
  have h2 : ∏ k ∈ Finset.range (M + 1), (1 - q ^ (2 * (M + k + 1))) =
      (∏ k ∈ Finset.range M, (1 - q ^ (2 * (M + k + 1)))) * (1 - q ^ (4 * M + 2)) := by
    rw [Finset.prod_range_succ, show 2 * (M + M + 1) = 4 * M + 2 by ring]
  have h3 : 2 * (M + 1 + M + 1) = 4 * M + 4 := by ring
  rw [h3]
  calc
    (∏ x ∈ Finset.range M, (1 - q ^ (2 * (M + 1 + x + 1)))) * (1 - q ^ (4 * M + 4)) *
        (1 - q ^ (2 * M + 2))
      = ((∏ x ∈ Finset.range M, (1 - q ^ (2 * (M + 1 + x + 1)))) * (1 - q ^ (2 * M + 2))) *
          (1 - q ^ (4 * M + 4)) := by ring
    _ = (∏ k ∈ Finset.range M, (1 - q ^ (2 * (M + k + 1)))) *
          ((1 - q ^ (4 * M + 2)) * (1 - q ^ (4 * M + 4))) := by
      rw [h1, h2]
      ring

private lemma onePlusInvPartial_ne_zero (N : ℕ) {q : ℚ} (hq0 : 0 ≤ q) (_hq1 : q < 1) :
    ∏ j ∈ Finset.range N, (1 + q ^ (j + 1)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  have hpow : 0 ≤ q ^ (j + 1) := pow_nonneg hq0 _
  linarith

private lemma evenTailPartial_ne_zero (M : ℕ) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    evenTailPartial M q ≠ 0 := by
  unfold evenTailPartial
  refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
  have hpow : q ^ (2 * (M + k + 1)) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  linarith

/-- Exact finite Euler odd-distinct partition identity for all `M : ℕ`:
`∏_{j=1}^{2M} (1 + q^j)⁻¹ = ∏_{m=0}^{M-1} (1 - q^{2m+1}) / ∏_{k=M+1}^{2M} (1 - q^{2k})`. -/
theorem euler_odd_distinct_finite_identity (M : ℕ) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    onePlusInvPartial (2 * M) q = oddMinusPartial M q / evenTailPartial M q := by
  induction M with
  | zero =>
    simp [onePlusInvPartial, oddMinusPartial, evenTailPartial]
  | succ M ih =>
    have hne_tail : evenTailPartial M q ≠ 0 := evenTailPartial_ne_zero M hq0 hq1
    have hne_tail_succ : evenTailPartial (M + 1) q ≠ 0 := evenTailPartial_ne_zero (M + 1) hq0 hq1
    have h2M2 : (1 - q ^ (2 * M + 2)) ≠ 0 := by
      have : q ^ (2 * M + 2) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
      linarith
    have h1p1 : (1 + q ^ (2 * M + 1)) ≠ 0 := by
      have : 0 ≤ q ^ (2 * M + 1) := pow_nonneg hq0 _
      linarith
    have h1p2 : (1 + q ^ (2 * M + 2)) ≠ 0 := by
      have : 0 ≤ q ^ (2 * M + 2) := pow_nonneg hq0 _
      linarith
    have hstep : onePlusInvPartial (2 * (M + 1)) q =
        onePlusInvPartial (2 * M) q * ((1 + q ^ (2 * M + 1)) * (1 + q ^ (2 * M + 2)))⁻¹ := by
      unfold onePlusInvPartial
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ]
      have ha : 2 * M + 1 = 2 * M + 1 := rfl
      have hb : 2 * M + 1 + 1 = 2 * M + 2 := by ring
      rw [hb]
      field_simp
    rw [hstep, ih]
    unfold oddMinusPartial
    rw [Finset.prod_range_succ]
    have htail := evenTailPartial_succ M q
    have hid1 : (1 - q ^ (4 * M + 2)) = (1 - q ^ (2 * M + 1)) * (1 + q ^ (2 * M + 1)) := by
      have : q ^ (4 * M + 2) = (q ^ (2 * M + 1)) ^ 2 := by ring
      rw [this]; ring
    have hid2 : (1 - q ^ (4 * M + 4)) = (1 - q ^ (2 * M + 2)) * (1 + q ^ (2 * M + 2)) := by
      have : q ^ (4 * M + 4) = (q ^ (2 * M + 2)) ^ 2 := by ring
      rw [this]; ring
    rw [hid1, hid2] at htail
    have h1m1 : (1 - q ^ (2 * M + 1)) ≠ 0 := by
      have : q ^ (2 * M + 1) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
      linarith
    have htail' : evenTailPartial (M + 1) q =
        evenTailPartial M q *
          ((1 - q ^ (2 * M + 1)) * (1 + q ^ (2 * M + 1)) * (1 + q ^ (2 * M + 2))) := by
      apply mul_right_cancel₀ h2M2
      linarith [htail]
    rw [htail']
    field_simp

/-- Finite Weierstrass product lower bound: `1 - ∑_{i<n} a_i ≤ ∏_{i<n} (1 - a_i)`. -/
theorem weierstrass_prod_ge_one_sub_sum (n : ℕ) (a : ℕ → ℚ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have han : 0 ≤ a n ∧ a n ≤ 1 := ha n
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.range n, (1 - a i) := by
      refine Finset.prod_nonneg fun i _ => ?_
      linarith [(ha i).2]
    have hstep : (1 - ∑ i ∈ Finset.range n, a i) * (1 - a n) ≤
        (∏ i ∈ Finset.range n, (1 - a i)) * (1 - a n) := by
      exact mul_le_mul_of_nonneg_right ih (by linarith [han.2])
    have hmul : 1 - (∑ i ∈ Finset.range n, a i + a n) ≤
        (1 - ∑ i ∈ Finset.range n, a i) * (1 - a n) := by
      have hprod_sum : 0 ≤ (∑ i ∈ Finset.range n, a i) * a n := by
        refine mul_nonneg (Finset.sum_nonneg fun i _ => (ha i).1) han.1
      linarith
    exact le_trans hmul hstep

private lemma geom_odd_sum_le (n k : ℕ) :
    ∑ i ∈ Finset.range k, (1 / 2 : ℚ) ^ (2 * (n + i) + 1) ≤
      (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (2 * n + 1) := by
  have hsum : ∑ i ∈ Finset.range k, (1 / 4 : ℚ) ^ i ≤ (4 / 3 : ℚ) := by
    have hg : (3 / 4 : ℚ) * ∑ i ∈ Finset.range k, (1 / 4 : ℚ) ^ i = 1 - (1 / 4 : ℚ) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    have hpow : 0 ≤ (1 / 4 : ℚ) ^ k := pow_nonneg (by norm_num) k
    linarith
  have hfact : ∑ i ∈ Finset.range k, (1 / 2 : ℚ) ^ (2 * (n + i) + 1) =
      (1 / 2 : ℚ) ^ (2 * n + 1) * ∑ i ∈ Finset.range k, (1 / 4 : ℚ) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 2 * (n + i) + 1 = (2 * n + 1) + 2 * i by ring, pow_add, pow_mul]
    norm_num
  rw [hfact]
  have hpow2 : 0 ≤ (1 / 2 : ℚ) ^ (2 * n + 1) := pow_nonneg (by norm_num) _
  nlinarith

private lemma oddTail_le_one (n k : ℕ) :
    ∏ i ∈ Finset.range k, (1 - (1 / 2 : ℚ) ^ (2 * (n + i) + 1)) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have h0 : 0 ≤ ∏ i ∈ Finset.range k, (1 - (1 / 2 : ℚ) ^ (2 * (n + i) + 1)) := by
      refine Finset.prod_nonneg fun i _ => ?_
      have : (1 / 2 : ℚ) ^ (2 * (n + i) + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h1 : (1 - (1 / 2 : ℚ) ^ (2 * (n + k) + 1)) ≤ 1 := by
      have : 0 ≤ (1 / 2 : ℚ) ^ (2 * (n + k) + 1) := pow_nonneg (by norm_num) _
      linarith
    exact le_trans (mul_le_of_le_one_right h0 h1) ih

/-- Uniform tail sandwich for `oddMinusPartial (n + k) (1 / 2)` for all `n, k : ℕ`. -/
theorem oddMinusPartial_sandwich (n k : ℕ) :
    oddMinusPartial n (1 / 2) * (1 - (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (2 * n + 1)) ≤
      oddMinusPartial (n + k) (1 / 2) ∧
    oddMinusPartial (n + k) (1 / 2) ≤ oddMinusPartial n (1 / 2) := by
  have hsplit : oddMinusPartial (n + k) (1 / 2) =
      oddMinusPartial n (1 / 2) * ∏ i ∈ Finset.range k, (1 - (1 / 2 : ℚ) ^ (2 * (n + i) + 1)) := by
    unfold oddMinusPartial
    rw [Finset.prod_range_add]
  have htail_ge : 1 - (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (2 * n + 1) ≤
      ∏ i ∈ Finset.range k, (1 - (1 / 2 : ℚ) ^ (2 * (n + i) + 1)) := by
    have hw := weierstrass_prod_ge_one_sub_sum k
      (fun i => (1 / 2 : ℚ) ^ (2 * (n + i) + 1))
      (fun i => ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩)
    have hgs := geom_odd_sum_le n k
    linarith
  have htail_le : ∏ i ∈ Finset.range k, (1 - (1 / 2 : ℚ) ^ (2 * (n + i) + 1)) ≤ 1 :=
    oddTail_le_one n k
  have hbase_nn : 0 ≤ oddMinusPartial n (1 / 2) := by
    unfold oddMinusPartial
    refine Finset.prod_nonneg fun i _ => ?_
    have : (1 / 2 : ℚ) ^ (2 * i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  rw [hsplit]
  exact ⟨mul_le_mul_of_nonneg_left htail_ge hbase_nn,
    mul_le_of_le_one_right hbase_nn htail_le⟩

/-- Rational partial Stevenhagen constant `1 - ∏_{m=0}^{n-1} (1 - 2^{-(2m+1)})`. -/
def stevenhagenPartial (n : ℕ) : ℚ :=
  1 - oddMinusPartial n (1 / 2)

/-- Exact uniform bounds on `α_FK` and `α_Stev` from `n = 9` onward:
`58057 / 100000 < stevenhagenPartial (9 + k) < 58058 / 100000` for all `k : ℕ`. -/
theorem stevenhagenPartial_bounds (k : ℕ) :
    (58057 / 100000 : ℚ) < stevenhagenPartial (9 + k) ∧
      stevenhagenPartial (9 + k) < (58058 / 100000 : ℚ) := by
  have hs := oddMinusPartial_sandwich 9 k
  have hval : oddMinusPartial 9 (1 / 2) =
      (1 - (1 / 2 : ℚ) ^ 1) * (1 - (1 / 2 : ℚ) ^ 3) * (1 - (1 / 2 : ℚ) ^ 5) *
      (1 - (1 / 2 : ℚ) ^ 7) * (1 - (1 / 2 : ℚ) ^ 9) * (1 - (1 / 2 : ℚ) ^ 11) *
      (1 - (1 / 2 : ℚ) ^ 13) * (1 - (1 / 2 : ℚ) ^ 15) * (1 - (1 / 2 : ℚ) ^ 17) := by
    simp only [oddMinusPartial, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hlo : (41942 / 100000 : ℚ) <
      oddMinusPartial 9 (1 / 2) * (1 - (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (2 * 9 + 1)) := by
    rw [hval]
    norm_num
  have hhi : oddMinusPartial 9 (1 / 2) < (41943 / 100000 : ℚ) := by
    rw [hval]
    norm_num
  unfold stevenhagenPartial
  constructor <;> linarith [hs.1, hs.2, hlo, hhi]

/-- Quantitative hierarchy separating `α_FK` (`r_4 = 0`), Fouvry–Klüners (`5/4 · α_FK`),
Chan–Koymans–Milovic–Pagano (`α_FK · ∑ 2^{-n(n+3)/2}`), and Stevenhagen (`1 - α_FK`). -/
theorem density_threshold_hierarchy (k : ℕ) :
    oddMinusPartial (9 + k) (1 / 2) < (1 / 2 : ℚ) ∧
    (524 / 1000 : ℚ) < (5 / 4 : ℚ) * oddMinusPartial (9 + k) (1 / 2) ∧
    (5 / 4 : ℚ) * oddMinusPartial (9 + k) (1 / 2) < (538 / 1000 : ℚ) ∧
    (538 / 1000 : ℚ) < oddMinusPartial (9 + k) (1 / 2) *
      (1 + (1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) ^ 5 + (1 / 2 : ℚ) ^ 9) ∧
    oddMinusPartial (9 + k) (1 / 2) *
      (1 + (1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) ^ 5 + (1 / 2 : ℚ) ^ 9) < stevenhagenPartial (9 + k) := by
  have hst := stevenhagenPartial_bounds k
  have hfk_lo : (41942 / 100000 : ℚ) < oddMinusPartial (9 + k) (1 / 2) := by
    have := hst.2; unfold stevenhagenPartial at this; linarith
  have hfk_hi : oddMinusPartial (9 + k) (1 / 2) < (41943 / 100000 : ℚ) := by
    have := hst.1; unfold stevenhagenPartial at this; linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end TruthMines.NegativePellStevenhagen
