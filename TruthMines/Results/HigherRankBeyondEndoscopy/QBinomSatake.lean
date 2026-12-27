-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TruthMines.Results.HigherRankBeyondEndoscopy.Statement.OrbitalZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gaussian `q`-Binomial Identities and Scaled-`ρ` Satake Trace Matching

Proves:
1. Pascal's `q`-binomial recurrence `qBinom_succ_succ` and boundary values `qBinom_zero_left`,
   `qBinom_zero_right`.
2. Rational Gaussian `q`-binomial product formula `qBinom_eq_prod` and specialization to
   `x = q^{-z}` for `q > 1` and `Re(z) > 0`.
3. Strict positivity / nonvanishing `qBinom_ofReal_ne_zero` for `x > 0`.
4. Cauchy's `q`-binomial power-series identity `eulerProd_mul_completeHomogeneousSeries` and the
   rank-`3` rational specialization `low_rank_n3_rational_formula` matching Deng–Espinosa
   (`arXiv:2608.22431v1`, Theorem 1.2, Eq. (1.2)).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.HigherRankBeyondEndoscopy

open NumberField Polynomial
open scoped BigOperators Classical
open TruthMines.Core.NumberTheory.Arith

/-! ### 1. Simplex Finset Bijections & Pascal's `q`-Binomial Recurrence -/

/-- The finite index set of `(m + 1)`-tuples of natural numbers summing to `e`. -/
def simplexFinset (e m : ℕ) : Finset (Fin (m + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (e + 1)).filter
    fun d => (∑ i : Fin (m + 1), d i) = e

lemma qBinom_eq_sum_simplex (e m : ℕ) (x : ℂ) :
    qBinom e m x = ∑ d ∈ simplexFinset e m, x ^ (∑ i : Fin (m + 1), (i : ℕ) * d i) :=
  rfl

lemma mem_simplexFinset_iff {e m : ℕ} {d : Fin (m + 1) → ℕ} :
    d ∈ simplexFinset e m ↔ (∑ i : Fin (m + 1), d i) = e := by
  simp only [simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hle : d i ≤ ∑ j : Fin (m + 1), d j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

@[simp]
theorem qBinom_zero_left (m : ℕ) (x : ℂ) : qBinom 0 m x = 1 := by
  rw [qBinom_eq_sum_simplex]
  have hset : simplexFinset 0 m = {fun _ => 0} := by
    ext d
    rw [mem_simplexFinset_iff, Finset.mem_singleton, Finset.sum_eq_zero_iff]
    constructor
    · intro h
      funext i
      exact h i (Finset.mem_univ i)
    · rintro rfl _ _
      rfl
  rw [hset, Finset.sum_singleton]
  simp

@[simp]
theorem qBinom_zero_right (e : ℕ) (x : ℂ) : qBinom e 0 x = 1 := by
  rw [qBinom_eq_sum_simplex]
  have hset : simplexFinset e 0 = {fun _ => e} := by
    ext d
    rw [mem_simplexFinset_iff, Finset.mem_singleton, Fin.sum_univ_one]
    constructor
    · intro h
      funext i
      fin_cases i
      exact h
    · rintro rfl
      rfl
  rw [hset, Finset.sum_singleton, Fin.sum_univ_one]
  simp

/-- Weighted complete homogeneous symmetric sum `∑_{d_0 + ⋯ + d_m = e} ∏_{i=0}^m (w i)^{d_i}`. -/
def completeHomogeneousSum {m : ℕ} (w : Fin (m + 1) → ℂ) (e : ℕ) : ℂ :=
  ∑ d ∈ simplexFinset e m, ∏ i : Fin (m + 1), (w i) ^ (d i)

lemma qBinom_eq_completeHomogeneousSum (e m : ℕ) (x : ℂ) :
    qBinom e m x = completeHomogeneousSum (fun i : Fin (m + 1) => x ^ (i : ℕ)) e := by
  rw [qBinom_eq_sum_simplex, completeHomogeneousSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [← pow_mul]
  rw [← Finset.prod_pow_eq_pow_sum]

@[simp]
lemma completeHomogeneousSum_zero {m : ℕ} (w : Fin (m + 1) → ℂ) :
    completeHomogeneousSum w 0 = 1 := by
  rw [completeHomogeneousSum]
  have hset : simplexFinset 0 m = {fun _ => 0} := by
    ext d
    rw [mem_simplexFinset_iff, Finset.mem_singleton, Finset.sum_eq_zero_iff]
    exact ⟨fun h => funext fun i => h i (Finset.mem_univ i), fun h => by subst h; intro _ _; rfl⟩
  rw [hset, Finset.sum_singleton]
  simp

lemma completeHomogeneousSum_base (w : Fin 1 → ℂ) (e : ℕ) :
    completeHomogeneousSum w e = (w 0) ^ e := by
  rw [completeHomogeneousSum]
  have hset : simplexFinset e 0 = {fun _ => e} := by
    ext d
    rw [mem_simplexFinset_iff, Finset.mem_singleton, Fin.sum_univ_one]
    exact ⟨fun h => funext fun i => by fin_cases i; exact h, fun h => by subst h; rfl⟩
  rw [hset, Finset.sum_singleton, Fin.prod_univ_one]

/-- Fundamental Pascal recurrence for complete homogeneous symmetric sums by splitting
`d (Fin.last (m + 1)) = 0` versus `d (Fin.last (m + 1)) ≥ 1`. -/
theorem completeHomogeneousSum_succ_succ {m : ℕ} (w : Fin (m + 2) → ℂ) (e : ℕ) :
    completeHomogeneousSum w (e + 1) =
      completeHomogeneousSum (fun i : Fin (m + 1) => w i.castSucc) (e + 1) +
        w (Fin.last (m + 1)) * completeHomogeneousSum w e := by
  classical
  unfold completeHomogeneousSum
  rw [← Finset.sum_filter_add_sum_filter_not (simplexFinset (e + 1) (m + 1))
    (fun d => d (Fin.last (m + 1)) = 0)]
  congr 1
  · refine Finset.sum_bij (fun d _ => fun i : Fin (m + 1) => d i.castSucc) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, mem_simplexFinset_iff] at hd
      rw [mem_simplexFinset_iff]
      have hsum := Fin.sum_univ_castSucc d
      rw [hd.2, add_zero] at hsum
      exact hsum.symm.trans hd.1
    · intro d₁ hd₁ d₂ hd₂ hEq
      rw [Finset.mem_filter] at hd₁ hd₂
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun hEq j) i
      exact hd₁.2.trans hd₂.2.symm
    · intro d' hd'
      rw [mem_simplexFinset_iff] at hd'
      let d : Fin (m + 2) → ℕ := Fin.snoc d' 0
      refine ⟨d, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_simplexFinset_iff]
        refine ⟨?_, Fin.snoc_last _ _⟩
        rw [Fin.sum_univ_castSucc]
        simp [d, hd']
      · funext j
        simp [d]
    · intro d hd
      rw [Finset.mem_filter] at hd
      rw [Fin.prod_univ_castSucc, hd.2, pow_zero, mul_one]
  · rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun d _ => Fin.snoc (fun i : Fin (m + 1) => d i.castSucc) (d (Fin.last (m + 1)) - 1))
      ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, mem_simplexFinset_iff] at hd
      have hpos : 1 ≤ d (Fin.last (m + 1)) := Nat.pos_of_ne_zero hd.2
      rw [mem_simplexFinset_iff, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hsum := Fin.sum_univ_castSucc d
      omega
    · intro d₁ hd₁ d₂ hd₂ hEq
      rw [Finset.mem_filter] at hd₁ hd₂
      have hpos₁ : 1 ≤ d₁ (Fin.last (m + 1)) := Nat.pos_of_ne_zero hd₁.2
      have hpos₂ : 1 ≤ d₂ (Fin.last (m + 1)) := Nat.pos_of_ne_zero hd₂.2
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hlast := congrFun hEq (Fin.last (m + 1))
        simp only [Fin.snoc_last] at hlast
        omega
      · have hj := congrFun hEq j.castSucc
        simpa [Fin.snoc_castSucc] using hj
    · intro d' hd'
      rw [mem_simplexFinset_iff] at hd'
      let d : Fin (m + 2) → ℕ :=
        Fin.snoc (fun i : Fin (m + 1) => d' i.castSucc) (d' (Fin.last (m + 1)) + 1)
      refine ⟨d, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_simplexFinset_iff]
        refine ⟨?_, by simp [d]⟩
        rw [Fin.sum_univ_castSucc]
        simp only [d, Fin.snoc_castSucc, Fin.snoc_last]
        have hsum := Fin.sum_univ_castSucc d'
        omega
      · funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [d, Fin.snoc_last, Nat.add_sub_cancel]
        · simp only [d, Fin.snoc_castSucc]
    · intro d hd
      rw [Finset.mem_filter] at hd
      have hpos : 1 ≤ d (Fin.last (m + 1)) := Nat.pos_of_ne_zero hd.2
      conv_lhs => rw [Fin.prod_univ_castSucc]
      conv_rhs => rw [Fin.prod_univ_castSucc]
      have hprod_eq :
          (∏ i : Fin (m + 1),
            w i.castSucc ^
              (Fin.snoc (α := fun _ => ℕ) (fun j : Fin (m + 1) => d j.castSucc)
                (d (Fin.last (m + 1)) - 1) i.castSucc)) =
          ∏ i : Fin (m + 1), w i.castSucc ^ d i.castSucc :=
        Finset.prod_congr rfl fun i _ => by rw [Fin.snoc_castSucc]
      rw [hprod_eq, Fin.snoc_last]
      have hpow : w (Fin.last (m + 1)) ^ d (Fin.last (m + 1)) =
          w (Fin.last (m + 1)) * w (Fin.last (m + 1)) ^ (d (Fin.last (m + 1)) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      rw [hpow]
      ring

/-- Pascal's `q`-binomial recurrence. -/
theorem qBinom_succ_succ (e m : ℕ) (x : ℂ) :
    qBinom (e + 1) (m + 1) x =
      qBinom (e + 1) m x + x ^ (m + 1) * qBinom e (m + 1) x := by
  rw [qBinom_eq_completeHomogeneousSum, qBinom_eq_completeHomogeneousSum,
    qBinom_eq_completeHomogeneousSum]
  simpa using completeHomogeneousSum_succ_succ (fun i : Fin (m + 2) => x ^ (i : ℕ)) e

/-! ### 2. Rational Gaussian `q`-Binomial Product Formula & Positivity -/

/-- Rational product identity `[e + m choose m]_x = ∏_{j=1}^m (1 - x^{e + j}) / (1 - x^j)`
whenever `x^j ≠ 1` for all `1 ≤ j ≤ m`. -/
theorem qBinom_eq_prod (e m : ℕ) (x : ℂ)
    (hx : ∀ j ∈ Finset.Icc 1 m, 1 - x ^ j ≠ 0) :
    qBinom e m x = ∏ j ∈ Finset.Icc 1 m, (1 - x ^ (e + j)) / (1 - x ^ j) := by
  induction m generalizing e with
  | zero =>
    have hIcc : Finset.Icc 1 0 = ∅ := by decide
    rw [qBinom_zero_right, hIcc, Finset.prod_empty]
  | succ m ih_m =>
    induction e with
    | zero =>
      rw [qBinom_zero_left]
      symm
      refine Finset.prod_eq_one fun j hj => ?_
      simp only [zero_add]
      exact div_self (hx j hj)
    | succ e ih_e =>
      have hx_sub : ∀ j ∈ Finset.Icc 1 m, 1 - x ^ j ≠ 0 := fun j hj =>
        hx j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ m)⟩)
      rw [qBinom_succ_succ, ih_m (e + 1) hx_sub, ih_e]
      have hsplit_num1 :
          (∏ j ∈ Finset.Icc 1 (m + 1), (1 - x ^ (e + j)) / (1 - x ^ j)) =
            (∏ j ∈ Finset.Icc 1 m, (1 - x ^ (e + j)) / (1 - x ^ j)) *
              ((1 - x ^ (e + (m + 1))) / (1 - x ^ (m + 1))) := by
        have hIoc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIoc, Finset.prod_insert (by simp), mul_comm]
      have hsplit_goal :
          (∏ j ∈ Finset.Icc 1 (m + 1), (1 - x ^ (e + 1 + j)) / (1 - x ^ j)) =
            (∏ j ∈ Finset.Icc 1 m, (1 - x ^ (e + 1 + j)) / (1 - x ^ j)) *
              ((1 - x ^ (e + 1 + (m + 1))) / (1 - x ^ (m + 1))) := by
        have hIoc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIoc, Finset.prod_insert (by simp), mul_comm]
      -- Telescope `∏_{j=1}^m (1 - x^{e + j})` vs `∏_{j=1}^m (1 - x^{e + 1 + j})`
      have htelescope :
          (∏ j ∈ Finset.Icc 1 m, (1 - x ^ (e + j))) * (1 - x ^ (e + (m + 1))) =
            (1 - x ^ (e + 1)) * (∏ j ∈ Finset.Icc 1 m, (1 - x ^ (e + 1 + j))) := by
        clear hx hx_sub ih_e ih_m hsplit_num1 hsplit_goal
        induction m with
        | zero =>
          simp
        | succ k ihk =>
          have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
          have hk_eq : e + (k + 1) = e + 1 + k := by omega
          have hk_eq2 : e + (k + 1 + 1) = e + 1 + (k + 1) := by omega
          calc
            ((1 - x ^ (e + (k + 1))) * ∏ j ∈ Finset.Icc 1 k, (1 - x ^ (e + j))) *
                (1 - x ^ (e + (k + 1 + 1)))
              = ((∏ j ∈ Finset.Icc 1 k, (1 - x ^ (e + j))) * (1 - x ^ (e + (k + 1)))) *
                  (1 - x ^ (e + 1 + (k + 1))) := by
                  rw [hk_eq2]; ring
            _ = ((1 - x ^ (e + 1)) * ∏ j ∈ Finset.Icc 1 k, (1 - x ^ (e + 1 + j))) *
                  (1 - x ^ (e + 1 + (k + 1))) := by
                  rw [ihk]
            _ = (1 - x ^ (e + 1)) *
                  ((1 - x ^ (e + 1 + (k + 1))) * ∏ j ∈ Finset.Icc 1 k, (1 - x ^ (e + 1 + j))) := by
                  ring
      have hden_ne : (∏ j ∈ Finset.Icc 1 m, (1 - x ^ j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr hx_sub
      have hlast_ne : 1 - x ^ (m + 1) ≠ 0 :=
        hx (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [hsplit_num1, hsplit_goal, Finset.prod_div_distrib, Finset.prod_div_distrib]
      field_simp [hden_ne, hlast_ne]
      calc
        (∏ j ∈ Finset.Icc 1 m, (1 - x ^ (e + 1 + j))) * (1 - x ^ (m + 1)) +
            (x ^ (m + 1) * ∏ j ∈ Finset.Icc 1 m, (1 - x ^ (e + j))) * (1 - x ^ (e + (m + 1)))
          = (∏ j ∈ Finset.Icc 1 m, (1 - x ^ (e + 1 + j))) * (1 - x ^ (m + 1)) +
              x ^ (m + 1) * ((1 - x ^ (e + 1)) * ∏ j ∈ Finset.Icc 1 m, (1 - x ^ (e + 1 + j))) := by
              rw [mul_assoc (x ^ (m + 1)), htelescope]
        _ = (∏ j ∈ Finset.Icc 1 m, (1 - x ^ (e + 1 + j))) *
              ((1 - x ^ (m + 1)) + x ^ (m + 1) * (1 - x ^ (e + 1))) := by
              ring
        _ = (∏ j ∈ Finset.Icc 1 m, (1 - x ^ (e + 1 + j))) * (1 - x ^ (e + 1 + (m + 1))) := by
              congr 1
              have hexp : (m + 1) + (e + 1) = e + 1 + (m + 1) := by omega
              rw [mul_sub, mul_one, ← pow_add, hexp]
              ring

/-- Specialization of the rational product identity to `x = q^{-z}` for `q > 1` and `Re(z) > 0`. -/
theorem qBinom_cpow_neg_eq_prod {q : ℕ} (hq : 1 < q) (e m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    qBinom e m ((q : ℂ) ^ (-z)) =
      ∏ j ∈ Finset.Icc 1 m,
        (1 - (q : ℂ) ^ (-(((e + j : ℕ) : ℂ) * z))) /
          (1 - (q : ℂ) ^ (-((j : ℂ) * z))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast ( zero_lt_one.trans hq )
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hpow_eq : ∀ k : ℕ, ((q : ℂ) ^ (-z)) ^ k = (q : ℂ) ^ (-((k : ℂ) * z)) := by
    intro k
    rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hx : ∀ j ∈ Finset.Icc 1 m, 1 - ((q : ℂ) ^ (-z)) ^ j ≠ 0 := by
    intro j hj
    rw [hpow_eq j]
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hj).1
    intro hzero
    have heq1 : (q : ℂ) ^ (-((j : ℂ) * z)) = 1 := (sub_eq_zero.mp hzero).symm
    have hnorm := congrArg norm heq1
    rw [norm_one, show (q : ℂ) = ((q : ℝ) : ℂ) from by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hq_pos] at hnorm
    have hre : (-((j : ℂ) * z)).re < 0 := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero, Left.neg_neg_iff]
      exact mul_pos hj_pos hz
    have hlt : (q : ℝ) ^ (-((j : ℂ) * z)).re < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) hre
    linarith
  rw [qBinom_eq_prod e m ((q : ℂ) ^ (-z)) hx]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hpow_eq (e + j), hpow_eq j]

/-- For real `x > 0`, `qBinom e m (x : ℂ)` is a positive real number, hence nonzero. -/
theorem qBinom_ofReal_ne_zero (e m : ℕ) {x : ℝ} (hx : 0 < x) :
    qBinom e m (x : ℂ) ≠ 0 := by
  rw [qBinom_eq_sum_simplex]
  have hreal : (∑ d ∈ simplexFinset e m, (x : ℂ) ^ (∑ i : Fin (m + 1), (i : ℕ) * d i)) =
      (((∑ d ∈ simplexFinset e m, x ^ (∑ i : Fin (m + 1), (i : ℕ) * d i)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal, Complex.ofReal_ne_zero]
  refine ne_of_gt (Finset.sum_pos (fun d _ => pow_pos hx _) ?_)
  let d₀ : Fin (m + 1) → ℕ := fun i => if i = 0 then e else 0
  refine ⟨d₀, mem_simplexFinset_iff.mpr ?_⟩
  simp [d₀]

/-! ### 3. Cauchy `q`-Binomial Power-Series Identity & Rank-`3` Deng–Espinosa Rational Formula -/

lemma powerSeries_one_sub_C_mul_X_mul_mk (α : ℂ) (f : ℕ → ℂ) :
    ((1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ) * PowerSeries.mk f) =
      PowerSeries.mk (fun k => match k with
        | 0 => f 0
        | e + 1 => f (e + 1) - α * f e) := by
  ext k
  cases k with
  | zero =>
    simp [sub_mul, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ e =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

theorem eulerProd_mul_completeHomogeneousSeries {r : ℕ} (w : Fin (r + 1) → ℂ) :
    ((∏ i : Fin (r + 1), (1 - PowerSeries.C (w i) * PowerSeries.X : PowerSeries ℂ)) *
      PowerSeries.mk (completeHomogeneousSum w)) = 1 := by
  induction r with
  | zero =>
    rw [Fin.prod_univ_one, powerSeries_one_sub_C_mul_X_mul_mk]
    ext k
    cases k with
    | zero =>
      simp [completeHomogeneousSum_base]
    | succ e =>
      simp [completeHomogeneousSum_base, pow_succ']
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, mul_assoc, powerSeries_one_sub_C_mul_X_mul_mk]
    have hstep : (PowerSeries.mk fun k => match k with
        | 0 => completeHomogeneousSum w 0
        | e + 1 => completeHomogeneousSum w (e + 1) -
            w (Fin.last (m + 1)) * completeHomogeneousSum w e) =
        PowerSeries.mk (completeHomogeneousSum (fun i : Fin (m + 1) => w i.castSucc)) := by
      ext k
      cases k with
      | zero => simp
      | succ e =>
        simp only [PowerSeries.coeff_mk, completeHomogeneousSum_succ_succ]
        ring
    rw [hstep]
    exact ih (fun i : Fin (m + 1) => w i.castSucc)

/-- Rank-`3` specialization of the closed-form local factor, matching Deng–Espinosa
(`arXiv:2608.22431v1`, Theorem 1.2, Eq. (1.2)) symbol-for-symbol. -/
theorem low_rank_n3_rational_formula (q e : ℕ) (hq : 1 < q) (z : ℂ) (hz : 0 < z.re) :
    let x : ℂ := (q : ℂ) ^ (-z)
    ((∏ j ∈ Finset.Icc 2 3,
        (1 - (q : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
          (1 - (q : ℂ) ^ (-((j : ℂ) * z)))) *
      qBinom e 2 x) =
    ((1 - x ^ (e + 1)) * (1 - x ^ (e + 2)) *
      (1 - (q : ℂ) ^ (-(1 : ℤ)) * x) * (1 - (q : ℂ) ^ (-(1 : ℤ)) * x ^ 2)) /
      ((1 - x) * (1 - x ^ 2) ^ 2 * (1 - x ^ 3)) := by
  intro x
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (zero_lt_one.trans hq)
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hpow_eq : ∀ k : ℕ, x ^ k = (q : ℂ) ^ (-((k : ℂ) * z)) := by
    intro k
    dsimp only [x]
    rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hnum_eq : ∀ k : ℕ,
      (q : ℂ) ^ (-(((k : ℂ) * z) + 1)) = (q : ℂ) ^ (-(1 : ℤ)) * x ^ k := by
    intro k
    have hexp : -(((k : ℂ) * z) + 1) = (-1 : ℂ) + (-((k : ℂ) * z)) := by ring
    rw [hexp, Complex.cpow_add _ _ hq_ne, Complex.cpow_neg_one, zpow_neg_one, ← hpow_eq k]
  have hx_ne : ∀ k : ℕ, 1 ≤ k → 1 - x ^ k ≠ 0 := by
    intro k hk hzero
    rw [hpow_eq k] at hzero
    have heq1 : (q : ℂ) ^ (-((k : ℂ) * z)) = 1 := (sub_eq_zero.mp hzero).symm
    have hnorm := congrArg norm heq1
    rw [norm_one, show (q : ℂ) = ((q : ℝ) : ℂ) from by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hq_pos] at hnorm
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hre : (-((k : ℂ) * z)).re < 0 := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero, Left.neg_neg_iff]
      exact mul_pos hk_pos hz
    have hlt : (q : ℝ) ^ (-((k : ℂ) * z)).re < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) hre
    linarith
  rw [qBinom_eq_prod e 2 x (fun j hj => hx_ne j (Finset.mem_Icc.mp hj).1)]
  have hI23 : Finset.Icc 2 3 = {2, 3} := by decide
  have hI12 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hI23, hI12, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  simp only [show (2 - 1 : ℕ) = 1 from rfl, show (3 - 1 : ℕ) = 2 from rfl]
  rw [hnum_eq 1, hnum_eq 2, ← hpow_eq 2, ← hpow_eq 3]
  have h1 : 1 - x ≠ 0 := by simpa using hx_ne 1 le_rfl
  have h2 : 1 - x ^ 2 ≠ 0 := hx_ne 2 (by decide)
  have h3 : 1 - x ^ 3 ≠ 0 := hx_ne 3 (by decide)
  rw [pow_one]
  field_simp [h1, h2, h3]

end TruthMines.Results.HigherRankBeyondEndoscopy
