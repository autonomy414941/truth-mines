module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.QuotientRing
public import TruthMines.Results.ErdosPrimePowerCofactorValues.SieveWeights

/-!
# Prime-Reciprocal Sieve Moments, Polynomial $\mathcal{B}$-Averaging, and Cubic Hölder Bounds

This module proves the prime-reciprocal and polynomial-moment estimates feeding into the explicit
positive-density lower bound for Erdős's prime-power cofactor sum $w_1(n)$:

* `sum_primes_inv_Ioc_ge`, `sum_primes_inv_Ioc_le`, and `outer_primes_card_ge`: calculus-free
  triadic/dyadic prime-reciprocal lower and upper bounds on $(Y^a, Y^{2187 a}]$ and outer prime
  counts on $(Q / 64, Q]$ via `chebyshev_theta_error_bounds` and `sum_primes_Ioc_eq_theta_sub`.
* `sum_primes_inv_mod_Ioc_le`: uniform triadic Selberg arithmetic-progression prime-reciprocal
  upper bound $\le 50 / \varphi(h)$ via `linearFormsPrimeCount_one_le_of_cutoff` with
  block-adaptive square-root sieve cutoff $z_j = \lfloor \sqrt{Q_j / (h Y)} \rfloor_+$.
* `sum_primes_tailWeight1_quad_le` and `sum_primes_tailWeightHalf_quad_le`: polynomial
  prime-reciprocal $\mathcal{B}^{(7)}$-averaging theorems for primitive quadratic integer
  polynomials.
* `cubic_holder_le`: pure-algebraic AM-GM $(3/2, 3)$ Hölder inequality on finite weighted sums.
-/

public noncomputable section

open Finset
open TruthMines.Core.NumberTheory.ExplicitPrimeBounds
open TruthMines.Core.NumberTheory.Sieve

namespace TruthMines.Results.ErdosPrimePowerCofactorValues

/-! ### 1. Logarithmic telescoping and triadic/dyadic prime-reciprocal bounds -/

theorem log_three_ge : (23 / 21 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 2719 / 1000 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hpow : (Real.exp (23 / 21 : ℝ)) ^ 21 = (Real.exp 1) ^ 23 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hle : (Real.exp (23 / 21 : ℝ)) ^ 21 ≤ (3 : ℝ) ^ 21 := by
    rw [hpow]
    exact (pow_le_pow_left₀ (Real.exp_nonneg 1) he 23).trans (by norm_num)
  have hexp_le : Real.exp (23 / 21 : ℝ) ≤ 3 := by
    by_contra hgt; push Not at hgt
    have : (3 : ℝ) ^ 21 < (Real.exp (23 / 21 : ℝ)) ^ 21 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    linarith
  calc (23 / 21 : ℝ) = Real.log (Real.exp (23 / 21 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos _) hexp_le

private lemma sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private lemma sum_range_inv_linear_ge {u₀ δ : ℝ} (hu₀ : 0 < u₀) (hδ : 0 < δ) (J : ℕ) :
    (Real.log (u₀ + ((J + 1 : ℕ) : ℝ) * δ) - Real.log (u₀ + δ)) / δ ≤
      ∑ j ∈ range J, 1 / (u₀ + ((j + 1 : ℕ) : ℝ) * δ) := by
  have htele : ∑ j ∈ range J,
      ((Real.log (u₀ + ((j + 1 + 1 : ℕ) : ℝ) * δ) - Real.log (u₀ + ((j + 1 : ℕ) : ℝ) * δ)) / δ) =
      (Real.log (u₀ + ((J + 1 : ℕ) : ℝ) * δ) - Real.log (u₀ + δ)) / δ := by
    have h1 := Finset.sum_range_sub (fun j : ℕ ↦ Real.log (u₀ + ((j + 1 : ℕ) : ℝ) * δ) / δ) J
    simp_rw [sub_div]
    rw [h1]
    simp
  rw [← htele]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set t : ℝ := u₀ + ((j + 1 : ℕ) : ℝ) * δ
  have ht : 0 < t := by dsimp [t]; positivity
  have hnext : u₀ + ((j + 1 + 1 : ℕ) : ℝ) * δ = t + δ := by dsimp [t]; push_cast; ring
  rw [hnext]
  have hlog : Real.log ((t + δ) / t) ≤ (t + δ) / t - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) ht.ne'] at hlog
  have hsub : (t + δ) / t - 1 = δ / t := by field_simp [ht.ne']; ring
  rw [hsub] at hlog
  rw [div_le_iff₀ hδ]
  calc Real.log (t + δ) - Real.log t ≤ δ / t := hlog
    _ = (1 / t) * δ := by ring

private lemma sum_range_inv_linear_le {u₀ δ : ℝ} (hu₀ : 0 < u₀) (hδ : 0 < δ) (J : ℕ) :
    ∑ j ∈ range J, 1 / (u₀ + ((j + 1 : ℕ) : ℝ) * δ) ≤
      (Real.log (u₀ + (J : ℝ) * δ) - Real.log u₀) / δ := by
  have htele : ∑ j ∈ range J,
      ((Real.log (u₀ + ((j + 1 : ℕ) : ℝ) * δ) - Real.log (u₀ + (j : ℝ) * δ)) / δ) =
      (Real.log (u₀ + (J : ℝ) * δ) - Real.log u₀) / δ := by
    have h1 := Finset.sum_range_sub (fun j : ℕ ↦ Real.log (u₀ + (j : ℝ) * δ) / δ) J
    simp_rw [sub_div]
    rw [h1]
    simp
  rw [← htele]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set t : ℝ := u₀ + ((j + 1 : ℕ) : ℝ) * δ
  have ht_prev : u₀ + (j : ℝ) * δ = t - δ := by dsimp [t]; push_cast; ring
  have hprev_pos : 0 < t - δ := by rw [← ht_prev]; positivity
  have ht_pos : 0 < t := by linarith
  rw [ht_prev]
  have hlog : Real.log ((t - δ) / t) ≤ (t - δ) / t - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hprev_pos ht_pos)
  rw [Real.log_div hprev_pos.ne' ht_pos.ne'] at hlog
  have hsub : (t - δ) / t - 1 = -(δ / t) := by field_simp [ht_pos.ne']; ring
  rw [hsub] at hlog
  rw [le_div_iff₀ hδ]
  have : δ / t ≤ Real.log t - Real.log (t - δ) := by linarith
  calc (1 / t) * δ = δ / t := by ring
    _ ≤ Real.log t - Real.log (t - δ) := this

/-- Outer prime count lower bound on $(Q / 64, Q]$ via `chebyshev_theta_error_bounds` and
`sum_primes_Ioc_eq_theta_sub`: for all $Q \ge 1920$, at least $\frac{17}{20} \frac{Q}{\log Q}$
primes lie in $(Q / 64, Q]$. -/
theorem outer_primes_card_ge {Q : ℝ} (hQ : 15500 ≤ Q) :
    (17 / 20 : ℝ) * (Q / Real.log Q) ≤
      (((Finset.Icc (1 : ℕ) ⌊Q⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ Q / 64 < (p : ℝ))).card : ℝ) := by
  let Pset := (Finset.Icc (1 : ℕ) ⌊Q⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ Q / 64 < (p : ℝ))
  have hQ_pos : 0 < Q := by linarith
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  rcases chebyshev_theta_error_bounds hQ with ⟨hth_lo, hth_hi⟩
  have hc_ge := chebyshevConst_ge
  have hsum_eq := sum_primes_Ioc_eq_theta_sub (by positivity : (0 : ℝ) ≤ Q / 64)
    (by linarith : Q / 64 ≤ Q)
  have hlo := hth_lo Q (by linarith) le_rfl
  have hhi := hth_hi (Q / 64) (by positivity) (by linarith)
  have hlog_sum_ge : (17 / 20 : ℝ) * Q ≤ ∑ p ∈ Pset, Real.log (p : ℝ) := by
    dsimp [Pset]; rw [hsum_eq]; nlinarith
  have hlog_sum_le : ∑ p ∈ Pset, Real.log (p : ℝ) ≤ (Pset.card : ℝ) * Real.log Q := by
    calc ∑ p ∈ Pset, Real.log (p : ℝ)
        ≤ ∑ _p ∈ Pset, Real.log Q := Finset.sum_le_sum fun p hp ↦ by
          rcases mem_filter.mp hp with ⟨hpI, hpr, _⟩
          have hp_le : (p : ℝ) ≤ Q :=
            (by exact_mod_cast (mem_Icc.mp hpI).2 : (p : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans
              (Nat.floor_le hQ_pos.le)
          exact Real.log_le_log (by exact_mod_cast hpr.pos) hp_le
      _ = (Pset.card : ℝ) * Real.log Q := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [show (17 / 20 : ℝ) * (Q / Real.log Q) = ((17 / 20 : ℝ) * Q) / Real.log Q by ring,
    div_le_iff₀ hlogQ_pos]
  exact hlog_sum_ge.trans hlog_sum_le

/-- Triadic Chebyshev prime-reciprocal lower bound on $(Y^a, Y^{2187 a}]$ ($2187 = 3^7$):
for all $Y \ge 243$ and $a \ge 12$, $\sum_{Y^a < p \le Y^{2187 a}} \frac{1}{p} \ge 3$. -/
theorem sum_primes_inv_Ioc_ge {Y a : ℕ} (hY : 243 ≤ Y) (ha : 12 ≤ a) :
    (3 : ℝ) ≤
      ∑ p ∈ (Finset.Icc 1 (Y ^ (2187 * a))).filter (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p),
        (1 : ℝ) / (p : ℝ) := by
  classical
  have hYR : (243 : ℝ) ≤ Y := by exact_mod_cast hY
  have haR : (12 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogY_ge : 5 * Real.log 3 ≤ Real.log (Y : ℝ) := by
    have h243 : ((3 : ℝ) ^ 5) ≤ (Y : ℝ) := by norm_num; linarith
    have hl := Real.log_le_log (by positivity) h243
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  let J : ℕ := ⌊((2186 * a : ℕ) : ℝ) * Real.log (Y : ℝ) / Real.log 3⌋₊
  have h3J_le : 3 ^ J ≤ Y ^ (2186 * a) := by
    have hlog_le : (J : ℝ) * Real.log 3 ≤ ((2186 * a : ℕ) : ℝ) * Real.log (Y : ℝ) := by
      rw [← le_div_iff₀ hlog3_pos]
      exact Nat.floor_le (by positivity)
    have hexp := Real.exp_le_exp.mpr hlog_le
    have hL : Real.exp ((J : ℝ) * Real.log 3) = ((3 ^ J : ℕ) : ℝ) := by
      rw [← Real.log_pow, Real.exp_log (by positivity), Nat.cast_pow, Nat.cast_ofNat]
    have hR : Real.exp (((2186 * a : ℕ) : ℝ) * Real.log (Y : ℝ)) = ((Y ^ (2186 * a) : ℕ) : ℝ) := by
      rw [← Real.log_pow, Real.exp_log (by positivity), Nat.cast_pow]
    rw [hL, hR] at hexp
    exact_mod_cast hexp
  have hJp1_gt : ((2186 * a : ℕ) : ℝ) * Real.log (Y : ℝ) < ((J + 1 : ℕ) : ℝ) * Real.log 3 := by
    rw [← div_lt_iff₀ hlog3_pos, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (((2186 * a : ℕ) : ℝ) * Real.log (Y : ℝ) / Real.log 3)
  let B : ℕ → Finset ℕ := fun j ↦
    (Finset.Icc 1 (3 ^ (j + 1) * Y ^ a)).filter (fun p : ℕ ↦ p.Prime ∧ 3 ^ j * Y ^ a < p)
  have hB_sub : (range J).biUnion B ⊆
      (Finset.Icc 1 (Y ^ (2187 * a))).filter (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p) := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨j, hj, hpB⟩
    have hj_lt : j < J := mem_range.mp hj
    rcases mem_filter.mp hpB with ⟨hpI, hpr, hgt⟩
    rcases mem_Icc.mp hpI with ⟨hp1, hple⟩
    have hjp1 : j + 1 ≤ J := by omega
    have hpow_le : 3 ^ (j + 1) * Y ^ a ≤ Y ^ (2187 * a) := by
      calc 3 ^ (j + 1) * Y ^ a ≤ 3 ^ J * Y ^ a :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hjp1)
        _ ≤ Y ^ (2186 * a) * Y ^ a := Nat.mul_le_mul_right _ h3J_le
        _ = Y ^ (2187 * a) := by rw [← pow_add]; congr 1; omega
    have hpow_ge : Y ^ a ≤ 3 ^ j * Y ^ a :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow j 3 (by decide))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, hple.trans hpow_le⟩, hpr, lt_of_le_of_lt hpow_ge hgt⟩
  have hB_disj : Set.PairwiseDisjoint (↑(range J) : Set ℕ) B := by
    intro i _ k _ hik
    change Disjoint (B i) (B k)
    rw [Finset.disjoint_left]
    intro p hpi hpk
    rcases mem_filter.mp hpi with ⟨hpiI, _, hpi_gt⟩
    rcases mem_filter.mp hpk with ⟨hpkI, _, hpk_gt⟩
    have hpi_le := (mem_Icc.mp hpiI).2
    have hpk_le := (mem_Icc.mp hpkI).2
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · have : 3 ^ (i + 1) * Y ^ a ≤ 3 ^ k * Y ^ a :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlt)
      omega
    · have : 3 ^ (k + 1) * Y ^ a ≤ 3 ^ i * Y ^ a :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hgt)
      omega
  have hblock : ∀ j : ℕ,
      (1 / 2 : ℝ) * (1 / ((a : ℝ) * Real.log (Y : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log 3)) ≤
        ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) := fun j ↦ by
    let Qnat : ℕ := 3 ^ (j + 1) * Y ^ a
    let Q : ℝ := (Qnat : ℝ)
    have hYa_ge : 15500 ≤ (Y ^ a : ℕ) := by
      calc 15500 ≤ 243 ^ 2 := by decide
        _ ≤ 243 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ Y ^ a := Nat.pow_le_pow_left hY a
    have hQ_ge : 15500 ≤ Q := by
      dsimp [Q, Qnat]
      have : 15500 ≤ 3 ^ (j + 1) * Y ^ a :=
        hYa_ge.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ 3 (by decide)))
      exact_mod_cast this
    have hQ3_ge : 30 ≤ Q / 3 := by linarith
    rcases chebyshev_theta_error_bounds hQ_ge with ⟨hth_lo, hth_hi⟩
    have hc_ge := chebyshevConst_ge
    have hBj_eq : B j = (Finset.Icc (1 : ℕ) ⌊Q⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ Q / 3 < (p : ℝ)) := by
      have hfl : ⌊Q⌋₊ = Qnat := Nat.floor_natCast Qnat
      dsimp [B, Q, Qnat]; rw [hfl]
      ext p; simp only [mem_filter]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      constructor <;> intro h
      · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
        have : ((3 ^ j * Y ^ a : ℕ) : ℝ) * 3 < (p : ℝ) * 3 := by
          have hp_gt : (3 ^ j * Y ^ a : ℝ) < p := by exact_mod_cast h
          push_cast; linarith
        convert this using 1; push_cast; rw [pow_succ]; ring
      · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)] at h
        have hcast : (((3 ^ (j + 1) * Y ^ a : ℕ) : ℝ)) = ((3 ^ j * Y ^ a : ℕ) : ℝ) * 3 := by
          push_cast; rw [pow_succ]; ring
        rw [hcast] at h
        have : ((3 ^ j * Y ^ a : ℕ) : ℝ) < (p : ℝ) := by linarith
        exact_mod_cast this
    have hsum_log := sum_primes_Ioc_eq_theta_sub (by positivity : (0 : ℝ) ≤ Q / 3) (by linarith : Q / 3 ≤ Q)
    rw [← hBj_eq] at hsum_log
    have hlo := hth_lo Q (by linarith) le_rfl
    have hhi := hth_hi (Q / 3) (by positivity) (by linarith)
    have hlog_ge : (1 / 2 : ℝ) * Q ≤ ∑ p ∈ B j, Real.log (p : ℝ) := by
      rw [hsum_log]; nlinarith
    have hlogQ : Real.log Q = (a : ℝ) * Real.log (Y : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log 3 := by
      dsimp [Q, Qnat]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, add_comm]
    have hlogQ_pos : 0 < Real.log Q := by rw [hlogQ]; positivity
    have hQ_pos : 0 < Q := by linarith
    have hterm : ∑ p ∈ B j, Real.log (p : ℝ) ≤
        (Q * Real.log Q) * ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rcases mem_filter.mp hp with ⟨hpI, hpr, _⟩
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hp_le : (p : ℝ) ≤ Q := Nat.cast_le.mpr (mem_Icc.mp hpI).2
      have hlp : Real.log (p : ℝ) ≤ Real.log Q := Real.log_le_log hp_pos hp_le
      rw [show Q * Real.log Q * (1 / (p : ℝ)) = (Q / (p : ℝ)) * Real.log Q by ring]
      have hQp : 1 ≤ Q / (p : ℝ) := (one_le_div hp_pos).mpr hp_le
      calc Real.log (p : ℝ) ≤ 1 * Real.log Q := by linarith
        _ ≤ (Q / (p : ℝ)) * Real.log Q := mul_le_mul_of_nonneg_right hQp hlogQ_pos.le
    rw [← hlogQ, show (1 / 2 : ℝ) * (1 / Real.log Q) = ((1 / 2 : ℝ) * Q) / (Q * Real.log Q) by
      field_simp [hQ_pos.ne', hlogQ_pos.ne'], div_le_iff₀ (mul_pos hQ_pos hlogQ_pos)]
    rw [mul_comm (Q * Real.log Q)] at hterm
    exact hlog_ge.trans hterm
  calc (3 : ℝ)
      ≤ (1 / 2 : ℝ) *
          ((Real.log ((a : ℝ) * Real.log (Y : ℝ) + ((J + 1 : ℕ) : ℝ) * Real.log 3) -
            Real.log ((a : ℝ) * Real.log (Y : ℝ) + Real.log 3)) / Real.log 3) := by
        have hnum : (3 : ℝ) ^ 6 * ((a : ℝ) * Real.log (Y : ℝ) + Real.log 3) ≤
            (a : ℝ) * Real.log (Y : ℝ) + ((J + 1 : ℕ) : ℝ) * Real.log 3 := by
          have h1 : ((2186 * a : ℕ) : ℝ) = 2186 * (a : ℝ) := by push_cast; ring
          rw [h1] at hJp1_gt
          have h2 : (3 : ℝ) ^ 6 = 729 := by norm_num
          rw [h2]
          nlinarith
        have hpos_den : 0 < (a : ℝ) * Real.log (Y : ℝ) + Real.log 3 := by positivity
        have hlog_ratio : 6 * Real.log 3 ≤
            Real.log ((a : ℝ) * Real.log (Y : ℝ) + ((J + 1 : ℕ) : ℝ) * Real.log 3) -
              Real.log ((a : ℝ) * Real.log (Y : ℝ) + Real.log 3) := by
          have hl := Real.log_le_log (by positivity) hnum
          rw [Real.log_mul (by positivity) hpos_den.ne', Real.log_pow, Nat.cast_ofNat] at hl
          linarith
        have hdiv : 6 ≤ (Real.log ((a : ℝ) * Real.log (Y : ℝ) + ((J + 1 : ℕ) : ℝ) * Real.log 3) -
            Real.log ((a : ℝ) * Real.log (Y : ℝ) + Real.log 3)) / Real.log 3 :=
          (le_div_iff₀ hlog3_pos).mpr hlog_ratio
        linarith
    _ ≤ (1 / 2 : ℝ) *
          ∑ j ∈ range J, 1 / ((a : ℝ) * Real.log (Y : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log 3) :=
        mul_le_mul_of_nonneg_left
          (sum_range_inv_linear_ge (by positivity) hlog3_pos J) (by norm_num)
    _ ≤ ∑ j ∈ range J, ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ hblock j
    _ = ∑ p ∈ (range J).biUnion B, (1 : ℝ) / (p : ℝ) := (Finset.sum_biUnion hB_disj).symm
    _ ≤ ∑ p ∈ (Finset.Icc 1 (Y ^ (2187 * a))).filter (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p),
          (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ ↦
          div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- Dyadic Chebyshev prime-reciprocal upper bound on $(Y^a, Y^{2187 a}]$ ($2187 < 2^{12} = 4096$):
for all $Y \ge 243$ and $a \ge 12$, $\sum_{Y^a < p \le Y^{2187 a}} \frac{1}{p} \le 19$. -/
theorem sum_primes_inv_Ioc_le {Y a : ℕ} (hY : 243 ≤ Y) (ha : 12 ≤ a) :
    ∑ p ∈ (Finset.Icc 1 (Y ^ (2187 * a))).filter (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p),
      (1 : ℝ) / (p : ℝ) ≤ 19 := by
  classical
  have hYR : (243 : ℝ) ≤ Y := by exact_mod_cast hY
  have haR : (12 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
  let J : ℕ := ⌊((2186 * a : ℕ) : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ + 1
  have hY_lt_2J : Y ^ (2186 * a) < 2 ^ J := by
    have hlt_log : ((2186 * a : ℕ) : ℝ) * Real.log (Y : ℝ) < (J : ℝ) * Real.log 2 := by
      rw [← div_lt_iff₀ hlog2_pos]
      dsimp [J]; rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (((2186 * a : ℕ) : ℝ) * Real.log (Y : ℝ) / Real.log 2)
    have hexp := Real.exp_lt_exp.mpr hlt_log
    have hL : Real.exp (((2186 * a : ℕ) : ℝ) * Real.log (Y : ℝ)) = ((Y ^ (2186 * a) : ℕ) : ℝ) := by
      rw [← Real.log_pow, Real.exp_log (by positivity), Nat.cast_pow]
    have hR : Real.exp ((J : ℝ) * Real.log 2) = ((2 ^ J : ℕ) : ℝ) := by
      rw [← Real.log_pow, Real.exp_log (by positivity), Nat.cast_pow, Nat.cast_ofNat]
    rw [hL, hR] at hexp
    exact_mod_cast hexp
  have hJm1_le : (((J - 1 : ℕ) : ℝ)) * Real.log 2 ≤ ((2186 * a : ℕ) : ℝ) * Real.log (Y : ℝ) := by
    have h1 : J - 1 = ⌊((2186 * a : ℕ) : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ := rfl
    rw [h1, ← le_div_iff₀ hlog2_pos]
    exact Nat.floor_le (by positivity)
  let B : ℕ → Finset ℕ := fun j ↦
    (Finset.Icc 1 (2 ^ (j + 1) * Y ^ a)).filter (fun p : ℕ ↦ p.Prime ∧ 2 ^ j * Y ^ a < p)
  have hcov : (Finset.Icc 1 (Y ^ (2187 * a))).filter (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p) ⊆
      (range J).biUnion B := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpr, hp_gt⟩
    rcases mem_Icc.mp hpI with ⟨hp1, hp_le⟩
    -- Take maximal `j` with `2^j * Y^a < p` via `Nat.log 2 ((p - 1) / Y ^ a)`
    let q := (p - 1) / Y ^ a
    have hYa_pos : 0 < Y ^ a := pow_pos (by omega) a
    have hq_pos : 1 ≤ q := by
      dsimp [q]; exact (Nat.le_div_iff_mul_le hYa_pos).mpr (by omega)
    let j := Nat.log 2 q
    have h2j_le_q : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hq_lt_2jp1 : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two q
    have hgt_j : 2 ^ j * Y ^ a < p := by
      have : 2 ^ j * Y ^ a ≤ p - 1 := (Nat.le_div_iff_mul_le hYa_pos).mp h2j_le_q
      omega
    have hle_jp1 : p ≤ 2 ^ (j + 1) * Y ^ a := by
      have : ¬ (2 ^ (j + 1) ≤ q) := not_le.mpr hq_lt_2jp1
      rw [Nat.le_div_iff_mul_le hYa_pos] at this
      omega
    have hj_lt_J : j < J := by
      by_contra hge; push Not at hge
      have h1 : 2 ^ J * Y ^ a ≤ 2 ^ j * Y ^ a :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right zero_lt_two hge)
      have h2 : Y ^ (2187 * a) < 2 ^ J * Y ^ a := by
        rw [show 2187 * a = 2186 * a + a by omega, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hY_lt_2J hYa_pos
      omega
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hj_lt_J,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, hle_jp1⟩, hpr, hgt_j⟩⟩
  have hblock : ∀ j : ℕ,
      ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) ≤
        (7 / 5 : ℝ) * (1 / ((a : ℝ) * Real.log (Y : ℝ) + (j : ℝ) * Real.log 2)) := fun j ↦ by
    let Qnat : ℕ := 2 ^ (j + 1) * Y ^ a
    let Q : ℝ := (Qnat : ℝ)
    have hYa_ge : 15500 ≤ (Y ^ a : ℕ) := by
      calc 15500 ≤ 243 ^ 2 := by decide
        _ ≤ 243 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ Y ^ a := Nat.pow_le_pow_left hY a
    have hQ_ge : 15500 ≤ Q := by
      dsimp [Q, Qnat]
      exact_mod_cast hYa_ge.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ 2 zero_lt_two))
    rcases chebyshev_theta_error_bounds hQ_ge with ⟨hth_lo, hth_hi⟩
    have hc_ge := chebyshevConst_ge
    have hBj_eq : B j = (Finset.Icc (1 : ℕ) ⌊Q⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ Q / 2 < (p : ℝ)) := by
      have hfl : ⌊Q⌋₊ = Qnat := Nat.floor_natCast Qnat
      dsimp [B, Q, Qnat]; rw [hfl]
      ext p; simp only [mem_filter]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      constructor <;> intro h
      · rw [div_lt_iff₀ zero_lt_two]
        have hp_gt : ((2 ^ j * Y ^ a : ℕ) : ℝ) < p := by exact_mod_cast h
        have hcast : Q = ((2 ^ j * Y ^ a : ℕ) : ℝ) * 2 := by dsimp [Q, Qnat]; push_cast; rw [pow_succ]; ring
        linarith
      · rw [div_lt_iff₀ zero_lt_two] at h
        have hcast : Q = ((2 ^ j * Y ^ a : ℕ) : ℝ) * 2 := by dsimp [Q, Qnat]; push_cast; rw [pow_succ]; ring
        have : ((2 ^ j * Y ^ a : ℕ) : ℝ) < (p : ℝ) := by linarith
        exact_mod_cast this
    have hsum_log := sum_primes_Ioc_eq_theta_sub (by positivity : (0 : ℝ) ≤ Q / 2) (by linarith : Q / 2 ≤ Q)
    rw [← hBj_eq] at hsum_log
    have hhi := hth_hi Q (by positivity) le_rfl
    have hlo := hth_lo (Q / 2) (by linarith) (by linarith)
    have hlog_le : ∑ p ∈ B j, Real.log (p : ℝ) ≤ (7 / 10 : ℝ) * Q := by
      rw [hsum_log]; nlinarith
    have hlogQ2 : Real.log (Q / 2) = (a : ℝ) * Real.log (Y : ℝ) + (j : ℝ) * Real.log 2 := by
      have hQ2 : Q / 2 = ((2 ^ j * Y ^ a : ℕ) : ℝ) := by
        dsimp [Q, Qnat]; push_cast; rw [pow_succ]; ring
      rw [hQ2, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, add_comm]
    have hlogQ2_pos : 0 < Real.log (Q / 2) := by rw [hlogQ2]; positivity
    have hQ_pos : 0 < Q := by linarith
    have hterm : ((Q / 2) * Real.log (Q / 2)) * ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ B j, Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [hBj_eq] at hp
      rcases mem_filter.mp hp with ⟨_, hpr, hp_gt⟩
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hlp : Real.log (Q / 2) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) hp_gt.le
      have hdiv_le : (Q / 2) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hp_gt.le
      rw [show (Q / 2) * Real.log (Q / 2) * (1 / (p : ℝ)) =
          ((Q / 2) / (p : ℝ)) * Real.log (Q / 2) by ring]
      calc ((Q / 2) / (p : ℝ)) * Real.log (Q / 2) ≤ 1 * Real.log (Q / 2) :=
            mul_le_mul_of_nonneg_right hdiv_le hlogQ2_pos.le
        _ ≤ Real.log (p : ℝ) := by linarith
    rw [← hlogQ2, show (7 / 5 : ℝ) * (1 / Real.log (Q / 2)) =
        ((7 / 10 : ℝ) * Q) / ((Q / 2) * Real.log (Q / 2)) by
      field_simp [hQ_pos.ne', hlogQ2_pos.ne']; ring,
      le_div_iff₀ (by positivity)]
    rw [mul_comm] at hterm
    exact hterm.trans hlog_le
  calc ∑ p ∈ (Finset.Icc 1 (Y ^ (2187 * a))).filter (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p),
        (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (range J).biUnion B, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
          div_nonneg zero_le_one (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ range J, ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) :=
        sum_biUnion_le_sum_of_nonneg _ _ _ fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
    _ ≤ (7 / 5 : ℝ) * ∑ j ∈ range J,
          1 / ((a : ℝ) * Real.log (Y : ℝ) + (j : ℝ) * Real.log 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ hblock j
    _ ≤ 19 := by
        have hJ_pos : 1 ≤ J := by dsimp [J]; omega
        rw [show J = (J - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have hj0 : 1 / ((a : ℝ) * Real.log (Y : ℝ)) ≤ 1 := by
          have : (1 : ℝ) ≤ (a : ℝ) * Real.log (Y : ℝ) := by
            have : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
              have hlt := Real.exp_one_lt_d9
              have he_le : Real.exp 1 ≤ (Y : ℝ) := by linarith
              calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
                _ ≤ Real.log (Y : ℝ) := Real.log_le_log (Real.exp_pos 1) he_le
            nlinarith
          exact (div_le_one (by positivity)).mpr this
        have hrest := sum_range_inv_linear_le (u₀ := (a : ℝ) * Real.log (Y : ℝ))
          (by positivity) hlog2_pos (J - 1)
        have hnum_le : (a : ℝ) * Real.log (Y : ℝ) + ((J - 1 : ℕ) : ℝ) * Real.log 2 ≤
            (2 : ℝ) ^ 12 * ((a : ℝ) * Real.log (Y : ℝ)) := by
          have h1 : ((2186 * a : ℕ) : ℝ) = 2186 * (a : ℝ) := by push_cast; ring
          rw [h1] at hJm1_le
          have h2 : (2 : ℝ) ^ 12 = 4096 := by norm_num
          rw [h2]; nlinarith
        have hlog_diff : (Real.log ((a : ℝ) * Real.log (Y : ℝ) + ((J - 1 : ℕ) : ℝ) * Real.log 2) -
            Real.log ((a : ℝ) * Real.log (Y : ℝ))) / Real.log 2 ≤ 12 := by
          rw [div_le_iff₀ hlog2_pos]
          have hl := Real.log_le_log (by positivity) hnum_le
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hl
          linarith
        nlinarith

private theorem sum_primes_inv_mod_block_le {Y a γ h r₀ : ℕ}
    (hY : 243 ≤ Y) (hh1 : 1 ≤ h) (hh_le : h ≤ Y ^ γ) (hγa : γ + 2 ≤ a) (j : ℕ) :
    ∑ p ∈ (Finset.Icc 1 (3 ^ (j + 1) * Y ^ a)).filter
        (fun p : ℕ ↦ p.Prime ∧ 3 ^ j * Y ^ a < p ∧ p % h = r₀ % h),
      (1 : ℝ) / (p : ℝ) ≤
      (6 / (h.totient : ℝ)) *
        (1 / (((a - γ - 1 : ℕ) : ℝ) * Real.log (Y : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log 3)) +
      6 / ((h.totient : ℝ) * (Y : ℝ)) := by
  classical
  have hYR : (243 : ℝ) ≤ Y := by exact_mod_cast hY
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
  have htot_pos : (0 : ℝ) < h.totient := by exact_mod_cast Nat.totient_pos.mpr hh1
  let B : ℕ → Finset ℕ := fun j ↦
    (Finset.Icc 1 (3 ^ (j + 1) * Y ^ a)).filter
      (fun p : ℕ ↦ p.Prime ∧ 3 ^ j * Y ^ a < p ∧ p % h = r₀ % h)
  change ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) ≤ _

  let Qnat : ℕ := 3 ^ (j + 1) * Y ^ a
  let Q : ℝ := (Qnat : ℝ)
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh1
  have hYa_gt_h : h * Y ≤ Y ^ a := by
    calc h * Y ≤ Y ^ γ * Y ^ 1 := by rw [pow_one]; exact Nat.mul_le_mul_right Y hh_le
      _ = Y ^ (γ + 1) := (pow_add Y γ 1).symm
      _ ≤ Y ^ a := Nat.pow_le_pow_right (by omega) (by omega)
  have hQ_ge_3hY : 3 * (h : ℝ) * (Y : ℝ) ≤ Q := by
    dsimp [Q, Qnat]
    have hnat : 3 * h * Y ≤ 3 ^ (j + 1) * Y ^ a := by
      calc 3 * h * Y = 3 ^ 1 * (h * Y) := by ring
        _ ≤ 3 ^ 1 * Y ^ a := Nat.mul_le_mul_left _ hYa_gt_h
        _ ≤ 3 ^ (j + 1) * Y ^ a :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast hnat
  let W : ℝ := Q / ((h : ℝ) * (Y : ℝ))
  have hW_ge3 : 3 ≤ W := by
    dsimp [W]; rw [le_div_iff₀ (by positivity)]; linarith
  let z : ℕ := ⌊Real.sqrt W⌋₊
  have hz1 : 1 ≤ z := by
    dsimp [z]; rw [Nat.one_le_floor_iff, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hz_sq_le : (z : ℝ) ^ 2 ≤ W := by
    have hz_le : (z : ℝ) ≤ Real.sqrt W := Nat.floor_le (Real.sqrt_nonneg W)
    calc (z : ℝ) ^ 2 ≤ (Real.sqrt W) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le 2
      _ = W := Real.sq_sqrt (by linarith)
  have hz_add_sq_gt : W < ((z : ℝ) + 1) ^ 2 := by
    have hgt : Real.sqrt W < (z : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt W)
    calc W = (Real.sqrt W) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ < ((z : ℝ) + 1) ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg W) (by decide)
  have hlog_z : (1 / 2 : ℝ) *
      (((a - γ - 1 : ℕ) : ℝ) * Real.log (Y : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log 3) ≤
      Real.log ((z : ℝ) + 1) := by
    have hW_ge_pow : ((3 ^ (j + 1) * Y ^ (a - γ - 1) : ℕ) : ℝ) ≤ W := by
      dsimp [W, Q, Qnat]
      rw [le_div_iff₀ (by positivity)]
      have hnat : (3 ^ (j + 1) * Y ^ (a - γ - 1)) * (h * Y) ≤ 3 ^ (j + 1) * Y ^ a := by
        calc (3 ^ (j + 1) * Y ^ (a - γ - 1)) * (h * Y)
            ≤ (3 ^ (j + 1) * Y ^ (a - γ - 1)) * (Y ^ γ * Y) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right Y hh_le)
          _ = 3 ^ (j + 1) * (Y ^ (a - γ - 1) * Y ^ γ * Y ^ 1) := by rw [pow_one]; ring
          _ = 3 ^ (j + 1) * Y ^ a := by
              rw [← pow_add, ← pow_add]; congr 2; omega
      exact_mod_cast hnat
    have hl1 := Real.log_le_log (by positivity) (hW_ge_pow.trans hz_add_sq_gt.le)
    rw [Real.log_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl1
    linarith
  -- Bound `(B j).card` by `linearFormsPrimeCount 1 (fun _ ↦ h) (fun _ ↦ (r₀ % h : ℤ)) (Q / h)`
  have hcard_le : ((B j).card : ℝ) ≤
      (linearFormsPrimeCount 1 (fun _ ↦ (h : ℤ)) (fun _ ↦ ((r₀ % h : ℕ) : ℤ)) (Q / (h : ℝ)) : ℝ) := by
    norm_cast
    rw [linearFormsPrimeCount]
    refine Finset.card_le_card_of_injOn (fun p ↦ p / h) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · rcases mem_filter.mp hp with ⟨hpI, hpr, hp_gt, hmod⟩
      have hp_le : p ≤ Qnat := (mem_Icc.mp hpI).2
      have hp_gt_h : h < p := by
        calc h ≤ h * Y := Nat.le_mul_of_pos_right h (by omega)
          _ ≤ Y ^ a := hYa_gt_h
          _ ≤ 3 ^ j * Y ^ a := Nat.le_mul_of_pos_left _ (Nat.one_le_pow j 3 (by decide))
          _ < p := hp_gt
      have hn1 : 1 ≤ p / h := (Nat.le_div_iff_mul_le hh1).mpr (by omega)
      have hn_le : p / h ≤ ⌊Q / (h : ℝ)⌋₊ := by
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hh_pos]
        have : (p / h) * h ≤ Qnat := (Nat.div_mul_le_self p h).trans hp_le
        dsimp [Q]; exact_mod_cast this
      rw [Finset.mem_coe, mem_linearFormsPrimeFinset_iff]
      refine ⟨⟨hn1, hn_le⟩, fun _ ↦ ⟨p, hpr, ?_⟩⟩
      have hdiv_mod : h * (p / h) + r₀ % h = p := by
        rw [← hmod]; exact Nat.div_add_mod p h
      exact_mod_cast hdiv_mod
    · have hm1 := (mem_filter.mp hp₁).2.2.2
      have hm2 := (mem_filter.mp hp₂).2.2.2
      have h1 := Nat.div_add_mod p₁ h
      have h2 := Nat.div_add_mod p₂ h
      dsimp at heq
      rw [heq, hm1, ← hm2] at h1
      exact h1.symm.trans h2
  have hsieve := linearFormsPrimeCount_one_le_of_cutoff hh1 ((r₀ % h : ℕ) : ℤ)
    (by positivity : 0 ≤ Q / (h : ℝ)) hz1
  have htot_le_h : (h.totient : ℝ) ≤ h := by exact_mod_cast Nat.totient_le h
  have hQ_pos : 0 < Q := by positivity
  have hsum_card : ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) ≤ (3 / Q) * ((B j).card : ℝ) := by
    calc ∑ p ∈ B j, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ B j, (3 / Q) := Finset.sum_le_sum fun p hp ↦ by
          rcases mem_filter.mp hp with ⟨_, hpr, hp_gt, _⟩
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
          have hQ3 : Q / 3 < (p : ℝ) := by
            rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
            have hp_gt' : ((3 ^ j * Y ^ a : ℕ) : ℝ) < p := by exact_mod_cast hp_gt
            have hcast : Q = ((3 ^ j * Y ^ a : ℕ) : ℝ) * 3 := by
              dsimp [Q, Qnat]; push_cast; rw [pow_succ]; ring
            linarith
          rw [div_le_div_iff₀ hp_pos hQ_pos]; linarith
      _ = (3 / Q) * ((B j).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain1 : ((h : ℝ) / h.totient) * ((Q / (h : ℝ)) / Real.log ((z : ℝ) + 1)) =
      Q / ((h.totient : ℝ) * Real.log ((z : ℝ) + 1)) := by
    field_simp [hh_pos.ne', htot_pos.ne']
  have hrem : (z : ℝ) + (z : ℝ) ^ 2 ≤ 2 * W := by
    have hz1' : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    have : (z : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
    linarith
  have hdenom_pos : 0 < ((a - γ - 1 : ℕ) : ℝ) * Real.log (Y : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log 3 := by
    positivity
  have hlog_z_pos : 0 < Real.log ((z : ℝ) + 1) := lt_of_lt_of_le (by positivity) hlog_z
  have h1 : (3 / Q) * (Q / ((h.totient : ℝ) * Real.log ((z : ℝ) + 1))) ≤
      (6 / (h.totient : ℝ)) *
        (1 / (((a - γ - 1 : ℕ) : ℝ) * Real.log (Y : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log 3)) := by
    have hlhs : (3 / Q) * (Q / ((h.totient : ℝ) * Real.log ((z : ℝ) + 1))) =
        3 / ((h.totient : ℝ) * Real.log ((z : ℝ) + 1)) := by
      field_simp [hQ_pos.ne', htot_pos.ne', hlog_z_pos.ne']
    have hrhs : (6 / (h.totient : ℝ)) *
        (1 / (((a - γ - 1 : ℕ) : ℝ) * Real.log (Y : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log 3)) =
        3 / ((h.totient : ℝ) * ((1 / 2 : ℝ) *
          (((a - γ - 1 : ℕ) : ℝ) * Real.log (Y : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log 3))) := by
      field_simp [htot_pos.ne', hdenom_pos.ne']; ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hlog_z htot_pos.le)
  have h2 : (3 / Q) * (2 * W) ≤ 6 / ((h.totient : ℝ) * (Y : ℝ)) := by
    have hlhs : (3 / Q) * (2 * W) = 6 / ((h : ℝ) * (Y : ℝ)) := by
      dsimp [W]; field_simp [hQ_pos.ne', hh_pos.ne', show (Y : ℝ) ≠ 0 by positivity]; ring
    rw [hlhs]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right htot_le_h (by positivity))
  have hcard_sieve : ((B j).card : ℝ) ≤
      Q / ((h.totient : ℝ) * Real.log ((z : ℝ) + 1)) + 2 * W := by
    linarith [hcard_le, hsieve, hmain1, hrem]
  have hmul_sieve := mul_le_mul_of_nonneg_left hcard_sieve (by positivity : 0 ≤ 3 / Q)
  linarith

/-- Uniform triadic Selberg arithmetic-progression prime-reciprocal bound:
if $1 \le h \le Y^\gamma$, $\gamma + 2 \le a < b$, $b - \gamma \le 6561 (a - \gamma - 1)$, and
$Y \ge \max(243, (12 b)^2)$, then for every residue $r_0$,
$$\sum_{\substack{Y^a < p \le Y^b \\ p \text{ prime}, \, p \equiv r_0 \pmod h}} \frac{1}{p} \le \frac{50}{\varphi(h)}.$$ -/
theorem sum_primes_inv_mod_Ioc_le {Y a b γ h r₀ : ℕ}
    (hY : 243 ≤ Y) (hYb : (12 * b) ^ 2 ≤ Y) (hh1 : 1 ≤ h) (hh_le : h ≤ Y ^ γ)
    (hγa : γ + 2 ≤ a) (hab : a < b) (hratio : b - γ ≤ 6561 * (a - γ - 1)) :
    ∑ p ∈ (Finset.Icc 1 (Y ^ b)).filter (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ p % h = r₀ % h),
      (1 : ℝ) / (p : ℝ) ≤ 50 / (h.totient : ℝ) := by
  classical
  have hYR : (243 : ℝ) ≤ Y := by exact_mod_cast hY
  have hlog3_ge : (23 / 21 : ℝ) ≤ Real.log 3 := log_three_ge
  have hlog3_pos : 0 < Real.log 3 := by linarith
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
  have htot_pos : (0 : ℝ) < h.totient := by exact_mod_cast Nat.totient_pos.mpr hh1
  let J : ℕ := ⌊((b - a : ℕ) : ℝ) * Real.log (Y : ℝ) / Real.log 3⌋₊ + 1
  have hY_lt_3J : Y ^ (b - a) < 3 ^ J := by
    have hlt_log : ((b - a : ℕ) : ℝ) * Real.log (Y : ℝ) < (J : ℝ) * Real.log 3 := by
      rw [← div_lt_iff₀ hlog3_pos]; dsimp [J]; push_cast
      exact Nat.lt_floor_add_one (((b - a : ℕ) : ℝ) * Real.log (Y : ℝ) / Real.log 3)
    have hexp := Real.exp_lt_exp.mpr hlt_log
    have hL : Real.exp (((b - a : ℕ) : ℝ) * Real.log (Y : ℝ)) = ((Y ^ (b - a) : ℕ) : ℝ) := by
      rw [← Real.log_pow, Real.exp_log (by positivity), Nat.cast_pow]
    have hR : Real.exp ((J : ℝ) * Real.log 3) = ((3 ^ J : ℕ) : ℝ) := by
      rw [← Real.log_pow, Real.exp_log (by positivity), Nat.cast_pow, Nat.cast_ofNat]
    rw [hL, hR] at hexp; exact_mod_cast hexp
  have hJm1_le : (((J - 1 : ℕ) : ℝ)) * Real.log 3 ≤ ((b - a : ℕ) : ℝ) * Real.log (Y : ℝ) := by
    have h1 : J - 1 = ⌊((b - a : ℕ) : ℝ) * Real.log (Y : ℝ) / Real.log 3⌋₊ := rfl
    rw [h1, ← le_div_iff₀ hlog3_pos]; exact Nat.floor_le (by positivity)
  let B : ℕ → Finset ℕ := fun j ↦
    (Finset.Icc 1 (3 ^ (j + 1) * Y ^ a)).filter
      (fun p : ℕ ↦ p.Prime ∧ 3 ^ j * Y ^ a < p ∧ p % h = r₀ % h)
  have hcov : (Finset.Icc 1 (Y ^ b)).filter
      (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ p % h = r₀ % h) ⊆ (range J).biUnion B := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpr, hp_gt, hmod⟩
    rcases mem_Icc.mp hpI with ⟨hp1, hp_le⟩
    let q := (p - 1) / Y ^ a
    have hYa_pos : 0 < Y ^ a := pow_pos (by omega) a
    have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hYa_pos).mpr (by omega)
    let j := Nat.log 3 q
    have h3j_le_q : 3 ^ j ≤ q := Nat.pow_log_le_self 3 (by omega)
    have hq_lt_3jp1 : q < 3 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) q
    have hgt_j : 3 ^ j * Y ^ a < p := by
      have : 3 ^ j * Y ^ a ≤ p - 1 := (Nat.le_div_iff_mul_le hYa_pos).mp h3j_le_q
      omega
    have hle_jp1 : p ≤ 3 ^ (j + 1) * Y ^ a := by
      have : ¬ (3 ^ (j + 1) ≤ q) := not_le.mpr hq_lt_3jp1
      rw [Nat.le_div_iff_mul_le hYa_pos] at this; omega
    have hj_lt_J : j < J := by
      by_contra hge; push Not at hge
      have h1 : 3 ^ J * Y ^ a ≤ 3 ^ j * Y ^ a :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hge)
      have h2 : Y ^ b < 3 ^ J * Y ^ a := by
        rw [show b = (b - a) + a by omega, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hY_lt_3J hYa_pos
      omega
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hj_lt_J,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, hle_jp1⟩, hpr, hgt_j, hmod⟩⟩
  have hblock : ∀ j : ℕ,
      ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) ≤
        (6 / (h.totient : ℝ)) *
          (1 / (((a - γ - 1 : ℕ) : ℝ) * Real.log (Y : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log 3)) +
        6 / ((h.totient : ℝ) * (Y : ℝ)) :=
    fun j ↦ sum_primes_inv_mod_block_le hY hh1 hh_le hγa j
  calc ∑ p ∈ (Finset.Icc 1 (Y ^ b)).filter (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ p % h = r₀ % h),
        (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (range J).biUnion B, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
          div_nonneg zero_le_one (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ range J, ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) :=
        sum_biUnion_le_sum_of_nonneg _ _ _ fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
    _ ≤ (6 / (h.totient : ℝ)) *
          (∑ j ∈ range J,
            1 / (((a - γ - 1 : ℕ) : ℝ) * Real.log (Y : ℝ) + ((j + 1 : ℕ) : ℝ) * Real.log 3)) +
        (J : ℝ) * (6 / ((h.totient : ℝ) * (Y : ℝ))) := by
        calc ∑ j ∈ range J, ∑ p ∈ B j, (1 : ℝ) / (p : ℝ)
            ≤ ∑ j ∈ range J,
                ((6 / (h.totient : ℝ)) *
                  (1 / (((a - γ - 1 : ℕ) : ℝ) * Real.log (Y : ℝ) +
                    ((j + 1 : ℕ) : ℝ) * Real.log 3)) +
                6 / ((h.totient : ℝ) * (Y : ℝ))) :=
              Finset.sum_le_sum fun j _ ↦ hblock j
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul]
    _ ≤ 50 / (h.totient : ℝ) := by
        have haγ_pos : 1 ≤ a - γ - 1 := by omega
        set u₀ : ℝ := ((a - γ - 1 : ℕ) : ℝ) * Real.log (Y : ℝ)
        have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
        have htele := sum_range_inv_linear_le hu₀_pos hlog3_pos J
        have hJ_log : (J : ℝ) * Real.log 3 ≤ ((b - a : ℕ) : ℝ) * Real.log (Y : ℝ) + Real.log 3 := by
          have : (J : ℝ) = ((J - 1 : ℕ) : ℝ) + 1 := by
            have : 1 ≤ J := by dsimp [J]; omega
            exact_mod_cast (Nat.sub_add_cancel this).symm
          rw [this]; nlinarith
        have hnum_le : u₀ + (J : ℝ) * Real.log 3 ≤ (3 : ℝ) ^ 8 * u₀ := by
          have h1 : u₀ + ((b - a : ℕ) : ℝ) * Real.log (Y : ℝ) = ((b - γ - 1 : ℕ) : ℝ) * Real.log (Y : ℝ) := by
            dsimp [u₀]
            have : (a - γ - 1) + (b - a) = b - γ - 1 := by omega
            rw [← add_mul, ← Nat.cast_add, this]
          have h2 : Real.log 3 ≤ Real.log (Y : ℝ) :=
            Real.log_le_log (by norm_num) (by linarith)
          have h3 : ((b - γ - 1 : ℕ) : ℝ) + 1 ≤ ((b - γ : ℕ) : ℝ) := by
            have : (b - γ - 1) + 1 = b - γ := by omega
            exact_mod_cast this.le
          have h4 : ((b - γ : ℕ) : ℝ) ≤ 6561 * ((a - γ - 1 : ℕ) : ℝ) := by exact_mod_cast hratio
          have h38 : (3 : ℝ) ^ 8 = 6561 := by norm_num
          rw [h38]; dsimp [u₀] at h1 ⊢; nlinarith
        have hlog_diff : (Real.log (u₀ + (J : ℝ) * Real.log 3) - Real.log u₀) / Real.log 3 ≤ 8 := by
          rw [div_le_iff₀ hlog3_pos]
          have hl := Real.log_le_log (by positivity) hnum_le
          rw [Real.log_mul (by positivity) hu₀_pos.ne', Real.log_pow, Nat.cast_ofNat] at hl
          linarith
        have hsum8 : ∑ j ∈ range J, 1 / (u₀ + ((j + 1 : ℕ) : ℝ) * Real.log 3) ≤ 8 :=
          htele.trans hlog_diff
        have hlogY_sqrt : Real.log (Y : ℝ) ≤ 2 * Real.sqrt (Y : ℝ) := by
          have hs_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr (by linarith)
          have hl := Real.log_le_sub_one_of_pos hs_pos
          have hsq : Real.log (Y : ℝ) = 2 * Real.log (Real.sqrt (Y : ℝ)) := by
            conv_lhs => rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ Y), Real.log_pow, Nat.cast_ofNat]
          linarith
        have h6J_le : 6 * (J : ℝ) ≤ 2 * (Y : ℝ) := by
          have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
          have hba_le : ((b - a : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b a
          have h12b_sqrt : 12 * (b : ℝ) ≤ Real.sqrt (Y : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 12 * (b : ℝ))]
            exact Real.sqrt_le_sqrt (by exact_mod_cast hYb)
          have hsqY : Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) := Real.mul_self_sqrt (by linarith)
          have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by linarith [hlog3_ge]
          have hJ_le : (J : ℝ) ≤ (b : ℝ) * (2 * Real.sqrt (Y : ℝ)) + 1 := by
            have hdiv_le : ((b - a : ℕ) : ℝ) * Real.log (Y : ℝ) / Real.log 3 ≤
                ((b - a : ℕ) : ℝ) * Real.log (Y : ℝ) :=
              div_le_self (by positivity) hlog3_ge1
            have hfl_le : (J : ℝ) ≤ ((b - a : ℕ) * Real.log (Y : ℝ) / Real.log 3) + 1 := by
              dsimp [J]; push_cast
              linarith [Nat.floor_le (by positivity : 0 ≤ ((b - a : ℕ) : ℝ) * Real.log (Y : ℝ) / Real.log 3)]
            nlinarith [Real.sqrt_nonneg (Y : ℝ)]
          nlinarith [Real.sqrt_nonneg (Y : ℝ)]
        have hrem_term : (J : ℝ) * (6 / ((h.totient : ℝ) * (Y : ℝ))) ≤ 2 / (h.totient : ℝ) := by
          rw [show (J : ℝ) * (6 / ((h.totient : ℝ) * (Y : ℝ))) =
              (6 * (J : ℝ)) / ((h.totient : ℝ) * (Y : ℝ)) by ring,
            div_le_div_iff₀ (by positivity) htot_pos]
          nlinarith
        have hmain_term : (6 / (h.totient : ℝ)) *
            (∑ j ∈ range J, 1 / (u₀ + ((j + 1 : ℕ) : ℝ) * Real.log 3)) ≤ 48 / (h.totient : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hsum8 (by positivity : 0 ≤ 6 / (h.totient : ℝ))
          have h2 : (6 / (h.totient : ℝ)) * 8 = 48 / (h.totient : ℝ) := by ring
          linarith
        have hadd50 : 48 / (h.totient : ℝ) + 2 / (h.totient : ℝ) = 50 / (h.totient : ℝ) := by ring
        linarith

/-! ### 2. Polynomial root bounds mod squarefree $m$ and prime-reciprocal $\mathcal{B}$-averaging -/

private def modQuadRootCount (A B C : ℤ) (n : ℕ) : ℕ :=
  ((range n).filter (fun x : ℕ ↦ (n : ℤ) ∣ A * (x : ℤ) ^ 2 + B * (x : ℤ) + C)).card

private lemma modQuadRootCount_eq_zmod {A B C : ℤ} {n : ℕ} [NeZero n] :
    modQuadRootCount A B C n =
      ((Finset.univ : Finset (ZMod n)).filter
        (fun z : ZMod n ↦ (A : ZMod n) * z ^ 2 + (B : ZMod n) * z + (C : ZMod n) = 0)).card := by
  classical
  dsimp [modQuadRootCount]
  refine Finset.card_bij (fun x _ ↦ (x : ZMod n)) ?_ ?_ ?_
  · intro x hx
    have hdvd := (mem_filter.mp hx).2
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ n] at hdvd
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    push_cast at hdvd; exact hdvd
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁ < n := mem_range.mp (mem_filter.mp hx₁).1
    have h2 : x₂ < n := mem_range.mp (mem_filter.mp hx₂).1
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  · intro z hz
    refine ⟨z.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt z), ?_⟩, ZMod.natCast_zmod_val z⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ n]
    push_cast
    rw [ZMod.natCast_zmod_val z]
    exact (mem_filter.mp hz).2

private lemma card_quad_roots_zmod_prime_le {A B C : ℤ} {p : ℕ} [Fact p.Prime]
    (hprim : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B ∧ (p : ℤ) ∣ C)) :
    ((Finset.univ : Finset (ZMod p)).filter
      (fun z : ZMod p ↦ (A : ZMod p) * z ^ 2 + (B : ZMod p) * z + (C : ZMod p) = 0)).card ≤ 2 ∧
    (A = 0 → ((Finset.univ : Finset (ZMod p)).filter
      (fun z : ZMod p ↦ (A : ZMod p) * z ^ 2 + (B : ZMod p) * z + (C : ZMod p) = 0)).card ≤ 1) := by
  classical
  have hp : p.Prime := Fact.out
  have hzero_iff : ∀ N : ℤ, (N : ZMod p) = 0 ↔ (p : ℤ) ∣ N := fun N ↦
    ZMod.intCast_zmod_eq_zero_iff_dvd N p
  constructor
  · by_cases hp2 : p = 2
    · exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, ZMod.card, hp2])
    · have h2_ne0 : (2 : ZMod p) ≠ 0 := by
        rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one)
      by_cases hAB : (A : ZMod p) = 0 ∧ (B : ZMod p) = 0
      · have hC0 : (C : ZMod p) ≠ 0 := fun hC ↦
          hprim ⟨(hzero_iff A).mp hAB.1, (hzero_iff B).mp hAB.2, (hzero_iff C).mp hC⟩
        have hemp : (Finset.univ : Finset (ZMod p)).filter
            (fun z : ZMod p ↦ (A : ZMod p) * z ^ 2 + (B : ZMod p) * z + (C : ZMod p) = 0) = ∅ := by
          ext z; simp [hAB.1, hAB.2, hC0]
        rw [hemp]; simp
      · let P : Polynomial (ZMod p) :=
          Polynomial.C (A : ZMod p) * Polynomial.X ^ 2 +
            Polynomial.C (B : ZMod p) * Polynomial.X + Polynomial.C (C : ZMod p)
        have hP_ne0 : P ≠ 0 := by
          intro h0
          have he0 : P.eval 0 = 0 := by rw [h0, Polynomial.eval_zero]
          have he1 : P.eval 1 = 0 := by rw [h0, Polynomial.eval_zero]
          have hem1 : P.eval (-1) = 0 := by rw [h0, Polynomial.eval_zero]
          simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X] at he0 he1 hem1
          have hC : (C : ZMod p) = 0 := by simpa using he0
          rw [hC, add_zero] at he1 hem1
          have h2A : (2 : ZMod p) * (A : ZMod p) = 0 := by
            calc (2 : ZMod p) * (A : ZMod p)
                = ((A : ZMod p) * 1 ^ 2 + (B : ZMod p) * 1) +
                    ((A : ZMod p) * (-1) ^ 2 + (B : ZMod p) * (-1)) := by ring
              _ = 0 + 0 := by rw [he1, hem1]
              _ = 0 := add_zero 0
          have h2B : (2 : ZMod p) * (B : ZMod p) = 0 := by
            calc (2 : ZMod p) * (B : ZMod p)
                = ((A : ZMod p) * 1 ^ 2 + (B : ZMod p) * 1) -
                    ((A : ZMod p) * (-1) ^ 2 + (B : ZMod p) * (-1)) := by ring
              _ = 0 - 0 := by rw [he1, hem1]
              _ = 0 := sub_zero 0
          exact hAB ⟨(mul_eq_zero.mp h2A).resolve_left h2_ne0,
            (mul_eq_zero.mp h2B).resolve_left h2_ne0⟩
        have hdeg : P.natDegree ≤ 2 := by
          dsimp [P]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact Polynomial.natDegree_C_mul_X_pow_le _ 2
          · have hdeg1 : (Polynomial.C (B : ZMod p) * Polynomial.X).natDegree ≤ 1 := by
              simpa using Polynomial.natDegree_C_mul_X_pow_le (B : ZMod p) 1
            exact hdeg1.trans (by decide)
        have hsub : (Finset.univ : Finset (ZMod p)).filter
            (fun z : ZMod p ↦ (A : ZMod p) * z ^ 2 + (B : ZMod p) * z + (C : ZMod p) = 0) ⊆
            P.roots.toFinset := by
          intro z hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
          have hval := (mem_filter.mp hz).2
          simpa [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X] using hval
        calc ((Finset.univ : Finset (ZMod p)).filter _).card
            ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ 2 := hdeg
  · intro hA0
    by_cases hB0 : (B : ZMod p) = 0
    · have hC0 : (C : ZMod p) ≠ 0 := fun hC ↦
        hprim ⟨hA0 ▸ dvd_zero _, (hzero_iff B).mp hB0, (hzero_iff C).mp hC⟩
      have hemp : (Finset.univ : Finset (ZMod p)).filter
          (fun z : ZMod p ↦ (A : ZMod p) * z ^ 2 + (B : ZMod p) * z + (C : ZMod p) = 0) = ∅ := by
        ext z; simp [hA0, hB0, hC0]
      rw [hemp]; simp
    · have hsub : (Finset.univ : Finset (ZMod p)).filter
          (fun z : ZMod p ↦ (A : ZMod p) * z ^ 2 + (B : ZMod p) * z + (C : ZMod p) = 0) ⊆
          {-(C : ZMod p) * (B : ZMod p)⁻¹} := by
        intro z hz
        have hval := (mem_filter.mp hz).2
        simp only [hA0, Int.cast_zero, zero_mul, zero_add] at hval
        rw [mem_singleton]
        have hmul : (B : ZMod p) * z = -(C : ZMod p) := eq_neg_of_add_eq_zero_left hval
        calc z = ((B : ZMod p)⁻¹ * (B : ZMod p)) * z := by rw [inv_mul_cancel₀ hB0, one_mul]
          _ = (B : ZMod p)⁻¹ * ((B : ZMod p) * z) := mul_assoc _ _ _
          _ = -(C : ZMod p) * (B : ZMod p)⁻¹ := by rw [hmul]; ring
      exact (Finset.card_le_card hsub).trans (by simp)

private lemma card_quad_roots_zmod_mul {A B C : ℤ} {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : m.Coprime n) :
    ((Finset.univ : Finset (ZMod (m * n))).filter
      (fun z : ZMod (m * n) ↦
        (A : ZMod (m * n)) * z ^ 2 + (B : ZMod (m * n)) * z + (C : ZMod (m * n)) = 0)).card =
    ((Finset.univ : Finset (ZMod m)).filter
      (fun z : ZMod m ↦ (A : ZMod m) * z ^ 2 + (B : ZMod m) * z + (C : ZMod m) = 0)).card *
    ((Finset.univ : Finset (ZMod n)).filter
      (fun z : ZMod n ↦ (A : ZMod n) * z ^ 2 + (B : ZMod n) * z + (C : ZMod n) = 0)).card := by
  classical
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun z _ ↦ e z) ?_ ?_ ?_
  · intro z hz
    have hval := (mem_filter.mp hz).2
    have he0 : e ((A : ZMod (m * n)) * (z * z) + (B : ZMod (m * n)) * z + (C : ZMod (m * n))) = 0 := by
      rw [← sq z, hval, map_zero]
    simp only [map_add, map_mul, map_intCast] at he0
    have hfst := congrArg Prod.fst he0
    have hsnd := congrArg Prod.snd he0
    simp only [Prod.fst_add, Prod.fst_mul, ← sq, Prod.snd_add, Prod.snd_mul] at hfst hsnd
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hfst⟩,
      mem_filter.mpr ⟨mem_univ _, hsnd⟩⟩
  · intro z₁ _ z₂ _ heq; exact e.injective heq
  · rintro ⟨u, v⟩ huv
    rcases mem_product.mp huv with ⟨hu, hv⟩
    let z := e.symm (u, v)
    have hez : e z = (u, v) := e.apply_symm_apply (u, v)
    refine ⟨z, mem_filter.mpr ⟨mem_univ _, ?_⟩, hez⟩
    apply e.injective
    rw [map_zero, sq]
    simp only [map_add, map_mul, map_intCast, hez]
    ext
    · simpa [← sq] using (mem_filter.mp hu).2
    · simpa [← sq] using (mem_filter.mp hv).2

/-- Root count bound modulo any squarefree integer $m \ge 1$ for $Q(x) = A x^2 + B x + C$ whose
coefficients share no prime divisor of $m$: at most $2^{\omega(m)}$ roots in `[0, m)`, and at most
$1$ when $A = 0$. -/
theorem card_quad_roots_mod_le {A B C : ℤ} {m : ℕ} (hm : 1 ≤ m) (hsq : Squarefree m)
    (hprim : ∀ p ∈ m.primeFactors, ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B ∧ (p : ℤ) ∣ C)) :
    ((range m).filter
      (fun x : ℕ ↦ (m : ℤ) ∣ A * (x : ℤ) ^ 2 + B * (x : ℤ) + C)).card ≤
        2 ^ m.primeFactors.card ∧
    (A = 0 → ((range m).filter
      (fun x : ℕ ↦ (m : ℤ) ∣ A * (x : ℤ) ^ 2 + B * (x : ℤ) + C)).card ≤ 1) := by
  classical
  change modQuadRootCount A B C m ≤ 2 ^ m.primeFactors.card ∧
    (A = 0 → modQuadRootCount A B C m ≤ 1)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1_eq : m = 1
    · subst hm1_eq
      dsimp [modQuadRootCount]
      exact ⟨(Finset.card_filter_le _ _).trans (by simp),
        fun _ ↦ (Finset.card_filter_le _ _).trans (by simp)⟩
    · have hm2 : 2 ≤ m := by omega
      let p := m.minFac
      let k := m / p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hm_eq : p * k = m := Nat.mul_div_cancel' hp_dvd
      have hk_lt : k < m := Nat.div_lt_self (by omega) hp.one_lt
      have hk1 : 1 ≤ k :=
        Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hm_eq; omega
      have hsq_k : Squarefree k := fun x hx ↦ hsq x (hx.trans ⟨p, by rw [← hm_eq]; ring⟩)
      have hcop : p.Coprime k := by
        rw [hp.coprime_iff_not_dvd]
        intro hpk
        rcases hpk with ⟨t, hkt⟩
        have hpp : p * p ∣ m := ⟨t, by rw [← hm_eq, hkt]; ring⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hp_mem : p ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩
      have hk_prim : ∀ q ∈ k.primeFactors, ¬ ((q : ℤ) ∣ A ∧ (q : ℤ) ∣ B ∧ (q : ℤ) ∣ C) := by
        intro q hq
        refine hprim q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, ?_, by omega⟩)
        rw [← hm_eq]
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) p
      have hpf_eq : m.primeFactors = {p} ∪ k.primeFactors := by
        ext q
        simp only [Nat.mem_primeFactors, mem_union, mem_singleton,
          show m ≠ 0 by omega, show k ≠ 0 by omega, ne_eq, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hq, hqm⟩
          rw [← hm_eq] at hqm
          rcases hq.dvd_mul.mp hqm with hqp | hqk
          · exact Or.inl ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm
          · exact Or.inr ⟨hq, hqk⟩
        · rintro (rfl | ⟨hq, hqk⟩)
          · exact ⟨hp, hp_dvd⟩
          · exact ⟨hq, by rw [← hm_eq]; exact dvd_mul_of_dvd_right hqk p⟩
      have hdisj_pk : Disjoint ({p} : Finset ℕ) k.primeFactors := by
        rw [Finset.disjoint_singleton_left]
        intro hpk
        exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hpk)
      have hcard_pf : m.primeFactors.card = k.primeFactors.card + 1 := by
        rw [hpf_eq, Finset.card_union_of_disjoint hdisj_pk, Finset.card_singleton, add_comm]
      have : Fact p.Prime := ⟨hp⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero k := ⟨by omega⟩
      have : NeZero (p * k) := ⟨by omega⟩
      have hmul_cnt : modQuadRootCount A B C m =
          modQuadRootCount A B C p * modQuadRootCount A B C k := by
        rw [← hm_eq, modQuadRootCount_eq_zmod, modQuadRootCount_eq_zmod,
          modQuadRootCount_eq_zmod]
        exact card_quad_roots_zmod_mul hcop
      rcases card_quad_roots_zmod_prime_le (hprim p hp_mem) with ⟨hp_le2, hp_le1⟩
      rw [← modQuadRootCount_eq_zmod] at hp_le2 hp_le1
      rcases ih k hk_lt hk1 hsq_k hk_prim with ⟨hk_le2, hk_le1⟩
      rw [hmul_cnt, hcard_pf, pow_succ']
      exact ⟨Nat.mul_le_mul hp_le2 hk_le2,
        fun hA0 ↦ by simpa using Nat.mul_le_mul (hp_le1 hA0) (hk_le1 hA0)⟩

/-! ### 3. Large-divisor tail and polynomial prime-reciprocal $\mathcal{B}$-averaging -/

/-- Scale threshold ensuring `(12 : ℝ) ^ ω(n) ≤ Y` for all `1 ≤ n ≤ Y ^ M` without constructing
large natural-number power towers. -/
@[expose] def tailCutoffThreshold (M : ℕ) : ℝ :=
  Real.exp (2 * Real.exp (4 * (M : ℝ) * Real.log 12) * Real.log 12)

theorem one_le_tailCutoffThreshold (M : ℕ) : 1 ≤ tailCutoffThreshold M := by
  unfold tailCutoffThreshold
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by have : 0 < Real.log 12 := Real.log_pos (by norm_num); positivity)

theorem twelve_pow_card_primeFactors_le_of_threshold {Y M n : ℕ}
    (hM : 1 ≤ M) (hY : tailCutoffThreshold M ≤ (Y : ℝ)) (hn1 : 1 ≤ n)
    (hn_le : (n : ℝ) ≤ (Y : ℝ) ^ M) :
    (12 : ℝ) ^ n.primeFactors.card ≤ (Y : ℝ) := by
  classical
  have hlog12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hYR1 : (1 : ℝ) ≤ Y := (one_le_tailCutoffThreshold M).trans hY
  let Breal : ℝ := Real.exp (4 * (M : ℝ) * Real.log 12)
  let B₀ : ℕ := ⌊Breal⌋₊
  let S₁ := n.primeFactors.filter (· ≤ B₀)
  let S₂ := n.primeFactors.filter (B₀ < ·)
  have hpart : n.primeFactors = S₁ ∪ S₂ := by
    ext p; simp only [S₁, S₂, mem_union, mem_filter]
    exact ⟨fun h ↦ by by_cases hp : p ≤ B₀ <;> [exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, by omega⟩],
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hcard : n.primeFactors.card = S₁.card + S₂.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hS1_le : (S₁.card : ℝ) ≤ Breal := by
    have hsub : S₁ ⊆ Finset.Icc 1 B₀ := fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpf, hle⟩
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).one_le, hle⟩
    have hc : S₁.card ≤ B₀ := (Finset.card_le_card hsub).trans (by simp)
    exact (by exact_mod_cast hc : (S₁.card : ℝ) ≤ B₀).trans (Nat.floor_le (Real.exp_pos _).le)
  have hS2_pow4 : ((12 : ℝ) ^ S₂.card) ^ 4 ≤ (Y : ℝ) := by
    have hpowM : (((12 : ℝ) ^ S₂.card) ^ 4) ^ M ≤ (Y : ℝ) ^ M := by
      have hB_eq : Breal = ((12 : ℝ) ^ 4) ^ M := by
        dsimp [Breal]
        have : 4 * (M : ℝ) * Real.log 12 = Real.log (((12 : ℝ) ^ 4) ^ M) := by
          rw [Real.log_pow, Real.log_pow]; norm_num; ring
        rw [this, Real.exp_log (by positivity)]
      calc (((12 : ℝ) ^ S₂.card) ^ 4) ^ M = (((12 : ℝ) ^ 4) ^ M) ^ S₂.card := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
        _ = ∏ _p ∈ S₂, Breal := by rw [← hB_eq, Finset.prod_const]
        _ ≤ ∏ p ∈ S₂, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p hp ↦ by
            have hgt : B₀ < p := (mem_filter.mp hp).2
            have h1 : Breal < (B₀ : ℝ) + 1 := Nat.lt_floor_add_one Breal
            have h2 : (B₀ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
            linarith
        _ ≤ (n : ℝ) := by
            rw [← Nat.cast_prod]
            have hdvd : (∏ p ∈ S₂, p) ∣ n :=
              (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans
                (Nat.prod_primeFactors_dvd n)
            exact_mod_cast Nat.le_of_dvd hn1 hdvd
        _ ≤ (Y : ℝ) ^ M := hn_le
    by_contra hgt; push Not at hgt
    have : (Y : ℝ) ^ M < (((12 : ℝ) ^ S₂.card) ^ 4) ^ M :=
      pow_lt_pow_left₀ hgt (by positivity) (by omega)
    linarith
  have hS1_pow4 : ((12 : ℝ) ^ S₁.card) ^ 4 ≤ (Y : ℝ) ^ 2 := by
    have hexp1 : ((12 : ℝ) ^ S₁.card) ^ 4 = Real.exp (4 * (S₁.card : ℝ) * Real.log 12) := by
      have : (0 : ℝ) < ((12 : ℝ) ^ S₁.card) ^ 4 := by positivity
      rw [← Real.exp_log this, Real.log_pow, Real.log_pow]; congr 1; push_cast; ring
    have hexp2 : Real.exp (4 * (S₁.card : ℝ) * Real.log 12) ≤ (tailCutoffThreshold M) ^ 2 := by
      unfold tailCutoffThreshold
      rw [← Real.exp_nat_mul]
      push_cast
      refine Real.exp_le_exp.mpr ?_
      dsimp [Breal] at hS1_le
      nlinarith
    have htc_nn : 0 ≤ tailCutoffThreshold M := zero_le_one.trans (one_le_tailCutoffThreshold M)
    exact (hexp1.le.trans hexp2).trans (pow_le_pow_left₀ htc_nn hY 2)
  have hcomb4 : ((12 : ℝ) ^ n.primeFactors.card) ^ 4 ≤ (Y : ℝ) ^ 4 := by
    rw [hcard, pow_add, mul_pow]
    calc ((12 : ℝ) ^ S₁.card) ^ 4 * ((12 : ℝ) ^ S₂.card) ^ 4
        ≤ (Y : ℝ) ^ 2 * (Y : ℝ) := mul_le_mul hS1_pow4 hS2_pow4 (by positivity) (by positivity)
      _ = (Y : ℝ) ^ 3 * 1 := by ring
      _ ≤ (Y : ℝ) ^ 3 * (Y : ℝ) := mul_le_mul_of_nonneg_left hYR1 (by positivity)
      _ = (Y : ℝ) ^ 4 := by ring
  by_contra hgt; push Not at hgt
  have : (Y : ℝ) ^ 4 < ((12 : ℝ) ^ n.primeFactors.card) ^ 4 :=
    pow_lt_pow_left₀ hgt (by positivity) (by decide)
  linarith

private lemma large_divisor_tailWeight1_le {Y M θ n : ℕ}
    (hM : 1 ≤ M) (hθ : 2 ≤ θ) (hY : tailCutoffThreshold M ≤ (Y : ℝ))
    (hn1 : 1 ≤ n) (hn_le : (n : ℝ) ≤ (Y : ℝ) ^ M) :
    (∑ m ∈ (tailRadical n).divisors.filter (Y ^ θ < ·),
      (11 : ℝ) ^ m.primeFactors.card / (m : ℝ)) ≤ 1 / (Y : ℝ) := by
  have hYR1 : (1 : ℝ) ≤ Y := (one_le_tailCutoffThreshold M).trans hY
  have h12 : (12 : ℝ) ^ (tailRadical n).primeFactors.card ≤ (Y : ℝ) :=
    twelve_pow_card_primeFactors_le_of_threshold hM hY (tailRadical_pos n)
      ((by exact_mod_cast tailRadical_le hn1 : (tailRadical n : ℝ) ≤ n).trans hn_le)
  have hsum_unw : ∑ m ∈ (tailRadical n).divisors, (11 : ℝ) ^ m.primeFactors.card =
      (12 : ℝ) ^ (tailRadical n).primeFactors.card := by
    classical
    rw [show (12 : ℝ) ^ (tailRadical n).primeFactors.card =
        ∏ _p ∈ (tailRadical n).primeFactors, (1 + (11 : ℝ)) by
      rw [Finset.prod_const]; norm_num, Finset.prod_one_add]
    symm
    refine Finset.sum_bij (fun S _ ↦ ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Nat.mem_divisors]
      exact ⟨(Finset.prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hS)).trans
        (Nat.prod_primeFactors_dvd _), tailRadical_ne_zero n⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := mem_powerset.mp hS₁; have h2 := mem_powerset.mp hS₂
      have hpf : ∀ T ⊆ (tailRadical n).primeFactors, (∏ p ∈ T, p).primeFactors = T := fun T hT ↦ by
        ext p
        have hne0 : (∏ q ∈ T, q) ≠ 0 :=
          (Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (hT hq)).pos).ne'
        simp only [Nat.mem_primeFactors, hne0, ne_eq, not_false_eq_true, and_true]
        refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun hpT ↦ ⟨Nat.prime_of_mem_primeFactors (hT hpT),
          Finset.dvd_prod_of_mem id hpT⟩⟩
        rcases (hp.prime.dvd_finsetProd_iff id).mp hd with ⟨q, hqT, hpq⟩
        have hqp : p = q := ((Nat.prime_of_mem_primeFactors (hT hqT)).dvd_iff_eq hp.ne_one).mp hpq |>.symm
        rwa [hqp]
      rw [← hpf S₁ h1, ← hpf S₂ h2, heq]
    · intro m hm
      have hsq := (divisor_of_tailRadical_props hm).2.2.1
      refine ⟨m.primeFactors, mem_powerset.mpr fun p hp ↦ ?_,
        Nat.prod_primeFactors_of_squarefree hsq⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hm),
        tailRadical_ne_zero n⟩
    · intro S hS
      have hsub := mem_powerset.mp hS
      have hpf : (∏ p ∈ S, p).primeFactors = S := by
        ext p
        have hne0 : (∏ q ∈ S, q) ≠ 0 :=
          (Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (hsub hq)).pos).ne'
        simp only [Nat.mem_primeFactors, hne0, ne_eq, not_false_eq_true, and_true]
        refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun hpS ↦ ⟨Nat.prime_of_mem_primeFactors (hsub hpS),
          Finset.dvd_prod_of_mem id hpS⟩⟩
        rcases (hp.prime.dvd_finsetProd_iff id).mp hd with ⟨q, hqS, hpq⟩
        have hqp : p = q := ((Nat.prime_of_mem_primeFactors (hsub hqS)).dvd_iff_eq hp.ne_one).mp hpq |>.symm
        rwa [hqp]
      rw [Finset.prod_const, hpf]
  calc ∑ m ∈ (tailRadical n).divisors.filter (Y ^ θ < ·),
        (11 : ℝ) ^ m.primeFactors.card / (m : ℝ)
      ≤ ∑ m ∈ (tailRadical n).divisors.filter (Y ^ θ < ·),
          (11 : ℝ) ^ m.primeFactors.card / ((Y : ℝ) ^ 2) := Finset.sum_le_sum fun m hm ↦ by
        have hm_gt : Y ^ θ < m := (mem_filter.mp hm).2
        have hY2_le : (Y : ℝ) ^ 2 ≤ (m : ℝ) := by
          have h1 : (Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ θ := pow_le_pow_right₀ hYR1 hθ
          have h2 : ((Y ^ θ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_gt.le
          rw [Nat.cast_pow] at h2
          exact h1.trans h2
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hY2_le
    _ ≤ (∑ m ∈ (tailRadical n).divisors, (11 : ℝ) ^ m.primeFactors.card) / ((Y : ℝ) ^ 2) := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
          (by positivity)
    _ ≤ (Y : ℝ) / ((Y : ℝ) ^ 2) := by
        rw [hsum_unw]
        exact div_le_div_of_nonneg_right h12 (by positivity)
    _ = 1 / (Y : ℝ) := by field_simp [show (Y : ℝ) ≠ 0 by positivity]

private lemma large_divisor_tailWeightHalf_le {Y M θ n : ℕ}
    (hM : 1 ≤ M) (hθ : 4 ≤ θ) (hY : tailCutoffThreshold M ≤ (Y : ℝ))
    (hn1 : 1 ≤ n) (hn_le : (n : ℝ) ≤ (Y : ℝ) ^ M) :
    (∑ m ∈ (tailRadical n).divisors.filter (Y ^ θ < ·),
      (3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)) ≤ 1 / (Y : ℝ) := by
  have hYR1 : (1 : ℝ) ≤ Y := (one_le_tailCutoffThreshold M).trans hY
  have h12 : (12 : ℝ) ^ (tailRadical n).primeFactors.card ≤ (Y : ℝ) :=
    twelve_pow_card_primeFactors_le_of_threshold hM hY (tailRadical_pos n)
      ((by exact_mod_cast tailRadical_le hn1 : (tailRadical n : ℝ) ≤ n).trans hn_le)
  calc ∑ m ∈ (tailRadical n).divisors.filter (Y ^ θ < ·),
        (3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)
      ≤ ∑ m ∈ (tailRadical n).divisors.filter (Y ^ θ < ·),
          (11 : ℝ) ^ m.primeFactors.card / ((Y : ℝ) ^ 2) := Finset.sum_le_sum fun m hm ↦ by
        have hm_gt : Y ^ θ < m := (mem_filter.mp hm).2
        have hY4_le : (Y : ℝ) ^ 4 ≤ (m : ℝ) := by
          have h1 : (Y : ℝ) ^ 4 ≤ (Y : ℝ) ^ θ := pow_le_pow_right₀ hYR1 hθ
          have h2 : ((Y ^ θ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_gt.le
          rw [Nat.cast_pow] at h2; exact h1.trans h2
        have hY2_le_sqrt : (Y : ℝ) ^ 2 ≤ Real.sqrt (m : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ (Y : ℝ) ^ 2)]
          refine Real.sqrt_le_sqrt ?_
          calc ((Y : ℝ) ^ 2) ^ 2 = (Y : ℝ) ^ 4 := by ring
            _ ≤ (m : ℝ) := hY4_le
        have hpow_le : (3 : ℝ) ^ m.primeFactors.card ≤ (11 : ℝ) ^ m.primeFactors.card :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        exact div_le_div₀ (by positivity) hpow_le (by positivity) hY2_le_sqrt
    _ ≤ 1 / (Y : ℝ) := by
        rw [← Finset.sum_div]
        have hunw : ∑ m ∈ (tailRadical n).divisors.filter (Y ^ θ < ·), (11 : ℝ) ^ m.primeFactors.card ≤
            (12 : ℝ) ^ (tailRadical n).primeFactors.card := by
          calc ∑ m ∈ (tailRadical n).divisors.filter (Y ^ θ < ·), (11 : ℝ) ^ m.primeFactors.card
              ≤ ∑ m ∈ (tailRadical n).divisors, (11 : ℝ) ^ m.primeFactors.card :=
                Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
            _ = (12 : ℝ) ^ (tailRadical n).primeFactors.card := by
                classical
                rw [show (12 : ℝ) ^ (tailRadical n).primeFactors.card =
                    ∏ _p ∈ (tailRadical n).primeFactors, (1 + (11 : ℝ)) by
                  rw [Finset.prod_const]; norm_num, Finset.prod_one_add]
                exact Finset.sum_bij (fun m _ ↦ m.primeFactors)
                  (fun m hm ↦ mem_powerset.mpr fun p hp ↦
                    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
                      (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hm),
                      tailRadical_ne_zero n⟩)
                  (fun m₁ hm₁ m₂ hm₂ heq ↦ by
                    rw [← Nat.prod_primeFactors_of_squarefree (divisor_of_tailRadical_props hm₁).2.2.1,
                      ← Nat.prod_primeFactors_of_squarefree (divisor_of_tailRadical_props hm₂).2.2.1,
                      heq])
                  (fun S hS ↦ by
                    have hSP := mem_powerset.mp hS
                    have hpf : (∏ p ∈ S, p).primeFactors = S := by
                      ext p
                      have hne0 : (∏ q ∈ S, q) ≠ 0 :=
                        (Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (hSP hq)).pos).ne'
                      simp only [Nat.mem_primeFactors, hne0, ne_eq, not_false_eq_true, and_true]
                      refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun hpS ↦ ⟨Nat.prime_of_mem_primeFactors (hSP hpS),
                        Finset.dvd_prod_of_mem id hpS⟩⟩
                      rcases (hp.prime.dvd_finsetProd_iff id).mp hd with ⟨q, hqS, hpq⟩
                      have hqp : p = q :=
                        ((Nat.prime_of_mem_primeFactors (hSP hqS)).dvd_iff_eq hp.ne_one).mp hpq |>.symm
                      rwa [hqp]
                    exact ⟨∏ p ∈ S, p, Nat.mem_divisors.mpr
                      ⟨(Finset.prod_dvd_prod_of_subset _ _ id hSP).trans (Nat.prod_primeFactors_dvd _),
                        tailRadical_ne_zero n⟩, hpf⟩)
                  (fun _ _ ↦ by rw [Finset.prod_const])
        calc (∑ m ∈ (tailRadical n).divisors.filter (Y ^ θ < ·), (11 : ℝ) ^ m.primeFactors.card) /
              ((Y : ℝ) ^ 2)
            ≤ (Y : ℝ) / ((Y : ℝ) ^ 2) := div_le_div_of_nonneg_right (hunw.trans h12) (by positivity)
          _ = 1 / (Y : ℝ) := by field_simp [show (Y : ℝ) ≠ 0 by positivity]

private lemma sum_primes_div_poly_mod_le {Y a θ : ℕ} {A B C : ℤ}
    (hY : 243 ≤ Y) (hYb : (12 * (2187 * a)) ^ 2 ≤ Y) (ha : 12 ≤ a)
    (hθa : θ + 2 ≤ a) (hratio : 2187 * a - θ ≤ 6561 * (a - θ - 1))
    {m : ℕ} (hm1 : 1 ≤ m) (hm_le : m ≤ Y ^ θ) (hsq : Squarefree m)
    (hprim : ∀ p ∈ m.primeFactors, ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B ∧ (p : ℤ) ∣ C)) :
    (∑ p ∈ (Finset.Icc 1 (Y ^ (2187 * a))).filter
        (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs),
      (1 : ℝ) / (p : ℝ)) ≤
      ((2 : ℝ) ^ m.primeFactors.card * 50) / (m.totient : ℝ) ∧
    (A = 0 → (∑ p ∈ (Finset.Icc 1 (Y ^ (2187 * a))).filter
        (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs),
      (1 : ℝ) / (p : ℝ)) ≤ 50 / (m.totient : ℝ)) := by
  classical
  let Rset := (range m).filter (fun x : ℕ ↦ (m : ℤ) ∣ A * (x : ℤ) ^ 2 + B * (x : ℤ) + C)
  let P_all := (Finset.Icc 1 (Y ^ (2187 * a))).filter
    (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs)
  have hcov : P_all ⊆ Rset.biUnion (fun x ↦
      (Finset.Icc 1 (Y ^ (2187 * a))).filter (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ p % m = x % m)) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpr, hp_gt, hdvd⟩
    let x := p % m
    have hx_lt : x < m := Nat.mod_lt p (by omega)
    have hmod_eq : p % m = x % m := (Nat.mod_eq_of_lt hx_lt).symm
    have hpoly_dvd : (m : ℤ) ∣ A * (x : ℤ) ^ 2 + B * (x : ℤ) + C := by
      have hdvd_p : (m : ℤ) ∣ A * (p : ℤ) ^ 2 + B * (p : ℤ) + C :=
        Int.natCast_dvd.mpr hdvd
      have hpx : (m : ℤ) ∣ (p : ℤ) - (x : ℤ) := by
        have h1 : (p : ℤ) = (m : ℤ) * ((p / m : ℕ) : ℤ) + (x : ℤ) := by
          exact_mod_cast (Nat.div_add_mod p m).symm
        exact ⟨((p / m : ℕ) : ℤ), by linarith⟩
      have hdiff : (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C) - (A * (x : ℤ) ^ 2 + B * (x : ℤ) + C) =
          ((p : ℤ) - (x : ℤ)) * (A * ((p : ℤ) + (x : ℤ)) + B) := by ring
      have hd_diff : (m : ℤ) ∣
          (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C) - (A * (x : ℤ) ^ 2 + B * (x : ℤ) + C) := by
        rw [hdiff]; exact dvd_mul_of_dvd_left hpx _
      have := dvd_sub hdvd_p hd_diff
      rwa [sub_sub_cancel] at this
    exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_range.mpr hx_lt, hpoly_dvd⟩,
      mem_filter.mpr ⟨hpI, hpr, hp_gt, hmod_eq⟩⟩
  have hsum_le : ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ≤ (Rset.card : ℝ) * (50 / (m.totient : ℝ)) := by
    calc ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ Rset.biUnion (fun x ↦
            (Finset.Icc 1 (Y ^ (2187 * a))).filter
              (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ p % m = x % m)), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
            div_nonneg zero_le_one (Nat.cast_nonneg _)
      _ ≤ ∑ x ∈ Rset, ∑ p ∈ (Finset.Icc 1 (Y ^ (2187 * a))).filter
            (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ p % m = x % m), (1 : ℝ) / (p : ℝ) :=
          sum_biUnion_le_sum_of_nonneg _ _ _ fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
      _ ≤ ∑ _x ∈ Rset, (50 / (m.totient : ℝ)) :=
          Finset.sum_le_sum fun x _ ↦
            sum_primes_inv_mod_Ioc_le hY hYb hm1 hm_le hθa (by omega) hratio
      _ = (Rset.card : ℝ) * (50 / (m.totient : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rcases card_quad_roots_mod_le hm1 hsq hprim with ⟨hc2, hc1⟩
  have htot_pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm1
  refine ⟨hsum_le.trans ?_, fun hA0 ↦ hsum_le.trans ?_⟩
  · calc (Rset.card : ℝ) * (50 / (m.totient : ℝ))
        ≤ ((2 : ℝ) ^ m.primeFactors.card) * (50 / (m.totient : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) (by positivity)
      _ = ((2 : ℝ) ^ m.primeFactors.card * 50) / (m.totient : ℝ) := by ring
  · calc (Rset.card : ℝ) * (50 / (m.totient : ℝ))
        ≤ 1 * (50 / (m.totient : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc1 hA0) (by positivity)
      _ = 50 / (m.totient : ℝ) := one_mul _

/-- Prime-reciprocal $\mathcal{B}^{(7)}_{1, 11}$-averaging for primitive quadratic integer polynomials:
$$\sum_{\substack{Y^a < p \le Y^{2187 a} \\ Q(p) \ne 0}} \frac{\mathcal{B}^{(7)}_{1, 11}(|Q(p)|)}{p} \le 801.$$ -/
theorem sum_primes_tailWeight1_quad_le {Y a θ M : ℕ} {A B C : ℤ}
    (hY : 243 ≤ Y) (hYb : (12 * (2187 * a)) ^ 2 ≤ Y) (ha : 12 ≤ a)
    (hM : 1 ≤ M) (hθ : 2 ≤ θ) (hθa : θ + 2 ≤ a) (hratio : 2187 * a - θ ≤ 6561 * (a - θ - 1))
    (hY_tail : tailCutoffThreshold M ≤ (Y : ℝ))
    (hprim : ∀ l : ℕ, l.Prime → 7 ≤ l → ¬ ((l : ℤ) ∣ A ∧ (l : ℤ) ∣ B ∧ (l : ℤ) ∣ C))
    (hsize : ∀ p : ℕ, p.Prime → Y ^ a < p → p ≤ Y ^ (2187 * a) →
      A * (p : ℤ) ^ 2 + B * (p : ℤ) + C ≠ 0 →
        ((A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs : ℝ) ≤ (Y : ℝ) ^ M) :
    (∑ p ∈ (Finset.Icc 1 (Y ^ (2187 * a))).filter
        (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ A * (p : ℤ) ^ 2 + B * (p : ℤ) + C ≠ 0),
      tailWeight1 11 (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs / (p : ℝ)) ≤ 801 := by
  classical
  let Pset := (Finset.Icc 1 (Y ^ (2187 * a))).filter
    (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ A * (p : ℤ) ^ 2 + B * (p : ℤ) + C ≠ 0)
  let Msmall := (Finset.Icc 1 (Y ^ θ)).filter
    (fun m : ℕ ↦ Squarefree m ∧ ∀ l ∈ m.primeFactors, 7 ≤ l)
  have hpoint : ∀ p ∈ Pset,
      tailWeight1 11 (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs ≤
        (∑ m ∈ Msmall,
          if m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs then
            (11 : ℝ) ^ m.primeFactors.card / (m : ℝ) else 0) +
        1 / (Y : ℝ) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpr, hp_gt, hne0⟩
    let N := (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs
    have hN1 : 1 ≤ N := Int.natAbs_pos.mpr hne0
    have hN_le : (N : ℝ) ≤ (Y : ℝ) ^ M := hsize p hpr hp_gt (mem_Icc.mp hpI).2 hne0
    rw [tailWeight1_eq_sum_divisors 11 N]
    have hpart : (tailRadical N).divisors =
        (tailRadical N).divisors.filter (· ≤ Y ^ θ) ∪
          (tailRadical N).divisors.filter (Y ^ θ < ·) := by
      ext m; simp only [mem_union, mem_filter]
      exact ⟨fun h ↦ by by_cases hm : m ≤ Y ^ θ <;> [exact Or.inl ⟨h, hm⟩; exact Or.inr ⟨h, by omega⟩],
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint ((tailRadical N).divisors.filter (· ≤ Y ^ θ))
        ((tailRadical N).divisors.filter (Y ^ θ < ·)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [hpart, Finset.sum_union hdisj]
    refine add_le_add ?_ (large_divisor_tailWeight1_le hM hθ hY_tail hN1 hN_le)
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun _ _ _ ↦ by positivity
    rcases mem_filter.mp hm with ⟨hmD, hm_le⟩
    rcases divisor_of_tailRadical_props hmD with ⟨hm1, hmdvd, hsq, hp7⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm_le⟩, hsq, hp7⟩, hmdvd⟩
  calc ∑ p ∈ Pset, tailWeight1 11 (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs / (p : ℝ)
      ≤ ∑ p ∈ Pset,
          ((∑ m ∈ Msmall,
            if m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs then
              ((11 : ℝ) ^ m.primeFactors.card / (m : ℝ)) * (1 / (p : ℝ)) else 0) +
          (1 / (Y : ℝ)) * (1 / (p : ℝ))) := Finset.sum_le_sum fun p hp ↦ by
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1.pos
        have h1 := div_le_div_of_nonneg_right (hpoint p hp) hp_pos.le
        rw [add_div, Finset.sum_div] at h1
        refine h1.trans (le_of_eq ?_)
        congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs <;> ring
        · ring
    _ = (∑ m ∈ Msmall, ((11 : ℝ) ^ m.primeFactors.card / (m : ℝ)) *
          ∑ p ∈ Pset.filter (fun p : ℕ ↦ m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs),
            (1 : ℝ) / (p : ℝ)) +
        (1 / (Y : ℝ)) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
    _ ≤ (∑ m ∈ Msmall,
          (22 : ℝ) ^ m.primeFactors.card * 50 / ((m : ℝ) * (m.totient : ℝ))) +
        (1 / 243 : ℝ) * 19 := by
        refine add_le_add (Finset.sum_le_sum fun m hm ↦ ?_) ?_
        · rcases mem_filter.mp hm with ⟨hmI, hsq, hp7⟩
          rcases mem_Icc.mp hmI with ⟨hm1, hm_le⟩
          have hsub_P : Pset.filter (fun p : ℕ ↦ m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs) ⊆
              (Finset.Icc 1 (Y ^ (2187 * a))).filter
                (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧
                  m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs) := fun p hp ↦ by
            rcases mem_filter.mp hp with ⟨hpP, hdvd⟩
            rcases mem_filter.mp hpP with ⟨hpI, hpr, hp_gt, _⟩
            exact mem_filter.mpr ⟨hpI, hpr, hp_gt, hdvd⟩
          have hm_poly := (sum_primes_div_poly_mod_le hY hYb ha hθa hratio hm1 hm_le hsq
            fun l hl ↦ hprim l (Nat.prime_of_mem_primeFactors hl) (hp7 l hl)).1
          have hle1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun _ _ _ ↦
            div_nonneg zero_le_one (Nat.cast_nonneg _)).trans hm_poly
          calc ((11 : ℝ) ^ m.primeFactors.card / (m : ℝ)) *
                (∑ p ∈ Pset.filter (fun p : ℕ ↦ m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs),
                  (1 : ℝ) / (p : ℝ))
              ≤ ((11 : ℝ) ^ m.primeFactors.card / (m : ℝ)) *
                  (((2 : ℝ) ^ m.primeFactors.card * 50) / (m.totient : ℝ)) :=
                mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = (22 : ℝ) ^ m.primeFactors.card * 50 / ((m : ℝ) * (m.totient : ℝ)) := by
                rw [show (22 : ℝ) = 11 * 2 by norm_num, mul_pow]; ring
        · have hsub : Pset ⊆ (Finset.Icc 1 (Y ^ (2187 * a))).filter
              (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p) := fun p hp ↦ by
            rcases mem_filter.mp hp with ⟨hpI, hpr, hp_gt, _⟩
            exact mem_filter.mpr ⟨hpI, hpr, hp_gt⟩
          have h19 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            div_nonneg zero_le_one (Nat.cast_nonneg _)).trans (sum_primes_inv_Ioc_le hY ha)
          have hY_inv : 1 / (Y : ℝ) ≤ 1 / 243 :=
            div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hY)
          exact mul_le_mul hY_inv h19
            (Finset.sum_nonneg fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)) (by norm_num)
    _ ≤ 801 := by
        have h16 := sum_tailSquarefree_22_le_16 (Y ^ θ)
        have hrew : ∑ m ∈ Msmall,
            (22 : ℝ) ^ m.primeFactors.card * 50 / ((m : ℝ) * (m.totient : ℝ)) =
            50 * ∑ m ∈ Msmall, (22 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * (m.totient : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hrew]; dsimp [Msmall]; linarith

/-- Prime-reciprocal $\mathcal{B}^{(7)}_{1/2, 3}$-averaging for primitive quadratic integer polynomials:
$$\sum_{\substack{Y^a < p \le Y^{2187 a} \\ Q(p) \ne 0}} \frac{\mathcal{B}^{(7)}_{1/2, 3}(|Q(p)|)}{p} \le 2001.$$ -/
theorem sum_primes_tailWeightHalf_quad_le {Y a θ M : ℕ} {A B C : ℤ}
    (hY : 243 ≤ Y) (hYb : (12 * (2187 * a)) ^ 2 ≤ Y) (ha : 12 ≤ a)
    (hM : 1 ≤ M) (hθ : 4 ≤ θ) (hθa : θ + 2 ≤ a) (hratio : 2187 * a - θ ≤ 6561 * (a - θ - 1))
    (hY_tail : tailCutoffThreshold M ≤ (Y : ℝ))
    (hprim : ∀ l : ℕ, l.Prime → 7 ≤ l → ¬ ((l : ℤ) ∣ A ∧ (l : ℤ) ∣ B ∧ (l : ℤ) ∣ C))
    (hsize : ∀ p : ℕ, p.Prime → Y ^ a < p → p ≤ Y ^ (2187 * a) →
      A * (p : ℤ) ^ 2 + B * (p : ℤ) + C ≠ 0 →
        ((A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs : ℝ) ≤ (Y : ℝ) ^ M) :
    (∑ p ∈ (Finset.Icc 1 (Y ^ (2187 * a))).filter
        (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ A * (p : ℤ) ^ 2 + B * (p : ℤ) + C ≠ 0),
      tailWeightHalf 3 (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs / (p : ℝ)) ≤ 2001 := by
  classical
  let Pset := (Finset.Icc 1 (Y ^ (2187 * a))).filter
    (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧ A * (p : ℤ) ^ 2 + B * (p : ℤ) + C ≠ 0)
  let Msmall := (Finset.Icc 1 (Y ^ θ)).filter
    (fun m : ℕ ↦ Squarefree m ∧ ∀ l ∈ m.primeFactors, 7 ≤ l)
  have hpoint : ∀ p ∈ Pset,
      tailWeightHalf 3 (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs ≤
        (∑ m ∈ Msmall,
          if m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs then
            (3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ) else 0) +
        1 / (Y : ℝ) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpr, hp_gt, hne0⟩
    let N := (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs
    have hN1 : 1 ≤ N := Int.natAbs_pos.mpr hne0
    have hN_le : (N : ℝ) ≤ (Y : ℝ) ^ M := hsize p hpr hp_gt (mem_Icc.mp hpI).2 hne0
    rw [tailWeightHalf_eq_sum_divisors 3 N]
    have hpart : (tailRadical N).divisors =
        (tailRadical N).divisors.filter (· ≤ Y ^ θ) ∪
          (tailRadical N).divisors.filter (Y ^ θ < ·) := by
      ext m; simp only [mem_union, mem_filter]
      exact ⟨fun h ↦ by by_cases hm : m ≤ Y ^ θ <;> [exact Or.inl ⟨h, hm⟩; exact Or.inr ⟨h, by omega⟩],
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint ((tailRadical N).divisors.filter (· ≤ Y ^ θ))
        ((tailRadical N).divisors.filter (Y ^ θ < ·)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [hpart, Finset.sum_union hdisj]
    refine add_le_add ?_ (large_divisor_tailWeightHalf_le hM hθ hY_tail hN1 hN_le)
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun _ _ _ ↦ by positivity
    rcases mem_filter.mp hm with ⟨hmD, hm_le⟩
    rcases divisor_of_tailRadical_props hmD with ⟨hm1, hmdvd, hsq, hp7⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm_le⟩, hsq, hp7⟩, hmdvd⟩
  calc ∑ p ∈ Pset, tailWeightHalf 3 (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs / (p : ℝ)
      ≤ ∑ p ∈ Pset,
          ((∑ m ∈ Msmall,
            if m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs then
              ((3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)) * (1 / (p : ℝ)) else 0) +
          (1 / (Y : ℝ)) * (1 / (p : ℝ))) := Finset.sum_le_sum fun p hp ↦ by
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1.pos
        have h1 := div_le_div_of_nonneg_right (hpoint p hp) hp_pos.le
        rw [add_div, Finset.sum_div] at h1
        refine h1.trans (le_of_eq ?_)
        congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs <;> ring
        · ring
    _ = (∑ m ∈ Msmall, ((3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)) *
          ∑ p ∈ Pset.filter (fun p : ℕ ↦ m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs),
            (1 : ℝ) / (p : ℝ)) +
        (1 / (Y : ℝ)) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
    _ ≤ (∑ m ∈ Msmall,
          (6 : ℝ) ^ m.primeFactors.card * 50 / (Real.sqrt (m : ℝ) * (m.totient : ℝ))) +
        (1 / 243 : ℝ) * 19 := by
        refine add_le_add (Finset.sum_le_sum fun m hm ↦ ?_) ?_
        · rcases mem_filter.mp hm with ⟨hmI, hsq, hp7⟩
          rcases mem_Icc.mp hmI with ⟨hm1, hm_le⟩
          have hsub_P : Pset.filter (fun p : ℕ ↦ m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs) ⊆
              (Finset.Icc 1 (Y ^ (2187 * a))).filter
                (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p ∧
                  m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs) := fun p hp ↦ by
            rcases mem_filter.mp hp with ⟨hpP, hdvd⟩
            rcases mem_filter.mp hpP with ⟨hpI, hpr, hp_gt, _⟩
            exact mem_filter.mpr ⟨hpI, hpr, hp_gt, hdvd⟩
          have hm_poly := (sum_primes_div_poly_mod_le hY hYb ha hθa hratio hm1 hm_le hsq
            fun l hl ↦ hprim l (Nat.prime_of_mem_primeFactors hl) (hp7 l hl)).1
          have hle1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun _ _ _ ↦
            div_nonneg zero_le_one (Nat.cast_nonneg _)).trans hm_poly
          calc ((3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)) *
                (∑ p ∈ Pset.filter (fun p : ℕ ↦ m ∣ (A * (p : ℤ) ^ 2 + B * (p : ℤ) + C).natAbs),
                  (1 : ℝ) / (p : ℝ))
              ≤ ((3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)) *
                  (((2 : ℝ) ^ m.primeFactors.card * 50) / (m.totient : ℝ)) :=
                mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = (6 : ℝ) ^ m.primeFactors.card * 50 / (Real.sqrt (m : ℝ) * (m.totient : ℝ)) := by
                rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]; ring
        · have hsub : Pset ⊆ (Finset.Icc 1 (Y ^ (2187 * a))).filter
              (fun p : ℕ ↦ p.Prime ∧ Y ^ a < p) := fun p hp ↦ by
            rcases mem_filter.mp hp with ⟨hpI, hpr, hp_gt, _⟩
            exact mem_filter.mpr ⟨hpI, hpr, hp_gt⟩
          have h19 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            div_nonneg zero_le_one (Nat.cast_nonneg _)).trans (sum_primes_inv_Ioc_le hY ha)
          have hY_inv : 1 / (Y : ℝ) ≤ 1 / 243 :=
            div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hY)
          exact mul_le_mul hY_inv h19
            (Finset.sum_nonneg fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)) (by norm_num)
    _ ≤ 2001 := by
        have h40 := sum_tailSquarefree_half_6_le_40 (Y ^ θ)
        have hrew : ∑ m ∈ Msmall,
            (6 : ℝ) ^ m.primeFactors.card * 50 / (Real.sqrt (m : ℝ) * (m.totient : ℝ)) =
            50 * ∑ m ∈ Msmall,
              (6 : ℝ) ^ m.primeFactors.card / (Real.sqrt (m : ℝ) * (m.totient : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hrew]; dsimp [Msmall]; linarith

/-! ### 4. Pure-algebraic cubic Hölder inequality -/

/-- Pure-algebraic $(3 / 2, 3)$ Hölder inequality on finite weighted sums (`w i, u i, v i ≥ 0`):
$$\left(\sum_{i \in s} w_i u_i v_i\right)^3 \le
  \left(\sum_{i \in s} w_i u_i \sqrt{u_i}\right)^2 \left(\sum_{i \in s} w_i v_i^3\right),$$
proved directly from the cubic AM-GM identity $2 a^3 + b^3 - 3 a^2 b = (a - b)^2 (2 a + b) \ge 0$. -/
theorem cubic_holder_le {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, w i * u i * v i) ^ 3 ≤
      (∑ i ∈ s, w i * u i * Real.sqrt (u i)) ^ 2 * (∑ i ∈ s, w i * v i ^ 3) := by
  set A : ℝ := ∑ i ∈ s, w i * u i * Real.sqrt (u i)
  set B : ℝ := ∑ i ∈ s, w i * v i ^ 3
  set S : ℝ := ∑ i ∈ s, w i * u i * v i
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i hi ↦ by
    have := hw i hi; have := hu i hi; positivity
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i hi ↦ by
    have := hw i hi; have := hv i hi; positivity
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (mul_nonneg (hw i hi) (hu i hi)) (hv i hi)
  by_cases hA0 : A = 0
  · have hS0 : S = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hterm0 : w i * u i * Real.sqrt (u i) = 0 := by
        by_contra hne
        have hpos : 0 < w i * u i * Real.sqrt (u i) :=
          lt_of_le_of_ne (mul_nonneg (mul_nonneg (hw i hi) (hu i hi)) (Real.sqrt_nonneg _)) (Ne.symm hne)
        have : 0 < A := lt_of_lt_of_le hpos
          (Finset.single_le_sum (f := fun j ↦ w j * u j * Real.sqrt (u j))
            (fun j hj ↦ mul_nonneg (mul_nonneg (hw j hj) (hu j hj))
              (Real.sqrt_nonneg _)) hi)
        linarith
      rcases mul_eq_zero.mp hterm0 with hwu | hsu
      · rw [hwu, zero_mul]
      · rw [Real.sqrt_eq_zero (hu i hi)] at hsu; rw [hsu, mul_zero, zero_mul]
    rw [hS0, hA0]; norm_num
  by_cases hB0 : B = 0
  · have hS0 : S = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hterm0 : w i * v i ^ 3 = 0 := by
        by_contra hne
        have hpos : 0 < w i * v i ^ 3 :=
          lt_of_le_of_ne (mul_nonneg (hw i hi) (pow_nonneg (hv i hi) 3)) (Ne.symm hne)
        have : 0 < B := lt_of_lt_of_le hpos
          (Finset.single_le_sum (f := fun j ↦ w j * v j ^ 3)
            (fun j hj ↦ mul_nonneg (hw j hj) (pow_nonneg (hv j hj) 3)) hi)
        linarith
      rcases mul_eq_zero.mp hterm0 with hw0 | hv3
      · rw [hw0, zero_mul, zero_mul]
      · rw [(pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hv3, mul_zero]
    rw [hS0, hB0]; norm_num
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
  let t : ℝ := (B / A) ^ ((1 : ℝ) / 3)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
  have ht3 : t ^ 3 = B / A := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hB_pos.le hA_pos.le)]
    norm_num
  have hsum_amgm : 3 * t ^ 2 * S ≤ 2 * t ^ 3 * A + B := by
    rw [show 3 * t ^ 2 * S = ∑ i ∈ s, w i * (3 * (t * Real.sqrt (u i)) ^ 2 * v i) by
      dsimp [S]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hu i hi)]; ring]
    rw [show 2 * t ^ 3 * A + B =
        ∑ i ∈ s, w i * (2 * (t * Real.sqrt (u i)) ^ 3 + v i ^ 3) by
      dsimp [A, B]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsq : (Real.sqrt (u i)) ^ 2 = u i := Real.sq_sqrt (hu i hi)
      rw [mul_pow, show (Real.sqrt (u i)) ^ 3 = (Real.sqrt (u i)) ^ 2 * Real.sqrt (u i) by ring,
        hsq]; ring]
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i hi)
    set a : ℝ := t * Real.sqrt (u i)
    set b : ℝ := v i
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ b := hv i hi
    have hid : 2 * a ^ 3 + b ^ 3 - 3 * a ^ 2 * b = (a - b) ^ 2 * (2 * a + b) := by ring
    have hnn : 0 ≤ (a - b) ^ 2 * (2 * a + b) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hRHS : 2 * t ^ 3 * A + B = 3 * B := by
    rw [ht3]; field_simp [hA_pos.ne']; ring
  rw [hRHS] at hsum_amgm
  have hcubed : (3 * t ^ 2 * S) ^ 3 ≤ (3 * B) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hsum_amgm 3
  have hlhs_c : (3 * t ^ 2 * S) ^ 3 = 27 * (B / A) ^ 2 * S ^ 3 := by
    have ht6 : (t ^ 2) ^ 3 = (t ^ 3) ^ 2 := by ring
    rw [mul_pow, mul_pow, ht6, ht3]; ring
  rw [hlhs_c] at hcubed
  have hmulA := mul_le_mul_of_nonneg_left hcubed (sq_nonneg A)
  have hsimpA : A ^ 2 * (27 * (B / A) ^ 2 * S ^ 3) = (27 * B ^ 2) * S ^ 3 := by
    field_simp [hA_pos.ne']
  have hsimpR : A ^ 2 * (3 * B) ^ 3 = (27 * B ^ 2) * (A ^ 2 * B) := by ring
  rw [hsimpA, hsimpR] at hmulA
  exact le_of_mul_le_mul_left hmulA (by positivity)

end TruthMines.Results.ErdosPrimePowerCofactorValues
