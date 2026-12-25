module
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TruthMines.Results.FanoThreefold43Manin.FiberBounds
/-!
# Non-Square Small-`z` Slab Bound via Jacobi Character Cancellation
This module proves that the small-`z` non-square slab
`{ (x, y, z) ∈ openTriplesFinset B | MaxNorm2 z ≤ (log B)⁶ }`
has cardinality `O(B (log B)² (log log B)²)` for all `B ≥ 3` (`card_small_z_openTriples_le`).
For each canonical primitive `z` with `¬ IsSquare (z₀ z₁)`, the unramified divisor-count
majorant of `sQuad z x = z₁ x₀² - z₀ x₁²` is governed by the Dirichlet convolution `1 * χ_z`
of the real character `χ_z(n) = J(z₀ z₁ | n)` (`Nat.Coprime n (2 |z₀ z₁|)`), whose period
`4 |z₀ z₁|` has exact zero character sum (`sum_chiZ_period_eq_zero`), saving a full factor of
`log B` over split square fibers.
-/
open Finset Filter
open scoped Topology Classical
@[expose] public noncomputable section
namespace TruthMines.Results.FanoThreefold43Manin

/-! ### Section 1: Elementary Logarithmic, Harmonic, and Divisor Power Bounds -/

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have hpow : ((5 / 6 : ℝ) ^ 6) ≤ (Real.exp (-1 / 6 : ℝ)) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h1 6
  have hexp6 : (Real.exp (-1 / 6 : ℝ)) ^ 6 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; norm_num
  rw [hexp6] at hpow
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv := (le_inv_comm₀ (by positivity : (0 : ℝ) < (5 / 6 : ℝ) ^ 6) hexp_pos).mp hpow
  calc Real.exp 1 ≤ ((5 / 6 : ℝ) ^ 6)⁻¹ := hinv
    _ < 3 := by norm_num

lemma one_lt_log_of_three_le {B : ℝ} (hB : 3 ≤ B) : 1 < Real.log B := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  exact lt_of_lt_of_le exp_one_lt_three hB

lemma log_log_pos_of_three_le {B : ℝ} (hB : 3 ≤ B) : 0 < Real.log (Real.log B) :=
  Real.log_pos (one_lt_log_of_three_le hB)

lemma harmonic_Icc_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  clear hM
  induction k with
  | zero =>
    have hset : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
    rw [hset]; simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (k + 1 + 1) ∉ Finset.Icc 1 (k + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hstep : (1 : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
      have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
      have hexp := Real.add_one_le_exp (-(1 / ((k + 1 + 1 : ℕ) : ℝ)))
      have hrat : -(1 / ((k + 1 + 1 : ℕ) : ℝ)) + 1 =
          ((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) := by
        field_simp [hpos2.ne']; push_cast; ring
      rw [hrat] at hexp
      have hlog := Real.log_le_log (div_pos hpos1 hpos2) hexp
      rw [Real.log_exp, Real.log_div hpos1.ne' hpos2.ne'] at hlog
      linarith
    linarith

lemma sum_inv_mul_sqrt_le_three (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) ≤ 3 := by
  induction N with
  | zero => simp
  | succ N _ =>
    rcases eq_zero_or_pos N with rfl | hN_pos
    · have hset : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
      rw [hset]; simp
    · have hsplit : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (N + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot1]
      have hterm : ∀ d : ℕ, 2 ≤ d →
          (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
            2 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 2 / Real.sqrt (d : ℝ) := by
        intro d hd2
        have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
          have : 1 ≤ d - 1 := by omega
          exact_mod_cast this
        have hs1 : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd1_pos
        have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
        have hdiff_sub : 2 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 2 / Real.sqrt (d : ℝ) =
            (2 * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ))) /
              (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ)) := by
          field_simp [hs1.ne', hsd.ne']
        rw [hdiff_sub, div_le_div_iff₀ (mul_pos hd_pos hsd) (mul_pos hs1 hsd)]
        have hconj : (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) = 1 := by
          calc (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
                (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))
              = (Real.sqrt (d : ℝ)) ^ 2 - (Real.sqrt ((d - 1 : ℕ) : ℝ)) ^ 2 := by ring
            _ = (d : ℝ) - ((d - 1 : ℕ) : ℝ) := by
                rw [Real.sq_sqrt hd_pos.le, Real.sq_sqrt hd1_pos.le]
            _ = 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
        have hsum_pos : 0 < Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) :=
          add_pos hsd hs1
        have hle_sum : Real.sqrt ((d - 1 : ℕ) : ℝ) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) ≤ 2 * (d : ℝ) := by
          have hle_sq : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d 1)
          calc Real.sqrt ((d - 1 : ℕ) : ℝ) *
                (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))
              ≤ Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ)) :=
                mul_le_mul hle_sq (add_le_add le_rfl hle_sq) (by positivity) (by positivity)
            _ = 2 * (Real.sqrt (d : ℝ)) ^ 2 := by ring
            _ = 2 * (d : ℝ) := by rw [Real.sq_sqrt hd_pos.le]
        have hmul_pos := mul_le_mul_of_nonneg_right hle_sum hsd.le
        have hrhs : 2 * (d : ℝ) * Real.sqrt (d : ℝ) =
            2 * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
              ((d : ℝ) * Real.sqrt (d : ℝ)) *
              (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) := by
          calc 2 * (d : ℝ) * Real.sqrt (d : ℝ)
              = 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * 1 := by ring
            _ = 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) *
                  ((Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
                    (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))) := by rw [← hconj]
            _ = _ := by ring
        nlinarith
      have htele : ∀ K : ℕ, 1 ≤ K →
          (∑ d ∈ Finset.Icc 2 (K + 1),
            (2 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 2 / Real.sqrt (d : ℝ))) =
            2 - 2 / Real.sqrt ((K + 1 : ℕ) : ℝ) := by
        intro K hK
        obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
        clear hK
        induction m with
        | zero =>
          have hset : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
          rw [hset]; simp
        | succ m ihm =>
          have hsp : Finset.Icc 2 (m + 3) = insert (m + 3) (Finset.Icc 2 (m + 2)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn : (m + 3) ∉ Finset.Icc 2 (m + 2) := by simp
          rw [hsp, Finset.sum_insert hn, ihm]
          have hsub_eq : m + 3 - 1 = m + 2 := by omega
          rw [hsub_eq]; ring
      have hsum2 : (∑ d ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) ≤ 2 := by
        calc (∑ d ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)))
            ≤ ∑ d ∈ Finset.Icc 2 (N + 1),
                (2 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 2 / Real.sqrt (d : ℝ)) :=
              Finset.sum_le_sum fun d hd => hterm d (Finset.mem_Icc.mp hd).1
          _ = 2 - 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) := htele N hN_pos
          _ ≤ 2 := by
              have : (0 : ℝ) ≤ 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by positivity
              linarith
      simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one]
      linarith

private lemma nat_prod_primeFactors_pow {n : ℕ} (hn0 : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0

private lemma card_divisors_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hb0 : b = 0
  · simp [hb0]
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
  · intro ⟨d₁, d₂⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.mem_divisors.mp h1).1 (Nat.mem_divisors.mp h2).1, mul_ne_zero ha0 hb0⟩
  · intro ⟨d₁, d₂⟩ hp ⟨e₁, e₂⟩ hq heq
    dsimp only at heq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨g1, g2⟩ := Finset.mem_product.mp hq
    have hd1_a := (Nat.mem_divisors.mp h1).1
    have hd2_b := (Nat.mem_divisors.mp h2).1
    have he1_a := (Nat.mem_divisors.mp g1).1
    have he2_b := (Nat.mem_divisors.mp g2).1
    have he1 : d₁ = e₁ := by
      apply Nat.dvd_antisymm
      · exact (hcop.coprime_dvd_left hd1_a).coprime_dvd_right he2_b |>.dvd_of_dvd_mul_right
          ⟨d₂, heq.symm⟩
      · exact (hcop.coprime_dvd_left he1_a).coprime_dvd_right hd2_b |>.dvd_of_dvd_mul_right
          ⟨e₂, heq⟩
    subst he1
    have hd1_pos : 0 < d₁ := Nat.pos_of_mem_divisors h1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd1_pos heq)
  · intro d hd
    have hdv : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    let d₁ := Nat.gcd d a
    let d₂ := Nat.gcd d b
    have hcop_12 : Nat.Coprime d₁ d₂ :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
    have hmul_dvd : d₁ * d₂ ∣ d :=
      hcop_12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
    have hd_dvd_mul : d ∣ d₁ * d₂ := by
      have h3 : d ∣ Nat.gcd (d * b) (a * b) := Nat.dvd_gcd (dvd_mul_right d b) hdv
      rw [Nat.gcd_mul_right] at h3
      have h5 : d ∣ Nat.gcd (d₁ * d) (d₁ * b) := Nat.dvd_gcd (dvd_mul_left d d₁) h3
      rwa [Nat.gcd_mul_left] at h5
    exact ⟨(d₁, d₂), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩,
      Nat.dvd_antisymm hmul_dvd hd_dvd_mul⟩

lemma exists_divisors_pow10_le_real :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ 10) ≤ C * (n : ℝ) := by
  have hk_le_pow2 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
    intro k; induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  have h10m : ∀ m : ℕ, 7 ≤ m → 10 * (m + 1) ≤ 2 ^ m := by
    intro m hm
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 7 := ⟨m - 7, by omega⟩
    clear hm
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ']; omega
  have hk_large : ∀ k : ℕ, 70 ≤ k → (k + 1) ^ 10 ≤ 2 ^ k := by
    intro k hk
    let m := k / 10
    have hm7 : 7 ≤ m := by dsimp [m]; omega
    have hk_lt : k + 1 ≤ 10 * (m + 1) := by dsimp [m]; omega
    have h10m_le : 10 * m ≤ k := Nat.mul_div_le k 10
    calc (k + 1) ^ 10 ≤ (10 * (m + 1)) ^ 10 := Nat.pow_le_pow_left hk_lt 10
      _ ≤ (2 ^ m) ^ 10 := Nat.pow_le_pow_left (h10m m hm7) 10
      _ = 2 ^ (10 * m) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h10m_le
  let P_small : Finset ℕ := (Finset.range 1024).filter Nat.Prime
  let bVal : ℝ := (70 : ℝ) ^ 10
  have hb_ge1 : (1 : ℝ) ≤ bVal := by dsimp [bVal]; norm_num
  let C_val : ℝ := bVal ^ P_small.card
  have hC_pos : 1 ≤ C_val := one_le_pow₀ hb_ge1
  refine ⟨C_val, hC_pos, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hprod_n : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n :=
    nat_prod_primeFactors_pow hn0
  have hdiv_prod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∏ p ∈ S, p ^ (n.factorization p)).divisors.card =
        ∏ p ∈ S, (n.factorization p + 1) := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons q s hq ih =>
      have hq_pr : q.Prime := hS q (Finset.mem_cons_self q s)
      have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_cons_of_mem hp)
      have hcop : Nat.Coprime (q ^ (n.factorization q)) (∏ p ∈ s, p ^ (n.factorization p)) :=
        Nat.Coprime.prod_right fun p hp =>
          Nat.Coprime.pow _ _ (hq_pr.coprime_iff_not_dvd.mpr fun hdv =>
            hq (((Nat.prime_dvd_prime_iff_eq hq_pr (hs_pr p hp)).mp hdv) ▸ hp))
      rw [Finset.prod_cons, Finset.prod_cons, card_divisors_mul_of_coprime hcop,
        ih hs_pr, Nat.divisors_prime_pow hq_pr, Finset.card_map, Finset.card_range]
  have hcard_eq : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    have h := hdiv_prod n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
    rwa [hprod_n] at h
  let cFactor (p : ℕ) : ℝ := if p < 1024 then bVal else 1
  have hpp_bound : ∀ p ∈ n.primeFactors,
      (((n.factorization p + 1 : ℕ) : ℝ) ^ 10) ≤
        cFactor p * ((p ^ (n.factorization p) : ℕ) : ℝ) := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    set k := n.factorization p
    by_cases hlt : p < 1024
    · dsimp [cFactor]; simp only [hlt, ↓reduceIte]
      rcases lt_or_ge k 70 with hk1 | hk2
      · have h1 : (((k + 1 : ℕ) : ℝ) ^ 10) ≤ bVal := by
          dsimp [bVal]
          have : ((k + 1 : ℕ) : ℝ) ≤ 70 := by exact_mod_cast (by omega : k + 1 ≤ 70)
          exact pow_le_pow_left₀ (by positivity) this 10
        have h2 : (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow k p hp_pr.pos
        calc (((k + 1 : ℕ) : ℝ) ^ 10) ≤ bVal * 1 := by linarith
          _ ≤ bVal * ((p ^ k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      · have h1 : (k + 1) ^ 10 ≤ p ^ k :=
          (hk_large k hk2).trans (Nat.pow_le_pow_left hp_pr.two_le k)
        have h1r : (((k + 1 : ℕ) : ℝ) ^ 10) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast h1
        calc (((k + 1 : ℕ) : ℝ) ^ 10) ≤ 1 * ((p ^ k : ℕ) : ℝ) := by linarith
          _ ≤ bVal * ((p ^ k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hb_ge1 (by positivity)
    · dsimp [cFactor]; simp only [hlt, ↓reduceIte, one_mul]
      have hge : 2 ^ 10 ≤ p := by norm_num; omega
      have hnat : (k + 1) ^ 10 ≤ p ^ k := by
        calc (k + 1) ^ 10 ≤ (2 ^ k) ^ 10 := Nat.pow_le_pow_left (hk_le_pow2 k) 10
          _ = (2 ^ 10) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ p ^ k := Nat.pow_le_pow_left hge k
      exact_mod_cast hnat
  have hprod_le :
      (∏ p ∈ n.primeFactors, (((n.factorization p + 1 : ℕ) : ℝ) ^ 10)) ≤
        (∏ p ∈ n.primeFactors, cFactor p) *
          (∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    have hstep : ∀ (T : Finset ℕ),
        (∀ p ∈ T, (((n.factorization p + 1 : ℕ) : ℝ) ^ 10) ≤
          cFactor p * ((p ^ (n.factorization p) : ℕ) : ℝ)) →
        (∏ p ∈ T, (((n.factorization p + 1 : ℕ) : ℝ) ^ 10)) ≤
          ∏ p ∈ T, (cFactor p * ((p ^ (n.factorization p) : ℕ) : ℝ)) := by
      intro T hT
      induction T using Finset.cons_induction with
      | empty => simp
      | cons q s hq ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        have hnn_lhs : (0 : ℝ) ≤ ∏ p ∈ s, (((n.factorization p + 1 : ℕ) : ℝ) ^ 10) :=
          Finset.prod_nonneg fun _ _ => by positivity
        have hnn_q : (0 : ℝ) ≤ cFactor q * ((q ^ (n.factorization q) : ℕ) : ℝ) := by
          dsimp [cFactor]; split_ifs <;> positivity
        exact mul_le_mul (hT q (Finset.mem_cons_self q s))
          (ih fun p hp => hT p (Finset.mem_cons_of_mem hp)) hnn_lhs hnn_q
    exact hstep n.primeFactors hpp_bound
  have hc_sub : (∏ p ∈ n.primeFactors, cFactor p) ≤ C_val := by
    let S₁ := n.primeFactors.filter (fun p => p < 1024)
    let S₂ := n.primeFactors.filter (fun p => ¬ p < 1024)
    have hunion : n.primeFactors = S₁ ∪ S₂ := by
      ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      by_cases h : p < 1024
      · exact ⟨fun hp => Or.inl ⟨hp, h⟩, fun h' => h'.elim And.left And.left⟩
      · exact ⟨fun hp => Or.inr ⟨hp, h⟩, fun h' => h'.elim And.left And.left⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hunion, Finset.prod_union hdisj]
    have hS₂_one : (∏ p ∈ S₂, cFactor p) = 1 :=
      Finset.prod_eq_one fun p hp => by
        have hnlt := (Finset.mem_filter.mp hp).2
        dsimp [cFactor]; simp only [hnlt, ↓reduceIte]
    rw [hS₂_one, mul_one]
    have hS₁_eq : (∏ p ∈ S₁, cFactor p) = bVal ^ S₁.card := by
      calc (∏ p ∈ S₁, cFactor p) = ∏ _p ∈ S₁, bVal :=
            Finset.prod_congr rfl fun p hp => by
              have hlt := (Finset.mem_filter.mp hp).2
              dsimp [cFactor]; simp only [hlt, ↓reduceIte]
        _ = bVal ^ S₁.card := Finset.prod_const bVal
    rw [hS₁_eq]
    have hsub_P : S₁ ⊆ P_small := by
      intro p hp
      obtain ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Nat.prime_of_mem_primeFactors hpf⟩
    exact pow_le_pow_right₀ hb_ge1 (Finset.card_le_card hsub_P)
  have hcast_lhs : ((n.divisors.card : ℝ) ^ 10) =
      ∏ p ∈ n.primeFactors, (((n.factorization p + 1 : ℕ) : ℝ) ^ 10) := by
    rw [hcard_eq, Nat.cast_prod, Finset.prod_pow]
  have hcast_rhs : (∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ)) = (n : ℝ) := by
    rw [← Nat.cast_prod, hprod_n]
  rw [hcast_lhs]
  rw [hcast_rhs] at hprod_le
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hc_sub (Nat.cast_nonneg n))

/-- Opaque real constant `C ≥ 1` satisfying `(τ(n))¹⁰ ≤ C · n` for all `n ≥ 1`. -/

def divisorsPow10Const : ℝ :=
  exists_divisors_pow10_le_real.choose

lemma divisorsPow10Const_ge_one : 1 ≤ divisorsPow10Const :=
  exists_divisors_pow10_le_real.choose_spec.1

theorem divisors_card_pow10_le {n : ℕ} (hn : 1 ≤ n) :
    ((n.divisors.card : ℝ) ^ 10) ≤ divisorsPow10Const * (n : ℝ) :=
  exists_divisors_pow10_le_real.choose_spec.2 n hn

lemma divisors_card_cubed_le_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ((n.divisors.card : ℝ) ^ 3) ≤
      Real.sqrt divisorsPow10Const * Real.sqrt (n : ℝ) := by
  have hd_pos : 1 ≤ n.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
  have hdr_ge1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast hd_pos
  have h6_le_10 : ((n.divisors.card : ℝ) ^ 6) ≤ ((n.divisors.card : ℝ) ^ 10) :=
    pow_le_pow_right₀ hdr_ge1 (by norm_num)
  have hsq : (((n.divisors.card : ℝ) ^ 3)) ^ 2 ≤ divisorsPow10Const * (n : ℝ) := by
    have : (((n.divisors.card : ℝ) ^ 3)) ^ 2 = ((n.divisors.card : ℝ) ^ 6) := by ring
    rw [this]; exact h6_le_10.trans (divisors_card_pow10_le hn)
  have hC_nn : 0 ≤ divisorsPow10Const := le_trans zero_le_one divisorsPow10Const_ge_one
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul hC_nn] at hsqrt
  exact hsqrt

lemma sum_divisors_cubed_div_sq_le (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ) ^ 2) ≤
      3 * Real.sqrt divisorsPow10Const := by
  calc (∑ d ∈ Finset.Icc 1 N, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ) ^ 2)
      ≤ ∑ d ∈ Finset.Icc 1 N,
          Real.sqrt divisorsPow10Const * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdr
        have hcub := divisors_card_cubed_le_sqrt hd1
        calc ((d.divisors.card : ℝ) ^ 3) / (d : ℝ) ^ 2
            ≤ (Real.sqrt divisorsPow10Const * Real.sqrt (d : ℝ)) / (d : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hcub (by positivity)
          _ = Real.sqrt divisorsPow10Const *
                ((Real.sqrt (d : ℝ)) / ((d : ℝ) * (Real.sqrt (d : ℝ)) ^ 2)) := by
              rw [Real.sq_sqrt hdr.le]; ring
          _ = Real.sqrt divisorsPow10Const *
                ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
              field_simp [hdr.ne', hsd.ne']
    _ = Real.sqrt divisorsPow10Const *
          ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt divisorsPow10Const * 3 :=
        mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three N) (Real.sqrt_nonneg _)
    _ = 3 * Real.sqrt divisorsPow10Const := by ring

/-! ### Section 2: Jacobi Character `chiZ`, Zero Period Sum, and Abel Summation -/

/-- Real quadratic Dirichlet-type character `χ_D(n) = J(D | n)` supported on integers coprime to
`2 |D|` (`0` when `gcd(n, 2 |D|) > 1`, in particular `χ_D(0) = 0` for `D ≠ 0`). -/

def chiZ (D : ℤ) (n : ℕ) : ℤ :=
  if Nat.Coprime n (2 * D.natAbs) then jacobiSym D n else 0

@[simp] lemma chiZ_zero_right {D : ℤ} (hD : D ≠ 0) : chiZ D 0 = 0 := by
  unfold chiZ
  have hne1 : 2 * D.natAbs ≠ 1 := by
    have : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD
    omega
  simp [Nat.coprime_zero_left, hne1]

lemma chiZ_of_coprime {D : ℤ} {n : ℕ} (h : Nat.Coprime n (2 * D.natAbs)) :
    chiZ D n = jacobiSym D n := by
  unfold chiZ; split_ifs; rfl

@[simp] lemma chiZ_one (D : ℤ) : chiZ D 1 = 1 := by
  simp [chiZ, jacobiSym.one_right]

lemma abs_chiZ_le_one (D : ℤ) (n : ℕ) : |(chiZ D n : ℝ)| ≤ 1 := by
  unfold chiZ
  split_ifs with hcop
  · rcases jacobiSym.trichotomy D n with h | h | h <;> rw [h] <;> norm_num
  · simp

lemma chiZ_mul (D : ℤ) (a b : ℕ) : chiZ D (a * b) = chiZ D a * chiZ D b := by
  by_cases ha : Nat.Coprime a (2 * D.natAbs)
  · by_cases hb : Nat.Coprime b (2 * D.natAbs)
    · have hab : Nat.Coprime (a * b) (2 * D.natAbs) := ha.mul_left hb
      rw [chiZ_of_coprime hab, chiZ_of_coprime ha, chiZ_of_coprime hb]
      by_cases ha0 : a = 0
      · subst ha0
        rw [Nat.coprime_zero_left] at ha
        omega
      · by_cases hb0 : b = 0
        · subst hb0
          rw [Nat.coprime_zero_left] at hb
          omega
        · exact jacobiSym.mul_right' D ha0 hb0
    · have hab : ¬ Nat.Coprime (a * b) (2 * D.natAbs) :=
        fun h => hb (h.coprime_dvd_left (dvd_mul_left b a))
      unfold chiZ; simp [hb, hab]
  · have hab : ¬ Nat.Coprime (a * b) (2 * D.natAbs) :=
      fun h => ha (h.coprime_dvd_left (dvd_mul_right a b))
    unfold chiZ; simp [ha, hab]

private lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : Nat.Coprime b m) :
    Nat.Coprime a m := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show a % m = b % m from h,
    ← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

private lemma odd_of_coprime_two {n : ℕ} (h : Nat.Coprime n 2) : Odd n := by
  rw [Nat.odd_iff]
  by_contra hnot
  have h2 : 2 ∣ n := by omega
  have hdv : 2 ∣ Nat.gcd n 2 := Nat.dvd_gcd h2 (dvd_refl 2)
  rw [h.gcd_eq_one] at hdv
  omega

lemma chiZ_periodic (D : ℤ) (n : ℕ) :
    chiZ D (n + 4 * D.natAbs) = chiZ D n := by
  have hcop_iff :
      Nat.Coprime (n + 4 * D.natAbs) (2 * D.natAbs) ↔ Nat.Coprime n (2 * D.natAbs) := by
    have heq : n + 4 * D.natAbs = n + 2 * (2 * D.natAbs) := by ring
    rw [heq, Nat.coprime_add_mul_right_left]
  unfold chiZ
  simp only [hcop_iff]
  split_ifs with hcop
  · have hcop2 : Nat.Coprime n 2 := hcop.coprime_dvd_right (dvd_mul_right 2 D.natAbs)
    have hodd_n : Odd n := odd_of_coprime_two hcop2
    have hodd_add : Odd (n + 4 * D.natAbs) := hodd_n.add_even ⟨2 * D.natAbs, by ring⟩
    rw [jacobiSym.mod_right D hodd_add, jacobiSym.mod_right D hodd_n, Nat.add_mod_right]
  · rfl

private lemma exists_nonresidue_jacobiSym {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ a : ℕ, 1 ≤ a ∧ Nat.Coprime a p ∧ jacobiSym (a : ℤ) p = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
  let a : ℕ := (u : ZMod p).val
  have hu_ne0 : (u : ZMod p) ≠ 0 := Units.ne_zero u
  have ha_pos : 1 ≤ a := by
    dsimp [a]
    by_contra h0
    have ha0 : (u : ZMod p).val = 0 := by omega
    exact hu_ne0 ((ZMod.val_eq_zero (u : ZMod p)).mp ha0)
  have ha_lt : a < p := (u : ZMod p).val_lt
  have hcop : Nat.Coprime a p :=
    (hp.coprime_iff_not_dvd.mpr fun hdv => Nat.not_lt.mpr (Nat.le_of_dvd ha_pos hdv) ha_lt).symm
  have hcast : ((a : ℤ) : ZMod p) = (u : ZMod p) := by
    dsimp [a]; simp
  have hjac : jacobiSym (a : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p (a : ℤ)]
    unfold legendreSym
    rwa [hcast]
  exact ⟨a, ha_pos, hcop, hjac⟩

private lemma exists_odd_part (K : ℕ) (hK : 1 ≤ K) :
    ∃ (e m : ℕ), K = 2 ^ e * m ∧ Odd m := by
  have hK0 : K ≠ 0 := by omega
  refine ⟨K.factorization 2, K / 2 ^ (K.factorization 2), ?_, ?_⟩
  · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd K 2)).symm
  · rw [Nat.odd_iff]
    by_contra hev
    have h2dvd : 2 ∣ K / 2 ^ (K.factorization 2) := by omega
    exact Nat.not_dvd_ordCompl Nat.prime_two hK0 h2dvd

lemma exists_coprime_chiZ_neg_one {D : ℤ} (hD : D ≠ 0) (hnsq : ¬ IsSquare D) :
    ∃ n : ℕ, 1 ≤ n ∧ Nat.Coprime n (4 * D.natAbs) ∧ chiZ D n = -1 := by
  set K := D.natAbs
  have hK_pos : 1 ≤ K := Int.natAbs_pos.mpr hD
  obtain ⟨e₂, M_odd, hK_eq, hM_odd⟩ := exists_odd_part K hK_pos
  have hM_pos : 1 ≤ M_odd := by
    rcases M_odd with _ | k
    · simp at hM_odd
    · omega
  have hcop_8_M : Nat.Coprime 8 M_odd := by
    have hcop2 : Nat.Coprime 2 M_odd :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun hdv => by
        rcases hM_odd with ⟨k, hk⟩; omega
    exact hcop2.pow_left 3
  by_cases hM_sq : ∃ s : ℕ, M_odd = s * s
  · obtain ⟨s_odd, hs_eq⟩ := hM_sq
    by_cases he₂_even : Even e₂
    · rcases he₂_even with ⟨r₂, hr₂⟩
      have hK_sq : K = (2 ^ r₂ * s_odd) * (2 ^ r₂ * s_odd) := by
        rw [hK_eq, hr₂, hs_eq]; ring
      have hD_neg : D = -(K : ℤ) := by
        rcases Int.natAbs_eq D with hpos | hneg
        · exfalso; apply hnsq
          refine ⟨((2 ^ r₂ * s_odd : ℕ) : ℤ), ?_⟩
          rw [hpos]
          change (K : ℤ) = _
          rw [hK_sq]; push_cast; ring
        · exact hneg
      let crt := Nat.chineseRemainder hcop_8_M 3 1
      let n : ℕ := crt.val + 8 * M_odd
      have hn_pos : 1 ≤ n := by dsimp [n]; omega
      have hn_mod8 : n % 8 = 3 := by
        have h1 : crt.val % 8 = 3 % 8 := crt.property.1
        dsimp [n]; rw [Nat.add_mul_mod_self_left, h1]
      have hn_modM : n ≡ 1 [MOD M_odd] := by
        dsimp [n]
        have h1 : crt.val % M_odd = 1 % M_odd := crt.property.2
        change (crt.val + 8 * M_odd) % M_odd = 1 % M_odd
        rwa [mul_comm 8 M_odd, Nat.add_mul_mod_self_left]
      have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
      have hn_cop2 : Nat.Coprime n 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      have hn_copM : Nat.Coprime n M_odd :=
        coprime_of_modEq hn_modM (Nat.coprime_one_left M_odd)
      have hn_cop4K : Nat.Coprime n (4 * K) := by
        rw [hK_eq]
        exact (hn_cop2.pow_right 2).mul_right ((hn_cop2.pow_right e₂).mul_right hn_copM)
      have hn_cop2K : Nat.Coprime n (2 * K) :=
        hn_cop4K.coprime_dvd_right ⟨2, by ring⟩
      refine ⟨n, hn_pos, hn_cop4K, ?_⟩
      rw [chiZ_of_coprime hn_cop2K]
      have hD_fact : D = (-1 : ℤ) * (((2 ^ r₂ * s_odd : ℕ) : ℤ) ^ 2) := by
        rw [hD_neg, hK_sq]; push_cast; ring
      have hcop_sq : Int.gcd ((2 ^ r₂ * s_odd : ℕ) : ℤ) n = 1 := by
        change Nat.Coprime (2 ^ r₂ * s_odd) n
        exact ((hn_cop2.pow_right r₂).mul_right
          (hn_copM.coprime_dvd_right ⟨s_odd, hs_eq⟩)).symm
      rw [hD_fact, jacobiSym.mul_left, jacobiSym.sq_one' hcop_sq, mul_one,
        jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_three_mod_four (by omega : n % 4 = 3)]
    · have he₂_odd : Odd e₂ := Nat.not_even_iff_odd.mp he₂_even
      rcases he₂_odd with ⟨r₂, hr₂⟩
      let crt := Nat.chineseRemainder hcop_8_M 5 1
      let n : ℕ := crt.val + 8 * M_odd
      have hn_pos : 1 ≤ n := by dsimp [n]; omega
      have hn_mod8 : n % 8 = 5 := by
        have h1 : crt.val % 8 = 5 % 8 := crt.property.1
        dsimp [n]; rw [Nat.add_mul_mod_self_left, h1]
      have hn_modM : n ≡ 1 [MOD M_odd] := by
        dsimp [n]
        have h1 : crt.val % M_odd = 1 % M_odd := crt.property.2
        change (crt.val + 8 * M_odd) % M_odd = 1 % M_odd
        rwa [mul_comm 8 M_odd, Nat.add_mul_mod_self_left]
      have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
      have hn_cop2 : Nat.Coprime n 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      have hn_copM : Nat.Coprime n M_odd :=
        coprime_of_modEq hn_modM (Nat.coprime_one_left M_odd)
      have hn_cop4K : Nat.Coprime n (4 * K) := by
        rw [hK_eq]
        exact (hn_cop2.pow_right 2).mul_right ((hn_cop2.pow_right e₂).mul_right hn_copM)
      have hn_cop2K : Nat.Coprime n (2 * K) :=
        hn_cop4K.coprime_dvd_right ⟨2, by ring⟩
      refine ⟨n, hn_pos, hn_cop4K, ?_⟩
      rw [chiZ_of_coprime hn_cop2K]
      have hjac_neg1 : jacobiSym (-1 : ℤ) n = 1 := by
        rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_one_mod_four (by omega : n % 4 = 1)]
      have hjac_2 : jacobiSym (2 : ℤ) n = -1 := by
        rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_mod_eight, hn_mod8]
        decide
      have hjac_K : jacobiSym (K : ℤ) n = -1 := by
        have hK_cast : (K : ℤ) = (2 : ℤ) * (((2 ^ r₂ * s_odd : ℕ) : ℤ) ^ 2) := by
          rw [hK_eq, hr₂, hs_eq]; push_cast; ring
        have hcop_sq : Int.gcd ((2 ^ r₂ * s_odd : ℕ) : ℤ) n = 1 := by
          change Nat.Coprime (2 ^ r₂ * s_odd) n
          exact ((hn_cop2.pow_right r₂).mul_right
            (hn_copM.coprime_dvd_right ⟨s_odd, hs_eq⟩)).symm
        rw [hK_cast, jacobiSym.mul_left, jacobiSym.sq_one' hcop_sq, mul_one, hjac_2]
      rcases Int.natAbs_eq D with hpos | hneg
      · rw [hpos]; exact hjac_K
      · rw [hneg]
        change jacobiSym (-(K : ℤ)) n = -1
        rw [show -(K : ℤ) = (-1 : ℤ) * (K : ℤ) by ring,
          jacobiSym.mul_left, hjac_neg1, one_mul, hjac_K]
  · have hex_odd_p : ∃ p ∈ M_odd.primeFactors, Odd (M_odd.factorization p) := by
      by_contra hall
      push Not at hall
      apply hM_sq
      let s : ℕ := ∏ p ∈ M_odd.primeFactors, p ^ (M_odd.factorization p / 2)
      refine ⟨s, ?_⟩
      have hprod := nat_prod_primeFactors_pow (by omega : M_odd ≠ 0)
      calc M_odd = ∏ p ∈ M_odd.primeFactors, p ^ (M_odd.factorization p) := hprod.symm
        _ = ∏ p ∈ M_odd.primeFactors, (p ^ (M_odd.factorization p / 2)) ^ 2 := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have hev : Even (M_odd.factorization p) := Nat.not_odd_iff_even.mp (hall p hp)
            rcases hev with ⟨k, hk⟩
            rw [← pow_mul, hk]
            congr 1; omega
        _ = (∏ p ∈ M_odd.primeFactors, p ^ (M_odd.factorization p / 2)) ^ 2 := Finset.prod_pow _ _ _
        _ = s * s := sq s
    obtain ⟨p, hp_mem, hp_odd_val⟩ := hex_odd_p
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h2dvd : 2 ∣ M_odd := Nat.dvd_of_mem_primeFactors hp_mem
      rcases hM_odd with ⟨k, hk⟩; omega
    obtain ⟨a₀, _, ha₀_cop, ha₀_jac⟩ := exists_nonresidue_jacobiSym hp_pr hp_ne2
    set v := M_odd.factorization p
    set pv := p ^ v
    set M_rem := M_odd / pv
    have hpv_dvd : pv ∣ M_odd := Nat.ordProj_dvd M_odd p
    have hM_split : M_odd = pv * M_rem := (Nat.mul_div_cancel' hpv_dvd).symm
    have hcop_p_rem : Nat.Coprime p M_rem :=
      hp_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp_pr (by omega))
    have hcop_pv_rem : Nat.Coprime pv M_rem := hcop_p_rem.pow_left v
    have hcop_8_pv : Nat.Coprime 8 pv := hcop_8_M.coprime_dvd_right hpv_dvd
    have hcop_crt : Nat.Coprime (8 * M_rem) pv := hcop_8_pv.mul_left hcop_pv_rem.symm
    let crt := Nat.chineseRemainder hcop_crt 1 a₀
    let n : ℕ := crt.val + 8 * M_odd
    have hn_pos : 1 ≤ n := by dsimp [n]; omega
    have h8M_eq : 8 * M_odd = (8 * M_rem) * pv := by rw [hM_split]; ring
    have hn_mod_8rem : n ≡ 1 [MOD 8 * M_rem] := by
      have h1 : crt.val % (8 * M_rem) = 1 % (8 * M_rem) := crt.property.1
      change (crt.val + 8 * M_odd) % (8 * M_rem) = 1 % (8 * M_rem)
      rw [h8M_eq, Nat.add_mul_mod_self_left, h1]
    have hn_mod_pv : n ≡ a₀ [MOD pv] := by
      have h2 : crt.val % pv = a₀ % pv := crt.property.2
      change (crt.val + 8 * M_odd) % pv = a₀ % pv
      rw [h8M_eq, Nat.add_mul_mod_self_right, h2]
    have hn_mod8 : n % 8 = 1 := by
      have hmod8 : n ≡ 1 [MOD 8] := hn_mod_8rem.of_dvd (dvd_mul_right 8 M_rem)
      change n % 8 = 1 % 8 at hmod8
      simpa using hmod8
    have hn_mod_rem : n ≡ 1 [MOD M_rem] := hn_mod_8rem.of_dvd (dvd_mul_left M_rem 8)
    have hv_pos : 1 ≤ v := by
      rcases hp_odd_val with ⟨k, hk⟩; omega
    have hp_dvd_pv : p ∣ pv := dvd_pow_self p (by omega)
    have hn_mod_p : n ≡ a₀ [MOD p] := hn_mod_pv.of_dvd hp_dvd_pv
    have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
    have hn_cop2 : Nat.Coprime n 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
    have hn_cop_rem : Nat.Coprime n M_rem :=
      coprime_of_modEq hn_mod_rem (Nat.coprime_one_left M_rem)
    have hn_cop_p : Nat.Coprime n p :=
      coprime_of_modEq hn_mod_p ha₀_cop
    have hn_cop_M : Nat.Coprime n M_odd := by
      rw [hM_split]; exact (hn_cop_p.pow_right v).mul_right hn_cop_rem
    have hn_cop4K : Nat.Coprime n (4 * K) := by
      rw [hK_eq]
      exact (hn_cop2.pow_right 2).mul_right ((hn_cop2.pow_right e₂).mul_right hn_cop_M)
    have hn_cop2K : Nat.Coprime n (2 * K) :=
      hn_cop4K.coprime_dvd_right ⟨2, by ring⟩
    refine ⟨n, hn_pos, hn_cop4K, ?_⟩
    rw [chiZ_of_coprime hn_cop2K]
    have hjac_neg1 : jacobiSym (-1 : ℤ) n = 1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_one_mod_four (by omega : n % 4 = 1)]
    have hjac_2 : jacobiSym (2 : ℤ) n = 1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_mod_eight, hn_mod8]
      decide
    have hrem_odd : Odd M_rem := by
      rcases hM_odd with ⟨k, hk⟩
      by_contra hev_r
      have h2r : 2 ∣ M_rem := by rw [Nat.not_odd_iff_even] at hev_r; exact even_iff_two_dvd.mp hev_r
      have h2M : 2 ∣ M_odd := h2r.trans ⟨pv, by rw [hM_split, mul_comm]⟩
      omega
    have hp_odd : Odd p := hp_pr.odd_of_ne_two hp_ne2
    have hjac_rem : jacobiSym (M_rem : ℤ) n = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hrem_odd (by omega : n % 4 = 1)]
      rw [jacobiSym.mod_left (n : ℤ) M_rem]
      have hmod_int : (n : ℤ) % (M_rem : ℤ) = ((1 : ℕ) : ℤ) % (M_rem : ℤ) := by
        exact_mod_cast (show n % M_rem = 1 % M_rem from hn_mod_rem)
      rw [hmod_int, Nat.cast_one, ← jacobiSym.mod_left (1 : ℤ) M_rem, jacobiSym.one_left]
    have hjac_p : jacobiSym (p : ℤ) n = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd (by omega : n % 4 = 1)]
      rw [jacobiSym.mod_left (n : ℤ) p]
      have hmod_int : (n : ℤ) % (p : ℤ) = (a₀ : ℤ) % (p : ℤ) := by
        exact_mod_cast (show n % p = a₀ % p from hn_mod_p)
      rw [hmod_int, ← jacobiSym.mod_left (a₀ : ℤ) p, ha₀_jac]
    have hjac_pv : jacobiSym (pv : ℤ) n = -1 := by
      dsimp [pv]
      rw [jacobiSym.pow_left, hjac_p]
      rcases hp_odd_val with ⟨k, hk⟩
      rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hjac_K : jacobiSym (K : ℤ) n = -1 := by
      rw [hK_eq, hM_split]
      push_cast
      rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left,
        hjac_2, one_pow, one_mul, hjac_pv, hjac_rem, mul_one]
    rcases Int.natAbs_eq D with hpos | hneg
    · rw [hpos]; exact hjac_K
    · rw [hneg]
      change jacobiSym (-(K : ℤ)) n = -1
      rw [show -(K : ℤ) = (-1 : ℤ) * (K : ℤ) by ring,
        jacobiSym.mul_left, hjac_neg1, one_mul, hjac_K]

lemma chiZ_mod_period (D : ℤ) (n : ℕ) :
    chiZ D (n % (4 * D.natAbs)) = chiZ D n := by
  set Q := 4 * D.natAbs
  have hiter : ∀ k : ℕ, chiZ D (n % Q + k * Q) = chiZ D (n % Q) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show n % Q + (k + 1) * Q = (n % Q + k * Q) + Q by ring, chiZ_periodic D, ih]
  have hdiv : n % Q + (n / Q) * Q = n := by
    rw [mul_comm]; exact Nat.mod_add_div n Q
  simpa [hdiv] using (hiter (n / Q)).symm

/-- **Exact Zero Period Sum of `chiZ D` for Every Non-Square `D ≠ 0`**:
`∑_{n = 0}^{4 |D| - 1} χ_D(n) = 0`. -/

theorem sum_chiZ_period_eq_zero {D : ℤ} (hD : D ≠ 0) (hnsq : ¬ IsSquare D) :
    (∑ n ∈ Finset.range (4 * D.natAbs), chiZ D n) = 0 := by
  set Q := 4 * D.natAbs
  have hQ_pos : 1 ≤ Q := by
    have : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD
    dsimp [Q]; omega
  obtain ⟨n₀, _, hn₀_cop, hn₀_neg⟩ := exists_coprime_chiZ_neg_one hD hnsq
  set S := ∑ n ∈ Finset.range Q, chiZ D n
  have hperm : (∑ n ∈ Finset.range Q, chiZ D ((n₀ * n) % Q)) = S := by
    refine Finset.sum_bij (fun n _ => (n₀ * n) % Q) ?_ ?_ ?_ ?_
    · intro n _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hQ_pos)
    · intro a ha b hb heq
      have ha_lt : a < Q := Finset.mem_range.mp ha
      have hb_lt : b < Q := Finset.mem_range.mp hb
      have hmod : n₀ * a ≡ n₀ * b [MOD Q] := heq
      have hmod' : a ≡ b [MOD Q] := Nat.ModEq.cancel_left_of_coprime hn₀_cop.symm hmod
      change a % Q = b % Q at hmod'
      rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod'
    · intro y hy
      have hy_lt : y < Q := Finset.mem_range.mp hy
      let _ : NeZero Q := ⟨by omega⟩
      let u₀ : (ZMod Q)ˣ := ZMod.unitOfCoprime n₀ hn₀_cop
      let x : ℕ := ((u₀⁻¹ : (ZMod Q)ˣ) : ZMod Q).val * y % Q
      refine ⟨x, Finset.mem_range.mpr (Nat.mod_lt _ hQ_pos), ?_⟩
      have hzmod : (((n₀ * x) % Q : ℕ) : ZMod Q) = (y : ZMod Q) := by
        rw [ZMod.natCast_mod]
        dsimp [x]
        rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
        have hu : (n₀ : ZMod Q) * ((u₀⁻¹ : (ZMod Q)ˣ) : ZMod Q) = 1 := by
          change ((u₀ : ZMod Q) * ((u₀⁻¹ : (ZMod Q)ˣ) : ZMod Q)) = 1
          exact Units.mul_inv u₀
        rw [← mul_assoc, hu, one_mul]
      have h1 : (n₀ * x) % Q < Q := Nat.mod_lt _ hQ_pos
      have hv := congrArg ZMod.val hzmod
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt hy_lt] at hv
    · intro _ _; rfl
  have hneg_S : -S = S := by
    calc -S = (-1) * S := by ring
      _ = chiZ D n₀ * ∑ n ∈ Finset.range Q, chiZ D n := by rw [hn₀_neg]
      _ = ∑ n ∈ Finset.range Q, (chiZ D n₀ * chiZ D n) := Finset.mul_sum _ _ _
      _ = ∑ n ∈ Finset.range Q, chiZ D ((n₀ * n) % Q) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [chiZ_mod_period D, chiZ_mul]
      _ = S := hperm
  omega

lemma abs_sum_chiZ_Icc_le {D : ℤ} (hD : D ≠ 0) (hnsq : ¬ IsSquare D) (N : ℕ) :
    |(∑ n ∈ Finset.Icc 1 N, (chiZ D n : ℝ))| ≤ 4 * (D.natAbs : ℝ) := by
  set Q := 4 * D.natAbs
  have hQ_pos : 1 ≤ Q := by
    have : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD
    dsimp [Q]; omega
  have hsum_range : (∑ n ∈ Finset.Icc 1 N, chiZ D n) = ∑ n ∈ Finset.range (N + 1), chiZ D n := by
    have hsp : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hn0 : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
    rw [hsp, Finset.sum_insert hn0, chiZ_zero_right hD, zero_add]
  have hblock_zero : ∀ q : ℕ, (∑ n ∈ Finset.range (q * Q), chiZ D n) = 0 := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * Q = q * Q + Q by ring, Finset.sum_range_add, ih, zero_add]
      have hper : (∑ x ∈ Finset.range Q, chiZ D (q * Q + x)) =
          ∑ x ∈ Finset.range Q, chiZ D x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have := chiZ_mod_period D (q * Q + x)
        rw [Nat.mul_add_mod_self_right] at this
        rw [← this, chiZ_mod_period D]
      rw [hper, sum_chiZ_period_eq_zero hD hnsq]
  set q := (N + 1) / Q
  set r := (N + 1) % Q
  have hdiv : q * Q + r = N + 1 := by rw [mul_comm]; exact Nat.div_add_mod (N + 1) Q
  have hr_lt : r < Q := Nat.mod_lt _ hQ_pos
  have hrem_eq : (∑ n ∈ Finset.range (N + 1), chiZ D n) =
      ∑ x ∈ Finset.range r, chiZ D (q * Q + x) := by
    rw [← hdiv, Finset.sum_range_add, hblock_zero q, zero_add]
  have hcast : (∑ n ∈ Finset.Icc 1 N, (chiZ D n : ℝ)) =
      ∑ x ∈ Finset.range r, (chiZ D (q * Q + x) : ℝ) := by
    exact_mod_cast (hsum_range.trans hrem_eq)
  rw [hcast]
  calc |(∑ x ∈ Finset.range r, (chiZ D (q * Q + x) : ℝ))|
      ≤ ∑ x ∈ Finset.range r, |(chiZ D (q * Q + x) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Finset.range r, (1 : ℝ) := Finset.sum_le_sum fun x _ => abs_chiZ_le_one D _
    _ = (r : ℝ) := by simp
    _ ≤ (Q : ℝ) := by exact_mod_cast hr_lt.le
    _ = 4 * (D.natAbs : ℝ) := by dsimp [Q]; push_cast; ring

/-- **Abel Summation for `∑_{d = 1}^N χ_D(d) / d`**:
For every non-square `D ≠ 0` and every `N : ℕ`,
`|∑_{d = 1}^N χ_D(d) / d| ≤ 5 + log(4 |D|)`. -/

theorem abs_sum_chiZ_div_le {D : ℤ} (hD : D ≠ 0) (hnsq : ¬ IsSquare D) (N : ℕ) :
    |(∑ d ∈ Finset.Icc 1 N, (chiZ D d : ℝ) / (d : ℝ))| ≤
      5 + Real.log (4 * (D.natAbs : ℝ)) := by
  set Q := 4 * D.natAbs
  have hK_pos : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD
  have hQ_pos : 1 ≤ Q := by dsimp [Q]; omega
  have hQr_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
  have hQr_eq : (Q : ℝ) = 4 * (D.natAbs : ℝ) := by dsimp [Q]; push_cast; ring
  have hlogQ_nn : 0 ≤ Real.log (4 * (D.natAbs : ℝ)) := by
    rw [← hQr_eq]; exact Real.log_nonneg hQr_ge1
  by_cases hN_le : N ≤ Q
  · rcases eq_zero_or_pos N with rfl | hN_pos
    · have hemp : Finset.Icc 1 0 = ∅ := by decide
      rw [hemp, Finset.sum_empty, abs_zero]
      linarith
    · calc |(∑ d ∈ Finset.Icc 1 N, (chiZ D d : ℝ) / (d : ℝ))|
          ≤ ∑ d ∈ Finset.Icc 1 N, |(chiZ D d : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
            rw [abs_div, abs_of_pos hd_pos]
            exact div_le_div_of_nonneg_right (abs_chiZ_le_one D d) hd_pos.le
        _ ≤ ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right hN_le) (fun _ _ _ => by positivity)
        _ ≤ 1 + Real.log (Q : ℝ) := harmonic_Icc_le_one_add_log hQ_pos
        _ ≤ 5 + Real.log (4 * (D.natAbs : ℝ)) := by rw [hQr_eq]; linarith
  · push Not at hN_le
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 Q ∪ Finset.Icc (Q + 1) N := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 Q) (Finset.Icc (Q + 1) N) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : |(∑ d ∈ Finset.Icc 1 Q, (chiZ D d : ℝ) / (d : ℝ))| ≤
        1 + Real.log (4 * (D.natAbs : ℝ)) := by
      rw [← hQr_eq]
      calc |(∑ d ∈ Finset.Icc 1 Q, (chiZ D d : ℝ) / (d : ℝ))|
          ≤ ∑ d ∈ Finset.Icc 1 Q, |(chiZ D d : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
            rw [abs_div, abs_of_pos hd_pos]
            exact div_le_div_of_nonneg_right (abs_chiZ_le_one D d) hd_pos.le
        _ ≤ 1 + Real.log (Q : ℝ) := harmonic_Icc_le_one_add_log hQ_pos
    let S_part (m : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 m, (chiZ D n : ℝ)
    have hS_bound : ∀ m : ℕ, |S_part m| ≤ (Q : ℝ) := fun m => by
      rw [hQr_eq]; exact abs_sum_chiZ_Icc_le hD hnsq m
    have hS_diff : ∀ d : ℕ, 1 ≤ d → (chiZ D d : ℝ) = S_part d - S_part (d - 1) := by
      intro d hd1
      dsimp [S_part]
      have hsp : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : d ∉ Finset.Icc 1 (d - 1) := by simp; omega
      rw [hsp, Finset.sum_insert hnot]; ring
    have habel : ∀ M : ℕ, Q < M →
        (∑ d ∈ Finset.Icc (Q + 1) M, (chiZ D d : ℝ) / (d : ℝ)) =
          S_part M / (M : ℝ) - S_part Q / ((Q + 1 : ℕ) : ℝ) +
            ∑ d ∈ Finset.Icc (Q + 1) (M - 1),
              S_part d * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
      intro M hQM
      obtain ⟨k, rfl⟩ : ∃ k, M = Q + 1 + k := ⟨M - (Q + 1), by omega⟩
      clear hQM
      induction k with
      | zero =>
        have h1 : Finset.Icc (Q + 1) (Q + 1 + 0) = ({Q + 1} : Finset ℕ) := by
          rw [Nat.add_zero]; exact Finset.Icc_self (Q + 1)
        have h2 : Finset.Icc (Q + 1) (Q + 1 + 0 - 1) = ∅ := by
          rw [Nat.add_zero, Nat.add_sub_cancel]; exact Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self Q)
        rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero,
          hS_diff (Q + 1) (by omega)]
        simp; ring
      | succ k ih =>
        have hsp1 : Finset.Icc (Q + 1) (Q + 1 + (k + 1)) =
            insert (Q + 1 + k + 1) (Finset.Icc (Q + 1) (Q + 1 + k)) := by
          generalize Q + 1 = q1
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn1 : (Q + 1 + k + 1) ∉ Finset.Icc (Q + 1) (Q + 1 + k) := by simp
        have hsp2 : Finset.Icc (Q + 1) (Q + 1 + (k + 1) - 1) =
            insert (Q + 1 + k) (Finset.Icc (Q + 1) (Q + 1 + k - 1)) := by
          generalize Q + 1 = q1
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn2 : (Q + 1 + k) ∉ Finset.Icc (Q + 1) (Q + 1 + k - 1) := by
          rw [Finset.mem_Icc]; have : 1 ≤ Q + 1 := Nat.succ_pos Q; omega
        rw [hsp1, Finset.sum_insert hn1, ih, hsp2, Finset.sum_insert hn2,
          hS_diff (Q + 1 + k + 1) (by omega)]
        have hsub : Q + 1 + k + 1 - 1 = Q + 1 + k := by omega
        have hadd_eq : Q + 1 + (k + 1) = Q + 1 + k + 1 := by omega
        rw [hsub, hadd_eq]; ring
    have htail_tele : ∀ M : ℕ, Q < M →
        (∑ d ∈ Finset.Icc (Q + 1) (M - 1),
          ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ))) =
          (1 : ℝ) / ((Q + 1 : ℕ) : ℝ) - (1 : ℝ) / (M : ℝ) := by
      intro M hQM
      obtain ⟨k, rfl⟩ : ∃ k, M = Q + 1 + k := ⟨M - (Q + 1), by omega⟩
      clear hQM
      induction k with
      | zero =>
        have h2 : Finset.Icc (Q + 1) (Q + 1 + 0 - 1) = ∅ := by
          rw [Nat.add_zero, Nat.add_sub_cancel]; exact Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self Q)
        rw [h2]; simp
      | succ k ih =>
        have hsp : Finset.Icc (Q + 1) (Q + 1 + (k + 1) - 1) =
            insert (Q + 1 + k) (Finset.Icc (Q + 1) (Q + 1 + k - 1)) := by
          generalize Q + 1 = q1
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn : (Q + 1 + k) ∉ Finset.Icc (Q + 1) (Q + 1 + k - 1) := by
          rw [Finset.mem_Icc]; have : 1 ≤ Q + 1 := Nat.succ_pos Q; omega
        rw [hsp, Finset.sum_insert hn, ih]
        have hadd_eq : Q + 1 + (k + 1) = Q + 1 + k + 1 := by omega
        rw [hadd_eq]; ring
    have htail : |(∑ d ∈ Finset.Icc (Q + 1) N, (chiZ D d : ℝ) / (d : ℝ))| ≤ 4 := by
      rw [habel N hN_le]
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le Q) hN_le)
      have h1 : |S_part N / (N : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hNr, div_le_one hNr]
        exact (hS_bound N).trans (by exact_mod_cast hN_le.le)
      have hQ1r : (0 : ℝ) < ((Q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos Q)
      have h2 : |S_part Q / ((Q + 1 : ℕ) : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hQ1r, div_le_one hQ1r]
        exact (hS_bound Q).trans (by exact_mod_cast Nat.le_succ Q)
      have h3 : |(∑ d ∈ Finset.Icc (Q + 1) (N - 1),
            S_part d * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)))| ≤ 2 := by
        calc |(∑ d ∈ Finset.Icc (Q + 1) (N - 1),
              S_part d * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)))|
            ≤ ∑ d ∈ Finset.Icc (Q + 1) (N - 1),
                |S_part d * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Finset.Icc (Q + 1) (N - 1),
                (Q : ℝ) * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd_pos : (0 : ℝ) < (d : ℝ) :=
                Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos Q) (Finset.mem_Icc.mp hd).1)
              have hdiff_nn : 0 ≤ (1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by
                have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
                linarith [one_div_le_one_div_of_le hd_pos hle]
              rw [abs_mul, abs_of_nonneg hdiff_nn]
              exact mul_le_mul_of_nonneg_right (hS_bound d) hdiff_nn
          _ = (Q : ℝ) * ∑ d ∈ Finset.Icc (Q + 1) (N - 1),
                ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ = (Q : ℝ) * ((1 : ℝ) / ((Q + 1 : ℕ) : ℝ) - (1 : ℝ) / (N : ℝ)) := by
              rw [htail_tele N hN_le]
          _ ≤ (Q : ℝ) * ((1 : ℝ) / ((Q + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Nat.cast_nonneg Q)
          _ = (Q : ℝ) / ((Q + 1 : ℕ) : ℝ) := mul_one_div _ _
          _ ≤ 2 := le_trans ((div_le_one hQ1r).mpr (by exact_mod_cast Nat.le_succ Q)) (by norm_num)
      calc |S_part N / (N : ℝ) - S_part Q / ((Q + 1 : ℕ) : ℝ) +
              ∑ d ∈ Finset.Icc (Q + 1) (N - 1),
                S_part d * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ))|
          ≤ |S_part N / (N : ℝ) - S_part Q / ((Q + 1 : ℕ) : ℝ)| +
              |∑ d ∈ Finset.Icc (Q + 1) (N - 1),
                S_part d * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ))| :=
            abs_add_le _ _
        _ ≤ (|S_part N / (N : ℝ)| + |S_part Q / ((Q + 1 : ℕ) : ℝ)|) + 2 :=
            add_le_add (abs_sub _ _) h3
        _ ≤ (1 + 1) + 2 := by linarith
        _ = 4 := by norm_num
    calc |(∑ d ∈ Finset.Icc 1 Q, (chiZ D d : ℝ) / (d : ℝ)) +
            (∑ d ∈ Finset.Icc (Q + 1) N, (chiZ D d : ℝ) / (d : ℝ))|
        ≤ |(∑ d ∈ Finset.Icc 1 Q, (chiZ D d : ℝ) / (d : ℝ))| +
            |(∑ d ∈ Finset.Icc (Q + 1) N, (chiZ D d : ℝ) / (d : ℝ))| := abs_add_le _ _
      _ ≤ (1 + Real.log (4 * (D.natAbs : ℝ))) + 4 := add_le_add hhead htail
      _ = 5 + Real.log (4 * (D.natAbs : ℝ)) := by ring

lemma sum_chiZ_divisors_nonneg (D : ℤ) {e : ℕ} (he : 1 ≤ e) :
    0 ≤ ∑ d ∈ e.divisors, chiZ D d := by
  have he0 : e ≠ 0 := by omega
  have hprod_e : (∏ p ∈ e.primeFactors, p ^ (e.factorization p)) = e :=
    nat_prod_primeFactors_pow he0
  have hmult_conv : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → Nat.Coprime a b →
      (∑ d ∈ (a * b).divisors, chiZ D d) =
        (∑ d₁ ∈ a.divisors, chiZ D d₁) * (∑ d₂ ∈ b.divisors, chiZ D d₂) := by
    intro a b ha0 hb0 hcop
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro ⟨d₁, d₂⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact Nat.mem_divisors.mpr
        ⟨mul_dvd_mul (Nat.mem_divisors.mp h1).1 (Nat.mem_divisors.mp h2).1, mul_ne_zero ha0 hb0⟩
    · intro ⟨d₁, d₂⟩ hp ⟨e₁, e₂⟩ hq heq
      dsimp only at heq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      obtain ⟨g1, g2⟩ := Finset.mem_product.mp hq
      have he1 : d₁ = e₁ := by
        apply Nat.dvd_antisymm
        · exact (hcop.coprime_dvd_left (Nat.mem_divisors.mp h1).1).coprime_dvd_right
            (Nat.mem_divisors.mp g2).1 |>.dvd_of_dvd_mul_right ⟨d₂, heq.symm⟩
        · exact (hcop.coprime_dvd_left (Nat.mem_divisors.mp g1).1).coprime_dvd_right
            (Nat.mem_divisors.mp h2).1 |>.dvd_of_dvd_mul_right ⟨e₂, heq⟩
      subst he1
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors h1) heq)
    · intro d hd
      have hdv : d ∣ a * b := (Nat.mem_divisors.mp hd).1
      let d₁ := Nat.gcd d a
      let d₂ := Nat.gcd d b
      have hcop_12 : Nat.Coprime d₁ d₂ :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
      have hmul_dvd : d₁ * d₂ ∣ d :=
        hcop_12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      have hd_dvd_mul : d ∣ d₁ * d₂ := by
        have h3 : d ∣ Nat.gcd (d * b) (a * b) := Nat.dvd_gcd (dvd_mul_right d b) hdv
        rw [Nat.gcd_mul_right] at h3
        have h5 : d ∣ Nat.gcd (d₁ * d) (d₁ * b) := Nat.dvd_gcd (dvd_mul_left d d₁) h3
        rwa [Nat.gcd_mul_left] at h5
      exact ⟨(d₁, d₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩,
        Nat.dvd_antisymm hmul_dvd hd_dvd_mul⟩
    · intro ⟨d₁, d₂⟩ _; exact (chiZ_mul D d₁ d₂).symm
  have hpp_nn : ∀ {p : ℕ} (hp : p.Prime) (k : ℕ),
      0 ≤ ∑ d ∈ (p ^ k).divisors, chiZ D d := by
    intro p hp k
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    have hpow_chi : ∀ j : ℕ, chiZ D (p ^ j) = (chiZ D p) ^ j := by
      intro j; induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, pow_succ, chiZ_mul, ih]
    simp only [Function.Embedding.coeFn_mk, hpow_chi]
    have hval : chiZ D p = 0 ∨ chiZ D p = 1 ∨ chiZ D p = -1 := by
      unfold chiZ
      split_ifs
      · exact jacobiSym.trichotomy D p
      · exact Or.inl rfl
    rcases hval with h0 | h1 | hm1
    · rw [h0]
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, zero_pow (by omega), add_zero]; exact ih
    · rw [h1]; simp; omega
    · rw [hm1]
      have hpair : ∀ m : ℕ, 0 ≤ ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          rcases m with _ | _ | m'
          · simp
          · simp
          · rw [Finset.sum_range_succ, Finset.sum_range_succ]
            have : (-1 : ℤ) ^ (m' + 1) + (-1 : ℤ) ^ (m' + 2) = 0 := by
              rw [pow_succ (-1 : ℤ) (m' + 1)]; ring
            linarith [ih m' (by omega)]
      exact hpair k
  have hind : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      0 ≤ ∑ d ∈ (∏ p ∈ S, p ^ (e.factorization p)).divisors, chiZ D d := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons q s hq ih =>
      have hq_pr : q.Prime := hS q (Finset.mem_cons_self q s)
      have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_cons_of_mem hp)
      have hcop : Nat.Coprime (q ^ (e.factorization q)) (∏ p ∈ s, p ^ (e.factorization p)) :=
        Nat.Coprime.prod_right fun p hp =>
          Nat.Coprime.pow _ _ (hq_pr.coprime_iff_not_dvd.mpr fun hdv =>
            hq (((Nat.prime_dvd_prime_iff_eq hq_pr (hs_pr p hp)).mp hdv) ▸ hp))
      have hq_ne : q ^ (e.factorization q) ≠ 0 := pow_ne_zero _ hq_pr.ne_zero
      have hs_ne : (∏ p ∈ s, p ^ (e.factorization p)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hs_pr p hp).ne_zero
      rw [Finset.prod_cons, hmult_conv hq_ne hs_ne hcop]
      exact mul_nonneg (hpp_nn hq_pr _) (ih hs_pr)
  rw [← hprod_e]
  exact hind e.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

/-- **Dirichlet Convolution Sum Bound `∑_{e ≤ R} (1 * χ_D)(e) / e`**:
For every non-square `D ≠ 0` and every `R ≥ 1`,
`∑_{e = 1}^R ((∑_{d ∣ e} χ_D(d)) / e) ≤ (5 + log(4 |D|)) · (1 + log R)`. -/

theorem sum_conv_chiZ_div_le {D : ℤ} (hD : D ≠ 0) (hnsq : ¬ IsSquare D) {R : ℕ} (hR : 1 ≤ R) :
    (∑ e ∈ Finset.Icc 1 R, ((∑ d ∈ e.divisors, chiZ D d : ℤ) : ℝ) / (e : ℝ)) ≤
      (5 + Real.log (4 * (D.natAbs : ℝ))) * (1 + Real.log (R : ℝ)) := by
  let H_har (M : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)
  have hH_mono : ∀ {a b : ℕ}, a ≤ b → H_har a ≤ H_har b := fun hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
      (fun _ _ _ => by positivity)
  have hH_nonneg : ∀ M : ℕ, 0 ≤ H_har M := fun _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  have hfubini :
      (∑ e ∈ Finset.Icc 1 R, ((∑ d ∈ e.divisors, chiZ D d : ℤ) : ℝ) / (e : ℝ)) =
        ∑ d ∈ Finset.Icc 1 R, ((chiZ D d : ℝ) / (d : ℝ)) * H_har (R / d) := by
    let Pairs₁ := (Finset.Icc 1 R).biUnion fun e =>
      e.divisors.image fun d => (e, d)
    let Pairs₂ := (Finset.Icc 1 R).biUnion fun d =>
      (Finset.Icc 1 (R / d)).image fun m => (d * m, d)
    have hPairs_eq : Pairs₁ = Pairs₂ := by
      ext ⟨e, d⟩
      simp only [Pairs₁, Pairs₂, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
        Nat.mem_divisors]
      constructor
      · rintro ⟨e', ⟨he1, heR⟩, d', ⟨hdv, _⟩, heq_pair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_pair
        obtain ⟨m, rfl⟩ := hdv
        have hd_pos : 1 ≤ d' := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at he1
        have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at he1
        have hm_le : m ≤ R / d' := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact heR)
        exact ⟨d', ⟨hd_pos, le_trans (Nat.le_mul_of_pos_right d' hm_pos) heR⟩,
          m, ⟨hm_pos, hm_le⟩, rfl⟩
      · rintro ⟨d', ⟨hd1, _⟩, m, ⟨hm1, hm_le⟩, heq_pair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_pair
        have he_le : d' * m ≤ R := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hm_le
        exact ⟨d' * m, ⟨Nat.mul_pos hd1 hm1, he_le⟩, d', ⟨⟨m, rfl⟩, (Nat.mul_pos hd1 hm1).ne'⟩, rfl⟩
    have hlhs : (∑ e ∈ Finset.Icc 1 R, ((∑ d ∈ e.divisors, chiZ D d : ℤ) : ℝ) / (e : ℝ)) =
        ∑ p ∈ Pairs₁, (chiZ D p.2 : ℝ) / (p.1 : ℝ) := by
      dsimp [Pairs₁]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Int.cast_sum, Finset.sum_div]
      · intro e₁ _ e₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hrhs : (∑ d ∈ Finset.Icc 1 R, ((chiZ D d : ℝ) / (d : ℝ)) * H_har (R / d)) =
        ∑ p ∈ Pairs₂, (chiZ D p.2 : ℝ) / (p.1 : ℝ) := by
      dsimp [Pairs₂, H_har]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [Finset.sum_image (fun m₁ _ m₂ _ h =>
          Nat.eq_of_mul_eq_mul_left hd1 (Prod.mk.inj h).1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        push_cast; ring
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    rw [hlhs, hrhs, hPairs_eq]
  rw [hfubini]
  let T (d : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 d, (chiZ D k : ℝ) / (k : ℝ)
  have hT_bound : ∀ d : ℕ, |T d| ≤ 5 + Real.log (4 * (D.natAbs : ℝ)) :=
    fun d => abs_sum_chiZ_div_le hD hnsq d
  have hT_diff : ∀ d : ℕ, 1 ≤ d → (chiZ D d : ℝ) / (d : ℝ) = T d - T (d - 1) := by
    intro d hd1
    dsimp [T]
    have hsp : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn : d ∉ Finset.Icc 1 (d - 1) := by simp; omega
    rw [hsp, Finset.sum_insert hn]; ring
  let hfun (d : ℕ) : ℝ := H_har (R / d)
  have hh_anti : ∀ d : ℕ, 1 ≤ d → hfun (d + 1) ≤ hfun d := fun d hd1 =>
    hH_mono (Nat.div_le_div_left (Nat.le_succ d) hd1)
  have habel_M : ∀ M : ℕ, 1 ≤ M →
      (∑ d ∈ Finset.Icc 1 M, ((chiZ D d : ℝ) / (d : ℝ)) * hfun d) =
        T M * hfun M + ∑ d ∈ Finset.Icc 1 (M - 1), T d * (hfun d - hfun (d + 1)) := by
    intro M hM
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    clear hM
    induction k with
    | zero =>
      have h1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
      have h2 : Finset.Icc 1 0 = ∅ := by decide
      rw [h1, show 1 - 1 = 0 from rfl, h2, Finset.sum_singleton, Finset.sum_empty,
        add_zero, hT_diff 1 le_rfl]
      have hT0 : T 0 = 0 := by dsimp [T]; simp
      rw [show 1 - 1 = 0 from rfl, hT0, sub_zero]
    | succ k ih =>
      have hsp1 : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn1 : (k + 2) ∉ Finset.Icc 1 (k + 1) := by simp
      have hsp2 : Finset.Icc 1 (k + 2 - 1) = insert (k + 1) (Finset.Icc 1 (k + 1 - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn2 : (k + 1) ∉ Finset.Icc 1 (k + 1 - 1) := by simp
      rw [hsp1, Finset.sum_insert hn1, ih, hsp2, Finset.sum_insert hn2,
        hT_diff (k + 2) (by omega)]
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [hsub]; ring
  have htele_M : ∀ M : ℕ, 1 ≤ M →
      hfun M + (∑ d ∈ Finset.Icc 1 (M - 1), (hfun d - hfun (d + 1))) = hfun 1 := by
    intro M hM
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    clear hM
    induction k with
    | zero =>
      have h2 : Finset.Icc 1 0 = ∅ := by decide
      rw [show 1 - 1 = 0 from rfl, h2, Finset.sum_empty, add_zero]
    | succ k ih =>
      have hsp : Finset.Icc 1 (k + 2 - 1) = insert (k + 1) (Finset.Icc 1 (k + 1 - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn : (k + 1) ∉ Finset.Icc 1 (k + 1 - 1) := by simp
      rw [hsp, Finset.sum_insert hn, ← ih]; ring
  rw [habel_M R hR]
  set B_chi := 5 + Real.log (4 * (D.natAbs : ℝ))
  calc T R * hfun R + ∑ d ∈ Finset.Icc 1 (R - 1), T d * (hfun d - hfun (d + 1))
      ≤ |T R * hfun R + ∑ d ∈ Finset.Icc 1 (R - 1), T d * (hfun d - hfun (d + 1))| :=
        le_abs_self _
    _ ≤ |T R * hfun R| +
          ∑ d ∈ Finset.Icc 1 (R - 1), |T d * (hfun d - hfun (d + 1))| :=
        (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ B_chi * hfun R +
          ∑ d ∈ Finset.Icc 1 (R - 1), B_chi * (hfun d - hfun (d + 1)) := by
        refine add_le_add ?_ (Finset.sum_le_sum fun d hd => ?_)
        · rw [abs_mul, abs_of_nonneg (hH_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hT_bound R) (hH_nonneg _)
        · have hdiff_nn : 0 ≤ hfun d - hfun (d + 1) :=
            sub_nonneg.mpr (hh_anti d (Finset.mem_Icc.mp hd).1)
          rw [abs_mul, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_right (hT_bound d) hdiff_nn
    _ = B_chi * (hfun R + ∑ d ∈ Finset.Icc 1 (R - 1), (hfun d - hfun (d + 1))) := by
        rw [← Finset.mul_sum, ← mul_add]
    _ = B_chi * hfun 1 := by rw [htele_M R hR]
    _ ≤ B_chi * (1 + Real.log (R : ℝ)) := by
        have hB_nn : 0 ≤ B_chi := by
          have h1 : (1 : ℝ) ≤ 4 * (D.natAbs : ℝ) := by
            have : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD
            have hc : (1 : ℝ) ≤ (D.natAbs : ℝ) := by exact_mod_cast this
            linarith
          dsimp [B_chi]; linarith [Real.log_nonneg h1]
        have hh1 : hfun 1 ≤ 1 + Real.log (R : ℝ) := by
          dsimp [hfun]; rw [Nat.div_one]
          exact harmonic_Icc_le_one_add_log hR
        exact mul_le_mul_of_nonneg_left hh1 hB_nn

/-! ### Section 3: Sublattice Decomposition of `{ x : gcd(x₀, x₁) = 1 ∧ e ∣ sQuad z x }` -/

/-- Unramified part of `e` coprime to `M`. -/
def eGood (M e : ℕ) : ℕ :=
  ∏ p ∈ e.primeFactors.filter (fun p => ¬ p ∣ M), p ^ (e.factorization p)

/-- Ramified (`M`-smooth) part of `e` whose prime factors all divide `M`. -/
def eBad (M e : ℕ) : ℕ :=
  ∏ p ∈ e.primeFactors.filter (fun p => p ∣ M), p ^ (e.factorization p)

lemma eBad_mul_eGood {M e : ℕ} (he : 1 ≤ e) :
    eBad M e * eGood M e = e := by
  have he0 : e ≠ 0 := by omega
  unfold eBad eGood
  have hdisj : Disjoint
      (e.primeFactors.filter (fun p => p ∣ M))
      (e.primeFactors.filter (fun p => ¬ p ∣ M)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.prod_union hdisj]
  have hunion :
      (e.primeFactors.filter (fun p => p ∣ M)) ∪
        (e.primeFactors.filter (fun p => ¬ p ∣ M)) = e.primeFactors := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : p ∣ M
    · exact ⟨fun h' => h'.elim And.left And.left, fun hp => Or.inl ⟨hp, h⟩⟩
    · exact ⟨fun h' => h'.elim And.left And.left, fun hp => Or.inr ⟨hp, h⟩⟩
  rw [hunion]
  exact nat_prod_primeFactors_pow he0

lemma eGood_pos (M e : ℕ) : 1 ≤ eGood M e := by
  unfold eGood
  exact Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma eBad_pos (M e : ℕ) : 1 ≤ eBad M e := by
  unfold eBad
  exact Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma coprime_eGood (M e : ℕ) : Nat.Coprime (eGood M e) M := by
  unfold eGood
  refine Nat.Coprime.prod_left fun p hp => ?_
  obtain ⟨hpf, hndvd⟩ := Finset.mem_filter.mp hp
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hpf
  exact (hp_pr.coprime_iff_not_dvd.mpr hndvd).pow_left _

lemma coprime_eBad_eGood (M e : ℕ) : Nat.Coprime (eBad M e) (eGood M e) := by
  unfold eBad eGood
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hne : p ≠ q := fun heq =>
    (Finset.mem_filter.mp hq).2 (heq ▸ (Finset.mem_filter.mp hp).2)
  exact (hp_pr.coprime_iff_not_dvd.mpr fun hdv =>
    hne ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hdv)).pow _ _

lemma primeFactors_eBad_subset {M e : ℕ} (hM : 1 ≤ M) :
    (eBad M e).primeFactors ⊆ M.primeFactors := by
  intro q hq
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ eBad M e := Nat.dvd_of_mem_primeFactors hq
  unfold eBad at hq_dvd
  obtain ⟨p, hp_mem, hqp⟩ := Prime.exists_mem_finset_dvd hq_pr.prime hq_dvd
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp_mem).1
  have hqp_p : q ∣ p := hq_pr.dvd_of_dvd_pow hqp
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hqp_p
  exact Nat.mem_primeFactors.mpr ⟨hq_pr, heq ▸ (Finset.mem_filter.mp hp_mem).2, by omega⟩

/-- Square-root residue set `{ t ∈ ZMod m | t² = c }` (`{0}` if `m = 0`). -/
def zmodSqrts (c : ℤ) (m : ℕ) : Finset (ZMod m) :=
  if hm : m = 0 then ∅
  else
    let _ : NeZero m := ⟨hm⟩
    (Finset.univ : Finset (ZMod m)).filter fun t => t ^ 2 = (c : ZMod m)

private lemma card_zmodSqrts_mul {c : ℤ} {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hcop : Nat.Coprime m₁ m₂) :
    (zmodSqrts c (m₁ * m₂)).card = (zmodSqrts c m₁).card * (zmodSqrts c m₂).card := by
  have h10 : m₁ ≠ 0 := by omega
  have h20 : m₂ ≠ 0 := by omega
  have h120 : m₁ * m₂ ≠ 0 := mul_ne_zero h10 h20
  let _ : NeZero m₁ := ⟨h10⟩
  let _ : NeZero m₂ := ⟨h20⟩
  let _ : NeZero (m₁ * m₂) := ⟨h120⟩
  unfold zmodSqrts
  simp only [h10, h20, h120, ↓reduceDIte]
  rw [← Finset.card_product]
  let eqv := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun t _ => eqv t) ?_ ?_ ?_
  · intro t ht
    have htsq : t ^ 2 = (c : ZMod (m₁ * m₂)) := (Finset.mem_filter.mp ht).2
    have hmap := congrArg eqv htsq
    rw [map_pow, map_intCast] at hmap
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hmap⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd hmap⟩⟩
  · intro t₁ _ t₂ _ heq
    exact eqv.injective heq
  · rintro ⟨u₁, u₂⟩ hu
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
    let t := eqv.symm (u₁, u₂)
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eqv.apply_symm_apply _⟩
    apply eqv.injective
    rw [map_pow, eqv.apply_symm_apply, map_intCast]
    exact Prod.ext (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2

private lemma card_zmodSqrts_odd_prime_pow_le_two {c : ℤ} {p k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcop : Nat.Coprime p c.natAbs) :
    (zmodSqrts c (p ^ k)).card ≤ 2 := by
  rcases eq_zero_or_pos k with rfl | hk_pos
  · unfold zmodSqrts; simp
    calc ((Finset.univ : Finset (ZMod 1)).filter _).card
        ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
      _ = 1 := ZMod.card 1
      _ ≤ 2 := by norm_num
  · have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    let _ : NeZero (p ^ k) := ⟨hpk0⟩
    unfold zmodSqrts
    simp only [hpk0, ↓reduceDIte]
    set F := (Finset.univ : Finset (ZMod (p ^ k))).filter fun t => t ^ 2 = (c : ZMod (p ^ k))
    by_cases hne : F.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have ht₀_sq : t₀ ^ 2 = (c : ZMod (p ^ k)) := (Finset.mem_filter.mp ht₀).2
      have hsub : F ⊆ ({t₀, -t₀} : Finset (ZMod (p ^ k))) := by
        intro t ht
        have ht_sq : t ^ 2 = (c : ZMod (p ^ k)) := (Finset.mem_filter.mp ht).2
        have hdiff_zmod : (t - t₀) * (t + t₀) = 0 := by
          calc (t - t₀) * (t + t₀) = t ^ 2 - t₀ ^ 2 := by ring
            _ = 0 := by rw [ht_sq, ht₀_sq, sub_self]
        have hdvd_int : ((p ^ k : ℕ) : ℤ) ∣
            ((t.val : ℤ) - (t₀.val : ℤ)) * ((t.val : ℤ) + (t₀.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simpa [ZMod.natCast_zmod_val] using hdiff_zmod
        -- `p` cannot divide both `t.val - t₀.val` and `t.val + t₀.val`
        have hnot_both : ¬ ((p : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ)) ∧
            (p : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ))) := by
          rintro ⟨h1, h2⟩
          have h2t : (p : ℤ) ∣ 2 * (t₀.val : ℤ) := by
            have := dvd_sub h2 h1
            convert this using 1; ring
          have hp_ndvd2 : ¬ ((p : ℤ) ∣ 2) := by
            intro hdv2
            have : p ∣ 2 := Int.ofNat_dvd.mp hdv2
            rcases (Nat.dvd_prime Nat.prime_two).mp this with rfl | rfl
            · exact hp.ne_one rfl
            · exact hp2 rfl
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have hp_t0 : (p : ℤ) ∣ (t₀.val : ℤ) :=
            (hp_int.dvd_or_dvd h2t).resolve_left hp_ndvd2
          have hp_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
            exact_mod_cast dvd_pow_self p hk_pos.ne'
          have hp_diff_c : ((p ^ k : ℕ) : ℤ) ∣ ((t₀.val : ℤ) ^ 2 - c) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            simp [ht₀_sq]
          have hp_c : (p : ℤ) ∣ c := by
            have h1' : (p : ℤ) ∣ ((t₀.val : ℤ) ^ 2 - c) := hp_pk.trans hp_diff_c
            have h2' : (p : ℤ) ∣ (t₀.val : ℤ) ^ 2 := by
              rw [sq]; exact dvd_mul_of_dvd_left hp_t0 _
            have h3' := dvd_sub h2' h1'
            simpa using h3'
          have hp_c_nat : p ∣ c.natAbs := Int.ofNat_dvd_left.mp hp_c
          have : p ∣ Nat.gcd p c.natAbs := Nat.dvd_gcd (dvd_refl p) hp_c_nat
          rw [hcop.gcd_eq_one] at this
          exact hp.not_dvd_one this
        by_cases hp1 : (p : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ))
        · have hp2' : ¬ ((p : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ))) := fun h => hnot_both ⟨hp1, h⟩
          have hcop_add : Nat.Coprime (p ^ k) ((t.val : ℤ) + (t₀.val : ℤ)).natAbs := by
            refine (hp.coprime_iff_not_dvd.mpr fun hdv => hp2' ?_).pow_left k
            exact Int.ofNat_dvd_left.mpr hdv
          have hdv1_nat : p ^ k ∣ ((t.val : ℤ) - (t₀.val : ℤ)).natAbs := by
            have hmul_nat : p ^ k ∣
                ((t.val : ℤ) - (t₀.val : ℤ)).natAbs * ((t.val : ℤ) + (t₀.val : ℤ)).natAbs := by
              rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdvd_int
            exact hcop_add.dvd_of_dvd_mul_right hmul_nat
          have hdv1 : ((p ^ k : ℕ) : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ)) :=
            Int.ofNat_dvd_left.mpr hdv1_nat
          have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((t.val : ℤ) - (t₀.val : ℤ)) (p ^ k)).mpr hdv1
          have hteq : t = t₀ := by
            push_cast at hz0
            simp only [ZMod.natCast_zmod_val] at hz0
            exact sub_eq_zero.mp hz0
          simp [hteq]
        · have hcop_sub : Nat.Coprime (p ^ k) ((t.val : ℤ) - (t₀.val : ℤ)).natAbs := by
            refine (hp.coprime_iff_not_dvd.mpr fun hdv => hp1 ?_).pow_left k
            exact Int.ofNat_dvd_left.mpr hdv
          have hdv2_nat : p ^ k ∣ ((t.val : ℤ) + (t₀.val : ℤ)).natAbs := by
            have hmul_nat : p ^ k ∣
                ((t.val : ℤ) - (t₀.val : ℤ)).natAbs * ((t.val : ℤ) + (t₀.val : ℤ)).natAbs := by
              rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdvd_int
            exact hcop_sub.dvd_of_dvd_mul_left hmul_nat
          have hdv2 : ((p ^ k : ℕ) : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ)) :=
            Int.ofNat_dvd_left.mpr hdv2_nat
          have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((t.val : ℤ) + (t₀.val : ℤ)) (p ^ k)).mpr hdv2
          have hteq : t = -t₀ := by
            push_cast at hz0
            simp only [ZMod.natCast_zmod_val] at hz0
            exact eq_neg_of_add_eq_zero_left hz0
          simp [hteq]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num

private lemma card_zmodSqrts_two_pow_le_four {c : ℤ} {k : ℕ}
    (hcop : Nat.Coprime 2 c.natAbs) :
    (zmodSqrts c (2 ^ k)).card ≤ 4 := by
  rcases k with _ | _ | k'
  · unfold zmodSqrts; simp
    calc ((Finset.univ : Finset (ZMod 1)).filter _).card
        ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
      _ = 1 := ZMod.card 1
      _ ≤ 4 := by norm_num
  · unfold zmodSqrts; simp
    calc ((Finset.univ : Finset (ZMod 2)).filter _).card
        ≤ (Finset.univ : Finset (ZMod 2)).card := Finset.card_filter_le _ _
      _ = 2 := ZMod.card 2
      _ ≤ 4 := by norm_num
  · set m := k' + 2
    have hm0 : 2 ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    let _ : NeZero (2 ^ m) := ⟨hm0⟩
    unfold zmodSqrts
    simp only [hm0, ↓reduceDIte]
    set F := (Finset.univ : Finset (ZMod (2 ^ m))).filter fun t => t ^ 2 = (c : ZMod (2 ^ m))
    by_cases hne : F.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have ht₀_sq : t₀ ^ 2 = (c : ZMod (2 ^ m)) := (Finset.mem_filter.mp ht₀).2
      let h : ℕ := 2 ^ (k' + 1)
      have h2h : 2 * h = 2 ^ m := by dsimp [h, m]; ring
      let hz : ZMod (2 ^ m) := (h : ZMod (2 ^ m))
      have hsub : F ⊆ ({t₀, t₀ + hz, -t₀, -t₀ + hz} : Finset (ZMod (2 ^ m))) := by
        intro t ht
        have ht_sq : t ^ 2 = (c : ZMod (2 ^ m)) := (Finset.mem_filter.mp ht).2
        have hdiff_zmod : (t - t₀) * (t + t₀) = 0 := by
          calc (t - t₀) * (t + t₀) = t ^ 2 - t₀ ^ 2 := by ring
            _ = 0 := by rw [ht_sq, ht₀_sq, sub_self]
        have hdvd_int : ((2 ^ m : ℕ) : ℤ) ∣
            ((t.val : ℤ) - (t₀.val : ℤ)) * ((t.val : ℤ) + (t₀.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; simpa [ZMod.natCast_zmod_val] using hdiff_zmod
        have ht₀_odd : ¬ ((2 : ℤ) ∣ (t₀.val : ℤ)) := by
          intro h2t0
          have h4_pk : (2 : ℤ) ∣ ((2 ^ m : ℕ) : ℤ) := by
            dsimp [m]; exact_mod_cast dvd_pow_self 2 (by omega)
          have hdiff_c : ((2 ^ m : ℕ) : ℤ) ∣ ((t₀.val : ℤ) ^ 2 - c) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; simp [ht₀_sq]
          have h2c : (2 : ℤ) ∣ c := by
            have h1' : (2 : ℤ) ∣ ((t₀.val : ℤ) ^ 2 - c) := h4_pk.trans hdiff_c
            have h2' : (2 : ℤ) ∣ (t₀.val : ℤ) ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left h2t0 _
            simpa using dvd_sub h2' h1'
          have h2c_nat : 2 ∣ c.natAbs := Int.ofNat_dvd_left.mp h2c
          have : 2 ∣ Nat.gcd 2 c.natAbs := Nat.dvd_gcd (dvd_refl 2) h2c_nat
          rw [hcop.gcd_eq_one] at this; omega
        -- Cannot have `4 ∣ t - t₀` and `4 ∣ t + t₀`, else `4 ∣ 2 t₀ ⟹ 2 ∣ t₀`
        have hnot4 : ¬ ((4 : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ)) ∧
            (4 : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ))) := by
          rintro ⟨h1, h2⟩
          have h4_2t0 : (4 : ℤ) ∣ 2 * (t₀.val : ℤ) := by
            have := dvd_sub h2 h1
            convert this using 1; ring
          rcases h4_2t0 with ⟨q, hq⟩
          exact ht₀_odd ⟨2 * q, by omega⟩
        -- Helper: if `¬ (4 ∣ B)` and `2^(k'+2) ∣ A * B`, then `h = 2^(k'+1) ∣ A`
        have hdvd_h_of_not4 : ∀ (A B : ℤ), ¬ ((4 : ℤ) ∣ B) →
            ((2 ^ m : ℕ) : ℤ) ∣ A * B → ((h : ℕ) : ℤ) ∣ A := by
          intro A B hn4 hAB
          by_cases h2B : (2 : ℤ) ∣ B
          · rcases h2B with ⟨B', rfl⟩
            have hodd_B' : ¬ ((2 : ℤ) ∣ B') := fun ⟨q, hq⟩ => hn4 ⟨q, by rw [hq]; ring⟩
            have hcop_B' : Nat.Coprime h B'.natAbs := by
              dsimp [h]
              refine (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdv => hodd_B' ?_).pow_left _
              exact Int.ofNat_dvd_left.mpr hdv
            have hAB' : ((h : ℕ) : ℤ) ∣ A * B' := by
              have : (2 : ℤ) * ((h : ℕ) : ℤ) ∣ (2 : ℤ) * (A * B') := by
                have heq1 : (2 : ℤ) * ((h : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast h2h
                rw [heq1, show 2 * (A * B') = A * (2 * B') by ring]; exact hAB
              exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp this
            have hnat : h ∣ A.natAbs * B'.natAbs := by
              rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hAB'
            exact Int.ofNat_dvd_left.mpr (hcop_B'.dvd_of_dvd_mul_right hnat)
          · have hcop_B : Nat.Coprime (2 ^ m) B.natAbs := by
              refine (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdv => h2B ?_).pow_left _
              exact Int.ofNat_dvd_left.mpr hdv
            have hnat : 2 ^ m ∣ A.natAbs * B.natAbs := by
              rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hAB
            have hdv_2m : 2 ^ m ∣ A.natAbs := hcop_B.dvd_of_dvd_mul_right hnat
            have hh_2m : h ∣ 2 ^ m := ⟨2, by rw [← h2h, mul_comm]⟩
            exact Int.ofNat_dvd_left.mpr (hh_2m.trans hdv_2m)
        -- Helper: `(h : ℤ) ∣ U` implies `(U : ZMod (2 ^ m)) = 0 ∨ (U : ZMod (2 ^ m)) = hz`
        have hzmod_two_vals : ∀ U : ℤ, ((h : ℕ) : ℤ) ∣ U →
            (U : ZMod (2 ^ m)) = 0 ∨ (U : ZMod (2 ^ m)) = hz := by
          intro U ⟨q, hq⟩
          rcases Int.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · left
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            refine ⟨r, ?_⟩
            have : ((2 ^ m : ℕ) : ℤ) = 2 * ((h : ℕ) : ℤ) := by exact_mod_cast h2h.symm
            rw [hq, this]; ring
          · right
            rw [← sub_eq_zero]
            have : (U : ZMod (2 ^ m)) - hz = (((U - (h : ℕ)) : ℤ) : ZMod (2 ^ m)) := by
              dsimp [hz]; push_cast; ring
            rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
            refine ⟨r, ?_⟩
            have : ((2 ^ m : ℕ) : ℤ) = 2 * ((h : ℕ) : ℤ) := by exact_mod_cast h2h.symm
            rw [hq, this]; ring
        by_cases h4add : (4 : ℤ) ∣ ((t.val : ℤ) + (t₀.val : ℤ))
        · have hn4sub : ¬ ((4 : ℤ) ∣ ((t.val : ℤ) - (t₀.val : ℤ))) :=
            fun h4s => hnot4 ⟨h4s, h4add⟩
          -- Wait: we need `¬ (4 ∣ t + t₀)` to conclude `h ∣ t - t₀`; here `h4add` holds so `¬ (4 ∣ t - t₀)` gives `h ∣ t + t₀`!
          have hdvh_add := hdvd_h_of_not4 ((t.val : ℤ) + (t₀.val : ℤ))
            ((t.val : ℤ) - (t₀.val : ℤ)) hn4sub (by rw [mul_comm]; exact hdvd_int)
          rcases hzmod_two_vals _ hdvh_add with hz0 | hzh
          · have hteq : t = -t₀ := by
              push_cast at hz0; simp only [ZMod.natCast_zmod_val] at hz0
              exact eq_neg_of_add_eq_zero_left hz0
            simp [hteq]
          · have hteq : t = -t₀ + hz := by
              push_cast at hzh; simp only [ZMod.natCast_zmod_val] at hzh
              calc t = (t + t₀) - t₀ := by ring
                _ = hz - t₀ := by rw [hzh]
                _ = -t₀ + hz := by ring
            simp [hteq]
        · have hdvh_sub := hdvd_h_of_not4 ((t.val : ℤ) - (t₀.val : ℤ))
            ((t.val : ℤ) + (t₀.val : ℤ)) h4add hdvd_int
          rcases hzmod_two_vals _ hdvh_sub with hz0 | hzh
          · have hteq : t = t₀ := by
              push_cast at hz0; simp only [ZMod.natCast_zmod_val] at hz0
              exact sub_eq_zero.mp hz0
            simp [hteq]
          · have hteq : t = t₀ + hz := by
              push_cast at hzh; simp only [ZMod.natCast_zmod_val] at hzh
              calc t = (t - t₀) + t₀ := by ring
                _ = t₀ + hz := by rw [hzh]; ring
            simp [hteq]
      calc F.card ≤ ({t₀, t₀ + hz, -t₀, -t₀ + hz} : Finset (ZMod (2 ^ m))).card :=
            Finset.card_le_card hsub
        _ ≤ ({t₀ + hz, -t₀, -t₀ + hz} : Finset (ZMod (2 ^ m))).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({-t₀, -t₀ + hz} : Finset (ZMod (2 ^ m))).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({-t₀ + hz} : Finset (ZMod (2 ^ m))).card + 1 + 1 + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num

/-- For `m ≥ 1` coprime to `2 |D|`, `#(zmodSqrts D m) ≤ ∑_{d ∣ m} χ_D(d)`. -/
lemma card_zmodSqrts_le_sum_chiZ {D : ℤ} (_hD : D ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) (hcop : Nat.Coprime m (2 * D.natAbs)) :
    ((zmodSqrts D m).card : ℤ) ≤ ∑ d ∈ m.divisors, chiZ D d := by
  have hm0 : m ≠ 0 := by omega
  have hprod_m : (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) = m :=
    nat_prod_primeFactors_pow hm0
  have hmult_conv : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → Nat.Coprime a b →
      (∑ d ∈ (a * b).divisors, chiZ D d) =
        (∑ d₁ ∈ a.divisors, chiZ D d₁) * (∑ d₂ ∈ b.divisors, chiZ D d₂) := by
    intro a b ha0 hb0 hcab
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro ⟨d₁, d₂⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact Nat.mem_divisors.mpr
        ⟨mul_dvd_mul (Nat.mem_divisors.mp h1).1 (Nat.mem_divisors.mp h2).1, mul_ne_zero ha0 hb0⟩
    · intro ⟨d₁, d₂⟩ hp ⟨e₁, e₂⟩ hq heq
      dsimp only at heq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      obtain ⟨g1, g2⟩ := Finset.mem_product.mp hq
      have he1 : d₁ = e₁ := by
        apply Nat.dvd_antisymm
        · exact (hcab.coprime_dvd_left (Nat.mem_divisors.mp h1).1).coprime_dvd_right
            (Nat.mem_divisors.mp g2).1 |>.dvd_of_dvd_mul_right ⟨d₂, heq.symm⟩
        · exact (hcab.coprime_dvd_left (Nat.mem_divisors.mp g1).1).coprime_dvd_right
            (Nat.mem_divisors.mp h2).1 |>.dvd_of_dvd_mul_right ⟨e₂, heq⟩
      subst he1
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors h1) heq)
    · intro d hd
      have hdv : d ∣ a * b := (Nat.mem_divisors.mp hd).1
      let d₁ := Nat.gcd d a
      let d₂ := Nat.gcd d b
      have hcop_12 : Nat.Coprime d₁ d₂ :=
        (hcab.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
      have hmul_dvd : d₁ * d₂ ∣ d :=
        hcop_12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      have hd_dvd_mul : d ∣ d₁ * d₂ := by
        have h3 : d ∣ Nat.gcd (d * b) (a * b) := Nat.dvd_gcd (dvd_mul_right d b) hdv
        rw [Nat.gcd_mul_right] at h3
        have h5 : d ∣ Nat.gcd (d₁ * d) (d₁ * b) := Nat.dvd_gcd (dvd_mul_left d d₁) h3
        rwa [Nat.gcd_mul_left] at h5
      exact ⟨(d₁, d₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩,
        Nat.dvd_antisymm hmul_dvd hd_dvd_mul⟩
    · intro ⟨d₁, d₂⟩ _; exact (chiZ_mul D d₁ d₂).symm
  have hpp : ∀ {p : ℕ} (hp : p.Prime) (k : ℕ), 1 ≤ k →
      Nat.Coprime p (2 * D.natAbs) →
      ((zmodSqrts D (p ^ k)).card : ℤ) ≤ ∑ d ∈ (p ^ k).divisors, chiZ D d := by
    intro p hp k hk1 hcop_p
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : 2 ∣ Nat.gcd 2 (2 * D.natAbs) := Nat.dvd_gcd (dvd_refl 2) (dvd_mul_right 2 _)
      rw [hcop_p.gcd_eq_one] at this; omega
    have hcop_pD : Nat.Coprime p D.natAbs :=
      hcop_p.coprime_dvd_right (dvd_mul_left D.natAbs 2)
    have hchi_p : chiZ D p = jacobiSym D p := chiZ_of_coprime hcop_p
    have hjac_pm : jacobiSym D p = 1 ∨ jacobiSym D p = -1 :=
      jacobiSym.eq_one_or_neg_one hcop_pD.symm
    rcases hjac_pm with hpos1 | hneg1
    · rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      have hpow1 : ∀ j : ℕ, chiZ D (p ^ j) = 1 := by
        intro j; induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, chiZ_mul, ih, hchi_p, hpos1]; ring
      simp only [Function.Embedding.coeFn_mk, hpow1, Finset.sum_const, Finset.card_range]
      have hle2 : (zmodSqrts D (p ^ k)).card ≤ 2 :=
        card_zmodSqrts_odd_prime_pow_le_two hp hp2 hcop_pD
      have hk2 : 2 ≤ k + 1 := by omega
      have hle_nat : (zmodSqrts D (p ^ k)).card ≤ k + 1 := hle2.trans hk2
      simpa using (Int.ofNat_le.mpr hle_nat)
    · -- `jacobiSym D p = -1`: no square roots mod `p`, hence none mod `p ^ k`!
      have hemp : (zmodSqrts D (p ^ k)).card = 0 := by
        have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
        unfold zmodSqrts
        simp only [hpk0, ↓reduceDIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
          Finset.mem_univ, forall_true_left]
        intro t htsq
        let _ : Fact p.Prime := ⟨hp⟩
        have hleg : legendreSym p D = -1 := by
          rw [jacobiSym.legendreSym.to_jacobiSym p D]; exact hneg1
        have hnsq_p : ¬ IsSquare (D : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
        let φ : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
        have hmap := congrArg φ htsq
        rw [map_pow, map_intCast] at hmap
        exact hnsq_p ⟨φ t, by rw [← sq, hmap]⟩
      rw [hemp, Nat.cast_zero]
      exact sum_chiZ_divisors_nonneg D (Nat.one_le_pow k p hp.pos)
  have hind : ∀ S : Finset ℕ, S ⊆ m.primeFactors →
      ((zmodSqrts D (∏ p ∈ S, p ^ (m.factorization p))).card : ℤ) ≤
        ∑ d ∈ (∏ p ∈ S, p ^ (m.factorization p)).divisors, chiZ D d := by
    intro S hS_sub
    induction S using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty, Nat.divisors_one, Finset.sum_singleton, chiZ_one]
      have hle : (zmodSqrts D 1).card ≤ 1 := by
        unfold zmodSqrts; simp only [one_ne_zero, ↓reduceDIte]
        exact (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast hle
    | cons q s hq ih =>
      have hq_mem : q ∈ m.primeFactors := hS_sub (Finset.mem_cons_self q s)
      have hs_sub : s ⊆ m.primeFactors := fun p hp => hS_sub (Finset.mem_cons_of_mem hp)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hk1 : 1 ≤ m.factorization q :=
        Nat.Prime.factorization_pos_of_dvd hq_pr hm0 (Nat.dvd_of_mem_primeFactors hq_mem)
      have hq_cop : Nat.Coprime q (2 * D.natAbs) :=
        hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq_mem)
      have hcop_qs : Nat.Coprime (q ^ (m.factorization q))
          (∏ p ∈ s, p ^ (m.factorization p)) :=
        Nat.Coprime.prod_right fun p hp =>
          have hp_pr := Nat.prime_of_mem_primeFactors (hs_sub hp)
          Nat.Coprime.pow _ _ (hq_pr.coprime_iff_not_dvd.mpr fun hdv =>
            hq (((Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hdv) ▸ hp))
      have hq_pos : 1 ≤ q ^ (m.factorization q) := Nat.one_le_pow _ _ hq_pr.pos
      have hs_pos : 1 ≤ ∏ p ∈ s, p ^ (m.factorization p) :=
        Finset.one_le_prod fun p hp =>
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hs_sub hp)).pos
      rw [Finset.prod_cons, card_zmodSqrts_mul hq_pos hs_pos hcop_qs,
        Nat.cast_mul, hmult_conv (by omega) (by omega) hcop_qs]
      exact mul_le_mul (hpp hq_pr _ hk1 hq_cop) (ih hs_sub)
        (Nat.cast_nonneg _) (sum_chiZ_divisors_nonneg D hq_pos)
  rw [← hprod_m]
  exact hind m.primeFactors (Finset.Subset.refl _)

lemma card_zmodSqrts_le_divisors_card {D : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hcop : Nat.Coprime m (2 * D.natAbs)) :
    (zmodSqrts D m).card ≤ m.divisors.card := by
  have hm0 : m ≠ 0 := by omega
  have hprod_m : (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) = m :=
    nat_prod_primeFactors_pow hm0
  have hind : ∀ S : Finset ℕ, S ⊆ m.primeFactors →
      (zmodSqrts D (∏ p ∈ S, p ^ (m.factorization p))).card ≤
        (∏ p ∈ S, p ^ (m.factorization p)).divisors.card := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty, Nat.divisors_one, Finset.card_singleton]
      unfold zmodSqrts; simp only [one_ne_zero, ↓reduceDIte]
      exact (Finset.card_filter_le _ _).trans (by simp)
    | cons q s hq ih =>
      have hq_mem : q ∈ m.primeFactors := hS (Finset.mem_cons_self q s)
      have hs_sub : s ⊆ m.primeFactors := fun p hp => hS (Finset.mem_cons_of_mem hp)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hk1 : 1 ≤ m.factorization q :=
        Nat.Prime.factorization_pos_of_dvd hq_pr hm0 (Nat.dvd_of_mem_primeFactors hq_mem)
      have hq_cop : Nat.Coprime q (2 * D.natAbs) :=
        hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq_mem)
      have hq2 : q ≠ 2 := by
        rintro rfl
        have : 2 ∣ Nat.gcd 2 (2 * D.natAbs) := Nat.dvd_gcd (dvd_refl 2) (dvd_mul_right 2 _)
        rw [hq_cop.gcd_eq_one] at this; omega
      have hq_copD : Nat.Coprime q D.natAbs :=
        hq_cop.coprime_dvd_right (dvd_mul_left D.natAbs 2)
      have hcop_qs : Nat.Coprime (q ^ (m.factorization q))
          (∏ p ∈ s, p ^ (m.factorization p)) :=
        Nat.Coprime.prod_right fun p hp =>
          have hp_pr := Nat.prime_of_mem_primeFactors (hs_sub hp)
          Nat.Coprime.pow _ _ (hq_pr.coprime_iff_not_dvd.mpr fun hdv =>
            hq (((Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hdv) ▸ hp))
      have hq_pos : 1 ≤ q ^ (m.factorization q) := Nat.one_le_pow _ _ hq_pr.pos
      have hs_pos : 1 ≤ ∏ p ∈ s, p ^ (m.factorization p) :=
        Finset.one_le_prod fun p hp =>
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hs_sub hp)).pos
      rw [Finset.prod_cons, card_zmodSqrts_mul hq_pos hs_pos hcop_qs,
        card_divisors_mul_of_coprime hcop_qs]
      have hq_le : (zmodSqrts D (q ^ (m.factorization q))).card ≤
          (q ^ (m.factorization q)).divisors.card := by
        rw [Nat.divisors_prime_pow hq_pr, Finset.card_map, Finset.card_range]
        exact (card_zmodSqrts_odd_prime_pow_le_two hq_pr hq2 hq_copD).trans (by omega)
      exact Nat.mul_le_mul hq_le (ih hs_sub)
  rw [← hprod_m]
  exact hind m.primeFactors (Finset.Subset.refl _)

private lemma pow_ceil_half_dvd_of_pow_dvd_sq {p : ℕ} (hp : p.Prime) :
    ∀ {a m : ℕ}, p ^ a ∣ m ^ 2 → p ^ ((a + 1) / 2) ∣ m
  | 0, _, _ => by simp
  | 1, m, h => by simpa using hp.dvd_of_dvd_pow (by simpa using h)
  | a + 2, m, h => by
    have hp_m2 : p ∣ m ^ 2 := (dvd_pow_self p (by omega : a + 2 ≠ 0)).trans h
    obtain ⟨m', rfl⟩ := hp.dvd_of_dvd_pow hp_m2
    have h' : p ^ a ∣ m' ^ 2 := by
      rcases h with ⟨q, hq⟩
      have heq : p ^ 2 * (m' ^ 2) = p ^ 2 * (p ^ a * q) := by
        calc p ^ 2 * (m' ^ 2) = (p * m') ^ 2 := by ring
          _ = p ^ (a + 2) * q := hq
          _ = p ^ 2 * (p ^ a * q) := by ring
      exact ⟨q, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) heq⟩
    have hrec := pow_ceil_half_dvd_of_pow_dvd_sq hp h'
    have hexp : (a + 2 + 1) / 2 = (a + 1) / 2 + 1 := by omega
    rw [hexp, pow_succ']
    exact mul_dvd_mul_left p hrec

private lemma exists_pow_factorization_mul_coprime {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime) :
    ∃ m : ℕ, n = p ^ (n.factorization p) * m ∧ Nat.Coprime p m := by
  by_cases hp_mem : p ∈ n.primeFactors
  · refine ⟨∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q), ?_, ?_⟩
    · have h1 := (Finset.mul_prod_erase n.primeFactors
        (fun q => q ^ (n.factorization q)) hp_mem).symm
      rwa [nat_prod_primeFactors_pow hn0] at h1
    · refine Nat.Coprime.prod_right fun q hq => ?_
      obtain ⟨hq_ne, hq_pf⟩ := Finset.mem_erase.mp hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
      exact (hp.coprime_iff_not_dvd.mpr fun hdv =>
        hq_ne ((Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hdv).symm).pow_right _
  · have hfk : n.factorization p = 0 := by
      by_contra hne
      exact hp_mem (Nat.mem_primeFactors.mpr
        ⟨hp, Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne), hn0⟩)
    refine ⟨n, by simp [hfk], hp.coprime_iff_not_dvd.mpr fun hdv =>
      hp_mem (Nat.mem_primeFactors.mpr ⟨hp, hdv, hn0⟩)⟩

/-- Additive subgroup of `ℤ²` carrying an explicit positive skew-determinant divisor. -/
private structure SkewSublat where
  carrier : Set (ℤ × ℤ)
  det : ℕ
  det_pos : 1 ≤ det
  zero_mem : (0, 0) ∈ carrier
  add_mem : ∀ {u w}, u ∈ carrier → w ∈ carrier → (u.1 + w.1, u.2 + w.2) ∈ carrier
  sub_mem : ∀ {u w}, u ∈ carrier → w ∈ carrier → (u.1 - w.1, u.2 - w.2) ∈ carrier
  det_dvd : ∀ {u w}, u ∈ carrier → w ∈ carrier → (det : ℤ) ∣ F1Int u w

private def SkewSublat.univ : SkewSublat where
  carrier := Set.univ
  det := 1
  det_pos := le_rfl
  zero_mem := trivial
  add_mem := fun _ _ => trivial
  sub_mem := fun _ _ => trivial
  det_dvd := fun _ _ => one_dvd _

private def SkewSublat.swap (L : SkewSublat) : SkewSublat where
  carrier := { u | (u.2, u.1) ∈ L.carrier }
  det := L.det
  det_pos := L.det_pos
  zero_mem := L.zero_mem
  add_mem := fun hu hw => L.add_mem hu hw
  sub_mem := fun hu hw => L.sub_mem hu hw
  det_dvd := by
    intro u w hu hw
    have h := L.det_dvd hu hw
    have heq : F1Int (u.2, u.1) (w.2, w.1) = -F1Int u w := by unfold F1Int; ring
    rw [heq] at h
    exact dvd_neg.mp h

private def SkewSublat.interCoprime (L₁ L₂ : SkewSublat)
    (hcop : Nat.Coprime L₁.det L₂.det) : SkewSublat where
  carrier := L₁.carrier ∩ L₂.carrier
  det := L₁.det * L₂.det
  det_pos := Nat.mul_pos L₁.det_pos L₂.det_pos
  zero_mem := ⟨L₁.zero_mem, L₂.zero_mem⟩
  add_mem := fun hu hw => ⟨L₁.add_mem hu.1 hw.1, L₂.add_mem hu.2 hw.2⟩
  sub_mem := fun hu hw => ⟨L₁.sub_mem hu.1 hw.1, L₂.sub_mem hu.2 hw.2⟩
  det_dvd := by
    intro u w hu hw
    have h1 : L₁.det ∣ (F1Int u w).natAbs := Int.ofNat_dvd_left.mp (L₁.det_dvd hu.1 hw.1)
    have h2 : L₂.det ∣ (F1Int u w).natAbs := Int.ofNat_dvd_left.mp (L₂.det_dvd hu.2 hw.2)
    exact_mod_cast Int.ofNat_dvd_left.mpr (hcop.mul_dvd_of_dvd_of_dvd h1 h2)

private def SkewSublat.good (z : ℤ × ℤ) (g : ℕ) (hg : 1 ≤ g)
    (hcop : Nat.Coprime g z.2.natAbs) (t : ZMod g) : SkewSublat where
  carrier := { u | (g : ℤ) ∣ (z.2 * u.1 - (t.val : ℤ) * u.2) }
  det := g
  det_pos := hg
  zero_mem := by simp
  add_mem := by
    intro u w hu hw
    dsimp at hu hw ⊢
    have h := dvd_add hu hw
    convert h using 1; ring
  sub_mem := by
    intro u w hu hw
    dsimp at hu hw ⊢
    have h := dvd_sub hu hw
    convert h using 1; ring
  det_dvd := by
    intro u w hu hw
    have hlin : (g : ℤ) ∣ z.2 * F1Int u w := by
      have h1 : (g : ℤ) ∣ w.2 * (z.2 * u.1 - (t.val : ℤ) * u.2) -
          u.2 * (z.2 * w.1 - (t.val : ℤ) * w.2) :=
        dvd_sub (dvd_mul_of_dvd_right hu w.2) (dvd_mul_of_dvd_right hw u.2)
      convert h1 using 1; unfold F1Int; ring
    have hnat : g ∣ z.2.natAbs * (F1Int u w).natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hlin
    exact Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_left hnat)

private def SkewSublat.badSmall (p b : ℕ) (hp : 1 ≤ p) : SkewSublat where
  carrier := { u | ((p ^ b : ℕ) : ℤ) ∣ u.2 }
  det := p ^ b
  det_pos := Nat.one_le_pow b p hp
  zero_mem := by simp
  add_mem := fun hu hw => dvd_add hu hw
  sub_mem := fun hu hw => dvd_sub hu hw
  det_dvd := by
    intro u w hu hw
    unfold F1Int
    exact dvd_sub (dvd_mul_of_dvd_right hw u.1) (dvd_mul_of_dvd_left hu w.1)

private def SkewSublat.badLarge (z₂' : ℤ) (p k₀ m : ℕ) (hp : p.Prime)
    (hcop : Nat.Coprime p z₂'.natAbs) (t : ZMod (p ^ m)) : SkewSublat where
  carrier := { u | ∃ u₂' : ℤ, u.2 = ((p ^ k₀ : ℕ) : ℤ) * u₂' ∧
      ((p ^ m : ℕ) : ℤ) ∣ (z₂' * u.1 - (t.val : ℤ) * u₂') }
  det := p ^ (k₀ + m)
  det_pos := Nat.one_le_pow _ _ hp.pos
  zero_mem := ⟨0, by simp, by simp⟩
  add_mem := by
    rintro u w ⟨u₂', hu2, hu⟩ ⟨w₂', hw2, hw⟩
    refine ⟨u₂' + w₂', by dsimp; rw [hu2, hw2]; push_cast; ring, ?_⟩
    have h := dvd_add hu hw
    have heq : z₂' * (u.1 + w.1) - (t.val : ℤ) * (u₂' + w₂') =
        (z₂' * u.1 - (t.val : ℤ) * u₂') + (z₂' * w.1 - (t.val : ℤ) * w₂') := by ring
    dsimp only; rwa [heq]
  sub_mem := by
    rintro u w ⟨u₂', hu2, hu⟩ ⟨w₂', hw2, hw⟩
    refine ⟨u₂' - w₂', by dsimp; rw [hu2, hw2]; push_cast; ring, ?_⟩
    have h := dvd_sub hu hw
    have heq : z₂' * (u.1 - w.1) - (t.val : ℤ) * (u₂' - w₂') =
        (z₂' * u.1 - (t.val : ℤ) * u₂') - (z₂' * w.1 - (t.val : ℤ) * w₂') := by ring
    dsimp only; rwa [heq]
  det_dvd := by
    rintro u w ⟨u₂', hu2, hu⟩ ⟨w₂', hw2, hw⟩
    have hlin : ((p ^ (k₀ + m) : ℕ) : ℤ) ∣ z₂' * F1Int u w := by
      have hdiff : ((p ^ m : ℕ) : ℤ) ∣
          w₂' * (z₂' * u.1 - (t.val : ℤ) * u₂') - u₂' * (z₂' * w.1 - (t.val : ℤ) * w₂') :=
        dvd_sub (dvd_mul_of_dvd_right hu w₂') (dvd_mul_of_dvd_right hw u₂')
      have hmul : ((p ^ k₀ : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) ∣
          ((p ^ k₀ : ℕ) : ℤ) * (w₂' * (z₂' * u.1 - (t.val : ℤ) * u₂') -
            u₂' * (z₂' * w.1 - (t.val : ℤ) * w₂')) :=
        mul_dvd_mul_left _ hdiff
      have hpow : ((p ^ k₀ : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) = ((p ^ (k₀ + m) : ℕ) : ℤ) := by
        push_cast; rw [← pow_add]
      rw [hpow] at hmul
      convert hmul using 1
      unfold F1Int; rw [hu2, hw2]; ring
    have hnat : p ^ (k₀ + m) ∣ z₂'.natAbs * (F1Int u w).natAbs := by
      rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hlin
    exact Int.ofNat_dvd_left.mpr ((hcop.pow_left (k₀ + m)).dvd_of_dvd_mul_left hnat)

private lemma zmod_mul_inv_of_coprime {m : ℕ} (_hm : 1 ≤ m) {b : ℤ}
    (hcop : Nat.Coprime m b.natAbs) :
    ∃ inv_b : ZMod m, (b : ZMod m) * inv_b = 1 := by
  have hg : Int.gcd b (m : ℤ) = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]; exact hcop.symm
  have hbez := Int.gcd_eq_gcd_ab b (m : ℤ)
  rw [hg, Nat.cast_one] at hbez
  refine ⟨(Int.gcdA b (m : ℤ) : ZMod m), ?_⟩
  have hcast := congrArg (fun x : ℤ => (x : ZMod m)) hbez.symm
  push_cast at hcast
  simpa using hcast

private lemma mem_goodSublat_list {z x : ℤ × ℤ} {g : ℕ} (hg : 1 ≤ g)
    (hcop : Nat.Coprime g (2 * (z.1 * z.2).natAbs))
    (hgcd : Int.gcd x.1 x.2 = 1) (hdvd : (g : ℤ) ∣ sQuad z x) :
    ∃ t ∈ zmodSqrts (z.1 * z.2) g,
      x ∈ (SkewSublat.good z g hg
        (by
          have : z.2.natAbs ∣ 2 * (z.1 * z.2).natAbs := by
            rw [Int.natAbs_mul]; exact ⟨2 * z.1.natAbs, by ring⟩
          exact hcop.coprime_dvd_right this) t).carrier := by
  have hg0 : g ≠ 0 := by omega
  let _ : NeZero g := ⟨hg0⟩
  have hcop_z2 : Nat.Coprime g z.2.natAbs := by
    have : z.2.natAbs ∣ 2 * (z.1 * z.2).natAbs := by
      rw [Int.natAbs_mul]; exact ⟨2 * z.1.natAbs, by ring⟩
    exact hcop.coprime_dvd_right this
  have hcop_x2 : Nat.Coprime g x.2.natAbs := by
    rw [Nat.Coprime]
    by_contra hne1
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_g : p ∣ g := hp_dvd.trans (Nat.gcd_dvd_left _ _)
    have hp_x2 : (p : ℤ) ∣ x.2 :=
      Int.ofNat_dvd_left.mpr (hp_dvd.trans (Nat.gcd_dvd_right _ _))
    have hp_sq : (p : ℤ) ∣ z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2 :=
      (Int.ofNat_dvd.mpr hp_g).trans hdvd
    have hp_zx1 : (p : ℤ) ∣ z.2 * x.1 ^ 2 := by
      have h1 : (p : ℤ) ∣ z.1 * x.2 ^ 2 := by
        rw [sq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp_x2 _) _
      simpa using dvd_add hp_sq h1
    have hp_z2_cop : Nat.Coprime p z.2.natAbs := hcop_z2.coprime_dvd_left hp_g
    have hp_x1_sq : p ∣ (x.1.natAbs) ^ 2 := by
      have : p ∣ z.2.natAbs * (x.1 ^ 2).natAbs := by
        rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hp_zx1
      simpa [Int.natAbs_pow] using hp_z2_cop.dvd_of_dvd_mul_left this
    have hp_x1 : (p : ℤ) ∣ x.1 := Int.ofNat_dvd_left.mpr (hp_pr.dvd_of_dvd_pow hp_x1_sq)
    have : p ∣ Int.gcd x.1 x.2 :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hp_x1) (Int.ofNat_dvd_left.mp hp_x2)
    rw [hgcd] at this
    exact hp_pr.not_dvd_one this
  obtain ⟨inv_x2, hinv_x2⟩ := zmod_mul_inv_of_coprime hg hcop_x2
  let t : ZMod g := ((z.2 * x.1 : ℤ) : ZMod g) * inv_x2
  have hmul_z2 : (g : ℤ) ∣ ((z.2 * x.1) ^ 2 - (z.1 * z.2) * x.2 ^ 2) := by
    have : (z.2 * x.1) ^ 2 - (z.1 * z.2) * x.2 ^ 2 = z.2 * sQuad z x := by
      unfold sQuad; ring
    rw [this]; exact dvd_mul_of_dvd_right hdvd z.2
  have hzmod_eq : (((z.2 * x.1 : ℤ) : ZMod g) ^ 2) =
      (((z.1 * z.2 : ℤ) : ZMod g)) * ((x.2 : ZMod g) ^ 2) := by
    rw [← sub_eq_zero]
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr hmul_z2
    push_cast at h0 ⊢; exact h0
  have ht_sq : t ^ 2 = ((z.1 * z.2 : ℤ) : ZMod g) := by
    dsimp [t]
    calc (((z.2 * x.1 : ℤ) : ZMod g) * inv_x2) ^ 2
        = (((z.2 * x.1 : ℤ) : ZMod g) ^ 2) * inv_x2 ^ 2 := by ring
      _ = ((z.1 * z.2 : ℤ) : ZMod g) * ((x.2 : ZMod g) * inv_x2) ^ 2 := by
          rw [hzmod_eq]; ring
      _ = ((z.1 * z.2 : ℤ) : ZMod g) := by rw [hinv_x2]; ring
  have ht_mem : t ∈ zmodSqrts (z.1 * z.2) g := by
    unfold zmodSqrts; simp only [hg0, ↓reduceDIte]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_sq⟩
  refine ⟨t, ht_mem, ?_⟩
  dsimp [SkewSublat.good]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  have htx2 : t * (x.2 : ZMod g) = ((z.2 * x.1 : ℤ) : ZMod g) := by
    dsimp [t]
    calc ((z.2 * x.1 : ℤ) : ZMod g) * inv_x2 * (x.2 : ZMod g)
        = ((z.2 * x.1 : ℤ) : ZMod g) * ((x.2 : ZMod g) * inv_x2) := by ring
      _ = ((z.2 * x.1 : ℤ) : ZMod g) := by rw [hinv_x2, mul_one]
  push_cast at htx2
  rw [htx2, sub_self]

/-- Prime-power sublattice cover when `¬ ((p : ℤ) ∣ z.1)` and `z.2 ≠ 0`. -/
private noncomputable def badPrimeListUnram1 (z : ℤ × ℤ) (p : ℕ) (hp : p.Prime)
    (hz2 : z.2 ≠ 0) (a : ℕ) : List SkewSublat :=
  if a = 0 then [SkewSublat.univ]
  else
    let k : ℕ := z.2.natAbs.factorization p
    if a ≤ k then
      [SkewSublat.badSmall p ((a + 1) / 2) hp.pos]
    else if k % 2 = 0 then
      let hm := exists_pow_factorization_mul_coprime (Int.natAbs_ne_zero.mpr hz2) hp
      let m_compl : ℕ := hm.choose
      let z₂' : ℤ := if 0 ≤ z.2 then (m_compl : ℤ) else -(m_compl : ℤ)
      have hcop_z2' : Nat.Coprime p z₂'.natAbs := by
        dsimp [z₂']; split_ifs <;> simpa [m_compl] using hm.choose_spec.2
      (zmodSqrts (z.1 * z₂') (p ^ (a - k))).toList.map fun t =>
        SkewSublat.badLarge z₂' p (k / 2) (a - k) hp hcop_z2' t
    else []

private lemma badPrimeListUnram1_spec {z : ℤ × ℤ} {p : ℕ} (hp : p.Prime)
    (hz1_ndvd : ¬ ((p : ℤ) ∣ z.1)) (hz2 : z.2 ≠ 0) (a : ℕ) :
    let Ls := badPrimeListUnram1 z p hp hz2 a
    (∀ L ∈ Ls, ∃ j : ℕ, L.det = p ^ j) ∧
    Ls.length ≤ (if a = 0 then 1 else if p = 2 then 4 else 2) ∧
    (∀ x : ℤ × ℤ, Int.gcd x.1 x.2 = 1 → ((p ^ a : ℕ) : ℤ) ∣ sQuad z x →
      ∃ L ∈ Ls, x ∈ L.carrier) := by
  dsimp only
  unfold badPrimeListUnram1
  dsimp only
  have hcop_z1 : Nat.Coprime p z.1.natAbs :=
    hp.coprime_iff_not_dvd.mpr fun hdv => hz1_ndvd (Int.ofNat_dvd_left.mpr hdv)
  by_cases ha0 : a = 0
  · simp only [ha0, ↓reduceIte, List.mem_singleton, List.length_singleton, le_refl, true_and]
    exact ⟨fun L hL => ⟨0, by rw [hL]; rfl⟩, fun x _ _ => ⟨SkewSublat.univ, rfl, trivial⟩⟩
  · simp only [ha0, ↓reduceIte]
    let k : ℕ := z.2.natAbs.factorization p
    have hm := exists_pow_factorization_mul_coprime (Int.natAbs_ne_zero.mpr hz2) hp
    set m_compl : ℕ := hm.choose
    have hm_eq : z.2.natAbs = p ^ k * m_compl := hm.choose_spec.1
    have hm_cop : Nat.Coprime p m_compl := hm.choose_spec.2
    let z₂' : ℤ := if 0 ≤ z.2 then (m_compl : ℤ) else -(m_compl : ℤ)
    have hz2_eq : z.2 = ((p ^ k : ℕ) : ℤ) * z₂' := by
      dsimp [z₂']
      split_ifs with hnn
      · have habs : (z.2.natAbs : ℤ) = z.2 := Int.natAbs_of_nonneg hnn
        rw [← habs, hm_eq]; push_cast; rfl
      · have habs : (z.2.natAbs : ℤ) = -z.2 := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnn)
        have : z.2 = -(z.2.natAbs : ℤ) := by omega
        rw [this, hm_eq]; push_cast; ring
    have hcop_z2' : Nat.Coprime p z₂'.natAbs := by
      dsimp [z₂']; split_ifs <;> simpa using hm_cop
    by_cases hak : a ≤ k
    · rw [ite_eq_left_iff.mpr fun h => (h hak).elim]
      simp only [List.mem_singleton, List.length_singleton]
      refine ⟨fun L hL => ⟨(a + 1) / 2, by rw [hL]; rfl⟩, by split_ifs <;> omega, ?_⟩
      intro x _ hdvd
      refine ⟨_, rfl, ?_⟩
      dsimp [SkewSublat.badSmall]
      have hpa_z2 : ((p ^ a : ℕ) : ℤ) ∣ z.2 := by
        rw [hz2_eq]
        exact dvd_mul_of_dvd_left (by exact_mod_cast Nat.pow_dvd_pow p hak) z₂'
      have hpa_z1x2 : ((p ^ a : ℕ) : ℤ) ∣ z.1 * x.2 ^ 2 := by
        have h1 : ((p ^ a : ℕ) : ℤ) ∣ z.2 * x.1 ^ 2 - sQuad z x :=
          dvd_sub (dvd_mul_of_dvd_left hpa_z2 _) hdvd
        convert h1 using 1; unfold sQuad; ring
      have hnat : p ^ a ∣ z.1.natAbs * (x.2.natAbs) ^ 2 := by
        have : (z.1 * x.2 ^ 2).natAbs = z.1.natAbs * (x.2.natAbs) ^ 2 := by
          rw [Int.natAbs_mul, Int.natAbs_pow]
        rw [← this]; exact Int.ofNat_dvd_left.mp hpa_z1x2
      have hpa_x2sq : p ^ a ∣ (x.2.natAbs) ^ 2 :=
        (hcop_z1.pow_left a).dvd_of_dvd_mul_left hnat
      exact Int.ofNat_dvd_left.mpr (pow_ceil_half_dvd_of_pow_dvd_sq hp hpa_x2sq)
    · rw [ite_eq_right_iff.mpr fun h => (hak h).elim]
      have hka : k < a := lt_of_not_ge hak
      have hpk_x2sq_of : ∀ x : ℤ × ℤ, ((p ^ a : ℕ) : ℤ) ∣ sQuad z x →
          p ^ k ∣ (x.2.natAbs) ^ 2 := by
        intro x hdvd
        have hpk_pa : ((p ^ k : ℕ) : ℤ) ∣ ((p ^ a : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_dvd_pow p hka.le
        have hpk_z2 : ((p ^ k : ℕ) : ℤ) ∣ z.2 := ⟨z₂', hz2_eq⟩
        have hpk_z1x2 : ((p ^ k : ℕ) : ℤ) ∣ z.1 * x.2 ^ 2 := by
          have h1 : ((p ^ k : ℕ) : ℤ) ∣ z.2 * x.1 ^ 2 - sQuad z x :=
            dvd_sub (dvd_mul_of_dvd_left hpk_z2 _) (hpk_pa.trans hdvd)
          convert h1 using 1; unfold sQuad; ring
        have hnat : p ^ k ∣ z.1.natAbs * (x.2.natAbs) ^ 2 := by
          have : (z.1 * x.2 ^ 2).natAbs = z.1.natAbs * (x.2.natAbs) ^ 2 := by
            rw [Int.natAbs_mul, Int.natAbs_pow]
          rw [← this]; exact Int.ofNat_dvd_left.mp hpk_z1x2
        exact (hcop_z1.pow_left k).dvd_of_dvd_mul_left hnat
      by_cases hk_even : k % 2 = 0
      · rw [ite_eq_left_iff.mpr fun h => (h hk_even).elim]
        simp only [List.mem_map, Finset.mem_toList, List.length_map, Finset.length_toList]
        have hcop_prod : Nat.Coprime p (z.1 * z₂').natAbs := by
          rw [Int.natAbs_mul]; exact hcop_z1.mul_right hcop_z2'
        refine ⟨?_, ?_, ?_⟩
        · rintro L ⟨t, _, rfl⟩
          exact ⟨k / 2 + (a - k), rfl⟩
        · by_cases hp2 : p = 2
          · subst hp2
            simp only [↓reduceIte]
            exact card_zmodSqrts_two_pow_le_four hcop_prod
          · simp only [hp2, ↓reduceIte]
            exact card_zmodSqrts_odd_prime_pow_le_two hp hp2 hcop_prod
        · intro x hgcd hdvd
          set k₀ := k / 2
          have hk_eq : k = 2 * k₀ := by omega
          have hpk_x2sq := hpk_x2sq_of x hdvd
          have hk0_ceil : (k + 1) / 2 = k₀ := by omega
          have hpk0_x2_nat : p ^ k₀ ∣ x.2.natAbs := by
            rw [← hk0_ceil]; exact pow_ceil_half_dvd_of_pow_dvd_sq hp hpk_x2sq
          obtain ⟨x₂', hx2_eq⟩ : ∃ x₂' : ℤ, x.2 = ((p ^ k₀ : ℕ) : ℤ) * x₂' :=
            Int.ofNat_dvd_left.mpr hpk0_x2_nat
          have hred : ((p ^ (a - k) : ℕ) : ℤ) ∣ (z₂' * x.1 ^ 2 - z.1 * x₂' ^ 2) := by
            rcases hdvd with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hpk_ne : ((p ^ k : ℕ) : ℤ) ≠ 0 := by
              exact_mod_cast pow_ne_zero k hp.ne_zero
            apply mul_left_cancel₀ hpk_ne
            have hpa_split : ((p ^ a : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) * ((p ^ (a - k) : ℕ) : ℤ) := by
              push_cast; rw [← pow_add, Nat.add_sub_of_le hka.le]
            have hlhs : ((p ^ k : ℕ) : ℤ) * (z₂' * x.1 ^ 2 - z.1 * x₂' ^ 2) = sQuad z x := by
              unfold sQuad
              rw [hz2_eq, hx2_eq]
              have hpk2 : (((p ^ k₀ : ℕ) : ℤ) ^ 2) = ((p ^ k : ℕ) : ℤ) := by
                push_cast; rw [← pow_mul, mul_comm, ← hk_eq]
              calc ((p ^ k : ℕ) : ℤ) * (z₂' * x.1 ^ 2 - z.1 * x₂' ^ 2)
                  = ((p ^ k : ℕ) : ℤ) * z₂' * x.1 ^ 2 -
                      z.1 * ((((p ^ k₀ : ℕ) : ℤ) ^ 2) * x₂' ^ 2) := by
                    rw [hpk2]; ring
                _ = ((p ^ k : ℕ) : ℤ) * z₂' * x.1 ^ 2 -
                      z.1 * (((p ^ k₀ : ℕ) : ℤ) * x₂') ^ 2 := by ring
            rw [hlhs, hq, hpa_split, mul_assoc]
          have hp_ndvd_x2' : ¬ ((p : ℤ) ∣ x₂') := by
            intro hpx2'
            have hpm_p : (p : ℤ) ∣ ((p ^ (a - k) : ℕ) : ℤ) := by
              exact_mod_cast dvd_pow_self p (by omega : a - k ≠ 0)
            have hp_zx1 : (p : ℤ) ∣ z₂' * x.1 ^ 2 := by
              have h1 := hpm_p.trans hred
              have h2 : (p : ℤ) ∣ z.1 * x₂' ^ 2 := by
                rw [sq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpx2' _) _
              simpa using dvd_add h1 h2
            have hp_x1sq : p ∣ (x.1.natAbs) ^ 2 := by
              have : p ∣ z₂'.natAbs * (x.1 ^ 2).natAbs := by
                rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hp_zx1
              simpa [Int.natAbs_pow] using hcop_z2'.dvd_of_dvd_mul_left this
            have hp_x1 : (p : ℤ) ∣ x.1 := Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow hp_x1sq)
            have hp_x2 : (p : ℤ) ∣ x.2 := by
              rw [hx2_eq]; exact dvd_mul_of_dvd_right hpx2' _
            have : p ∣ Int.gcd x.1 x.2 :=
              Nat.dvd_gcd (Int.ofNat_dvd_left.mp hp_x1) (Int.ofNat_dvd_left.mp hp_x2)
            rw [hgcd] at this
            exact hp.not_dvd_one this
          have hcop_pm_x2' : Nat.Coprime (p ^ (a - k)) x₂'.natAbs :=
            (hp.coprime_iff_not_dvd.mpr fun hdv =>
              hp_ndvd_x2' (Int.ofNat_dvd_left.mpr hdv)).pow_left _
          have hpm_pos : 1 ≤ p ^ (a - k) := Nat.one_le_pow _ _ hp.pos
          have hpm_ne : p ^ (a - k) ≠ 0 := by omega
          let _ : NeZero (p ^ (a - k)) := ⟨hpm_ne⟩
          obtain ⟨inv_x2', hinv_x2'⟩ := zmod_mul_inv_of_coprime hpm_pos hcop_pm_x2'
          let t : ZMod (p ^ (a - k)) := ((z₂' * x.1 : ℤ) : ZMod (p ^ (a - k))) * inv_x2'
          have hmul_z2' : ((p ^ (a - k) : ℕ) : ℤ) ∣
              ((z₂' * x.1) ^ 2 - (z.1 * z₂') * x₂' ^ 2) := by
            have : (z₂' * x.1) ^ 2 - (z.1 * z₂') * x₂' ^ 2 =
                z₂' * (z₂' * x.1 ^ 2 - z.1 * x₂' ^ 2) := by ring
            rw [this]; exact dvd_mul_of_dvd_right hred z₂'
          have hzmod_eq : (((z₂' * x.1 : ℤ) : ZMod (p ^ (a - k))) ^ 2) =
              (((z.1 * z₂' : ℤ) : ZMod (p ^ (a - k)))) * ((x₂' : ZMod (p ^ (a - k))) ^ 2) := by
            rw [← sub_eq_zero]
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (a - k))).mpr hmul_z2'
            push_cast at h0 ⊢; exact h0
          have ht_sq : t ^ 2 = ((z.1 * z₂' : ℤ) : ZMod (p ^ (a - k))) := by
            dsimp [t]
            calc (((z₂' * x.1 : ℤ) : ZMod (p ^ (a - k))) * inv_x2') ^ 2
                = (((z₂' * x.1 : ℤ) : ZMod (p ^ (a - k))) ^ 2) * inv_x2' ^ 2 := by ring
              _ = ((z.1 * z₂' : ℤ) : ZMod (p ^ (a - k))) *
                    ((x₂' : ZMod (p ^ (a - k))) * inv_x2') ^ 2 := by
                  rw [hzmod_eq]; ring
              _ = ((z.1 * z₂' : ℤ) : ZMod (p ^ (a - k))) := by rw [hinv_x2']; ring
          have ht_mem : t ∈ zmodSqrts (z.1 * z₂') (p ^ (a - k)) := by
            unfold zmodSqrts; simp only [hpm_ne, ↓reduceDIte]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_sq⟩
          refine ⟨_, ⟨t, ht_mem, rfl⟩, x₂', hx2_eq, ?_⟩
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; simp only [ZMod.natCast_zmod_val]
          have htx2' : t * (x₂' : ZMod (p ^ (a - k))) =
              ((z₂' * x.1 : ℤ) : ZMod (p ^ (a - k))) := by
            dsimp [t]
            calc ((z₂' * x.1 : ℤ) : ZMod (p ^ (a - k))) * inv_x2' * (x₂' : ZMod (p ^ (a - k)))
                = ((z₂' * x.1 : ℤ) : ZMod (p ^ (a - k))) *
                    ((x₂' : ZMod (p ^ (a - k))) * inv_x2') := by ring
              _ = ((z₂' * x.1 : ℤ) : ZMod (p ^ (a - k))) := by rw [hinv_x2', mul_one]
          dsimp only [z₂', m_compl] at htx2' ⊢
          push_cast at htx2' ⊢
          rw [htx2', sub_self]
      · rw [ite_eq_right_iff.mpr fun h => (hk_even h).elim]
        simp only [List.not_mem_nil, IsEmpty.forall_iff,
          List.length_nil, Nat.zero_le, true_and]
        refine ⟨fun _ => trivial, fun x hgcd hdvd => False.elim ?_⟩
        have hpk_x2sq := hpk_x2sq_of x hdvd
        set k₁ := (k + 1) / 2
        have h2k1 : 2 * k₁ = k + 1 :=
          (fun (n : ℕ) (hn : ¬ n % 2 = 0) => (by omega : 2 * ((n + 1) / 2) = n + 1)) k hk_even
        have hk1_pos : k₁ ≠ 0 :=
          (fun (n : ℕ) (hn : ¬ n % 2 = 0) => (by omega : (n + 1) / 2 ≠ 0)) k hk_even
        have hk1_le_a : k + 1 ≤ a := hka
        have hk1_x2 : p ^ k₁ ∣ x.2.natAbs := pow_ceil_half_dvd_of_pow_dvd_sq hp hpk_x2sq
        have hpk1_x2sq : ((p ^ (k + 1) : ℕ) : ℤ) ∣ x.2 ^ 2 := by
          have : p ^ (k + 1) ∣ (x.2.natAbs) ^ 2 := by
            rw [← h2k1, mul_comm, pow_mul]
            exact pow_dvd_pow_of_dvd hk1_x2 2
          rw [← Int.natAbs_pow] at this
          exact Int.ofNat_dvd_left.mpr this
        have hpk1_pa : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((p ^ a : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_dvd_pow p hk1_le_a
        have hpk1_z2x1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ z.2 * x.1 ^ 2 := by
          have h1 := hpk1_pa.trans hdvd
          have h2 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ z.1 * x.2 ^ 2 := dvd_mul_of_dvd_right hpk1_x2sq _
          have h3 := dvd_add h1 h2
          convert h3 using 1; unfold sQuad; ring
        have hp_z2'x1 : (p : ℤ) ∣ z₂' * x.1 ^ 2 := by
          rcases hpk1_z2x1 with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hpk_ne : ((p ^ k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero k hp.ne_zero
          apply mul_left_cancel₀ hpk_ne
          have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) * (p : ℤ) := by
            push_cast; rw [pow_succ]
          rw [hz2_eq] at hq
          linear_combination hq + q * hpow
        have hp_x1sq : p ∣ (x.1.natAbs) ^ 2 := by
          have : p ∣ z₂'.natAbs * (x.1 ^ 2).natAbs := by
            rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hp_z2'x1
          simpa [Int.natAbs_pow] using hcop_z2'.dvd_of_dvd_mul_left this
        have hp_x1 : p ∣ x.1.natAbs := hp.dvd_of_dvd_pow hp_x1sq
        have hp_x2 : p ∣ x.2.natAbs :=
          (dvd_pow_self p hk1_pos).trans hk1_x2
        have : p ∣ Int.gcd x.1 x.2 := Nat.dvd_gcd hp_x1 hp_x2
        rw [hgcd] at this
        exact hp.not_dvd_one this

private def listInvDetSum (Ls : List SkewSublat) : ℝ :=
  (Ls.map fun L => (1 : ℝ) / (L.det : ℝ)).sum

private lemma listInvDetSum_nonneg (Ls : List SkewSublat) : 0 ≤ listInvDetSum Ls := by
  unfold listInvDetSum
  induction Ls with
  | nil => simp
  | cons L rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / (L.det : ℝ) := by positivity
    linarith

private lemma listInvDetSum_swap (Ls : List SkewSublat) :
    listInvDetSum (Ls.map SkewSublat.swap) = listInvDetSum Ls := by
  unfold listInvDetSum
  rw [List.map_map]
  rfl

private lemma listInvDetSum_eq_of_det_eq {Ls : List SkewSublat} {d : ℕ}
    (hd : ∀ L ∈ Ls, L.det = d) :
    listInvDetSum Ls = (Ls.length : ℝ) / (d : ℝ) := by
  unfold listInvDetSum
  induction Ls with
  | nil => simp
  | cons L rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hL : L.det = d := hd L List.mem_cons_self
    have hrest : (rest.map fun M => (1 : ℝ) / (M.det : ℝ)).sum = (rest.length : ℝ) / (d : ℝ) :=
      ih fun M hM => hd M (List.mem_cons_of_mem L hM)
    rw [hL, hrest]; ring

private lemma sum_inv_pow_Icc_le {c : ℝ} (hc : 1 < c) (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / c ^ m) ≤ 1 / (c - 1) := by
  have hc0 : 0 < c := by linarith
  have hcm1 : 0 < c - 1 := by linarith
  have hexact : ∀ k : ℕ,
      (∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / c ^ m) = (1 - 1 / c ^ k) / (c - 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : (k + 1) ∉ Finset.Icc 1 k := by simp
      rw [hsp, Finset.sum_insert hnm, ih, pow_succ]
      have hck_ne : c ^ k ≠ 0 := pow_ne_zero k hc0.ne'
      field_simp [hc0.ne', hcm1.ne', hck_ne]
      ring
  rw [hexact N]
  have hnn : (0 : ℝ) ≤ (1 / c ^ N) / (c - 1) := by positivity
  linarith [show (1 - 1 / c ^ N) / (c - 1) = 1 / (c - 1) - (1 / c ^ N) / (c - 1) by ring]

private lemma sum_inv_pow_ceil_half_Icc_le {c : ℝ} (hc : 1 < c) (N : ℕ) :
    (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / c ^ ((a + 1) / 2)) ≤ 2 / (c - 1) := by
  have hc0 : 0 < c := by linarith
  have hcm1 : 0 < c - 1 := by linarith
  let rem (n : ℕ) : ℝ :=
    if n % 2 = 0 then 2 / ((c - 1) * c ^ (n / 2))
    else (c + 1) / ((c - 1) * c ^ ((n + 1) / 2))
  have hexact : ∀ k : ℕ,
      (∑ a ∈ Finset.Icc 1 k, (1 : ℝ) / c ^ ((a + 1) / 2)) = 2 / (c - 1) - rem k := by
    intro k; induction k with
    | zero => dsimp [rem]; simp
    | succ k ih =>
      have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : (k + 1) ∉ Finset.Icc 1 k := by simp
      rw [hsp, Finset.sum_insert hnm, ih]
      dsimp [rem]
      by_cases hpar : k % 2 = 0
      · have hpar1 : (k + 1) % 2 ≠ 0 := by omega
        have hd1 : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
        simp only [hpar, ↓reduceIte, hpar1, hd1, pow_succ]
        have hck_ne : c ^ (k / 2) ≠ 0 := pow_ne_zero _ hc0.ne'
        field_simp [hc0.ne', hcm1.ne', hck_ne]
        ring
      · have hpar1 : (k + 1) % 2 = 0 := by omega
        have hd1 : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
        simp only [hpar, ↓reduceIte, hpar1, hd1]
        have hck_ne : c ^ ((k + 1) / 2) ≠ 0 := pow_ne_zero _ hc0.ne'
        field_simp [hc0.ne', hcm1.ne', hck_ne]
        ring
  rw [hexact N]
  have hrem_nn : 0 ≤ rem N := by dsimp [rem]; split_ifs <;> positivity
  linarith

private lemma badPrimeListUnram1_weight_sum_le {z : ℤ × ℤ} {p : ℕ} (hp : p.Prime)
    (hz1_ndvd : ¬ ((p : ℤ) ∣ z.1)) (hz2 : z.2 ≠ 0) (R : ℕ) :
    (∑ a ∈ Finset.range (R + 1), listInvDetSum (badPrimeListUnram1 z p hp hz2 a)) ≤
      (if p = 2 then (5 : ℝ) else if p ∣ z.2.natAbs then 1 + 4 / (p : ℝ) else 5) := by
  let k : ℕ := z.2.natAbs.factorization p
  let w : ℕ → ℝ := fun a => listInvDetSum (badPrimeListUnram1 z p hp hz2 a)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hw0 : w 0 = 1 := by
    dsimp [w]; unfold badPrimeListUnram1 listInvDetSum
    simp [SkewSublat.univ]
  have hw_small : ∀ a : ℕ, 1 ≤ a → a ≤ k → w a = (1 : ℝ) / (p : ℝ) ^ ((a + 1) / 2) := by
    intro a ha1 hak
    have ha0 : a ≠ 0 := by omega
    dsimp [w]; unfold badPrimeListUnram1 listInvDetSum
    rw [ite_eq_right_iff.mpr fun h => (ha0 h).elim]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h => (h hak).elim]
    simp only [List.map_singleton, List.sum_singleton]
    dsimp [SkewSublat.badSmall]; push_cast; ring
  have hw_large : ∀ a : ℕ, k < a →
      w a ≤ (if k % 2 = 0 then
        ((if p = 2 then (4 : ℝ) else 2) / (p : ℝ) ^ (k / 2)) * ((1 : ℝ) / (p : ℝ) ^ (a - k))
      else 0) := by
    intro a hka
    have ha0 : a ≠ 0 := (Nat.zero_lt_of_lt hka).ne'
    have hnak : ¬ (a ≤ k) := not_le_of_gt hka
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte]
      have hspec := badPrimeListUnram1_spec hp hz1_ndvd hz2 a
      have hdet_eq : ∀ L ∈ badPrimeListUnram1 z p hp hz2 a, L.det = p ^ (k / 2 + (a - k)) := by
        unfold badPrimeListUnram1
        rw [ite_eq_right_iff.mpr fun h => (ha0 h).elim]
        dsimp only
        rw [ite_eq_right_iff.mpr fun h => (hnak h).elim,
          ite_eq_left_iff.mpr fun h => (h hke).elim]
        simp only [List.mem_map, Finset.mem_toList]
        rintro L ⟨t, _, rfl⟩; rfl
      have hweq := listInvDetSum_eq_of_det_eq hdet_eq
      dsimp [w]; rw [hweq]
      have hlen_le : ((badPrimeListUnram1 z p hp hz2 a).length : ℝ) ≤
          (if p = 2 then (4 : ℝ) else 2) := by
        have h2 := hspec.2.1
        simp only [ha0, ↓reduceIte] at h2
        split_ifs at h2 ⊢ <;> exact_mod_cast h2
      have hpow_cast : ((p ^ (k / 2 + (a - k)) : ℕ) : ℝ) =
          (p : ℝ) ^ (k / 2) * (p : ℝ) ^ (a - k) := by
        push_cast; rw [pow_add]
      rw [hpow_cast]
      calc ((badPrimeListUnram1 z p hp hz2 a).length : ℝ) /
              ((p : ℝ) ^ (k / 2) * (p : ℝ) ^ (a - k))
          ≤ (if p = 2 then (4 : ℝ) else 2) / ((p : ℝ) ^ (k / 2) * (p : ℝ) ^ (a - k)) :=
            div_le_div_of_nonneg_right hlen_le (by positivity)
        _ = ((if p = 2 then (4 : ℝ) else 2) / (p : ℝ) ^ (k / 2)) *
              ((1 : ℝ) / (p : ℝ) ^ (a - k)) := by ring
    · simp only [hke, ↓reduceIte]
      dsimp [w]; unfold badPrimeListUnram1 listInvDetSum
      rw [ite_eq_right_iff.mpr fun h => (ha0 h).elim]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h => (hnak h).elim,
        ite_eq_right_iff.mpr fun h => (hke h).elim]
      simp
  set S_small : ℝ := ∑ a ∈ (Finset.Icc 1 R).filter (fun a => a ≤ k), w a
  set S_large : ℝ := ∑ a ∈ (Finset.Icc 1 R).filter (fun a => k < a), w a
  have hsplit_range : (∑ a ∈ Finset.range (R + 1), w a) = 1 + S_small + S_large := by
    have hr : Finset.range (R + 1) = insert 0 (Finset.Icc 1 R) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), hw0]
    have hfilt := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R) (fun a => a ≤ k) w).symm
    have hnot : (Finset.Icc 1 R).filter (fun a => ¬ a ≤ k) =
        (Finset.Icc 1 R).filter (fun a => k < a) := by
      ext a; simp only [Finset.mem_filter, not_le]
    rw [hnot] at hfilt
    dsimp [S_small, S_large]; linarith
  have hsmall_bound : S_small ≤ (if k = 0 then (0 : ℝ) else 2 / ((p : ℝ) - 1)) := by
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      have hemp : (Finset.Icc 1 R).filter (fun a => a ≤ k) = ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, _⟩, h2⟩
        rw [hk0] at h2; omega
      dsimp [S_small]; rw [hemp, Finset.sum_empty]
    · simp only [hk0, ↓reduceIte]
      dsimp [S_small]
      calc (∑ a ∈ (Finset.Icc 1 R).filter (fun a => a ≤ k), w a)
          = ∑ a ∈ (Finset.Icc 1 R).filter (fun a => a ≤ k),
              (1 : ℝ) / (p : ℝ) ^ ((a + 1) / 2) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
            exact hw_small a (Finset.mem_Icc.mp h1).1 h2
        _ ≤ ∑ a ∈ Finset.Icc 1 R, (1 : ℝ) / (p : ℝ) ^ ((a + 1) / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              by positivity
        _ ≤ 2 / ((p : ℝ) - 1) := sum_inv_pow_ceil_half_Icc_le hp_gt1 R
  have hshift_sum :
      (∑ a ∈ (Finset.Icc 1 R).filter (fun a => k < a), (1 : ℝ) / (p : ℝ) ^ (a - k)) ≤
        1 / ((p : ℝ) - 1) := by
    calc (∑ a ∈ (Finset.Icc 1 R).filter (fun a => k < a), (1 : ℝ) / (p : ℝ) ^ (a - k))
        ≤ ∑ m ∈ Finset.Icc 1 R, (1 : ℝ) / (p : ℝ) ^ m := by
          refine Finset.sum_le_sum_of_injOn (fun a => a - k) ?_ ?_ ?_ ?_
          · intro a₁ ha₁ a₂ ha₂ heq
            have h1 : k ≤ a₁ := ((Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).2).le
            have h2 : k ≤ a₂ := ((Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).2).le
            dsimp at heq
            calc a₁ = a₁ - k + k := (Nat.sub_add_cancel h1).symm
              _ = a₂ - k + k := by rw [heq]
              _ = a₂ := Nat.sub_add_cancel h2
          · intro m hm
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_Icc.mpr
              ⟨Nat.sub_pos_of_lt h2, (Nat.sub_le a k).trans (Finset.mem_Icc.mp h1).2⟩
          · intro _ _; exact le_rfl
          · intro _ _ _; positivity
      _ ≤ 1 / ((p : ℝ) - 1) := sum_inv_pow_Icc_le hp_gt1 R
  have hlarge_bound : S_large ≤
      (if k % 2 = 0 then
        ((if p = 2 then (4 : ℝ) else 2) / (p : ℝ) ^ (k / 2)) * (1 / ((p : ℝ) - 1))
      else 0) := by
    dsimp [S_large]
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte]
      calc (∑ a ∈ (Finset.Icc 1 R).filter (fun a => k < a), w a)
          ≤ ∑ a ∈ (Finset.Icc 1 R).filter (fun a => k < a),
              (((if p = 2 then (4 : ℝ) else 2) / (p : ℝ) ^ (k / 2)) *
                ((1 : ℝ) / (p : ℝ) ^ (a - k))) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have h := hw_large a (Finset.mem_filter.mp ha).2
            simpa [hke] using h
        _ = ((if p = 2 then (4 : ℝ) else 2) / (p : ℝ) ^ (k / 2)) *
              (∑ a ∈ (Finset.Icc 1 R).filter (fun a => k < a), (1 : ℝ) / (p : ℝ) ^ (a - k)) := by
            rw [← Finset.mul_sum]
        _ ≤ ((if p = 2 then (4 : ℝ) else 2) / (p : ℝ) ^ (k / 2)) * (1 / ((p : ℝ) - 1)) := by
            refine mul_le_mul_of_nonneg_left hshift_sum ?_
            split_ifs <;> positivity
    · simp only [hke, ↓reduceIte]
      calc (∑ a ∈ (Finset.Icc 1 R).filter (fun a => k < a), w a)
          ≤ ∑ _a ∈ (Finset.Icc 1 R).filter (fun a => k < a), (0 : ℝ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have h := hw_large a (Finset.mem_filter.mp ha).2
            simpa [hke] using h
        _ = 0 := by simp
  change (∑ a ∈ Finset.range (R + 1), w a) ≤ _
  rw [hsplit_range]
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte] at hlarge_bound ⊢
    by_cases hk0 : k = 0
    · have hs1 : S_small ≤ 0 := by simpa [hk0] using hsmall_bound
      have hs2 : S_large ≤ 4 := by
        have h' : S_large ≤ (4 : ℝ) / (2 : ℝ) ^ (0 : ℕ) * (1 / ((2 : ℝ) - 1)) := by
          simpa [hk0] using hlarge_bound
        norm_num at h'; exact h'
      linarith
    · have hs1 : S_small ≤ 2 := by
        have h' : S_small ≤ 2 / ((2 : ℝ) - 1) := by simpa [hk0] using hsmall_bound
        norm_num at h'; exact h'
      by_cases hke : k % 2 = 0
      · have hk2_pos : 1 ≤ k / 2 := by omega
        have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k / 2) := by
          have : 2 ^ 1 ≤ 2 ^ (k / 2) := Nat.pow_le_pow_right (by norm_num) hk2_pos
          exact_mod_cast this
        have hs2 : S_large ≤ 2 := by
          have h' : S_large ≤ (4 : ℝ) / (2 : ℝ) ^ (k / 2) * (1 / ((2 : ℝ) - 1)) := by
            simpa [hke] using hlarge_bound
          have h4 : (4 : ℝ) / (2 : ℝ) ^ (k / 2) ≤ 2 := by
            calc (4 : ℝ) / (2 : ℝ) ^ (k / 2) ≤ 4 / 2 :=
                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow2
              _ = 2 := by norm_num
          linarith
        linarith
      · have hs2 : S_large ≤ 0 := by simpa [hke] using hlarge_bound
        linarith
  · simp only [hp2, ↓reduceIte] at hlarge_bound ⊢
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by have := hp.two_le; omega
      exact_mod_cast this
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    by_cases hpdvd : p ∣ z.2.natAbs
    · simp only [hpdvd, ↓reduceIte]
      have hk_pos : 1 ≤ k :=
        Nat.Prime.factorization_pos_of_dvd hp (Int.natAbs_ne_zero.mpr hz2) hpdvd
      have hk0 : k ≠ 0 := by omega
      have hs1 : S_small ≤ 2 / ((p : ℝ) - 1) := by simpa [hk0] using hsmall_bound
      have hrat : 2 / ((p : ℝ) - 1) + 2 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 / (p : ℝ) := by
        rw [div_add_div _ _ hpm1_pos.ne' (mul_pos hp_pos hpm1_pos).ne',
          div_le_div_iff₀ (mul_pos hpm1_pos (mul_pos hp_pos hpm1_pos)) hp_pos]
        have hnn : (0 : ℝ) ≤ 2 * (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 3) := by
          have : (0 : ℝ) ≤ (p : ℝ) - 3 := by linarith
          positivity
        linarith [show 4 * (((p : ℝ) - 1) * ((p : ℝ) * ((p : ℝ) - 1))) -
          (2 * ((p : ℝ) * ((p : ℝ) - 1)) + ((p : ℝ) - 1) * 2) * (p : ℝ) =
          2 * (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 3) by ring]
      by_cases hke : k % 2 = 0
      · have hs2' : S_large ≤ (2 : ℝ) / (p : ℝ) ^ (k / 2) * (1 / ((p : ℝ) - 1)) := by
          simpa [hke] using hlarge_bound
        have hk2_pos : 1 ≤ k / 2 := by omega
        have hpowp : (p : ℝ) ≤ (p : ℝ) ^ (k / 2) := by
          have : p ^ 1 ≤ p ^ (k / 2) := Nat.pow_le_pow_right hp.pos hk2_pos
          simpa using (show ((p ^ 1 : ℕ) : ℝ) ≤ ((p ^ (k / 2) : ℕ) : ℝ) by exact_mod_cast this)
        have h2p : (2 : ℝ) / (p : ℝ) ^ (k / 2) * (1 / ((p : ℝ) - 1)) ≤
            2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have h1 : (2 : ℝ) / (p : ℝ) ^ (k / 2) ≤ 2 / (p : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hp_pos hpowp
          calc (2 : ℝ) / (p : ℝ) ^ (k / 2) * (1 / ((p : ℝ) - 1))
              ≤ (2 / (p : ℝ)) * (1 / ((p : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                field_simp [hp_pos.ne', hpm1_pos.ne']
        linarith
      · have hs2 : S_large ≤ 0 := by simpa [hke] using hlarge_bound
        have hnn : (0 : ℝ) ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by positivity
        linarith
    · simp only [hpdvd, ↓reduceIte]
      have hk0 : k = 0 := Nat.factorization_eq_zero_of_not_dvd hpdvd
      have hs1 : S_small ≤ 0 := by simpa [hk0] using hsmall_bound
      have hs2 : S_large ≤ 2 * (1 / ((p : ℝ) - 1)) := by simpa [hk0] using hlarge_bound
      have hle2 : 2 * (1 / ((p : ℝ) - 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one hpm1_pos]; linarith
      linarith

private noncomputable def badPrimeList (z : ℤ × ℤ) (p : ℕ) (hp : p.Prime)
    (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) (a : ℕ) : List SkewSublat :=
  if (p : ℤ) ∣ z.1 then
    (badPrimeListUnram1 (z.2, z.1) p hp hz1 a).map SkewSublat.swap
  else
    badPrimeListUnram1 z p hp hz2 a

private lemma badPrimeList_spec {z : ℤ × ℤ} (hz_cop : Int.gcd z.1 z.2 = 1)
    (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    let Ls := badPrimeList z p hp hz1 hz2 a
    (∀ L ∈ Ls, ∃ j : ℕ, L.det = p ^ j) ∧
    Ls.length ≤ (if p = 2 ∧ a ≠ 0 then 2 else 1) * (p ^ a).divisors.card ∧
    (∀ x : ℤ × ℤ, Int.gcd x.1 x.2 = 1 → ((p ^ a : ℕ) : ℤ) ∣ sQuad z x →
      ∃ L ∈ Ls, x ∈ L.carrier) := by
  dsimp only
  unfold badPrimeList
  have hlen_bound : (if a = 0 then 1 else if p = 2 then 4 else 2) ≤
      (if p = 2 ∧ a ≠ 0 then 2 else 1) * (p ^ a).divisors.card := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases hp2 : p = 2 <;> simp [ha0, hp2] <;> omega
  by_cases hpz1 : (p : ℤ) ∣ z.1
  · simp only [hpz1, ↓reduceIte, List.mem_map, List.length_map]
    have hp_ndvd_z2 : ¬ ((p : ℤ) ∣ z.2) := by
      intro hpz2
      have : p ∣ Int.gcd z.1 z.2 :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpz1) (Int.ofNat_dvd_left.mp hpz2)
      rw [hz_cop] at this
      exact hp.not_dvd_one this
    obtain ⟨hdet, hlen, hcov⟩ := badPrimeListUnram1_spec (z := (z.2, z.1)) hp hp_ndvd_z2 hz1 a
    refine ⟨?_, hlen.trans hlen_bound, ?_⟩
    · rintro L ⟨M, hM, rfl⟩
      exact hdet M hM
    · intro x hgcd hdvd
      have hgcd_sw : Int.gcd x.2 x.1 = 1 := by rw [Int.gcd_comm]; exact hgcd
      have hdvd_sw : ((p ^ a : ℕ) : ℤ) ∣ sQuad (z.2, z.1) (x.2, x.1) := by
        have : sQuad (z.2, z.1) (x.2, x.1) = -sQuad z x := by unfold sQuad; ring
        rw [this]; exact dvd_neg.mpr hdvd
      obtain ⟨M, hM, hxM⟩ := hcov (x.2, x.1) hgcd_sw hdvd_sw
      exact ⟨SkewSublat.swap M, ⟨M, hM, rfl⟩, hxM⟩
  · simp only [hpz1, ↓reduceIte]
    obtain ⟨hdet, hlen, hcov⟩ := badPrimeListUnram1_spec hp hpz1 hz2 a
    exact ⟨hdet, hlen.trans hlen_bound, hcov⟩

private lemma badPrimeList_weight_sum_le {z : ℤ × ℤ} (hz_cop : Int.gcd z.1 z.2 = 1)
    (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) {p : ℕ} (hp : p.Prime)
    (hpM : p ∣ 2 * (z.1 * z.2).natAbs) (R : ℕ) :
    (∑ a ∈ Finset.range (R + 1), listInvDetSum (badPrimeList z p hp hz1 hz2 a)) ≤
      (if p = 2 then (5 : ℝ) else 1 + 4 / (p : ℝ)) := by
  unfold badPrimeList
  by_cases hpz1 : (p : ℤ) ∣ z.1
  · simp only [hpz1, ↓reduceIte, listInvDetSum_swap]
    have hp_ndvd_z2 : ¬ ((p : ℤ) ∣ z.2) := by
      intro hpz2
      have : p ∣ Int.gcd z.1 z.2 :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpz1) (Int.ofNat_dvd_left.mp hpz2)
      rw [hz_cop] at this
      exact hp.not_dvd_one this
    have h := badPrimeListUnram1_weight_sum_le (z := (z.2, z.1)) hp hp_ndvd_z2 hz1 R
    have hpz1_nat : p ∣ z.1.natAbs := Int.ofNat_dvd_left.mp hpz1
    by_cases hp2 : p = 2
    · subst hp2; simpa using h
    · simpa [hp2, hpz1_nat] using h
  · simp only [hpz1, ↓reduceIte]
    have h := badPrimeListUnram1_weight_sum_le hp hpz1 hz2 R
    by_cases hp2 : p = 2
    · subst hp2; simpa using h
    · have hp_prod : p ∣ (z.1 * z.2).natAbs := by
        have hcop2 : Nat.Coprime p 2 :=
          hp.coprime_iff_not_dvd.mpr fun hdv =>
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdv)
        exact hcop2.dvd_of_dvd_mul_left hpM
      rw [Int.natAbs_mul] at hp_prod
      have hpz1_not : ¬ (p ∣ z.1.natAbs) := fun hdv => hpz1 (Int.ofNat_dvd_left.mpr hdv)
      have hpz2_nat : p ∣ z.2.natAbs := (hp.dvd_mul.mp hp_prod).resolve_left hpz1_not
      simpa [hp2, hpz2_nat] using h

private def combineCoprimeLists (L₁ L₂ : List SkewSublat) : List SkewSublat :=
  L₁.flatMap fun A => L₂.map fun B =>
    if h : Nat.Coprime A.det B.det then SkewSublat.interCoprime A B h else SkewSublat.univ

private lemma combineCoprimeLists_spec {L₁ L₂ : List SkewSublat}
    (hcop : ∀ A ∈ L₁, ∀ B ∈ L₂, Nat.Coprime A.det B.det) :
    let L := combineCoprimeLists L₁ L₂
    L.length = L₁.length * L₂.length ∧
    listInvDetSum L = listInvDetSum L₁ * listInvDetSum L₂ ∧
    (∀ C ∈ L, ∃ A ∈ L₁, ∃ B ∈ L₂, C.det = A.det * B.det) ∧
    (∀ x : ℤ × ℤ, (∃ A ∈ L₁, x ∈ A.carrier) → (∃ B ∈ L₂, x ∈ B.carrier) →
      ∃ C ∈ L, x ∈ C.carrier) := by
  dsimp only
  induction L₁ with
  | nil =>
    simp [combineCoprimeLists, listInvDetSum]
  | cons A₀ rest ih =>
    have hcop_A₀ : ∀ B ∈ L₂, Nat.Coprime A₀.det B.det :=
      fun B hB => hcop A₀ List.mem_cons_self B hB
    have hcop_rest : ∀ A ∈ rest, ∀ B ∈ L₂, Nat.Coprime A.det B.det :=
      fun A hA B hB => hcop A (List.mem_cons_of_mem _ hA) B hB
    obtain ⟨hlen_r, hw_r, hdet_r, hcov_r⟩ := ih hcop_rest
    unfold combineCoprimeLists at *
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    have hw_head : listInvDetSum (L₂.map fun B =>
        if h : Nat.Coprime A₀.det B.det then SkewSublat.interCoprime A₀ B h else SkewSublat.univ) =
        ((1 : ℝ) / (A₀.det : ℝ)) * listInvDetSum L₂ := by
      clear ih hlen_r hw_r hdet_r hcov_r hcop hcop_rest
      induction L₂ with
      | nil => simp [listInvDetSum]
      | cons B₀ Bs ihB =>
        have hc0 : Nat.Coprime A₀.det B₀.det := hcop_A₀ B₀ List.mem_cons_self
        have hcs : ∀ B ∈ Bs, Nat.Coprime A₀.det B.det :=
          fun B hB => hcop_A₀ B (List.mem_cons_of_mem _ hB)
        unfold listInvDetSum at ihB ⊢
        simp only [List.map_cons, List.sum_cons]
        rw [dite_eq_left_of_eq_true (eq_true hc0), ihB hcs]
        dsimp [SkewSublat.interCoprime]
        push_cast; ring
    have hw_app : ∀ Xs Ys : List SkewSublat,
        listInvDetSum (Xs ++ Ys) = listInvDetSum Xs + listInvDetSum Ys := by
      intro Xs Ys; unfold listInvDetSum; simp
    refine ⟨by rw [hlen_r]; ring, ?_, ?_, ?_⟩
    · rw [hw_app, hw_head, hw_r]
      unfold listInvDetSum
      simp only [List.map_cons, List.sum_cons]
      ring
    · intro C hC
      rcases List.mem_append.mp hC with hhead | htail
      · obtain ⟨B, hB, hCB⟩ := List.mem_map.mp hhead
        have hc : Nat.Coprime A₀.det B.det := hcop_A₀ B hB
        rw [dite_eq_left_of_eq_true (eq_true hc)] at hCB
        subst hCB
        exact ⟨A₀, List.mem_cons_self, B, hB, rfl⟩
      · obtain ⟨A, hA, B, hB, hcd⟩ := hdet_r C htail
        exact ⟨A, List.mem_cons_of_mem _ hA, B, hB, hcd⟩
    · rintro x ⟨A, hA, hxA⟩ ⟨B, hB, hxB⟩
      rcases List.mem_cons.mp hA with rfl | hA_rest
      · have hc : Nat.Coprime A.det B.det := hcop_A₀ B hB
        refine ⟨SkewSublat.interCoprime A B hc, List.mem_append_left _ ?_, ⟨hxA, hxB⟩⟩
        rw [List.mem_map]
        exact ⟨B, hB, dite_eq_left_of_eq_true (eq_true hc)⟩
      · obtain ⟨C, hC, hxC⟩ := hcov_r x ⟨A, hA_rest, hxA⟩ ⟨B, hB, hxB⟩
        exact ⟨C, List.mem_append_right _ hC, hxC⟩

private lemma card_shear_filter_of_sublat_cover {α W₁ W₂ : ℝ}
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    ∀ (Ls : List SkewSublat) (P : ℤ × ℤ → Prop) [DecidablePred P],
      (∀ x ∈ intShearRect2 α W₁ W₂, P x → Int.gcd x.1 x.2 = 1 ∧ ∃ L ∈ Ls, x ∈ L.carrier) →
      (((intShearRect2 α W₁ W₂).filter P).card : ℝ) ≤
        (12 * W₁ * W₂) * listInvDetSum Ls + 2 * (Ls.length : ℝ)
  | [], P, _, hcov => by
    have hemp : (intShearRect2 α W₁ W₂).filter P = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hx, hPx⟩
      obtain ⟨_, L, hL, _⟩ := hcov x hx hPx
      exact List.not_mem_nil hL
    rw [hemp]; simp [listInvDetSum]
  | L₀ :: rest, P, _, hcov => by
    classical
    let S₀ := (intShearRect2 α W₁ W₂).filter fun x => x ∈ L₀.carrier ∧ Int.gcd x.1 x.2 = 1
    let P_rest : ℤ × ℤ → Prop := fun x => P x ∧ x ∉ L₀.carrier
    have hsub : (intShearRect2 α W₁ W₂).filter P ⊆
        S₀ ∪ (intShearRect2 α W₁ W₂).filter P_rest := by
      intro x hx
      obtain ⟨hx_rect, hPx⟩ := Finset.mem_filter.mp hx
      by_cases hx0 : x ∈ L₀.carrier
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hx_rect, hx0, (hcov x hx_rect hPx).1⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hx_rect, hPx, hx0⟩)
    have hcard_union : (((intShearRect2 α W₁ W₂).filter P).card : ℝ) ≤
        (S₀.card : ℝ) + (((intShearRect2 α W₁ W₂).filter P_rest).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h0_bound : (S₀.card : ℝ) ≤ (12 * W₁ * W₂) / (L₀.det : ℝ) + 2 :=
      card_prim_sublattice_shear_le hW₁ hW₂ L₀.det_pos L₀.zero_mem
        L₀.add_mem L₀.sub_mem L₀.det_dvd
    have hrest_cov : ∀ x ∈ intShearRect2 α W₁ W₂, P_rest x →
        Int.gcd x.1 x.2 = 1 ∧ ∃ L ∈ rest, x ∈ L.carrier := by
      intro x hx ⟨hPx, hnot0⟩
      obtain ⟨hgcd, L, hL, hxL⟩ := hcov x hx hPx
      rcases List.mem_cons.mp hL with rfl | hL_rest
      · exact (hnot0 hxL).elim
      · exact ⟨hgcd, L, hL_rest, hxL⟩
    have hrest_bound := card_shear_filter_of_sublat_cover hW₁ hW₂ rest P_rest hrest_cov
    unfold listInvDetSum at hrest_bound ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hdiv_eq : (12 * W₁ * W₂) / (L₀.det : ℝ) =
        (12 * W₁ * W₂) * ((1 : ℝ) / (L₀.det : ℝ)) := by ring
    linarith

private lemma prod_one_add_four_div_primeFactors_le {N : ℕ} (hN : 1 ≤ N) :
    (∏ p ∈ N.primeFactors, (1 + 4 / (p : ℝ))) ≤
      ∑ d ∈ N.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ) := by
  have hN0 : N ≠ 0 := by omega
  have hind : ∀ S : Finset ℕ, S ⊆ N.primeFactors →
      (∏ p ∈ S, (1 + 4 / (p : ℝ))) ≤
        ∑ d ∈ (∏ p ∈ S, p).divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ) := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons q s hq ih =>
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS (Finset.mem_cons_self q s))
      have hs_sub : s ⊆ N.primeFactors := fun p hp => hS (Finset.mem_cons_of_mem hp)
      set m : ℕ := ∏ p ∈ s, p
      have hm_pos : 1 ≤ m := Finset.one_le_prod fun p hp =>
        (Nat.prime_of_mem_primeFactors (hs_sub hp)).pos
      have hm0 : m ≠ 0 := by omega
      have hq0 : q ≠ 0 := hq_pr.ne_zero
      have hcop_qm : Nat.Coprime q m := Nat.Coprime.prod_right fun p hp => by
        have hp_pr := Nat.prime_of_mem_primeFactors (hs_sub hp)
        exact hq_pr.coprime_iff_not_dvd.mpr fun hdv =>
          hq (((Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hdv) ▸ hp)
      let D₁ := m.divisors
      let D₂ := m.divisors.image (fun d => q * d)
      have hdisj : Disjoint D₁ D₂ := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp hd2
        have hqd_m : q ∣ m := (dvd_mul_right q d').trans (Nat.mem_divisors.mp hd1).1
        have : q ∣ Nat.gcd q m := Nat.dvd_gcd (dvd_refl q) hqd_m
        rw [hcop_qm.gcd_eq_one] at this
        exact hq_pr.not_dvd_one this
      have hsub_qm : D₁ ∪ D₂ ⊆ (q * m).divisors := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Nat.mem_divisors.mpr
            ⟨(Nat.mem_divisors.mp h1).1.trans (dvd_mul_left m q), mul_ne_zero hq0 hm0⟩
        · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
          exact Nat.mem_divisors.mpr
            ⟨mul_dvd_mul_left q (Nat.mem_divisors.mp hd).1, mul_ne_zero hq0 hm0⟩
      let f : ℕ → ℝ := fun d => ((d.divisors.card : ℝ) ^ 3) / (d : ℝ)
      have hD2_ge : (4 / (q : ℝ)) * (∑ d ∈ D₁, f d) ≤ ∑ x ∈ D₂, f x := by
        have himg : (∑ x ∈ D₂, f x) = ∑ d ∈ D₁, f (q * d) :=
          Finset.sum_image fun d₁ _ d₂ _ heq => Nat.eq_of_mul_eq_mul_left hq_pr.pos heq
        rw [himg, Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        have hcop_qd : Nat.Coprime q d := hcop_qm.coprime_dvd_right (Nat.mem_divisors.mp hd).1
        have hcard_qd : (q * d).divisors.card = 2 * d.divisors.card := by
          rw [card_divisors_mul_of_coprime hcop_qd, hq_pr.divisors,
            Finset.card_insert_of_notMem (by simp [hq_pr.ne_one.symm]), Finset.card_singleton]
        dsimp [f]
        rw [hcard_qd]
        push_cast
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.pos
        have hd_nn : (0 : ℝ) ≤ ((d.divisors.card : ℝ) ^ 3) / (d : ℝ) := by positivity
        calc (4 / (q : ℝ)) * (((d.divisors.card : ℝ) ^ 3) / (d : ℝ))
            ≤ (8 / (q : ℝ)) * (((d.divisors.card : ℝ) ^ 3) / (d : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ hd_nn
              exact div_le_div_of_nonneg_right (by norm_num) hq_pos.le
          _ = ((2 * (d.divisors.card : ℝ)) ^ 3) / ((q : ℝ) * (d : ℝ)) := by ring
      have hqm_eq : ∏ p ∈ Finset.cons q s hq, p = q * m := Finset.prod_cons hq
      rw [hqm_eq, Finset.prod_cons]
      calc (1 + 4 / (q : ℝ)) * (∏ p ∈ s, (1 + 4 / (p : ℝ)))
          ≤ (1 + 4 / (q : ℝ)) * (∑ d ∈ D₁, f d) :=
            mul_le_mul_of_nonneg_left (ih hs_sub) (by positivity)
        _ = (∑ d ∈ D₁, f d) + (4 / (q : ℝ)) * (∑ d ∈ D₁, f d) := by ring
        _ ≤ (∑ d ∈ D₁, f d) + (∑ x ∈ D₂, f x) := by linarith [hD2_ge]
        _ = ∑ x ∈ D₁ ∪ D₂, f x := (Finset.sum_union hdisj).symm
        _ ≤ ∑ x ∈ (q * m).divisors, f x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_qm fun _ _ _ => by dsimp [f]; positivity
  have hrad_dvd : (∏ p ∈ N.primeFactors, p) ∣ N := by
    conv_rhs => rw [← nat_prod_primeFactors_pow hN0]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hk1 : 1 ≤ N.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hN0
        (Nat.dvd_of_mem_primeFactors hp)
    simpa using Nat.pow_dvd_pow p hk1
  have hsub_div : (∏ p ∈ N.primeFactors, p).divisors ⊆ N.divisors :=
    Nat.divisors_subset_of_dvd hN0 hrad_dvd
  exact (hind N.primeFactors (Finset.Subset.refl _)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun _ _ _ => by positivity)

lemma sum_divisors_card_Icc_le {R : ℕ} (hR : 1 ≤ R) :
    (∑ e ∈ Finset.Icc 1 R, (e.divisors.card : ℝ)) ≤
      (R : ℝ) * (1 + Real.log (R : ℝ)) := by
  have hnat : (∑ e ∈ Finset.Icc 1 R, e.divisors.card) =
      ∑ d ∈ Finset.Icc 1 R, (R / d) := by
    have hlhs : (∑ e ∈ Finset.Icc 1 R, e.divisors.card) =
        ∑ e ∈ Finset.Icc 1 R, ∑ d ∈ Finset.Icc 1 R, (if d ∣ e then 1 else 0) := by
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨he1, heR⟩ := Finset.mem_Icc.mp he
      have hdiv_eq : e.divisors = (Finset.Icc 1 R).filter (fun d => d ∣ e) := by
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨hdv, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdv he1,
          (Nat.le_of_dvd he1 hdv).trans heR⟩, hdv⟩, fun ⟨_, hdv⟩ => ⟨hdv, by omega⟩⟩
      rw [hdiv_eq, Finset.card_filter]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    rw [← Finset.card_filter, show R / d = (Finset.Icc 1 (R / d)).card by simp]
    refine Finset.card_bij (fun e _ => e / d) ?_ ?_ ?_
    · intro e he
      obtain ⟨he_mem, hde⟩ := Finset.mem_filter.mp he
      obtain ⟨he1, heR⟩ := Finset.mem_Icc.mp he_mem
      rcases hde with ⟨q, rfl⟩
      rw [Nat.mul_div_right q hd1]
      rcases eq_zero_or_pos q with rfl | hq1
      · simp at he1
      · exact Finset.mem_Icc.mpr
          ⟨hq1, Nat.le_div_iff_mul_le hd1 |>.mpr (by rw [mul_comm]; exact heR)⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      rw [← Nat.mul_div_cancel' h1, heq, Nat.mul_div_cancel' h2]
    · intro q hq
      obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hq
      refine ⟨d * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hd1 hq1, ?_⟩, dvd_mul_right d q⟩, Nat.mul_div_right q hd1⟩
      have := (Nat.le_div_iff_mul_le hd1).mp hqR
      rwa [mul_comm]
  calc (∑ e ∈ Finset.Icc 1 R, (e.divisors.card : ℝ))
      = ((∑ e ∈ Finset.Icc 1 R, e.divisors.card : ℕ) : ℝ) := by push_cast; rfl
    _ = ((∑ d ∈ Finset.Icc 1 R, (R / d) : ℕ) : ℝ) := by rw [hnat]
    _ = ∑ d ∈ Finset.Icc 1 R, ((R / d : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ d ∈ Finset.Icc 1 R, ((R : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self R d
    _ = (R : ℝ) * (∑ d ∈ Finset.Icc 1 R, (1 : ℝ) / (d : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_Icc_le_one_add_log hR) (by positivity)

/-- Master arithmetic sublattice bound over a sheared rectangle: summing over all `1 ≤ e ≤ R`,
the number of primitive lattice points `x ∈ intShearRect2 α W₁ W₂` with `e ∣ sQuad z x` is bounded
by `60 W₁ W₂ · (∑_{d ∣ |z₁ z₂|} τ(d)³ / d) · (5 + log(4 |z₁ z₂|)) · (1 + log R) + 4 R (1 + log R)`. -/
theorem sum_card_prim_sQuad_dvd_shear_le {z : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    (hnsq : ¬ IsSquare (z.1 * z.2))
    {α W₁ W₂ : ℝ} (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) {R : ℕ} (hR : 1 ≤ R) :
    (∑ e ∈ Finset.Icc 1 R,
      (((intShearRect2 α W₁ W₂).filter fun x =>
          Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x).card : ℝ)) ≤
      60 * W₁ * W₂ *
        (∑ d ∈ (z.1 * z.2).natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ)) *
        (5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))) *
        (1 + Real.log (R : ℝ)) +
      4 * (R : ℝ) * (1 + Real.log (R : ℝ)) := by
  set D : ℤ := z.1 * z.2
  have hD : D ≠ 0 := mul_ne_zero hz1 hz2
  have hD_pos : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD
  set M : ℕ := 2 * D.natAbs
  have hM_pos : 1 ≤ M := by omega
  let wPrime (p a : ℕ) : ℝ :=
    if hp : p.Prime then listInvDetSum (badPrimeList z p hp hz1 hz2 a) else 1
  have hwPrime_nn : ∀ p a, 0 ≤ wPrime p a := by
    intro p a; dsimp [wPrime]; split_ifs
    · exact listInvDetSum_nonneg _
    · norm_num
  -- Step 1: Existential sublattice cover for `b` whose prime factors lie in `S ⊆ M.primeFactors`
  have hbad_cover : ∀ (b : ℕ) (S : Finset ℕ), S ⊆ M.primeFactors →
      ∃ Ls : List SkewSublat,
        (∀ L ∈ Ls, ∀ q : ℕ, q.Prime → q ∉ S → Nat.Coprime L.det q) ∧
        Ls.length ≤ (if 2 ∈ S then 2 else 1) *
          (∏ p ∈ S, p ^ (b.factorization p)).divisors.card ∧
        listInvDetSum Ls = (∏ p ∈ S, wPrime p (b.factorization p)) ∧
        (∀ x : ℤ × ℤ, Int.gcd x.1 x.2 = 1 →
          (((∏ p ∈ S, p ^ (b.factorization p)) : ℕ) : ℤ) ∣ sQuad z x →
          ∃ L ∈ Ls, x ∈ L.carrier) := by
    intro b S hS
    induction S using Finset.cons_induction with
    | empty =>
      refine ⟨[SkewSublat.univ], ?_, ?_, ?_, ?_⟩
      · intro L hL _ _ _
        rw [List.mem_singleton.mp hL]; exact Nat.coprime_one_left _
      · simp
      · simp [listInvDetSum, SkewSublat.univ]
      · intro x _ _; exact ⟨SkewSublat.univ, List.mem_singleton_self _, trivial⟩
    | cons p₀ s hp₀ ih =>
      have hp₀_mem : p₀ ∈ M.primeFactors := hS (Finset.mem_cons_self p₀ s)
      have hs_sub : s ⊆ M.primeFactors := fun p hp => hS (Finset.mem_cons_of_mem hp)
      have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
      obtain ⟨Ls_s, hcop_s, hlen_s, hw_s, hcov_s⟩ := ih hs_sub
      let L₀ := badPrimeList z p₀ hp₀_pr hz1 hz2 (b.factorization p₀)
      obtain ⟨hdet₀, hlen₀, hcov₀⟩ :=
        badPrimeList_spec hz_cop hz1 hz2 hp₀_pr (b.factorization p₀)
      have hcop_pair : ∀ A ∈ L₀, ∀ B ∈ Ls_s, Nat.Coprime A.det B.det := by
        intro A hA B hB
        obtain ⟨j, hj⟩ := hdet₀ A hA
        rw [hj]
        exact ((hcop_s B hB p₀ hp₀_pr hp₀).pow_right j).symm
      obtain ⟨hlen_c, hw_c, hdet_c, hcov_c⟩ := combineCoprimeLists_spec hcop_pair
      refine ⟨combineCoprimeLists L₀ Ls_s, ?_, ?_, ?_, ?_⟩
      · intro C hC q hq_pr hq_nmem
        obtain ⟨A, hA, B, hB, hcd⟩ := hdet_c C hC
        obtain ⟨j, hj⟩ := hdet₀ A hA
        have hq_ne : p₀ ≠ q := fun heq => hq_nmem (heq ▸ Finset.mem_cons_self p₀ s)
        have hq_ns : q ∉ s := fun hqs => hq_nmem (Finset.mem_cons_of_mem hqs)
        rw [hcd, hj]
        have hc1 : Nat.Coprime (p₀ ^ j) q :=
          (hp₀_pr.coprime_iff_not_dvd.mpr fun hdv =>
            hq_ne ((Nat.prime_dvd_prime_iff_eq hp₀_pr hq_pr).mp hdv)).pow_left j
        exact hc1.mul_left (hcop_s B hB q hq_pr hq_ns)
      · rw [hlen_c, Finset.prod_cons]
        have hcop_prod : Nat.Coprime (p₀ ^ (b.factorization p₀))
            (∏ p ∈ s, p ^ (b.factorization p)) :=
          Nat.Coprime.prod_right fun p hp => by
            have hp_pr := Nat.prime_of_mem_primeFactors (hs_sub hp)
            exact (hp₀_pr.coprime_iff_not_dvd.mpr fun hdv =>
              hp₀ (((Nat.prime_dvd_prime_iff_eq hp₀_pr hp_pr).mp hdv) ▸ hp)).pow _ _
        rw [card_divisors_mul_of_coprime hcop_prod]
        have h2_factor : (if p₀ = 2 ∧ b.factorization p₀ ≠ 0 then 2 else 1) *
            (if 2 ∈ s then 2 else 1) ≤ (if 2 ∈ Finset.cons p₀ s hp₀ then 2 else 1) := by
          by_cases hp2 : p₀ = 2
          · subst hp2; simp [hp₀]
            split_ifs <;> omega
          · by_cases h2s : 2 ∈ s <;> simp [hp2, Ne.symm hp2, h2s]
        calc L₀.length * Ls_s.length
            ≤ ((if p₀ = 2 ∧ b.factorization p₀ ≠ 0 then 2 else 1) *
                (p₀ ^ (b.factorization p₀)).divisors.card) *
              ((if 2 ∈ s then 2 else 1) *
                (∏ p ∈ s, p ^ (b.factorization p)).divisors.card) :=
              Nat.mul_le_mul hlen₀ hlen_s
          _ = ((if p₀ = 2 ∧ b.factorization p₀ ≠ 0 then 2 else 1) *
                (if 2 ∈ s then 2 else 1)) *
              ((p₀ ^ (b.factorization p₀)).divisors.card *
                (∏ p ∈ s, p ^ (b.factorization p)).divisors.card) := by ring
          _ ≤ (if 2 ∈ Finset.cons p₀ s hp₀ then 2 else 1) *
              ((p₀ ^ (b.factorization p₀)).divisors.card *
                (∏ p ∈ s, p ^ (b.factorization p)).divisors.card) :=
              Nat.mul_le_mul_right _ h2_factor
      · rw [hw_c, hw_s, Finset.prod_cons]
        dsimp [wPrime]; rw [dite_eq_left_of_eq_true (eq_true hp₀_pr)]
      · intro x hgcd hdvd
        rw [Finset.prod_cons, Nat.cast_mul] at hdvd
        exact hcov_c x (hcov₀ x hgcd ((dvd_mul_right _ _).trans hdvd))
          (hcov_s x hgcd ((dvd_mul_left _ _).trans hdvd))
  -- Step 2: Pointwise bound for each `e ∈ Finset.Icc 1 R`
  let badWeight (b : ℕ) : ℝ := ∏ p ∈ M.primeFactors, wPrime p (b.factorization p)
  have hbadWeight_nn : ∀ b, 0 ≤ badWeight b := fun b =>
    Finset.prod_nonneg fun p _ => hwPrime_nn p _
  let goodWeight (g : ℕ) : ℝ := ((∑ d ∈ g.divisors, chiZ D d : ℤ) : ℝ) / (g : ℝ)
  have hgoodWeight_nn : ∀ g : ℕ, 1 ≤ g → 0 ≤ goodWeight g := by
    intro g hg
    dsimp [goodWeight]
    have hnn : (0 : ℝ) ≤ ((∑ d ∈ g.divisors, chiZ D d : ℤ) : ℝ) := by
      exact_mod_cast sum_chiZ_divisors_nonneg D hg
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    exact div_nonneg hnn hg_pos.le
  have he_pointwise : ∀ e ∈ Finset.Icc 1 R,
      (((intShearRect2 α W₁ W₂).filter fun x =>
          Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x).card : ℝ) ≤
        (12 * W₁ * W₂) * (badWeight (eBad M e) * goodWeight (eGood M e)) +
          4 * (e.divisors.card : ℝ) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    set b := eBad M e
    set g := eGood M e
    have hb_pos : 1 ≤ b := eBad_pos M e
    have hg_pos : 1 ≤ g := eGood_pos M e
    have hbg_eq : b * g = e := eBad_mul_eGood he1
    have hcop_bg : Nat.Coprime b g := coprime_eBad_eGood M e
    have hcop_gM : Nat.Coprime g M := coprime_eGood M e
    have hb_sub : b.primeFactors ⊆ M.primeFactors := primeFactors_eBad_subset hM_pos
    have hb_prod_M : (∏ p ∈ M.primeFactors, p ^ (b.factorization p)) = b := by
      rw [← Finset.prod_subset hb_sub]
      · exact nat_prod_primeFactors_pow (by omega)
      · intro p _ hp_nb
        have hfk0 : b.factorization p = 0 := by
          by_contra hne
          exact hp_nb (Finsupp.mem_support_iff.mpr hne)
        simp [hfk0]
    obtain ⟨L_bad, hcop_bad, hlen_bad, hw_bad, hcov_bad⟩ :=
      hbad_cover b M.primeFactors (Finset.Subset.refl _)
    rw [hb_prod_M] at hlen_bad hcov_bad
    have hcop_gz2 : Nat.Coprime g z.2.natAbs := by
      have : z.2.natAbs ∣ M := by
        dsimp [M, D]; rw [Int.natAbs_mul]; exact ⟨2 * z.1.natAbs, by ring⟩
      exact hcop_gM.coprime_dvd_right this
    let L_good : List SkewSublat :=
      (zmodSqrts D g).toList.map fun t => SkewSublat.good z g hg_pos hcop_gz2 t
    have hcop_bad_good : ∀ A ∈ L_bad, ∀ B ∈ L_good, Nat.Coprime A.det B.det := by
      intro A hA B hB
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hB
      dsimp [SkewSublat.good]
      refine Nat.coprime_of_dvd fun q hq_pr hqA hqg => ?_
      have hq_not_M : q ∉ M.primeFactors := by
        intro hqM
        have hq_dvd_M : q ∣ M := Nat.dvd_of_mem_primeFactors hqM
        have : q ∣ Nat.gcd g M := Nat.dvd_gcd hqg hq_dvd_M
        rw [hcop_gM.gcd_eq_one] at this
        exact hq_pr.not_dvd_one this
      have hc := hcop_bad A hA q hq_pr hq_not_M
      have : q ∣ Nat.gcd A.det q := Nat.dvd_gcd hqA (dvd_refl q)
      rw [hc.gcd_eq_one] at this
      exact hq_pr.not_dvd_one this
    obtain ⟨hlen_all, hw_all, _, hcov_all⟩ := combineCoprimeLists_spec hcop_bad_good
    have hlen_good_le : L_good.length ≤ g.divisors.card := by
      dsimp [L_good]; rw [List.length_map, Finset.length_toList]
      exact card_zmodSqrts_le_divisors_card hg_pos hcop_gM
    have hw_good_le : listInvDetSum L_good ≤ goodWeight g := by
      have hdet_g : ∀ B ∈ L_good, B.det = g := by
        intro B hB; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hB; rfl
      rw [listInvDetSum_eq_of_det_eq hdet_g]
      dsimp [L_good, goodWeight]; rw [List.length_map, Finset.length_toList]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_zmodSqrts_le_sum_chiZ hD hg_pos hcop_gM
    have hlen_all_le : (combineCoprimeLists L_bad L_good).length ≤ 2 * e.divisors.card := by
      rw [hlen_all, ← hbg_eq, card_divisors_mul_of_coprime hcop_bg]
      have h2le : (if 2 ∈ M.primeFactors then 2 else 1) ≤ 2 := by split_ifs <;> omega
      calc L_bad.length * L_good.length
          ≤ (2 * b.divisors.card) * g.divisors.card :=
            Nat.mul_le_mul (hlen_bad.trans (Nat.mul_le_mul_right _ h2le)) hlen_good_le
        _ = 2 * (b.divisors.card * g.divisors.card) := by ring
    have hshear := card_shear_filter_of_sublat_cover (α := α) hW₁ hW₂
      (combineCoprimeLists L_bad L_good)
      (fun x => Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x)
      (by
        intro x _ ⟨hgcd, hdvd⟩
        rw [← hbg_eq, Nat.cast_mul] at hdvd
        have hdvd_b : (b : ℤ) ∣ sQuad z x := (dvd_mul_right _ _).trans hdvd
        have hdvd_g : (g : ℤ) ∣ sQuad z x := (dvd_mul_left _ _).trans hdvd
        obtain ⟨t, ht, hxt⟩ := mem_goodSublat_list hg_pos hcop_gM hgcd hdvd_g
        have hg_ex : ∃ B ∈ L_good, x ∈ B.carrier :=
          ⟨SkewSublat.good z g hg_pos hcop_gz2 t,
           List.mem_map.mpr ⟨t, Finset.mem_toList.mpr ht, rfl⟩, hxt⟩
        exact ⟨hgcd, hcov_all x (hcov_bad x hgcd hdvd_b) hg_ex⟩)
    calc (((intShearRect2 α W₁ W₂).filter fun x =>
            Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x).card : ℝ)
        ≤ (12 * W₁ * W₂) * listInvDetSum (combineCoprimeLists L_bad L_good) +
            2 * ((combineCoprimeLists L_bad L_good).length : ℝ) := hshear
      _ ≤ (12 * W₁ * W₂) * (badWeight b * goodWeight g) + 4 * (e.divisors.card : ℝ) := by
          rw [hw_all, hw_bad]
          have h1 : badWeight b * listInvDetSum L_good ≤ badWeight b * goodWeight g :=
            mul_le_mul_of_nonneg_left hw_good_le (hbadWeight_nn b)
          have h2 : ((combineCoprimeLists L_bad L_good).length : ℝ) ≤
              2 * (e.divisors.card : ℝ) := by exact_mod_cast hlen_all_le
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 12 * W₁) hW₂.le]
  -- Step 3: Bound `∑_{b ∈ Smooth(S, R)} ∏_{p ∈ S} wPrime p (b.factorization p)` by induction on `S`
  have hsmooth_prod : ∀ S : Finset ℕ, S ⊆ M.primeFactors →
      (∑ b ∈ (Finset.Icc 1 R).filter (fun b => b.primeFactors ⊆ S),
        ∏ p ∈ S, wPrime p (b.factorization p)) ≤
      ∏ p ∈ S, (∑ a ∈ Finset.range (R + 1), wPrime p a) := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty]
      have hsub1 : (Finset.Icc 1 R).filter (fun b => b.primeFactors ⊆ ∅) ⊆ ({1} : Finset ℕ) := by
        intro b hb
        obtain ⟨hbI, hemp⟩ := Finset.mem_filter.mp hb
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hbI).1
        have hpf_eq : b.primeFactors = ∅ := Finset.Subset.antisymm hemp (Finset.empty_subset _)
        have hb_eq1 : b = 1 := by
          by_contra hne1
          obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
          have : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩
          rw [hpf_eq] at this; exact Finset.notMem_empty p this
        exact Finset.mem_singleton.mpr hb_eq1
      calc (∑ b ∈ (Finset.Icc 1 R).filter (fun b => b.primeFactors ⊆ ∅), (1 : ℝ))
          ≤ ∑ _b ∈ ({1} : Finset ℕ), (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by norm_num
        _ = 1 := by simp
    | cons q s hq ih =>
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS (Finset.mem_cons_self q s))
      have hs_sub : s ⊆ M.primeFactors := fun p hp => hS (Finset.mem_cons_of_mem hp)
      let Sm_qs := (Finset.Icc 1 R).filter (fun b => b.primeFactors ⊆ Finset.cons q s hq)
      let Sm_s := (Finset.Icc 1 R).filter (fun b' => b'.primeFactors ⊆ s)
      let decomp (b : ℕ) : ℕ × ℕ := (b.factorization q, ∏ p ∈ s, p ^ (b.factorization p))
      have hdecomp_eq : ∀ b ∈ Sm_qs, q ^ (decomp b).1 * (decomp b).2 = b := by
        intro b hb
        obtain ⟨hbI, hb_sub⟩ := Finset.mem_filter.mp hb
        have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp hbI).1; omega
        dsimp [decomp]
        have hpc : q ^ (b.factorization q) * (∏ p ∈ s, p ^ (b.factorization p)) =
            ∏ p ∈ Finset.cons q s hq, p ^ (b.factorization p) :=
          (Finset.prod_cons (f := fun p => p ^ (b.factorization p)) hq).symm
        rw [hpc, ← Finset.prod_subset hb_sub]
        · exact nat_prod_primeFactors_pow hb0
        · intro p _ hp_nb
          have hfk0 : b.factorization p = 0 := by
            by_contra hne
            exact hp_nb (Finsupp.mem_support_iff.mpr hne)
          simp [hfk0]
      have hfact_snd : ∀ b ∈ Sm_qs, ∀ p ∈ s,
          (decomp b).2.factorization p = b.factorization p := by
        intro b _ p hp
        dsimp [decomp]
        rw [Nat.factorization_prod fun r hr =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs_sub hr)).ne_zero]
        simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single p]
        · rw [Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactors (hs_sub hp)), mul_one]
        · intro r hr hrp
          have hpr_r := Nat.prime_of_mem_primeFactors (hs_sub hr)
          have hpr_p := Nat.prime_of_mem_primeFactors (hs_sub hp)
          have hf0 : r.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hdv =>
              hrp ((Nat.prime_dvd_prime_iff_eq hpr_p hpr_r).mp hdv).symm
          rw [hf0, mul_zero]
        · intro hnp; exact (hnp hp).elim
      calc (∑ b ∈ Sm_qs, ∏ p ∈ Finset.cons q s hq, wPrime p (b.factorization p))
          = ∑ b ∈ Sm_qs,
              (wPrime q (decomp b).1 * ∏ p ∈ s, wPrime p ((decomp b).2.factorization p)) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.prod_cons]
            congr 1
            exact Finset.prod_congr rfl fun p hp => by rw [hfact_snd b hb p hp]
        _ ≤ ∑ pair ∈ (Finset.range (R + 1)) ×ˢ Sm_s,
              (wPrime q pair.1 * ∏ p ∈ s, wPrime p (pair.2.factorization p)) := by
            refine Finset.sum_le_sum_of_injOn decomp ?_ ?_ ?_ ?_
            · intro b₁ hb₁ b₂ hb₂ heq
              have h1 := hdecomp_eq b₁ (Finset.mem_coe.mp hb₁)
              have h2 := hdecomp_eq b₂ (Finset.mem_coe.mp hb₂)
              rw [← h1, heq, h2]
            · intro pair hpair
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpair
              obtain ⟨hbI, _⟩ := Finset.mem_filter.mp hb
              obtain ⟨hb1, hbR⟩ := Finset.mem_Icc.mp hbI
              have hqb : q ^ (decomp b).1 * (decomp b).2 = b := hdecomp_eq b hb
              have hd2_pos : 1 ≤ (decomp b).2 := Finset.one_le_prod fun p hp =>
                Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hs_sub hp)).pos
              have ha_le : (decomp b).1 ≤ R := by
                have hk_pow : (decomp b).1 < 2 ^ (decomp b).1 := Nat.lt_two_pow_self
                have h2_le_q : 2 ^ (decomp b).1 ≤ q ^ (decomp b).1 :=
                  Nat.pow_le_pow_left hq_pr.two_le _
                have hqa_le_b : q ^ (decomp b).1 ≤ b :=
                  (Nat.le_mul_of_pos_right _ hd2_pos).trans hqb.le
                omega
              have hd2_le : (decomp b).2 ≤ R := by
                have hqa_pos : 1 ≤ q ^ (decomp b).1 := Nat.one_le_pow _ _ hq_pr.pos
                have : (decomp b).2 ≤ b :=
                  (Nat.le_mul_of_pos_left _ hqa_pos).trans hqb.le
                exact this.trans hbR
              have hd2_pf : (decomp b).2.primeFactors ⊆ s := by
                intro r hr
                have hr_pr := Nat.prime_of_mem_primeFactors hr
                have hr_dvd := Nat.dvd_of_mem_primeFactors hr
                dsimp [decomp] at hr_dvd
                obtain ⟨p, hp, hrp⟩ := Prime.exists_mem_finset_dvd hr_pr.prime hr_dvd
                have hp_pr := Nat.prime_of_mem_primeFactors (hs_sub hp)
                have hr_p : r ∣ p := hr_pr.dvd_of_dvd_pow hrp
                rwa [(Nat.prime_dvd_prime_iff_eq hr_pr hp_pr).mp hr_p]
              exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd2_pos, hd2_le⟩, hd2_pf⟩⟩
            · intro _ _; exact le_rfl
            · intro pair _ _
              exact mul_nonneg (hwPrime_nn q pair.1)
                (Finset.prod_nonneg fun p _ => hwPrime_nn p _)
        _ = (∑ a ∈ Finset.range (R + 1), wPrime q a) *
              (∑ b' ∈ Sm_s, ∏ p ∈ s, wPrime p (b'.factorization p)) := by
            symm
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
        _ ≤ (∑ a ∈ Finset.range (R + 1), wPrime q a) *
              (∏ p ∈ s, (∑ a ∈ Finset.range (R + 1), wPrime p a)) :=
            mul_le_mul_of_nonneg_left (ih hs_sub)
              (Finset.sum_nonneg fun a _ => hwPrime_nn q a)
        _ = ∏ p ∈ Finset.cons q s hq, (∑ a ∈ Finset.range (R + 1), wPrime p a) := by
            rw [Finset.prod_cons]
  -- Step 4: Bound `∏_{p ∈ M.primeFactors} (∑_{a ≤ R} wPrime p a)`
  have hprod_M_bound :
      (∏ p ∈ M.primeFactors, (∑ a ∈ Finset.range (R + 1), wPrime p a)) ≤
        5 * (∑ d ∈ D.natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ)) := by
    have h2_mem : 2 ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 D.natAbs, by omega⟩
    rw [← Finset.mul_prod_erase M.primeFactors _ h2_mem]
    have hw2 : (∑ a ∈ Finset.range (R + 1), wPrime 2 a) ≤ 5 := by
      have h := badPrimeList_weight_sum_le hz_cop hz1 hz2 Nat.prime_two
        (dvd_mul_right 2 D.natAbs) R
      have heq : ∀ a, wPrime 2 a = listInvDetSum (badPrimeList z 2 Nat.prime_two hz1 hz2 a) := by
        intro a; dsimp [wPrime]; rw [dite_eq_left_of_eq_true (eq_true Nat.prime_two)]
      simpa [heq] using h
    have herase_sub : M.primeFactors.erase 2 ⊆ D.natAbs.primeFactors := by
      intro p hp
      obtain ⟨hp_ne2, hpM⟩ := Finset.mem_erase.mp hp
      have hp_pr := Nat.prime_of_mem_primeFactors hpM
      have hp_dvd_M := Nat.dvd_of_mem_primeFactors hpM
      have hcop2 : Nat.Coprime p 2 := hp_pr.coprime_iff_not_dvd.mpr fun hdv =>
        hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp hdv)
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, hcop2.dvd_of_dvd_mul_left hp_dvd_M, by omega⟩
    have hreal_prod_le : ∀ (T : Finset ℕ) (u v : ℕ → ℝ),
        (∀ p ∈ T, 0 ≤ u p) → (∀ p ∈ T, u p ≤ v p) → (∏ p ∈ T, u p) ≤ ∏ p ∈ T, v p := by
      intro T u v hu0 huv
      induction T using Finset.cons_induction with
      | empty => simp
      | cons r t hr ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        have hu_r : 0 ≤ u r := hu0 r (Finset.mem_cons_self r t)
        have hv_r : 0 ≤ v r := hu_r.trans (huv r (Finset.mem_cons_self r t))
        have hut : 0 ≤ ∏ p ∈ t, u p :=
          Finset.prod_nonneg fun p hp => hu0 p (Finset.mem_cons_of_mem hp)
        exact mul_le_mul (huv r (Finset.mem_cons_self r t))
          (ih (fun p hp => hu0 p (Finset.mem_cons_of_mem hp))
              (fun p hp => huv p (Finset.mem_cons_of_mem hp))) hut hv_r
    have hreal_one_le_prod : ∀ (T : Finset ℕ) (u : ℕ → ℝ),
        (∀ p ∈ T, 1 ≤ u p) → (1 : ℝ) ≤ ∏ p ∈ T, u p := by
      intro T u hu1
      induction T using Finset.cons_induction with
      | empty => simp
      | cons r t hr ih =>
        rw [Finset.prod_cons]
        have h1 : 1 ≤ u r := hu1 r (Finset.mem_cons_self r t)
        have h2 : 1 ≤ ∏ p ∈ t, u p := ih fun p hp => hu1 p (Finset.mem_cons_of_mem hp)
        nlinarith
    have herase_le : (∏ p ∈ M.primeFactors.erase 2, (∑ a ∈ Finset.range (R + 1), wPrime p a)) ≤
        ∏ p ∈ D.natAbs.primeFactors, (1 + 4 / (p : ℝ)) := by
      calc (∏ p ∈ M.primeFactors.erase 2, (∑ a ∈ Finset.range (R + 1), wPrime p a))
          ≤ ∏ p ∈ M.primeFactors.erase 2, (1 + 4 / (p : ℝ)) := by
            refine hreal_prod_le _ _ _
              (fun p _ => Finset.sum_nonneg fun a _ => hwPrime_nn p a) ?_
            intro p hp
            obtain ⟨hp_ne2, hpM⟩ := Finset.mem_erase.mp hp
            have hp_pr := Nat.prime_of_mem_primeFactors hpM
            have hp_dvd_M := Nat.dvd_of_mem_primeFactors hpM
            have h := badPrimeList_weight_sum_le hz_cop hz1 hz2 hp_pr hp_dvd_M R
            have heq : ∀ a, wPrime p a = listInvDetSum (badPrimeList z p hp_pr hz1 hz2 a) := by
              intro a; dsimp [wPrime]; rw [dite_eq_left_of_eq_true (eq_true hp_pr)]
            simpa [heq, hp_ne2] using h
        _ ≤ ∏ p ∈ D.natAbs.primeFactors, (1 + 4 / (p : ℝ)) := by
            rw [← Finset.prod_sdiff herase_sub]
            have h1 : (1 : ℝ) ≤ ∏ p ∈ D.natAbs.primeFactors \ M.primeFactors.erase 2,
                (1 + 4 / (p : ℝ)) :=
              hreal_one_le_prod _ _ fun p _ => by
                linarith [show (0 : ℝ) ≤ 4 / (p : ℝ) by positivity]
            have hnn : (0 : ℝ) ≤ ∏ p ∈ M.primeFactors.erase 2, (1 + 4 / (p : ℝ)) :=
              Finset.prod_nonneg fun p _ => by positivity
            nlinarith
    calc (∑ a ∈ Finset.range (R + 1), wPrime 2 a) *
            (∏ p ∈ M.primeFactors.erase 2, (∑ a ∈ Finset.range (R + 1), wPrime p a))
        ≤ 5 * (∏ p ∈ D.natAbs.primeFactors, (1 + 4 / (p : ℝ))) :=
          mul_le_mul hw2 herase_le
            (Finset.prod_nonneg fun p _ => Finset.sum_nonneg fun a _ => hwPrime_nn p a)
            (by norm_num)
      _ ≤ 5 * (∑ d ∈ D.natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (prod_one_add_four_div_primeFactors_le hD_pos) (by norm_num)
  -- Step 5: Assemble `∑_{e = 1}^R`
  let Sm_M := (Finset.Icc 1 R).filter (fun b => b.primeFactors ⊆ M.primeFactors)
  have hsum_bg :
      (∑ e ∈ Finset.Icc 1 R, badWeight (eBad M e) * goodWeight (eGood M e)) ≤
        (∑ b ∈ Sm_M, badWeight b) * (∑ g ∈ Finset.Icc 1 R, goodWeight g) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_le_sum_of_injOn (fun e => (eBad M e, eGood M e)) ?_ ?_ ?_ ?_
    · intro e₁ he₁ e₂ he₂ heq
      have h1 : 1 ≤ e₁ := (Finset.mem_Icc.mp (Finset.mem_coe.mp he₁)).1
      have h2 : 1 ≤ e₂ := (Finset.mem_Icc.mp (Finset.mem_coe.mp he₂)).1
      dsimp at heq
      calc e₁ = eBad M e₁ * eGood M e₁ := (eBad_mul_eGood h1).symm
        _ = eBad M e₂ * eGood M e₂ := by rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
        _ = e₂ := eBad_mul_eGood h2
    · intro pair hpair
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpair
      obtain ⟨he1, heR⟩ := Finset.mem_Icc.mp he
      have hbg := eBad_mul_eGood (M := M) he1
      have hb1 := eBad_pos M e
      have hg1 := eGood_pos M e
      have hbR : eBad M e ≤ R := (Nat.le_mul_of_pos_right _ hg1).trans (hbg.le.trans heR)
      have hgR : eGood M e ≤ R := (Nat.le_mul_of_pos_left _ hb1).trans (hbg.le.trans heR)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hbR⟩, primeFactors_eBad_subset hM_pos⟩,
         Finset.mem_Icc.mpr ⟨hg1, hgR⟩⟩
    · intro _ _; exact le_rfl
    · intro pair hpair _
      obtain ⟨_, hg⟩ := Finset.mem_product.mp hpair
      exact mul_nonneg (hbadWeight_nn pair.1) (hgoodWeight_nn pair.2 (Finset.mem_Icc.mp hg).1)
  have hbad_total : (∑ b ∈ Sm_M, badWeight b) ≤
      5 * (∑ d ∈ D.natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ)) :=
    (hsmooth_prod M.primeFactors (Finset.Subset.refl _)).trans hprod_M_bound
  have hgood_total : (∑ g ∈ Finset.Icc 1 R, goodWeight g) ≤
      (5 + Real.log (4 * (D.natAbs : ℝ))) * (1 + Real.log (R : ℝ)) :=
    sum_conv_chiZ_div_le hD hnsq hR
  calc (∑ e ∈ Finset.Icc 1 R,
          (((intShearRect2 α W₁ W₂).filter fun x =>
              Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x).card : ℝ))
      ≤ ∑ e ∈ Finset.Icc 1 R,
          ((12 * W₁ * W₂) * (badWeight (eBad M e) * goodWeight (eGood M e)) +
            4 * (e.divisors.card : ℝ)) :=
        Finset.sum_le_sum he_pointwise
    _ = (12 * W₁ * W₂) * (∑ e ∈ Finset.Icc 1 R, badWeight (eBad M e) * goodWeight (eGood M e)) +
          4 * (∑ e ∈ Finset.Icc 1 R, (e.divisors.card : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (12 * W₁ * W₂) *
          ((5 * (∑ d ∈ D.natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ))) *
            ((5 + Real.log (4 * (D.natAbs : ℝ))) * (1 + Real.log (R : ℝ)))) +
          4 * ((R : ℝ) * (1 + Real.log (R : ℝ))) := by
        have hbg_prod :
            (∑ e ∈ Finset.Icc 1 R, badWeight (eBad M e) * goodWeight (eGood M e)) ≤
              (5 * (∑ d ∈ D.natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ))) *
                ((5 + Real.log (4 * (D.natAbs : ℝ))) * (1 + Real.log (R : ℝ))) :=
          hsum_bg.trans (mul_le_mul hbad_total hgood_total
            (Finset.sum_nonneg fun g hg => hgoodWeight_nn g (Finset.mem_Icc.mp hg).1)
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)))
        refine add_le_add (mul_le_mul_of_nonneg_left hbg_prod (by positivity)) ?_
        exact mul_le_mul_of_nonneg_left (sum_divisors_card_Icc_le hR) (by norm_num)
    _ = 60 * W₁ * W₂ *
          (∑ d ∈ D.natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ)) *
          (5 + Real.log (4 * (D.natAbs : ℝ))) *
          (1 + Real.log (R : ℝ)) +
        4 * (R : ℝ) * (1 + Real.log (R : ℝ)) := by ring

private lemma nat_gcd_mul_left_of_coprime {a b n : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd (a * b) n = Nat.gcd a n * Nat.gcd b n := by
  apply Nat.dvd_antisymm
  · obtain ⟨d₁, d₂, hd₁a, hd₂b, heq⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_left (a * b) n)
    have hgn : Nat.gcd (a * b) n ∣ n := Nat.gcd_dvd_right (a * b) n
    rw [← heq] at hgn ⊢
    exact Nat.mul_dvd_mul
      (Nat.dvd_gcd hd₁a ((dvd_mul_right d₁ d₂).trans hgn))
      (Nat.dvd_gcd hd₂b ((dvd_mul_left d₂ d₁).trans hgn))
  · have hcop_g : Nat.Coprime (Nat.gcd a n) (Nat.gcd b n) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_left a n)).coprime_dvd_right (Nat.gcd_dvd_left b n)
    exact Nat.dvd_gcd
      (Nat.mul_dvd_mul (Nat.gcd_dvd_left a n) (Nat.gcd_dvd_left b n))
      (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a n) (Nat.gcd_dvd_right b n))

private lemma nat_gcd_mul_right_of_coprime {m u v : ℕ} (hcop : Nat.Coprime m v) :
    Nat.gcd m (u * v) = Nat.gcd m u :=
  Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((hcop.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right
        (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right u v)))

private lemma badPrimeListUnram1_weight_pointwise_le {z : ℤ × ℤ} {p : ℕ} (hp : p.Prime)
    (hz1_ndvd : ¬ ((p : ℤ) ∣ z.1)) (hz2 : z.2 ≠ 0) (a : ℕ) :
    listInvDetSum (badPrimeListUnram1 z p hp hz2 a) ≤
      (if p = 2 ∧ a ≠ 0 then (2 : ℝ) else 1) *
        (((p ^ a).divisors.card : ℝ) * Real.sqrt (Nat.gcd (p ^ a) z.2.natAbs : ℝ)) /
        ((p ^ a : ℕ) : ℝ) := by
  let k : ℕ := z.2.natAbs.factorization p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpa_pos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos a
  rcases eq_zero_or_pos a with rfl | ha_pos
  · unfold badPrimeListUnram1 listInvDetSum
    simp [SkewSublat.univ]
  · have ha0 : a ≠ 0 := ha_pos.ne'
    have hdiv_card : (p ^ a).divisors.card = a + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    rcases le_or_gt a k with hak | hka
    · have hw : listInvDetSum (badPrimeListUnram1 z p hp hz2 a) =
          (1 : ℝ) / (p : ℝ) ^ ((a + 1) / 2) := by
        unfold badPrimeListUnram1 listInvDetSum
        rw [ite_eq_right_iff.mpr fun h => (ha0 h).elim]
        dsimp only
        rw [ite_eq_left_iff.mpr fun h => (h hak).elim]
        simp only [List.map_singleton, List.sum_singleton]
        dsimp [SkewSublat.badSmall]; push_cast; ring
      rw [hw]
      have hpa_dvd : p ^ a ∣ z.2.natAbs :=
        (Nat.pow_dvd_pow p hak).trans (Nat.ordProj_dvd z.2.natAbs p)
      have hgcd_eq : Nat.gcd (p ^ a) z.2.natAbs = p ^ a := Nat.gcd_eq_left hpa_dvd
      rw [hgcd_eq]
      have hsqrt_le : (1 : ℝ) / (p : ℝ) ^ ((a + 1) / 2) ≤
          Real.sqrt ((p ^ a : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hpa_pos, one_mul]
        have h2a : a * 2 ≤ (a + 1) / 2 * 2 + a := by omega
        have hnat2 : (p ^ a) ^ 2 ≤ p ^ a * (p ^ ((a + 1) / 2)) ^ 2 := by
          rw [← pow_mul, ← pow_mul, ← pow_add, add_comm a]
          exact Nat.pow_le_pow_right hp.pos h2a
        have hr2 : ((p ^ a : ℕ) : ℝ) ^ 2 ≤
            (Real.sqrt ((p ^ a : ℕ) : ℝ) * (p : ℝ) ^ ((a + 1) / 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hpa_pos.le]
          exact_mod_cast hnat2
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hr2
      have hfac_ge1 : (1 : ℝ) ≤
          (if p = 2 ∧ a ≠ 0 then (2 : ℝ) else 1) * ((p ^ a).divisors.card : ℝ) := by
        rw [hdiv_card]
        have ha1_r : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + 1)
        split_ifs <;> linarith
      calc (1 : ℝ) / (p : ℝ) ^ ((a + 1) / 2)
          ≤ 1 * (Real.sqrt ((p ^ a : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) := by linarith
        _ ≤ ((if p = 2 ∧ a ≠ 0 then (2 : ℝ) else 1) * ((p ^ a).divisors.card : ℝ)) *
              (Real.sqrt ((p ^ a : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hfac_ge1 (by positivity)
        _ = (if p = 2 ∧ a ≠ 0 then (2 : ℝ) else 1) *
              (((p ^ a).divisors.card : ℝ) * Real.sqrt ((p ^ a : ℕ) : ℝ)) /
              ((p ^ a : ℕ) : ℝ) := by ring
    · have hnak : ¬ (a ≤ k) := not_le_of_gt hka
      by_cases hke : k % 2 = 0
      · have hspec := badPrimeListUnram1_spec hp hz1_ndvd hz2 a
        have hdet_eq : ∀ L ∈ badPrimeListUnram1 z p hp hz2 a, L.det = p ^ (k / 2 + (a - k)) := by
          unfold badPrimeListUnram1
          rw [ite_eq_right_iff.mpr fun h => (ha0 h).elim]
          dsimp only
          rw [ite_eq_right_iff.mpr fun h => (hnak h).elim,
            ite_eq_left_iff.mpr fun h => (h hke).elim]
          simp only [List.mem_map, Finset.mem_toList]
          rintro L ⟨t, _, rfl⟩; rfl
        rw [listInvDetSum_eq_of_det_eq hdet_eq]
        have hlen_le : ((badPrimeListUnram1 z p hp hz2 a).length : ℝ) ≤
            (if p = 2 ∧ a ≠ 0 then (2 : ℝ) else 1) * ((p ^ a).divisors.card : ℝ) := by
          have h2 := hspec.2.1
          rw [hdiv_card]
          have ha2 : (2 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ a + 1)
          by_cases hp2 : p = 2
          · subst hp2
            simp only [ha0, ↓reduceIte] at h2
            have h2r : ((badPrimeListUnram1 z 2 hp hz2 a).length : ℝ) ≤ 4 := by exact_mod_cast h2
            split_ifs with hcond
            · linarith
            · exact (hcond ⟨rfl, ha0⟩).elim
          · simp only [ha0, hp2, ↓reduceIte] at h2
            have h2r : ((badPrimeListUnram1 z p hp hz2 a).length : ℝ) ≤ 2 := by exact_mod_cast h2
            split_ifs with hcond
            · exact (hp2 hcond.1).elim
            · linarith
        have hpk_dvd : p ^ k ∣ Nat.gcd (p ^ a) z.2.natAbs :=
          Nat.dvd_gcd (Nat.pow_dvd_pow p hka.le) (Nat.ordProj_dvd z.2.natAbs p)
        have hgcd_pos : 0 < Nat.gcd (p ^ a) z.2.natAbs :=
          Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos a)
        have hpk_le : ((p ^ (k / 2) : ℕ) : ℝ) ≤ Real.sqrt (Nat.gcd (p ^ a) z.2.natAbs : ℝ) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          have hkeq : p ^ k = (p ^ (k / 2)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          have hle_nat : (p ^ (k / 2)) ^ 2 ≤ Nat.gcd (p ^ a) z.2.natAbs := by
            rw [← hkeq]; exact Nat.le_of_dvd hgcd_pos hpk_dvd
          exact_mod_cast hle_nat
        have hpa_split : ((p ^ (k / 2) : ℕ) : ℝ) * ((p ^ (k / 2 + (a - k)) : ℕ) : ℝ) =
            ((p ^ a : ℕ) : ℝ) := by
          norm_cast; rw [← pow_add]; congr 1; omega
        have hdet_pos : (0 : ℝ) < ((p ^ (k / 2 + (a - k)) : ℕ) : ℝ) := by
          exact_mod_cast pow_pos hp.pos _
        have hinv_le : (1 : ℝ) / ((p ^ (k / 2 + (a - k)) : ℕ) : ℝ) ≤
            Real.sqrt (Nat.gcd (p ^ a) z.2.natAbs : ℝ) / ((p ^ a : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hdet_pos hpa_pos, one_mul, ← hpa_split]
          exact mul_le_mul_of_nonneg_right hpk_le hdet_pos.le
        calc ((badPrimeListUnram1 z p hp hz2 a).length : ℝ) /
                ((p ^ (k / 2 + (a - k)) : ℕ) : ℝ)
            = ((badPrimeListUnram1 z p hp hz2 a).length : ℝ) *
                ((1 : ℝ) / ((p ^ (k / 2 + (a - k)) : ℕ) : ℝ)) := by ring
          _ ≤ ((if p = 2 ∧ a ≠ 0 then (2 : ℝ) else 1) * ((p ^ a).divisors.card : ℝ)) *
                (Real.sqrt (Nat.gcd (p ^ a) z.2.natAbs : ℝ) / ((p ^ a : ℕ) : ℝ)) :=
              mul_le_mul hlen_le hinv_le (by positivity) (by split_ifs <;> positivity)
          _ = (if p = 2 ∧ a ≠ 0 then (2 : ℝ) else 1) *
                (((p ^ a).divisors.card : ℝ) * Real.sqrt (Nat.gcd (p ^ a) z.2.natAbs : ℝ)) /
                ((p ^ a : ℕ) : ℝ) := by ring
      · unfold badPrimeListUnram1 listInvDetSum
        rw [ite_eq_right_iff.mpr fun h => (ha0 h).elim]
        dsimp only
        rw [ite_eq_right_iff.mpr fun h => (hnak h).elim,
          ite_eq_right_iff.mpr fun h => (hke h).elim]
        simp only [List.map_nil, List.sum_nil]
        split_ifs <;> positivity

private lemma badPrimeList_weight_pointwise_le {z : ℤ × ℤ} (hz_cop : Int.gcd z.1 z.2 = 1)
    (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    listInvDetSum (badPrimeList z p hp hz1 hz2 a) ≤
      (if p = 2 ∧ a ≠ 0 then (2 : ℝ) else 1) *
        (((p ^ a).divisors.card : ℝ) *
          Real.sqrt (Nat.gcd (p ^ a) (z.1 * z.2).natAbs : ℝ)) /
        ((p ^ a : ℕ) : ℝ) := by
  unfold badPrimeList
  by_cases hpz1 : (p : ℤ) ∣ z.1
  · simp only [hpz1, ↓reduceIte, listInvDetSum_swap]
    have hp_ndvd_z2 : ¬ ((p : ℤ) ∣ z.2) := by
      intro hpz2
      have : p ∣ Int.gcd z.1 z.2 :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpz1) (Int.ofNat_dvd_left.mp hpz2)
      rw [hz_cop] at this
      exact hp.not_dvd_one this
    have hcop_z2 : Nat.Coprime (p ^ a) z.2.natAbs :=
      (hp.coprime_iff_not_dvd.mpr fun hdv =>
        hp_ndvd_z2 (Int.ofNat_dvd_left.mpr hdv)).pow_left a
    have hgcd : Nat.gcd (p ^ a) (z.1 * z.2).natAbs = Nat.gcd (p ^ a) z.1.natAbs := by
      rw [Int.natAbs_mul]; exact nat_gcd_mul_right_of_coprime hcop_z2
    rw [hgcd]
    exact badPrimeListUnram1_weight_pointwise_le (z := (z.2, z.1)) hp hp_ndvd_z2 hz1 a
  · simp only [hpz1, ↓reduceIte]
    have hcop_z1 : Nat.Coprime (p ^ a) z.1.natAbs :=
      (hp.coprime_iff_not_dvd.mpr fun hdv =>
        hpz1 (Int.ofNat_dvd_left.mpr hdv)).pow_left a
    have hgcd : Nat.gcd (p ^ a) (z.1 * z.2).natAbs = Nat.gcd (p ^ a) z.2.natAbs := by
      rw [Int.natAbs_mul, mul_comm]; exact nat_gcd_mul_right_of_coprime hcop_z1
    rw [hgcd]
    exact badPrimeListUnram1_weight_pointwise_le hp hpz1 hz2 a

private lemma prod_badPrimeList_weight_le {z : ℤ × ℤ} (hz_cop : Int.gcd z.1 z.2 = 1)
    (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) (b : ℕ) (S : Finset ℕ) (hS_pr : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S,
      (if hp : p.Prime then listInvDetSum (badPrimeList z p hp hz1 hz2 (b.factorization p))
       else 1)) ≤
      ((if 2 ∈ S then (2 : ℝ) else 1) *
        (((∏ p ∈ S, p ^ (b.factorization p)).divisors.card : ℝ) *
          Real.sqrt (Nat.gcd (∏ p ∈ S, p ^ (b.factorization p)) (z.1 * z.2).natAbs : ℝ))) /
        (((∏ p ∈ S, p ^ (b.factorization p)) : ℕ) : ℝ) := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Nat.divisors_one, Finset.card_singleton,
      Nat.gcd_one_left]
    split_ifs with h2
    · exact (Finset.notMem_empty 2 h2).elim
    · norm_num
  | cons p₀ s hp₀ ih =>
    have hp₀_pr : p₀.Prime := hS_pr p₀ (Finset.mem_cons_self p₀ s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hS_pr p (Finset.mem_cons_of_mem hp)
    have hcop_prod : Nat.Coprime (p₀ ^ (b.factorization p₀))
        (∏ p ∈ s, p ^ (b.factorization p)) :=
      Nat.Coprime.prod_right fun p hp => by
        have hp_pr := hs_pr p hp
        exact (hp₀_pr.coprime_iff_not_dvd.mpr fun hdv =>
          hp₀ (((Nat.prime_dvd_prime_iff_eq hp₀_pr hp_pr).mp hdv) ▸ hp)).pow _ _
    set q₁ : ℕ := p₀ ^ (b.factorization p₀)
    set q₂ : ℕ := ∏ p ∈ s, p ^ (b.factorization p)
    set c₁ : ℝ := if p₀ = 2 ∧ b.factorization p₀ ≠ 0 then 2 else 1
    set c₂ : ℝ := if 2 ∈ s then 2 else 1
    set c₃ : ℝ := if 2 ∈ Finset.cons p₀ s hp₀ then 2 else 1
    have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; split_ifs <;> norm_num
    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by dsimp [q₁]; exact_mod_cast pow_pos hp₀_pr.pos _
    have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by
      dsimp [q₂]
      exact_mod_cast Finset.one_le_prod fun p hp => Nat.one_le_pow _ _ (hs_pr p hp).pos
    have hw0 :
        (if hp : p₀.Prime then
          listInvDetSum (badPrimeList z p₀ hp hz1 hz2 (b.factorization p₀))
         else 1) ≤
        c₁ * ((q₁.divisors.card : ℝ) *
          Real.sqrt (Nat.gcd q₁ (z.1 * z.2).natAbs : ℝ)) / (q₁ : ℝ) := by
      rw [dite_eq_left_of_eq_true (eq_true hp₀_pr)]
      exact badPrimeList_weight_pointwise_le hz_cop hz1 hz2 hp₀_pr (b.factorization p₀)
    have hih :
        (∏ p ∈ s,
          (if hp : p.Prime then listInvDetSum (badPrimeList z p hp hz1 hz2 (b.factorization p))
           else 1)) ≤
        (c₂ * ((q₂.divisors.card : ℝ) *
          Real.sqrt (Nat.gcd q₂ (z.1 * z.2).natAbs : ℝ))) / (q₂ : ℝ) := ih hs_pr
    have hprod_nn :
        0 ≤ ∏ p ∈ s,
          (if hp : p.Prime then listInvDetSum (badPrimeList z p hp hz1 hz2 (b.factorization p))
           else 1) :=
      Finset.prod_nonneg fun p _ => by
        split_ifs
        · exact listInvDetSum_nonneg _
        · norm_num
    have hrhs1_nn :
        0 ≤ c₁ * ((q₁.divisors.card : ℝ) *
          Real.sqrt (Nat.gcd q₁ (z.1 * z.2).natAbs : ℝ)) / (q₁ : ℝ) :=
      div_nonneg (mul_nonneg hc₁_nn (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
        hq₁_pos.le
    rw [Finset.prod_cons]
    have hmul := mul_le_mul hw0 hih hprod_nn hrhs1_nn
    have h2_r : c₁ * c₂ ≤ c₃ := by
      dsimp [c₁, c₂, c₃]
      by_cases hp2 : p₀ = 2
      · subst hp2; simp [hp₀]; split_ifs <;> norm_num
      · by_cases h2s : 2 ∈ s <;> simp [hp2, Ne.symm hp2, h2s]
    have hq_cons : (∏ p ∈ Finset.cons p₀ s hp₀, p ^ (b.factorization p)) = q₁ * q₂ :=
      Finset.prod_cons hp₀
    change _ ≤ (c₃ * (((∏ p ∈ Finset.cons p₀ s hp₀, p ^ (b.factorization p)).divisors.card : ℝ) *
        Real.sqrt (Nat.gcd (∏ p ∈ Finset.cons p₀ s hp₀, p ^ (b.factorization p))
          (z.1 * z.2).natAbs : ℝ))) /
        (((∏ p ∈ Finset.cons p₀ s hp₀, p ^ (b.factorization p)) : ℕ) : ℝ)
    rw [hq_cons, card_divisors_mul_of_coprime hcop_prod, nat_gcd_mul_left_of_coprime hcop_prod]
    refine hmul.trans ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    have hnum_nn : (0 : ℝ) ≤
        (q₁.divisors.card : ℝ) * (q₂.divisors.card : ℝ) *
        Real.sqrt (Nat.gcd q₁ (z.1 * z.2).natAbs : ℝ) *
        Real.sqrt (Nat.gcd q₂ (z.1 * z.2).natAbs : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    calc (c₁ * ((q₁.divisors.card : ℝ) * Real.sqrt (Nat.gcd q₁ (z.1 * z.2).natAbs : ℝ)) / (q₁ : ℝ)) *
          ((c₂ * ((q₂.divisors.card : ℝ) * Real.sqrt (Nat.gcd q₂ (z.1 * z.2).natAbs : ℝ))) / (q₂ : ℝ))
        = ((c₁ * c₂) *
            ((q₁.divisors.card : ℝ) * (q₂.divisors.card : ℝ) *
              Real.sqrt (Nat.gcd q₁ (z.1 * z.2).natAbs : ℝ) *
              Real.sqrt (Nat.gcd q₂ (z.1 * z.2).natAbs : ℝ))) /
            ((q₁ : ℝ) * (q₂ : ℝ)) := by ring
      _ ≤ (c₃ *
            ((q₁.divisors.card : ℝ) * (q₂.divisors.card : ℝ) *
              Real.sqrt (Nat.gcd q₁ (z.1 * z.2).natAbs : ℝ) *
              Real.sqrt (Nat.gcd q₂ (z.1 * z.2).natAbs : ℝ))) /
            ((q₁ : ℝ) * (q₂ : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2_r hnum_nn)
            (mul_pos hq₁_pos hq₂_pos).le
      _ = (c₃ *
            (((q₁.divisors.card : ℝ) * (q₂.divisors.card : ℝ)) *
              (Real.sqrt (Nat.gcd q₁ (z.1 * z.2).natAbs : ℝ) *
                Real.sqrt (Nat.gcd q₂ (z.1 * z.2).natAbs : ℝ)))) /
            ((q₁ : ℝ) * (q₂ : ℝ)) := by ring

/-- **Pointwise Primitive Quadratic Congruence Bound in a Shear Rectangle**:
For primitive `z = (z₁, z₂)` (`z₁ ≠ 0`, `z₂ ≠ 0`) and every `e ≥ 1`,
factoring `e = b · g` with `b = eBad (2 |z₁ z₂|) e` and `g = eGood (2 |z₁ z₂|) e` gives
`#{x ∈ intShearRect2 α W₁ W₂ : gcd(x)=1 ∧ e ∣ sQuad z x} ≤ 24 W₁ W₂ · (τ(b) √gcd(b, |z₁ z₂|) / b) · ((∑_{d ∣ g} χ_{z₁ z₂}(d)) / g) + 4 τ(e)`. -/
theorem card_prim_sQuad_dvd_shear_pointwise_le {z : ℤ × ℤ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    {α W₁ W₂ : ℝ} (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) {e : ℕ} (he : 1 ≤ e) :
    (((intShearRect2 α W₁ W₂).filter fun x =>
        Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x).card : ℝ) ≤
      (24 * W₁ * W₂) *
        ((((eBad (2 * (z.1 * z.2).natAbs) e).divisors.card : ℝ) *
          Real.sqrt (Nat.gcd (eBad (2 * (z.1 * z.2).natAbs) e) (z.1 * z.2).natAbs : ℝ)) /
          (eBad (2 * (z.1 * z.2).natAbs) e : ℝ)) *
        (((∑ d ∈ (eGood (2 * (z.1 * z.2).natAbs) e).divisors, chiZ (z.1 * z.2) d : ℤ) : ℝ) /
          (eGood (2 * (z.1 * z.2).natAbs) e : ℝ)) +
      4 * (e.divisors.card : ℝ) := by
  have hD : z.1 * z.2 ≠ 0 := mul_ne_zero hz1 hz2
  have hD_pos : 1 ≤ (z.1 * z.2).natAbs := Int.natAbs_pos.mpr hD
  set M : ℕ := 2 * (z.1 * z.2).natAbs
  have hM_pos : 1 ≤ M := by omega
  generalize hb_eq : eBad M e = b
  generalize hg_eq : eGood M e = g
  have hb_pos : 1 ≤ b := hb_eq ▸ eBad_pos M e
  have hg_pos : 1 ≤ g := hg_eq ▸ eGood_pos M e
  have hbg_eq : b * g = e := by rw [← hb_eq, ← hg_eq]; exact eBad_mul_eGood he
  have hcop_bg : Nat.Coprime b g := by rw [← hb_eq, ← hg_eq]; exact coprime_eBad_eGood M e
  have hcop_gM : Nat.Coprime g M := by rw [← hg_eq]; exact coprime_eGood M e
  have hb_sub : b.primeFactors ⊆ M.primeFactors := by
    rw [← hb_eq]; exact primeFactors_eBad_subset hM_pos
  have hb_prod_M : (∏ p ∈ M.primeFactors, p ^ (b.factorization p)) = b := by
    rw [← Finset.prod_subset hb_sub]
    · exact nat_prod_primeFactors_pow (by omega)
    · intro p _ hp_nb
      have hfk0 : b.factorization p = 0 := by
        by_contra hne
        exact hp_nb (Finsupp.mem_support_iff.mpr hne)
      simp [hfk0]
  let wPrime (p a : ℕ) : ℝ :=
    if hp : p.Prime then listInvDetSum (badPrimeList z p hp hz1 hz2 a) else 1
  have hbad_cover : ∀ (S : Finset ℕ), S ⊆ M.primeFactors →
      ∃ Ls : List SkewSublat,
        (∀ L ∈ Ls, ∀ q : ℕ, q.Prime → q ∉ S → Nat.Coprime L.det q) ∧
        Ls.length ≤ (if 2 ∈ S then 2 else 1) *
          (∏ p ∈ S, p ^ (b.factorization p)).divisors.card ∧
        listInvDetSum Ls = (∏ p ∈ S, wPrime p (b.factorization p)) ∧
        (∀ x : ℤ × ℤ, Int.gcd x.1 x.2 = 1 →
          (((∏ p ∈ S, p ^ (b.factorization p)) : ℕ) : ℤ) ∣ sQuad z x →
          ∃ L ∈ Ls, x ∈ L.carrier) := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty =>
      refine ⟨[SkewSublat.univ], ?_, ?_, ?_, ?_⟩
      · intro L hL _ _ _; rw [List.mem_singleton.mp hL]; exact Nat.coprime_one_left _
      · simp
      · simp [listInvDetSum, SkewSublat.univ]
      · intro x _ _; exact ⟨SkewSublat.univ, List.mem_singleton_self _, trivial⟩
    | cons p₀ s hp₀ ih =>
      have hp₀_mem : p₀ ∈ M.primeFactors := hS (Finset.mem_cons_self p₀ s)
      have hs_sub : s ⊆ M.primeFactors := fun p hp => hS (Finset.mem_cons_of_mem hp)
      have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
      obtain ⟨Ls_s, hcop_s, hlen_s, hw_s, hcov_s⟩ := ih hs_sub
      let L₀ := badPrimeList z p₀ hp₀_pr hz1 hz2 (b.factorization p₀)
      obtain ⟨hdet₀, hlen₀, hcov₀⟩ :=
        badPrimeList_spec hz_cop hz1 hz2 hp₀_pr (b.factorization p₀)
      have hcop_pair : ∀ A ∈ L₀, ∀ B ∈ Ls_s, Nat.Coprime A.det B.det := by
        intro A hA B hB
        obtain ⟨j, hj⟩ := hdet₀ A hA
        rw [hj]
        exact ((hcop_s B hB p₀ hp₀_pr hp₀).pow_right j).symm
      obtain ⟨hlen_c, hw_c, hdet_c, hcov_c⟩ := combineCoprimeLists_spec hcop_pair
      refine ⟨combineCoprimeLists L₀ Ls_s, ?_, ?_, ?_, ?_⟩
      · intro C hC q hq_pr hq_nmem
        obtain ⟨A, hA, B, hB, hcd⟩ := hdet_c C hC
        obtain ⟨j, hj⟩ := hdet₀ A hA
        have hq_ne : p₀ ≠ q := fun heq => hq_nmem (heq ▸ Finset.mem_cons_self p₀ s)
        have hq_ns : q ∉ s := fun hqs => hq_nmem (Finset.mem_cons_of_mem hqs)
        rw [hcd, hj]
        have hc1 : Nat.Coprime (p₀ ^ j) q :=
          (hp₀_pr.coprime_iff_not_dvd.mpr fun hdv =>
            hq_ne ((Nat.prime_dvd_prime_iff_eq hp₀_pr hq_pr).mp hdv)).pow_left j
        exact hc1.mul_left (hcop_s B hB q hq_pr hq_ns)
      · rw [hlen_c, Finset.prod_cons]
        have hcop_prod : Nat.Coprime (p₀ ^ (b.factorization p₀))
            (∏ p ∈ s, p ^ (b.factorization p)) :=
          Nat.Coprime.prod_right fun p hp => by
            have hp_pr := Nat.prime_of_mem_primeFactors (hs_sub hp)
            exact (hp₀_pr.coprime_iff_not_dvd.mpr fun hdv =>
              hp₀ (((Nat.prime_dvd_prime_iff_eq hp₀_pr hp_pr).mp hdv) ▸ hp)).pow _ _
        rw [card_divisors_mul_of_coprime hcop_prod]
        have h2_factor : (if p₀ = 2 ∧ b.factorization p₀ ≠ 0 then 2 else 1) *
            (if 2 ∈ s then 2 else 1) ≤ (if 2 ∈ Finset.cons p₀ s hp₀ then 2 else 1) := by
          by_cases hp2 : p₀ = 2
          · subst hp2; simp [hp₀]; split_ifs <;> omega
          · by_cases h2s : 2 ∈ s <;> simp [hp2, Ne.symm hp2, h2s]
        calc L₀.length * Ls_s.length
            ≤ ((if p₀ = 2 ∧ b.factorization p₀ ≠ 0 then 2 else 1) *
                (p₀ ^ (b.factorization p₀)).divisors.card) *
              ((if 2 ∈ s then 2 else 1) *
                (∏ p ∈ s, p ^ (b.factorization p)).divisors.card) :=
              Nat.mul_le_mul hlen₀ hlen_s
          _ = ((if p₀ = 2 ∧ b.factorization p₀ ≠ 0 then 2 else 1) *
                (if 2 ∈ s then 2 else 1)) *
              ((p₀ ^ (b.factorization p₀)).divisors.card *
                (∏ p ∈ s, p ^ (b.factorization p)).divisors.card) := by ring
          _ ≤ (if 2 ∈ Finset.cons p₀ s hp₀ then 2 else 1) *
              ((p₀ ^ (b.factorization p₀)).divisors.card *
                (∏ p ∈ s, p ^ (b.factorization p)).divisors.card) :=
              Nat.mul_le_mul_right _ h2_factor
      · rw [hw_c, hw_s, Finset.prod_cons]
        dsimp [wPrime]; rw [dite_eq_left_of_eq_true (eq_true hp₀_pr)]
      · intro x hgcd hdvd
        rw [Finset.prod_cons, Nat.cast_mul] at hdvd
        exact hcov_c x (hcov₀ x hgcd ((dvd_mul_right _ _).trans hdvd))
          (hcov_s x hgcd ((dvd_mul_left _ _).trans hdvd))
  obtain ⟨L_bad, hcop_bad, hlen_bad, hw_bad, hcov_bad⟩ :=
    hbad_cover M.primeFactors (Finset.Subset.refl _)
  rw [hb_prod_M] at hlen_bad hcov_bad
  have hbad_nn : 0 ≤ ((b.divisors.card : ℝ) * Real.sqrt (Nat.gcd b (z.1 * z.2).natAbs : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hbad_le : listInvDetSum L_bad ≤
      2 * (((b.divisors.card : ℝ) * Real.sqrt (Nat.gcd b (z.1 * z.2).natAbs : ℝ)) / (b : ℝ)) := by
    rw [hw_bad]
    have h := prod_badPrimeList_weight_le hz_cop hz1 hz2 b M.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [hb_prod_M] at h
    have h2le : (if 2 ∈ M.primeFactors then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
    refine h.trans ?_
    calc ((if 2 ∈ M.primeFactors then (2 : ℝ) else 1) *
            ((b.divisors.card : ℝ) * Real.sqrt (Nat.gcd b (z.1 * z.2).natAbs : ℝ))) / (b : ℝ)
        ≤ (2 * ((b.divisors.card : ℝ) * Real.sqrt (Nat.gcd b (z.1 * z.2).natAbs : ℝ))) / (b : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2le hbad_nn)
            (Nat.cast_nonneg b)
      _ = 2 * (((b.divisors.card : ℝ) * Real.sqrt (Nat.gcd b (z.1 * z.2).natAbs : ℝ)) / (b : ℝ)) := by
          ring
  have hcop_gz2 : Nat.Coprime g z.2.natAbs := by
    have : z.2.natAbs ∣ M := by
      dsimp [M]; rw [Int.natAbs_mul]; exact ⟨2 * z.1.natAbs, by ring⟩
    exact hcop_gM.coprime_dvd_right this
  let L_good : List SkewSublat :=
    (zmodSqrts (z.1 * z.2) g).toList.map fun t => SkewSublat.good z g hg_pos hcop_gz2 t
  have hcop_bad_good : ∀ A ∈ L_bad, ∀ B ∈ L_good, Nat.Coprime A.det B.det := by
    intro A hA B hB
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hB
    dsimp [SkewSublat.good]
    refine Nat.coprime_of_dvd fun q hq_pr hqA hqg => ?_
    have hq_not_M : q ∉ M.primeFactors := by
      intro hqM
      have hq_dvd_M : q ∣ M := Nat.dvd_of_mem_primeFactors hqM
      have : q ∣ Nat.gcd g M := Nat.dvd_gcd hqg hq_dvd_M
      rw [hcop_gM.gcd_eq_one] at this
      exact hq_pr.not_dvd_one this
    have hc := hcop_bad A hA q hq_pr hq_not_M
    have : q ∣ Nat.gcd A.det q := Nat.dvd_gcd hqA (dvd_refl q)
    rw [hc.gcd_eq_one] at this
    exact hq_pr.not_dvd_one this
  obtain ⟨hlen_all, hw_all, _, hcov_all⟩ := combineCoprimeLists_spec hcop_bad_good
  have hlen_good_le : L_good.length ≤ g.divisors.card := by
    dsimp [L_good]; rw [List.length_map, Finset.length_toList]
    exact card_zmodSqrts_le_divisors_card hg_pos hcop_gM
  have hw_good_le : listInvDetSum L_good ≤
      ((∑ d ∈ g.divisors, chiZ (z.1 * z.2) d : ℤ) : ℝ) / (g : ℝ) := by
    have hdet_g : ∀ B ∈ L_good, B.det = g := by
      intro B hB; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hB; rfl
    rw [listInvDetSum_eq_of_det_eq hdet_g]
    dsimp [L_good]; rw [List.length_map, Finset.length_toList]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast card_zmodSqrts_le_sum_chiZ hD hg_pos hcop_gM
  have hlen_all_le : (combineCoprimeLists L_bad L_good).length ≤ 2 * e.divisors.card := by
    rw [hlen_all, ← hbg_eq, card_divisors_mul_of_coprime hcop_bg]
    have h2le : (if 2 ∈ M.primeFactors then 2 else 1) ≤ 2 := by split_ifs <;> omega
    calc L_bad.length * L_good.length
        ≤ (2 * b.divisors.card) * g.divisors.card :=
          Nat.mul_le_mul (hlen_bad.trans (Nat.mul_le_mul_right _ h2le)) hlen_good_le
      _ = 2 * (b.divisors.card * g.divisors.card) := by ring
  have hshear := card_shear_filter_of_sublat_cover (α := α) hW₁ hW₂
    (combineCoprimeLists L_bad L_good)
    (fun x => Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x)
    (by
      intro x _ ⟨hgcd, hdvd⟩
      rw [← hbg_eq, Nat.cast_mul] at hdvd
      have hdvd_b : (b : ℤ) ∣ sQuad z x := (dvd_mul_right _ _).trans hdvd
      have hdvd_g : (g : ℤ) ∣ sQuad z x := (dvd_mul_left _ _).trans hdvd
      obtain ⟨t, ht, hxt⟩ := mem_goodSublat_list hg_pos hcop_gM hgcd hdvd_g
      have hg_ex : ∃ B ∈ L_good, x ∈ B.carrier :=
        ⟨SkewSublat.good z g hg_pos hcop_gz2 t,
         List.mem_map.mpr ⟨t, Finset.mem_toList.mpr ht, rfl⟩, hxt⟩
      exact ⟨hgcd, hcov_all x (hcov_bad x hgcd hdvd_b) hg_ex⟩)
  calc (((intShearRect2 α W₁ W₂).filter fun x =>
          Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x).card : ℝ)
      ≤ (12 * W₁ * W₂) * listInvDetSum (combineCoprimeLists L_bad L_good) +
          2 * ((combineCoprimeLists L_bad L_good).length : ℝ) := hshear
    _ ≤ (12 * W₁ * W₂) *
          ((2 * (((b.divisors.card : ℝ) * Real.sqrt (Nat.gcd b (z.1 * z.2).natAbs : ℝ)) / (b : ℝ))) *
            (((∑ d ∈ g.divisors, chiZ (z.1 * z.2) d : ℤ) : ℝ) / (g : ℝ))) +
          4 * (e.divisors.card : ℝ) := by
        rw [hw_all]
        have hprod_le := mul_le_mul hbad_le hw_good_le (listInvDetSum_nonneg _)
          (mul_nonneg (by norm_num) (div_nonneg hbad_nn (Nat.cast_nonneg b)))
        have hlen_r : ((combineCoprimeLists L_bad L_good).length : ℝ) ≤
            2 * (e.divisors.card : ℝ) := by exact_mod_cast hlen_all_le
        have hW_nn : 0 ≤ 12 * W₁ * W₂ := by positivity
        linarith [mul_le_mul_of_nonneg_left hprod_le hW_nn]
    _ = (24 * W₁ * W₂) *
          (((b.divisors.card : ℝ) * Real.sqrt (Nat.gcd b (z.1 * z.2).natAbs : ℝ)) / (b : ℝ)) *
          (((∑ d ∈ g.divisors, chiZ (z.1 * z.2) d : ℤ) : ℝ) / (g : ℝ)) +
        4 * (e.divisors.card : ℝ) := by ring

/-! ### Section 4: Proof of `card_small_z_openTriples_le` -/

lemma sum_arith_geom_sqrt_two_le (N : ℕ) :
    (∑ r ∈ Finset.range N, ((r : ℝ) + 2) / (Real.sqrt 2) ^ r) ≤ 16 := by
  have h75_le : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  let g (r : ℕ) : ℝ := ((7 / 2 : ℝ) * (r : ℝ) + 63 / 4) / (7 / 5 : ℝ) ^ r
  have htele : ∀ n : ℕ,
      (∑ r ∈ Finset.range n, ((r : ℝ) + 2) / (7 / 5 : ℝ) ^ r) = g 0 - g n := by
    intro n; induction n with
    | zero => simp [g]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [g]
      rw [pow_succ]
      have hpow_ne : ((7 / 5 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [hpow_ne]
      push_cast; ring
  calc (∑ r ∈ Finset.range N, ((r : ℝ) + 2) / (Real.sqrt 2) ^ r)
      ≤ ∑ r ∈ Finset.range N, ((r : ℝ) + 2) / (7 / 5 : ℝ) ^ r := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hpow : ((7 / 5 : ℝ) ^ r) ≤ (Real.sqrt 2) ^ r :=
          pow_le_pow_left₀ (by norm_num) h75_le r
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = g 0 - g N := htele N
    _ ≤ 16 := by
        have hgN : 0 ≤ g N := by dsimp [g]; positivity
        have hg0 : g 0 = 63 / 4 := by dsimp [g]; norm_num
        rw [hg0]; linarith

lemma divisors_card_le_two_mul_filter_sqrt {S : ℕ} (hS : 1 ≤ S) :
    (S.divisors.card : ℝ) ≤
      2 * (((Finset.Icc 1 (Nat.sqrt S)).filter (fun e => e ∣ S)).card : ℝ) := by
  let D_low := (Finset.Icc 1 (Nat.sqrt S)).filter (fun e => e ∣ S)
  have hsub : S.divisors ⊆ D_low ∪ D_low.image (fun e => S / e) := by
    intro d hd
    obtain ⟨hd_dvd, hS0⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hS
    by_cases hle : d ≤ Nat.sqrt S
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hle⟩, hd_dvd⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨S / d, ?_, Nat.div_div_self hd_dvd hS0⟩
      have hq_dvd : S / d ∣ S := Nat.div_dvd_of_dvd hd_dvd
      have hq_pos : 1 ≤ S / d := Nat.div_pos (Nat.le_of_dvd hS hd_dvd) hd_pos
      have hq_le : S / d ≤ Nat.sqrt S := by
        by_contra hgt
        have h1 : Nat.sqrt S + 1 ≤ d := by omega
        have h2 : Nat.sqrt S + 1 ≤ S / d := by omega
        have hmul : (Nat.sqrt S + 1) * (Nat.sqrt S + 1) ≤ d * (S / d) := Nat.mul_le_mul h1 h2
        rw [Nat.mul_div_cancel' hd_dvd] at hmul
        exact Nat.not_lt.mpr hmul (Nat.lt_succ_sqrt S)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, hq_dvd⟩
  have hnat : S.divisors.card ≤ 2 * D_low.card := by
    calc S.divisors.card
        ≤ (D_low ∪ D_low.image (fun e => S / e)).card := Finset.card_le_card hsub
      _ ≤ D_low.card + (D_low.image (fun e => S / e)).card := Finset.card_union_le _ _
      _ ≤ D_low.card + D_low.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * D_low.card := by ring
  exact_mod_cast hnat

lemma card_maxNorm2_eq_le {N : ℕ} (hN : 1 ≤ N) :
    (((intBox2 N).filter (fun p => MaxNorm2 p = N)).card : ℝ) ≤ 12 * (N : ℝ) := by
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let B : Finset ℤ := {-(N : ℤ), (N : ℤ)}
  have hsub : (intBox2 N).filter (fun p => MaxNorm2 p = N) ⊆ (B ×ˢ I) ∪ (I ×ˢ B) := by
    intro ⟨a, b⟩ hp
    obtain ⟨hbox, hmax⟩ := Finset.mem_filter.mp hp
    obtain ⟨haI, hbI⟩ := Finset.mem_product.mp hbox
    unfold MaxNorm2 at hmax; dsimp at hmax
    have hor : a.natAbs = N ∨ b.natAbs = N := by omega
    rcases hor with haN | hbN
    · apply Finset.mem_union_left
      refine Finset.mem_product.mpr ⟨?_, hbI⟩
      dsimp [B]; simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · apply Finset.mem_union_right
      refine Finset.mem_product.mpr ⟨haI, ?_⟩
      dsimp [B]; simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  have hB_card : B.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hI_card : I.card ≤ 3 * N := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  have hnat : ((intBox2 N).filter (fun p => MaxNorm2 p = N)).card ≤ 12 * N := by
    calc ((intBox2 N).filter (fun p => MaxNorm2 p = N)).card
        ≤ ((B ×ˢ I) ∪ (I ×ˢ B)).card := Finset.card_le_card hsub
      _ ≤ (B ×ˢ I).card + (I ×ˢ B).card := Finset.card_union_le _ _
      _ = B.card * I.card + I.card * B.card := by rw [Finset.card_product, Finset.card_product]
      _ ≤ 2 * (3 * N) + (3 * N) * 2 :=
          Nat.add_le_add (Nat.mul_le_mul hB_card hI_card) (Nat.mul_le_mul hI_card hB_card)
      _ = 12 * N := by ring
  exact_mod_cast hnat

lemma sum_inv_maxNorm2_sq_box_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ x ∈ (intBox2 M).filter (fun x => 1 ≤ MaxNorm2 x),
      (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) ≤
      12 * (1 + Real.log (M : ℝ)) := by
  let S := (intBox2 M).filter (fun x => 1 ≤ MaxNorm2 x)
  have hmaps : ∀ x ∈ S, MaxNorm2 x ∈ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨hbox, h1⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨h1, mem_intBox2_iff.mp hbox⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc (∑ X ∈ Finset.Icc 1 M,
          ∑ x ∈ S.filter (fun x => MaxNorm2 x = X), (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2))
      ≤ ∑ X ∈ Finset.Icc 1 M, 12 * ((1 : ℝ) / (X : ℝ)) := by
        refine Finset.sum_le_sum fun X hX => ?_
        obtain ⟨hX1, hXM⟩ := Finset.mem_Icc.mp hX
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
        have hfib_sub : S.filter (fun x => MaxNorm2 x = X) ⊆
            (intBox2 X).filter (fun x => MaxNorm2 x = X) := by
          intro x hx
          obtain ⟨hxS, hxX⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr (by omega), hxX⟩
        have hfib_eq :
            (∑ x ∈ S.filter (fun x => MaxNorm2 x = X), (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) =
              ((S.filter (fun x => MaxNorm2 x = X)).card : ℝ) * ((1 : ℝ) / (X : ℝ) ^ 2) := by
          trans (∑ _x ∈ S.filter (fun x => MaxNorm2 x = X), (1 : ℝ) / (X : ℝ) ^ 2)
          · refine Finset.sum_congr rfl fun x hx => ?_
            rw [(Finset.mem_filter.mp hx).2]
          · simp
        rw [hfib_eq]
        have hcard_le : ((S.filter (fun x => MaxNorm2 x = X)).card : ℝ) ≤ 12 * (X : ℝ) := by
          have h1 : ((S.filter (fun x => MaxNorm2 x = X)).card : ℝ) ≤
              (((intBox2 X).filter (fun x => MaxNorm2 x = X)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hfib_sub
          exact h1.trans (card_maxNorm2_eq_le hX1)
        calc ((S.filter (fun x => MaxNorm2 x = X)).card : ℝ) * ((1 : ℝ) / (X : ℝ) ^ 2)
            ≤ (12 * (X : ℝ)) * ((1 : ℝ) / (X : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = 12 * ((1 : ℝ) / (X : ℝ)) := by field_simp [hX_pos.ne']
    _ = 12 * (∑ X ∈ Finset.Icc 1 M, (1 : ℝ) / (X : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 12 * (1 + Real.log (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_Icc_le_one_add_log hM) (by norm_num)

lemma sum_badDivSum_box_le (Z_hi : ℕ) :
    (∑ z ∈ (intBox2 Z_hi).filter (fun z => Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0),
      (∑ d ∈ (z.1 * z.2).natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ))) ≤
      36 * divisorsPow10Const * (Z_hi : ℝ) ^ 2 := by
  let g (n : ℕ) : ℝ := ∑ d ∈ n.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ)
  have hg_nn : ∀ n, 0 ≤ g n := fun _ => Finset.sum_nonneg fun _ _ => by positivity
  -- 1D bound: `∑_{n = 1}^{Z_hi} g n ≤ 3 * √divisorsPow10Const * Z_hi`
  have h1D : (∑ n ∈ Finset.Icc 1 Z_hi, g n) ≤
      3 * Real.sqrt divisorsPow10Const * (Z_hi : ℝ) := by
    have hswap : (∑ n ∈ Finset.Icc 1 Z_hi, g n) =
        ∑ n ∈ Finset.Icc 1 Z_hi,
          ∑ d ∈ Finset.Icc 1 Z_hi, (if d ∣ n then ((d.divisors.card : ℝ) ^ 3) / (d : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn1, hnZ⟩ := Finset.mem_Icc.mp hn
      have hdiv_eq : n.divisors = (Finset.Icc 1 Z_hi).filter (fun d => d ∣ n) := by
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hdv, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdv hn1,
          (Nat.le_of_dvd hn1 hdv).trans hnZ⟩, hdv⟩, fun ⟨_, hdv⟩ => ⟨hdv, by omega⟩⟩
      dsimp [g]; rw [hdiv_eq, Finset.sum_filter]
    rw [hswap, Finset.sum_comm]
    calc (∑ d ∈ Finset.Icc 1 Z_hi,
            ∑ n ∈ Finset.Icc 1 Z_hi,
              (if d ∣ n then ((d.divisors.card : ℝ) ^ 3) / (d : ℝ) else 0))
        ≤ ∑ d ∈ Finset.Icc 1 Z_hi,
            ((Z_hi : ℝ) * (((d.divisors.card : ℝ) ^ 3) / (d : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hcard_le : (((Finset.Icc 1 Z_hi).filter (fun n => d ∣ n)).card : ℝ) ≤
              (Z_hi : ℝ) / (d : ℝ) := by
            have hnat : ((Finset.Icc 1 Z_hi).filter (fun n => d ∣ n)).card ≤ Z_hi / d := by
              rw [show Z_hi / d = (Finset.Icc 1 (Z_hi / d)).card by simp]
              refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
              · intro n hn
                obtain ⟨hnI, hdn⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
                obtain ⟨hn1, hnZ⟩ := Finset.mem_Icc.mp hnI
                rcases hdn with ⟨q, rfl⟩
                dsimp
                rw [Nat.mul_div_right q hd1]
                rcases eq_zero_or_pos q with rfl | hq1
                · simp at hn1
                · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
                    ⟨hq1, (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact hnZ)⟩)
              · intro n₁ hn₁ n₂ hn₂ heq
                dsimp at heq
                have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
                have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
                rw [← Nat.mul_div_cancel' h1, heq, Nat.mul_div_cancel' h2]
            rw [le_div_iff₀ hd_pos]
            have h1 : (((Finset.Icc 1 Z_hi).filter (fun n => d ∣ n)).card : ℝ) * (d : ℝ) ≤
                ((Z_hi / d : ℕ) : ℝ) * (d : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) hd_pos.le
            exact h1.trans (by exact_mod_cast Nat.div_mul_le_self Z_hi d)
          calc (((Finset.Icc 1 Z_hi).filter (fun n => d ∣ n)).card : ℝ) *
                  (((d.divisors.card : ℝ) ^ 3) / (d : ℝ))
              ≤ ((Z_hi : ℝ) / (d : ℝ)) * (((d.divisors.card : ℝ) ^ 3) / (d : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = (Z_hi : ℝ) * (((d.divisors.card : ℝ) ^ 3) / (d : ℝ) ^ 2) := by ring
      _ = (Z_hi : ℝ) *
            (∑ d ∈ Finset.Icc 1 Z_hi, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (Z_hi : ℝ) * (3 * Real.sqrt divisorsPow10Const) :=
          mul_le_mul_of_nonneg_left (sum_divisors_cubed_div_sq_le Z_hi) (by positivity)
      _ = 3 * Real.sqrt divisorsPow10Const * (Z_hi : ℝ) := by ring
  -- 1D integer sum over `I_nz = (Icc (-Z_hi) Z_hi).erase 0`
  let I_nz : Finset ℤ := (Finset.Icc (-(Z_hi : ℤ)) (Z_hi : ℤ)).filter (fun u => u ≠ 0)
  have h1D_int : (∑ u ∈ I_nz, g u.natAbs) ≤
      6 * Real.sqrt divisorsPow10Const * (Z_hi : ℝ) := by
    have hsplit : I_nz =
        (Finset.Icc (1 : ℤ) (Z_hi : ℤ)) ∪ (Finset.Icc (-(Z_hi : ℤ)) (-1 : ℤ)) := by
      ext u; simp only [I_nz, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (Z_hi : ℤ))
        (Finset.Icc (-(Z_hi : ℤ)) (-1 : ℤ)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpos_sum : (∑ u ∈ Finset.Icc (1 : ℤ) (Z_hi : ℤ), g u.natAbs) =
        ∑ n ∈ Finset.Icc 1 Z_hi, g n := by
      refine Finset.sum_bij (fun u _ => u.natAbs) ?_ ?_ ?_ ?_
      · intro u hu; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hu
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_Icc.mp hu₁).1
        have h2 := (Finset.mem_Icc.mp hu₂).1
        omega
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        exact ⟨(n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.natAbs_natCast n⟩
      · intro _ _; rfl
    have hneg_sum : (∑ u ∈ Finset.Icc (-(Z_hi : ℤ)) (-1 : ℤ), g u.natAbs) =
        ∑ n ∈ Finset.Icc 1 Z_hi, g n := by
      refine Finset.sum_bij (fun u _ => u.natAbs) ?_ ?_ ?_ ?_
      · intro u hu; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hu
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_Icc.mp hu₁).2
        have h2 := (Finset.mem_Icc.mp hu₂).2
        omega
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        exact ⟨-(n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro _ _; rfl
    rw [hpos_sum, hneg_sum]
    linarith
  -- Multiplicativity of `g` on coprime `z.1.natAbs, z.2.natAbs`
  have hg_mult : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → g (a * b) = g a * g b := by
    intro a b ha0 hb0 hcop
    dsimp [g]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro ⟨d₁, d₂⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact Nat.mem_divisors.mpr
        ⟨mul_dvd_mul (Nat.mem_divisors.mp h1).1 (Nat.mem_divisors.mp h2).1, mul_ne_zero ha0 hb0⟩
    · intro ⟨d₁, d₂⟩ hp ⟨e₁, e₂⟩ hq heq
      dsimp at heq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      obtain ⟨g1, g2⟩ := Finset.mem_product.mp hq
      have he1 : d₁ = e₁ := by
        apply Nat.dvd_antisymm
        · exact (hcop.coprime_dvd_left (Nat.mem_divisors.mp h1).1).coprime_dvd_right
            (Nat.mem_divisors.mp g2).1 |>.dvd_of_dvd_mul_right ⟨d₂, heq.symm⟩
        · exact (hcop.coprime_dvd_left (Nat.mem_divisors.mp g1).1).coprime_dvd_right
            (Nat.mem_divisors.mp h2).1 |>.dvd_of_dvd_mul_right ⟨e₂, heq⟩
      subst he1
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors h1) heq)
    · intro d hd
      have hdv : d ∣ a * b := (Nat.mem_divisors.mp hd).1
      let d₁ := Nat.gcd d a
      let d₂ := Nat.gcd d b
      have hcop_12 : Nat.Coprime d₁ d₂ :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
      have hmul_dvd : d₁ * d₂ ∣ d :=
        hcop_12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      have hd_dvd_mul : d ∣ d₁ * d₂ := by
        have h3 : d ∣ Nat.gcd (d * b) (a * b) := Nat.dvd_gcd (dvd_mul_right d b) hdv
        rw [Nat.gcd_mul_right] at h3
        have h5 : d ∣ Nat.gcd (d₁ * d) (d₁ * b) := Nat.dvd_gcd (dvd_mul_left d d₁) h3
        rwa [Nat.gcd_mul_left] at h5
      exact ⟨(d₁, d₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩,
        Nat.dvd_antisymm hmul_dvd hd_dvd_mul⟩
    · intro ⟨d₁, d₂⟩ _
      have hcop_12 : Nat.Coprime d₁ d₂ :=
        (hcop.coprime_dvd_left (Nat.mem_divisors.mp (Finset.mem_product.mp ‹_›).1).1).coprime_dvd_right
          (Nat.mem_divisors.mp (Finset.mem_product.mp ‹_›).2).1
      rw [card_divisors_mul_of_coprime hcop_12]
      push_cast; ring
  have hsub_prod : (intBox2 Z_hi).filter (fun z => Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0) ⊆
      I_nz ×ˢ I_nz := by
    intro ⟨z₁, z₂⟩ hz
    obtain ⟨hbox, _, hz1, hz2⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hbox
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, hz1⟩, Finset.mem_filter.mpr ⟨h2, hz2⟩⟩
  calc (∑ z ∈ (intBox2 Z_hi).filter (fun z => Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0),
          g (z.1 * z.2).natAbs)
      = ∑ z ∈ (intBox2 Z_hi).filter (fun z => Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0),
          (g z.1.natAbs * g z.2.natAbs) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        obtain ⟨_, hcop, hz1, hz2⟩ := Finset.mem_filter.mp hz
        rw [Int.natAbs_mul]
        exact hg_mult (Int.natAbs_ne_zero.mpr hz1) (Int.natAbs_ne_zero.mpr hz2) hcop
    _ ≤ ∑ z ∈ I_nz ×ˢ I_nz, (g z.1.natAbs * g z.2.natAbs) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun z _ _ =>
          mul_nonneg (hg_nn _) (hg_nn _)
    _ = (∑ u ∈ I_nz, g u.natAbs) * (∑ v ∈ I_nz, g v.natAbs) := by
        symm; rw [Finset.sum_mul_sum, ← Finset.sum_product']
    _ ≤ (6 * Real.sqrt divisorsPow10Const * (Z_hi : ℝ)) *
          (6 * Real.sqrt divisorsPow10Const * (Z_hi : ℝ)) :=
        mul_le_mul h1D_int h1D_int (Finset.sum_nonneg fun _ _ => hg_nn _) (by positivity)
    _ = 36 * (Real.sqrt divisorsPow10Const ^ 2) * (Z_hi : ℝ) ^ 2 := by ring
    _ = 36 * divisorsPow10Const * (Z_hi : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (le_trans (by norm_num) divisorsPow10Const_ge_one)]

lemma mem_shear_union_of_sQuad_le {z x : ℤ × ℤ} {X₀ r : ℕ}
    (hz2 : z.2 ≠ 0) (hz_le : z.1.natAbs ≤ z.2.natAbs)
    (hX₀ : 1 ≤ X₀) (hx_max : MaxNorm2 x ≤ 2 * X₀)
    (hS_le : ((sQuad z x).natAbs : ℝ) ≤
      (8 * (X₀ : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) / (2 : ℝ) ^ r) :
    let α : ℝ := if 0 ≤ (z.1 : ℝ) / (z.2 : ℝ) then Real.sqrt ((z.1 : ℝ) / (z.2 : ℝ)) else 0
    let W₁ : ℝ := (3 * (X₀ : ℝ)) / (Real.sqrt 2) ^ r
    let W₂ : ℝ := 2 * (X₀ : ℝ)
    x ∈ intShearRect2 α W₁ W₂ ∪ intShearRect2 (-α) W₁ W₂ := by
  intro α W₁ W₂
  have habs_int : ∀ m : ℤ, (m.natAbs : ℝ) = |(m : ℝ)| := fun m => by
    rcases le_or_gt 0 m with hm | hm
    · rw [abs_of_nonneg (by exact_mod_cast hm)]
      simpa using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hm)
    · rw [abs_of_neg (by exact_mod_cast hm), ← Int.cast_neg]
      simpa using congrArg (Int.cast (R := ℝ)) (Int.ofNat_natAbs_of_nonpos hm.le)
  have hz2_max : MaxNorm2 z = z.2.natAbs := max_eq_right hz_le
  have hZ_pos : (0 : ℝ) < (MaxNorm2 z : ℝ) := by
    rw [hz2_max]; exact_mod_cast Int.natAbs_pos.mpr hz2
  have hz2_abs : |(z.2 : ℝ)| = (MaxNorm2 z : ℝ) := by
    rw [hz2_max, habs_int]
  have hx2_le : |(x.2 : ℝ)| ≤ W₂ := by
    dsimp [W₂]
    have h1 : x.2.natAbs ≤ MaxNorm2 x := le_max_right _ _
    have h2 : x.2.natAbs ≤ 2 * X₀ := h1.trans hx_max
    rw [← habs_int]
    exact_mod_cast h2
  have hs_real : |(z.2 : ℝ) * (x.1 : ℝ) ^ 2 - (z.1 : ℝ) * (x.2 : ℝ) ^ 2| ≤
      (8 * (X₀ : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) / (2 : ℝ) ^ r := by
    have hcast : ((sQuad z x).natAbs : ℝ) =
        |(z.2 : ℝ) * (x.1 : ℝ) ^ 2 - (z.1 : ℝ) * (x.2 : ℝ) ^ 2| := by
      rw [habs_int]; unfold sQuad; push_cast; rfl
    rwa [← hcast]
  have hdiv_z2 : |(x.1 : ℝ) ^ 2 - ((z.1 : ℝ) / (z.2 : ℝ)) * (x.2 : ℝ) ^ 2| ≤
      (8 * (X₀ : ℝ) ^ 2) / (2 : ℝ) ^ r := by
    have hz2_ne : (z.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz2
    have hfact : |(z.2 : ℝ) * (x.1 : ℝ) ^ 2 - (z.1 : ℝ) * (x.2 : ℝ) ^ 2| =
        (MaxNorm2 z : ℝ) * |(x.1 : ℝ) ^ 2 - ((z.1 : ℝ) / (z.2 : ℝ)) * (x.2 : ℝ) ^ 2| := by
      rw [← hz2_abs, ← abs_mul]
      congr 1; field_simp [hz2_ne]
    rw [hfact] at hs_real
    have hmul_le : (MaxNorm2 z : ℝ) *
        |(x.1 : ℝ) ^ 2 - ((z.1 : ℝ) / (z.2 : ℝ)) * (x.2 : ℝ) ^ 2| ≤
        (MaxNorm2 z : ℝ) * ((8 * (X₀ : ℝ) ^ 2) / (2 : ℝ) ^ r) := by
      calc (MaxNorm2 z : ℝ) * |(x.1 : ℝ) ^ 2 - ((z.1 : ℝ) / (z.2 : ℝ)) * (x.2 : ℝ) ^ 2|
          ≤ (8 * (X₀ : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) / (2 : ℝ) ^ r := hs_real
        _ = (MaxNorm2 z : ℝ) * ((8 * (X₀ : ℝ) ^ 2) / (2 : ℝ) ^ r) := by ring
    exact le_of_mul_le_mul_left hmul_le hZ_pos
  have hW1_pos : 0 < W₁ := by
    dsimp [W₁]
    have : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀
    positivity
  have hW1_sq : W₁ ^ 2 = (9 * (X₀ : ℝ) ^ 2) / (2 : ℝ) ^ r := by
    dsimp [W₁]
    rw [div_pow, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have h8_lt_9 : (8 * (X₀ : ℝ) ^ 2) / (2 : ℝ) ^ r < W₁ ^ 2 := by
    rw [hW1_sq]
    have hX_pos : (0 : ℝ) < (X₀ : ℝ) ^ 2 := by
      have : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀
      positivity
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  rw [Finset.mem_union, mem_intShearRect2_iff, mem_intShearRect2_iff]
  by_cases hsign : 0 ≤ (z.1 : ℝ) / (z.2 : ℝ)
  · have hα_sq : α ^ 2 = (z.1 : ℝ) / (z.2 : ℝ) := by
      dsimp [α]; rw [ite_eq_left_iff.mpr fun h => (h hsign).elim, Real.sq_sqrt hsign]
    have hprod_lt : |(x.1 : ℝ) - α * (x.2 : ℝ)| * |(x.1 : ℝ) - (-α) * (x.2 : ℝ)| < W₁ ^ 2 := by
      rw [← abs_mul]
      have hdiff : ((x.1 : ℝ) - α * (x.2 : ℝ)) * ((x.1 : ℝ) - (-α) * (x.2 : ℝ)) =
          (x.1 : ℝ) ^ 2 - ((z.1 : ℝ) / (z.2 : ℝ)) * (x.2 : ℝ) ^ 2 := by
        rw [← hα_sq]; ring
      rw [hdiff]
      exact lt_of_le_of_lt hdiv_z2 h8_lt_9
    by_contra hneither
    have hn1 : W₁ < |(x.1 : ℝ) - α * (x.2 : ℝ)| := by
      by_contra hle; exact hneither (Or.inl ⟨not_lt.mp hle, hx2_le⟩)
    have hn2 : W₁ < |(x.1 : ℝ) - (-α) * (x.2 : ℝ)| := by
      by_contra hle; exact hneither (Or.inr ⟨not_lt.mp hle, hx2_le⟩)
    have : W₁ ^ 2 < |(x.1 : ℝ) - α * (x.2 : ℝ)| * |(x.1 : ℝ) - (-α) * (x.2 : ℝ)| := by
      rw [sq]; exact mul_lt_mul'' hn1 hn2 hW1_pos.le hW1_pos.le
    linarith
  · left
    refine ⟨?_, hx2_le⟩
    have hα0 : α = 0 := by
      dsimp [α]; exact ite_eq_right_iff.mpr fun h => (hsign h).elim
    rw [hα0, zero_mul, sub_zero]
    have hx1_sq : |(x.1 : ℝ)| ^ 2 ≤
        |(x.1 : ℝ) ^ 2 - ((z.1 : ℝ) / (z.2 : ℝ)) * (x.2 : ℝ) ^ 2| := by
      rw [sq_abs]
      have hterm_nn : 0 ≤ -(((z.1 : ℝ) / (z.2 : ℝ)) * (x.2 : ℝ) ^ 2) := by
        have hneg : (z.1 : ℝ) / (z.2 : ℝ) < 0 := lt_of_not_ge hsign
        nlinarith [sq_nonneg (x.2 : ℝ)]
      have hval_nn : 0 ≤ (x.1 : ℝ) ^ 2 - ((z.1 : ℝ) / (z.2 : ℝ)) * (x.2 : ℝ) ^ 2 := by
        linarith [sq_nonneg (x.1 : ℝ)]
      rw [abs_of_nonneg hval_nn]
      linarith
    have hlt_sq : |(x.1 : ℝ)| ^ 2 < W₁ ^ 2 := lt_of_le_of_lt (hx1_sq.trans hdiv_z2) h8_lt_9
    nlinarith [abs_nonneg (x.1 : ℝ)]

private lemma pow_two_gt_of_floor_two_log {A : ℝ} (hA : 1 ≤ A) :
    A < (2 : ℝ) ^ (Nat.floor (2 * Real.log A) + 2) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    by_contra hge
    have h2 : (2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := not_lt.mp hge
    have hsq : (4 : ℝ) ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by nlinarith
    have hexp1 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [exp_one_lt_three]
  set K : ℕ := Nat.floor (2 * Real.log A) + 2
  have hlog_nn : 0 ≤ 2 * Real.log A := mul_nonneg (by norm_num) (Real.log_nonneg hA)
  have hK_gt : 2 * Real.log A < (K : ℝ) := by
    have hfl := Nat.lt_floor_add_one (2 * Real.log A)
    dsimp [K]; push_cast; linarith
  have hA_pos : 0 < A := by linarith
  calc A = Real.exp (Real.log A) := (Real.exp_log hA_pos).symm
    _ < Real.exp ((K : ℝ) * (1 / 2 : ℝ)) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = (Real.exp (1 / 2 : ℝ)) ^ K := Real.exp_nat_mul (1 / 2 : ℝ) K
    _ ≤ (2 : ℝ) ^ K := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half.le K

private lemma exists_dyadic_level {S M : ℝ} (hS1 : 1 ≤ S) (hSM : S ≤ M) :
    ∃ r ∈ Finset.range (Nat.floor (2 * Real.log M) + 2),
      M / (2 : ℝ) ^ (r + 1) < S ∧ S ≤ M / (2 : ℝ) ^ r := by
  set K : ℕ := Nat.floor (2 * Real.log M) + 2
  let F := (Finset.range K).filter (fun r => S ≤ M / (2 : ℝ) ^ r)
  have h0F : 0 ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by dsimp [K]; omega), by simpa using hSM⟩
  let r := F.max' ⟨0, h0F⟩
  have hrF : r ∈ F := Finset.max'_mem F ⟨0, h0F⟩
  obtain ⟨hr_range, hr_le⟩ := Finset.mem_filter.mp hrF
  have hrK : r < K := Finset.mem_range.mp hr_range
  refine ⟨r, hr_range, ?_, hr_le⟩
  by_cases hr1 : r + 1 < K
  · by_contra hge
    have hmem : r + 1 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hr1, not_lt.mp hge⟩
    have := Finset.le_max' F (r + 1) hmem
    omega
  · have heqK : r + 1 = K := by omega
    rw [heqK]
    have hMK : M < (2 : ℝ) ^ K := pow_two_gt_of_floor_two_log (hS1.trans hSM)
    have hdiv1 : M / (2 : ℝ) ^ K < 1 := (div_lt_one (by positivity)).mpr hMK
    linarith

lemma exists_dyadic_nat_shell {n M : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    ∃ k ∈ Finset.range (Nat.floor (2 * Real.log (M : ℝ)) + 2),
      2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  set K : ℕ := Nat.floor (2 * Real.log (M : ℝ)) + 2
  let F := (Finset.range K).filter (fun k => 2 ^ k ≤ n)
  have h0F : 0 ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by dsimp [K]; omega), by simpa using hn1⟩
  let k := F.max' ⟨0, h0F⟩
  have hkF : k ∈ F := Finset.max'_mem F ⟨0, h0F⟩
  obtain ⟨hk_range, hk_le⟩ := Finset.mem_filter.mp hkF
  have hkK : k < K := Finset.mem_range.mp hk_range
  refine ⟨k, hk_range, hk_le, ?_⟩
  by_cases hk1 : k + 1 < K
  · by_contra hge
    have hmem : k + 1 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hk1, not_lt.mp hge⟩
    have := Finset.le_max' F (k + 1) hmem
    omega
  · have heqK : k + 1 = K := by omega
    rw [heqK]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hn1.trans hnM)
    have hMK : (M : ℝ) < (2 : ℝ) ^ K := pow_two_gt_of_floor_two_log hM1
    have hn_lt : (n : ℝ) < ((2 ^ K : ℕ) : ℝ) := by
      have hnM_r : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
      simpa using lt_of_le_of_lt hnM_r hMK
    exact_mod_cast hn_lt

private lemma large_x_dyadic_shell_prim_unram_le {z : ℤ × ℤ} {X₀ B_nat : ℕ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    (hnsq : ¬ IsSquare (z.1 * z.2)) (hz_le : z.1.natAbs ≤ z.2.natAbs)
    (hX₀ : 1 ≤ X₀) (hB : 1 ≤ B_nat) (hXZ : X₀ * MaxNorm2 z ≤ B_nat) :
    let Z := MaxNorm2 z
    let K := Nat.floor (2 * Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ)) + 2
    (∑ x ∈ (intBox2 (2 * X₀)).filter (fun x => Int.gcd x.1 x.2 = 1),
      ((sQuad z x).natAbs.divisors.card : ℝ) *
        (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
          ((sQuad z x).natAbs : ℝ)) 1))) ≤
      46080 * (X₀ : ℝ) ^ 2 *
        (∑ d ∈ (z.1 * z.2).natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ)) *
        (5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))) *
        (1 + Real.log (4 * (B_nat : ℝ))) +
      1536 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * (1 + Real.log (4 * (B_nat : ℝ))) +
      32 * ((K : ℝ) * ((K : ℝ) + 2)) * (1 + Real.log (4 * (B_nat : ℝ))) := by
  intro Z K
  have hZ1 : 1 ≤ Z := by
    have h1 : 1 ≤ z.2.natAbs := Int.natAbs_pos.mpr hz2
    have h2 : z.2.natAbs ≤ Z := le_max_right _ _
    exact h1.trans h2
  set M_nat : ℕ := 8 * X₀ ^ 2 * Z
  set M : ℝ := (M_nat : ℝ)
  have hM_pos : 1 ≤ M := by
    have : 1 ≤ M_nat := by dsimp [M_nat]; nlinarith
    dsimp [M]; exact_mod_cast this
  let S_box := (intBox2 (2 * X₀)).filter (fun x => Int.gcd x.1 x.2 = 1)
  let F_val (x : ℤ × ℤ) : ℝ :=
    ((sQuad z x).natAbs.divisors.card : ℝ) *
      (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ)) 1))
  have hF_nn : ∀ x, 0 ≤ F_val x := fun x =>
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg zero_le_one (Real.log_nonneg (le_max_right _ _)))
  have hS_bounds : ∀ x ∈ S_box, 1 ≤ ((sQuad z x).natAbs : ℝ) ∧ ((sQuad z x).natAbs : ℝ) ≤ M := by
    intro x hx
    obtain ⟨hbox, hgcd⟩ := Finset.mem_filter.mp hx
    have hx_ne : x ≠ (0, 0) := by
      rintro rfl; simp at hgcd
    have hs_ne : sQuad z x ≠ 0 := sQuad_ne_zero_of_not_isSquare hx_ne hnsq
    have h1 : 1 ≤ (sQuad z x).natAbs := Int.natAbs_pos.mpr hs_ne
    have hx_max : MaxNorm2 x ≤ 2 * X₀ := mem_intBox2_iff.mp hbox
    have hx1 : x.1.natAbs ≤ 2 * X₀ := (le_max_left _ _).trans hx_max
    have hx2 : x.2.natAbs ≤ 2 * X₀ := (le_max_right _ _).trans hx_max
    have hz1_le : z.1.natAbs ≤ Z := le_max_left _ _
    have hz2_le : z.2.natAbs ≤ Z := le_max_right _ _
    have hup_nat : (sQuad z x).natAbs ≤ M_nat := by
      unfold sQuad
      calc (z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2).natAbs
          ≤ (z.2 * x.1 ^ 2).natAbs + (z.1 * x.2 ^ 2).natAbs := Int.natAbs_sub_le _ _
        _ = z.2.natAbs * x.1.natAbs ^ 2 + z.1.natAbs * x.2.natAbs ^ 2 := by
            simp [Int.natAbs_mul, Int.natAbs_pow]
        _ ≤ Z * (2 * X₀) ^ 2 + Z * (2 * X₀) ^ 2 :=
            Nat.add_le_add
              (Nat.mul_le_mul hz2_le (Nat.pow_le_pow_left hx1 2))
              (Nat.mul_le_mul hz1_le (Nat.pow_le_pow_left hx2 2))
        _ = M_nat := by dsimp [M_nat]; ring
    exact ⟨by exact_mod_cast h1, by dsimp [M]; exact_mod_cast hup_nat⟩
  let Level (r : ℕ) : Finset (ℤ × ℤ) :=
    S_box.filter fun x =>
      M / (2 : ℝ) ^ (r + 1) < ((sQuad z x).natAbs : ℝ) ∧
        ((sQuad z x).natAbs : ℝ) ≤ M / (2 : ℝ) ^ r
  have hcover_levels : S_box ⊆ (Finset.range K).biUnion Level := by
    intro x hx
    obtain ⟨h1, h2⟩ := hS_bounds x hx
    obtain ⟨r, hr, hlt, hle⟩ := exists_dyadic_level h1 h2
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hx, hlt, hle⟩⟩
  have hdisj_levels : Set.PairwiseDisjoint (↑(Finset.range K)) Level := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, hgt1, hle1⟩ := Finset.mem_filter.mp hx1
    obtain ⟨_, hgt2, hle2⟩ := Finset.mem_filter.mp hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (r₁ + 1) ≤ (2 : ℝ) ^ r₂ := by
        have : (2 : ℕ) ^ (r₁ + 1) ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by norm_num) hlt
        exact_mod_cast this
      have hM_nn : 0 ≤ M := by linarith
      have : M / (2 : ℝ) ^ r₂ ≤ M / (2 : ℝ) ^ (r₁ + 1) :=
        div_le_div_of_nonneg_left hM_nn (by positivity) hpow
      linarith
    · have hpow : (2 : ℝ) ^ (r₂ + 1) ≤ (2 : ℝ) ^ r₁ := by
        have : (2 : ℕ) ^ (r₂ + 1) ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by norm_num) hgt
        exact_mod_cast this
      have hM_nn : 0 ≤ M := by linarith
      have : M / (2 : ℝ) ^ r₁ ≤ M / (2 : ℝ) ^ (r₂ + 1) :=
        div_le_div_of_nonneg_left hM_nn (by positivity) hpow
      linarith
  have hsum_levels : (∑ x ∈ S_box, F_val x) ≤
      ∑ r ∈ Finset.range K, ∑ x ∈ Level r, F_val x := by
    calc (∑ x ∈ S_box, F_val x)
        ≤ ∑ x ∈ (Finset.range K).biUnion Level, F_val x :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover_levels fun x _ _ => hF_nn x
      _ = ∑ r ∈ Finset.range K, ∑ x ∈ Level r, F_val x :=
          Finset.sum_biUnion hdisj_levels
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  set BadDiv : ℝ :=
    ∑ d ∈ (z.1 * z.2).natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ)
  set LogZ : ℝ := 5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))
  set LogB : ℝ := 1 + Real.log (4 * (B_nat : ℝ))
  have hBadDiv_nn : 0 ≤ BadDiv := Finset.sum_nonneg fun _ _ => by positivity
  have hLogZ_nn : 0 ≤ LogZ := by
    have h1 : (1 : ℝ) ≤ 4 * ((z.1 * z.2).natAbs : ℝ) := by
      have : 1 ≤ (z.1 * z.2).natAbs := Int.natAbs_pos.mpr (mul_ne_zero hz1 hz2)
      have hc : (1 : ℝ) ≤ ((z.1 * z.2).natAbs : ℝ) := by exact_mod_cast this
      linarith
    dsimp [LogZ]; linarith [Real.log_nonneg h1]
  have hLogB_nn : 0 ≤ LogB := by
    have h1 : (1 : ℝ) ≤ 4 * (B_nat : ℝ) := by
      have hc : (1 : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hB
      linarith
    dsimp [LogB]; linarith [Real.log_nonneg h1]
  -- Bound on each level `r`
  have hlevel_bound : ∀ r ∈ Finset.range K,
      (∑ x ∈ Level r, F_val x) ≤
        ((2880 * (X₀ : ℝ) ^ 2 * BadDiv * LogZ * LogB) *
          (((r : ℝ) + 2) / (Real.sqrt 2) ^ r)) +
        ((96 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * LogB) *
          (((r : ℝ) + 2) / (Real.sqrt 2) ^ r)) +
        (32 * LogB * ((r : ℝ) + 2)) := by
    intro r _
    -- Step A: `1 + log(max(16 X₀² Z / S, 1)) ≤ 2 * (r + 2)` on `Level r`
    have hlog_r : ∀ x ∈ Level r,
        1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ)) 1) ≤
          2 * ((r : ℝ) + 2) := by
      intro x hx
      obtain ⟨hxS, hgt, _⟩ := Finset.mem_filter.mp hx
      have hS_pos : (0 : ℝ) < ((sQuad z x).natAbs : ℝ) := by linarith [(hS_bounds x hxS).1]
      have h16M : 16 * (X₀ : ℝ) ^ 2 * (Z : ℝ) = 2 * M := by
        dsimp [M, M_nat]; push_cast; ring
      have hratio_le : (16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ) ≤
          (2 : ℝ) ^ (r + 2) := by
        rw [h16M, div_le_iff₀ hS_pos]
        have hgt' : M < ((sQuad z x).natAbs : ℝ) * (2 : ℝ) ^ (r + 1) :=
          (div_lt_iff₀ (by positivity)).mp hgt
        have h2pow : (2 : ℝ) ^ (r + 2) = 2 * (2 : ℝ) ^ (r + 1) := by rw [pow_succ']
        rw [h2pow]; linarith
      have hmax_le : max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ)) 1 ≤
          (2 : ℝ) ^ (r + 2) := by
        refine max_le hratio_le ?_
        have : (2 : ℕ) ^ 0 ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      have hlog_le : Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ)) 1) ≤
          ((r : ℝ) + 2) := by
        calc Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ)) 1)
            ≤ Real.log ((2 : ℝ) ^ (r + 2)) :=
              Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
          _ = ((r + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (r + 2)
          _ ≤ ((r + 2 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le_one (by positivity)
          _ = (r : ℝ) + 2 := by push_cast; ring
      linarith
    -- Step B: Cutoff `R_r` for `Nat.sqrt S` on `Level r`
    let R_real : ℝ := (3 * (X₀ : ℝ) * Real.sqrt (Z : ℝ)) / (Real.sqrt 2) ^ r
    let R_r : ℕ := Nat.floor R_real + 1
    have hRr_pos : 1 ≤ R_r := by dsimp [R_r]; omega
    have hR_real_nn : 0 ≤ R_real := by dsimp [R_real]; positivity
    have hRr_le_real : (R_r : ℝ) ≤ R_real + 1 := by
      dsimp [R_r]; push_cast
      linarith [Nat.floor_le hR_real_nn]
    have hLogRr_le : 1 + Real.log (R_r : ℝ) ≤ LogB := by
      have hRr_le_4B : (R_r : ℝ) ≤ 4 * (B_nat : ℝ) := by
        have hsqrt2_ge1 : (1 : ℝ) ≤ (Real.sqrt 2) ^ r := by
          have : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          exact one_le_pow₀ this
        have hsqrtZ_le : Real.sqrt (Z : ℝ) ≤ (Z : ℝ) := by
          have hZ_r : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ1
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Z : ℝ)),
            Real.sqrt_nonneg (Z : ℝ)]
        have hRr1 : R_real ≤ 3 * (X₀ : ℝ) * (Z : ℝ) := by
          dsimp [R_real]
          calc (3 * (X₀ : ℝ) * Real.sqrt (Z : ℝ)) / (Real.sqrt 2) ^ r
              ≤ (3 * (X₀ : ℝ) * Real.sqrt (Z : ℝ)) / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt2_ge1
            _ ≤ 3 * (X₀ : ℝ) * (Z : ℝ) := by
                rw [div_one]
                exact mul_le_mul_of_nonneg_left hsqrtZ_le (by positivity)
        have hXZ_r : (X₀ : ℝ) * (Z : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hXZ
        have hB1 : (1 : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hB
        linarith
      dsimp [LogB]
      have hRr_pos_r : (0 : ℝ) < (R_r : ℝ) := by exact_mod_cast hRr_pos
      linarith [Real.log_le_log hRr_pos_r hRr_le_4B]
    have hsqrtS_le : ∀ x ∈ Level r, Nat.sqrt (sQuad z x).natAbs ≤ R_r := by
      intro x hx
      obtain ⟨_, _, hle⟩ := Finset.mem_filter.mp hx
      have hsq_le : ((Nat.sqrt (sQuad z x).natAbs : ℝ) ^ 2) ≤ R_real ^ 2 := by
        have h1 : ((Nat.sqrt (sQuad z x).natAbs : ℕ) : ℝ) ^ 2 ≤ ((sQuad z x).natAbs : ℝ) := by
          rw [sq]; exact_mod_cast Nat.sqrt_le (sQuad z x).natAbs
        have h2 : M / (2 : ℝ) ^ r ≤ R_real ^ 2 := by
          dsimp [R_real, M, M_nat]
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Z : ℝ)),
            ← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast
          have hXZ_pos : (0 : ℝ) ≤ (X₀ : ℝ) ^ 2 * (Z : ℝ) := by positivity
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact h1.trans (hle.trans h2)
      have hreal_le : (Nat.sqrt (sQuad z x).natAbs : ℝ) ≤ R_real := by
        nlinarith [hR_real_nn, show (0 : ℝ) ≤ (Nat.sqrt (sQuad z x).natAbs : ℝ) by positivity]
      have hlt_Rr : (Nat.sqrt (sQuad z x).natAbs : ℝ) < (R_r : ℝ) := by
        dsimp [R_r]; push_cast
        exact lt_of_le_of_lt hreal_le (Nat.lt_floor_add_one R_real)
      exact (Nat.cast_lt.mp hlt_Rr).le
    -- Step C: Cover `Level r` by `intShearRect2 (±α) W₁ W₂` and apply `sum_card_prim_sQuad_dvd_shear_le`
    let α : ℝ := if 0 ≤ (z.1 : ℝ) / (z.2 : ℝ) then Real.sqrt ((z.1 : ℝ) / (z.2 : ℝ)) else 0
    let W₁ : ℝ := (3 * (X₀ : ℝ)) / (Real.sqrt 2) ^ r
    let W₂ : ℝ := 2 * (X₀ : ℝ)
    have hW1_pos : 0 < W₁ := by
      dsimp [W₁]; have : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀
      positivity
    have hW2_pos : 0 < W₂ := by
      dsimp [W₂]; have : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀
      positivity
    have h60W : 60 * W₁ * W₂ = (360 * (X₀ : ℝ) ^ 2) / (Real.sqrt 2) ^ r := by
      dsimp [W₁, W₂]; ring
    have htau_sum : (∑ x ∈ Level r, ((sQuad z x).natAbs.divisors.card : ℝ)) ≤
        4 * (((360 * (X₀ : ℝ) ^ 2) / (Real.sqrt 2) ^ r) * BadDiv * LogZ * LogB +
          4 * (R_real + 1) * LogB) := by
      have hpt : ∀ x ∈ Level r, ((sQuad z x).natAbs.divisors.card : ℝ) ≤
          2 * (∑ e ∈ Finset.Icc 1 R_r, (if (e : ℤ) ∣ sQuad z x then (1 : ℝ) else 0)) := by
        intro x hx
        have hS1_nat : 1 ≤ (sQuad z x).natAbs := by
          exact_mod_cast (hS_bounds x (Finset.mem_filter.mp hx).1).1
        have hdiv2 := divisors_card_le_two_mul_filter_sqrt hS1_nat
        have hsub_e : (Finset.Icc 1 (Nat.sqrt (sQuad z x).natAbs)).filter
            (fun e => e ∣ (sQuad z x).natAbs) ⊆
            (Finset.Icc 1 R_r).filter (fun e => (e : ℤ) ∣ sQuad z x) := by
          intro e he
          obtain ⟨heI, hedv⟩ := Finset.mem_filter.mp he
          obtain ⟨he1, hesq⟩ := Finset.mem_Icc.mp heI
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨he1, hesq.trans (hsqrtS_le x hx)⟩,
             Int.ofNat_dvd_left.mpr hedv⟩
        have hcard_e : (((Finset.Icc 1 (Nat.sqrt (sQuad z x).natAbs)).filter
            (fun e => e ∣ (sQuad z x).natAbs)).card : ℝ) ≤
            ∑ e ∈ Finset.Icc 1 R_r, (if (e : ℤ) ∣ sQuad z x then (1 : ℝ) else 0) := by
          rw [Finset.sum_boole]
          exact_mod_cast Finset.card_le_card hsub_e
        linarith
      have hswap_e :
          (∑ x ∈ Level r, ∑ e ∈ Finset.Icc 1 R_r,
              (if (e : ℤ) ∣ sQuad z x then (1 : ℝ) else 0)) ≤
          (∑ e ∈ Finset.Icc 1 R_r,
              (((intShearRect2 α W₁ W₂).filter fun x =>
                  Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x).card : ℝ)) +
          (∑ e ∈ Finset.Icc 1 R_r,
              (((intShearRect2 (-α) W₁ W₂).filter fun x =>
                  Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x).card : ℝ)) := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Finset.sum_boole]
        have hsub_u : (Level r).filter (fun x => (e : ℤ) ∣ sQuad z x) ⊆
            ((intShearRect2 α W₁ W₂).filter fun x =>
                Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x) ∪
            ((intShearRect2 (-α) W₁ W₂).filter fun x =>
                Int.gcd x.1 x.2 = 1 ∧ (e : ℤ) ∣ sQuad z x) := by
          intro x hx
          obtain ⟨hxL, hedv⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxS, _, hle⟩ := Finset.mem_filter.mp hxL
          obtain ⟨hbox, hgcd⟩ := Finset.mem_filter.mp hxS
          have hmem_u := mem_shear_union_of_sQuad_le hz2 hz_le hX₀
            (mem_intBox2_iff.mp hbox) (by simpa [M, M_nat, Z] using hle)
          rcases Finset.mem_union.mp hmem_u with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hgcd, hedv⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hgcd, hedv⟩)
        exact_mod_cast (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
      have hpos_α := sum_card_prim_sQuad_dvd_shear_le hz_cop hz1 hz2 hnsq
        (α := α) hW1_pos hW2_pos hRr_pos
      have hneg_α := sum_card_prim_sQuad_dvd_shear_le hz_cop hz1 hz2 hnsq
        (α := -α) hW1_pos hW2_pos hRr_pos
      rw [h60W] at hpos_α hneg_α
      have hmono_R :
          ((360 * (X₀ : ℝ) ^ 2) / (Real.sqrt 2) ^ r) * BadDiv * LogZ *
              (1 + Real.log (R_r : ℝ)) +
            4 * (R_r : ℝ) * (1 + Real.log (R_r : ℝ)) ≤
          ((360 * (X₀ : ℝ) ^ 2) / (Real.sqrt 2) ^ r) * BadDiv * LogZ * LogB +
            4 * (R_real + 1) * LogB := by
        have hA_nn : 0 ≤ ((360 * (X₀ : ℝ) ^ 2) / (Real.sqrt 2) ^ r) * BadDiv * LogZ :=
          mul_nonneg (mul_nonneg (by positivity) hBadDiv_nn) hLogZ_nn
        have h1 := mul_le_mul_of_nonneg_left hLogRr_le hA_nn
        have hLogRr_nn : 0 ≤ 1 + Real.log (R_r : ℝ) := by
          have : (1 : ℝ) ≤ (R_r : ℝ) := by exact_mod_cast hRr_pos
          linarith [Real.log_nonneg this]
        have h2 : 4 * (R_r : ℝ) * (1 + Real.log (R_r : ℝ)) ≤ 4 * (R_real + 1) * LogB := by
          calc 4 * (R_r : ℝ) * (1 + Real.log (R_r : ℝ))
              ≤ 4 * (R_real + 1) * (1 + Real.log (R_r : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) hLogRr_nn
            _ ≤ 4 * (R_real + 1) * LogB :=
                mul_le_mul_of_nonneg_left hLogRr_le (by linarith)
        linarith
      calc (∑ x ∈ Level r, ((sQuad z x).natAbs.divisors.card : ℝ))
          ≤ ∑ x ∈ Level r,
              (2 * (∑ e ∈ Finset.Icc 1 R_r, (if (e : ℤ) ∣ sQuad z x then (1 : ℝ) else 0))) :=
            Finset.sum_le_sum hpt
        _ = 2 * (∑ x ∈ Level r, ∑ e ∈ Finset.Icc 1 R_r,
              (if (e : ℤ) ∣ sQuad z x then (1 : ℝ) else 0)) := by rw [← Finset.mul_sum]
        _ ≤ 4 * (((360 * (X₀ : ℝ) ^ 2) / (Real.sqrt 2) ^ r) * BadDiv * LogZ * LogB +
              4 * (R_real + 1) * LogB) := by
            linarith [hswap_e, hpos_α.trans hmono_R, hneg_α.trans hmono_R]
    calc (∑ x ∈ Level r, F_val x)
        ≤ ∑ x ∈ Level r, (((sQuad z x).natAbs.divisors.card : ℝ) * (2 * ((r : ℝ) + 2))) := by
          refine Finset.sum_le_sum fun x hx => ?_
          dsimp [F_val]
          exact mul_le_mul_of_nonneg_left (hlog_r x hx) (Nat.cast_nonneg _)
      _ = (2 * ((r : ℝ) + 2)) * (∑ x ∈ Level r, ((sQuad z x).natAbs.divisors.card : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (2 * ((r : ℝ) + 2)) *
            (4 * (((360 * (X₀ : ℝ) ^ 2) / (Real.sqrt 2) ^ r) * BadDiv * LogZ * LogB +
              4 * (R_real + 1) * LogB)) :=
          mul_le_mul_of_nonneg_left htau_sum (by positivity)
      _ = ((2880 * (X₀ : ℝ) ^ 2 * BadDiv * LogZ * LogB) *
            (((r : ℝ) + 2) / (Real.sqrt 2) ^ r)) +
          ((96 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * LogB) *
            (((r : ℝ) + 2) / (Real.sqrt 2) ^ r)) +
          (32 * LogB * ((r : ℝ) + 2)) := by
          dsimp [R_real]; ring
  -- Sum over `r ∈ Finset.range K`
  have hsum_r_lin : (∑ r ∈ Finset.range K, ((r : ℝ) + 2)) ≤ (K : ℝ) * ((K : ℝ) + 2) := by
    calc (∑ r ∈ Finset.range K, ((r : ℝ) + 2))
        ≤ ∑ _r ∈ Finset.range K, ((K : ℝ) + 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hr).le
          linarith
      _ = (K : ℝ) * ((K : ℝ) + 2) := by simp; ring
  have hsum_ag := sum_arith_geom_sqrt_two_le K
  calc (∑ x ∈ S_box, F_val x)
      ≤ ∑ r ∈ Finset.range K, ∑ x ∈ Level r, F_val x := hsum_levels
    _ ≤ ∑ r ∈ Finset.range K,
          (((2880 * (X₀ : ℝ) ^ 2 * BadDiv * LogZ * LogB) *
              (((r : ℝ) + 2) / (Real.sqrt 2) ^ r)) +
            ((96 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * LogB) *
              (((r : ℝ) + 2) / (Real.sqrt 2) ^ r)) +
            (32 * LogB * ((r : ℝ) + 2))) :=
        Finset.sum_le_sum hlevel_bound
    _ = (2880 * (X₀ : ℝ) ^ 2 * BadDiv * LogZ * LogB) *
          (∑ r ∈ Finset.range K, ((r : ℝ) + 2) / (Real.sqrt 2) ^ r) +
        (96 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * LogB) *
          (∑ r ∈ Finset.range K, ((r : ℝ) + 2) / (Real.sqrt 2) ^ r) +
        (32 * LogB) * (∑ r ∈ Finset.range K, ((r : ℝ) + 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    _ ≤ (2880 * (X₀ : ℝ) ^ 2 * BadDiv * LogZ * LogB) * 16 +
        (96 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * LogB) * 16 +
        (32 * LogB) * ((K : ℝ) * ((K : ℝ) + 2)) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left hsum_ag
            (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hBadDiv_nn) hLogZ_nn) hLogB_nn)
        · exact mul_le_mul_of_nonneg_left hsum_ag
            (mul_nonneg (by positivity) hLogB_nn)
        · exact mul_le_mul_of_nonneg_left hsum_r_lin (by positivity)
    _ = 46080 * (X₀ : ℝ) ^ 2 * BadDiv * LogZ * LogB +
        1536 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * LogB +
        32 * ((K : ℝ) * ((K : ℝ) + 2)) * LogB := by ring

lemma large_x_dyadic_shell_prim_le {z : ℤ × ℤ} {X₀ B_nat : ℕ}
    (hz_cop : Int.gcd z.1 z.2 = 1) (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0)
    (hnsq : ¬ IsSquare (z.1 * z.2))
    (hX₀ : 1 ≤ X₀) (hB : 1 ≤ B_nat) (hXZ : X₀ * MaxNorm2 z ≤ B_nat) :
    let Z := MaxNorm2 z
    let K := Nat.floor (2 * Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ)) + 2
    (∑ x ∈ (intBox2 (2 * X₀)).filter (fun x => Int.gcd x.1 x.2 = 1),
      ((sQuad z x).natAbs.divisors.card : ℝ) *
        (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
          ((sQuad z x).natAbs : ℝ)) 1))) ≤
      46080 * (X₀ : ℝ) ^ 2 *
        (∑ d ∈ (z.1 * z.2).natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ)) *
        (5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))) *
        (1 + Real.log (4 * (B_nat : ℝ))) +
      1536 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * (1 + Real.log (4 * (B_nat : ℝ))) +
      32 * ((K : ℝ) * ((K : ℝ) + 2)) * (1 + Real.log (4 * (B_nat : ℝ))) := by
  rcases le_total z.1.natAbs z.2.natAbs with hz_le | hz_ge
  · exact large_x_dyadic_shell_prim_unram_le hz_cop hz1 hz2 hnsq hz_le hX₀ hB hXZ
  · intro Z K
    let z_sw : ℤ × ℤ := (z.2, z.1)
    have hZ_sw : MaxNorm2 z_sw = Z := by
      dsimp [z_sw, Z]; unfold MaxNorm2; exact max_comm _ _
    have hcop_sw : Int.gcd z_sw.1 z_sw.2 = 1 := by
      dsimp [z_sw]; rw [Int.gcd_comm]; exact hz_cop
    have hnsq_sw : ¬ IsSquare (z_sw.1 * z_sw.2) := by
      dsimp [z_sw]; rw [mul_comm]; exact hnsq
    have hprod_sw : (z_sw.1 * z_sw.2).natAbs = (z.1 * z.2).natAbs := by
      dsimp [z_sw]; rw [mul_comm]
    have hbij :
        (∑ x ∈ (intBox2 (2 * X₀)).filter (fun x => Int.gcd x.1 x.2 = 1),
          ((sQuad z x).natAbs.divisors.card : ℝ) *
            (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
              ((sQuad z x).natAbs : ℝ)) 1))) =
        (∑ y ∈ (intBox2 (2 * X₀)).filter (fun y => Int.gcd y.1 y.2 = 1),
          ((sQuad z_sw y).natAbs.divisors.card : ℝ) *
            (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
              ((sQuad z_sw y).natAbs : ℝ)) 1))) := by
      refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hbox, hgcd⟩ := Finset.mem_filter.mp hx
        have hbox' : (x.2, x.1) ∈ intBox2 (2 * X₀) := by
          rw [mem_intBox2_iff] at hbox ⊢
          unfold MaxNorm2 at hbox ⊢; dsimp; rwa [max_comm]
        exact Finset.mem_filter.mpr ⟨hbox', by dsimp; rw [Int.gcd_comm]; exact hgcd⟩
      · intro x₁ _ x₂ _ heq
        exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
      · intro y hy
        obtain ⟨hbox, hgcd⟩ := Finset.mem_filter.mp hy
        have hbox' : (y.2, y.1) ∈ intBox2 (2 * X₀) := by
          rw [mem_intBox2_iff] at hbox ⊢
          unfold MaxNorm2 at hbox ⊢; dsimp; rwa [max_comm]
        exact ⟨(y.2, y.1), Finset.mem_filter.mpr
          ⟨hbox', by dsimp; rw [Int.gcd_comm]; exact hgcd⟩, by ext <;> rfl⟩
      · intro x _
        have hs_sw : (sQuad z_sw (x.2, x.1)).natAbs = (sQuad z x).natAbs := by
          have : sQuad z_sw (x.2, x.1) = -sQuad z x := by dsimp [z_sw]; unfold sQuad; ring
          rw [this, Int.natAbs_neg]
        rw [hs_sw]
    rw [hbij]
    have hsw := large_x_dyadic_shell_prim_unram_le (z := z_sw) (X₀ := X₀) (B_nat := B_nat)
      hcop_sw hz2 hz1 hnsq_sw hz_ge hX₀ hB (by rwa [hZ_sw])
    dsimp only at hsw
    rw [hZ_sw, hprod_sw] at hsw
    exact hsw

def badDivZ (z : ℤ × ℤ) : ℝ :=
  ∑ d ∈ (z.1 * z.2).natAbs.divisors, ((d.divisors.card : ℝ) ^ 3) / (d : ℝ)

lemma badDivZ_nonneg (z : ℤ × ℤ) : 0 ≤ badDivZ z :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma small_x_yFiberFolded_pointwise_le
    {B L LL : ℝ} {B_nat : ℕ} {z x : ℤ × ℤ}
    (hL_ge16 : 16 ≤ L) (hLL_le_2sqrtL : LL ≤ 2 * Real.sqrt L)
    (hlog4_le2 : Real.log 4 ≤ 2) (hLL_eq : Real.log L = LL)
    (hBnat_le : (B_nat : ℝ) ≤ B) (hBnat_pos : 1 ≤ B_nat)
    (hz_can : IsCanon2 z) (hx_can : IsCanon2 x) (hnsq : ¬ IsSquare (z.1 * z.2))
    (hZ_le : (MaxNorm2 z : ℝ) ≤ L ^ 4) (hX_le : (MaxNorm2 x : ℝ) ≤ L ^ 5) :
    ((yFiberFolded x z B_nat).card : ℝ) ≤
      (3200 * divisorsPow10Const * B * L ^ 2) *
        ((1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
  have hL_pos : 0 < L := by linarith
  have hsx : sQuad z x ≠ 0 := sQuad_ne_zero_of_not_isSquare hx_can.ne_zero hnsq
  have hS1 : 1 ≤ (sQuad z x).natAbs := Int.natAbs_pos.mpr hsx
  have hS_le_nat : (sQuad z x).natAbs ≤ 2 * (MaxNorm2 x) ^ 2 * MaxNorm2 z := by
    unfold sQuad
    have hx1 : x.1.natAbs ≤ MaxNorm2 x := le_max_left _ _
    have hx2 : x.2.natAbs ≤ MaxNorm2 x := le_max_right _ _
    have hz1 : z.1.natAbs ≤ MaxNorm2 z := le_max_left _ _
    have hz2 : z.2.natAbs ≤ MaxNorm2 z := le_max_right _ _
    calc (z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2).natAbs
        ≤ (z.2 * x.1 ^ 2).natAbs + (z.1 * x.2 ^ 2).natAbs := Int.natAbs_sub_le _ _
      _ = z.2.natAbs * x.1.natAbs ^ 2 + z.1.natAbs * x.2.natAbs ^ 2 := by
          simp [Int.natAbs_mul, Int.natAbs_pow]
      _ ≤ MaxNorm2 z * (MaxNorm2 x) ^ 2 + MaxNorm2 z * (MaxNorm2 x) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul hz2 (Nat.pow_le_pow_left hx1 2))
            (Nat.mul_le_mul hz1 (Nat.pow_le_pow_left hx2 2))
      _ = 2 * (MaxNorm2 x) ^ 2 * MaxNorm2 z := by ring
  have hS_le_L15 : ((sQuad z x).natAbs : ℝ) ≤ 2 * L ^ 15 := by
    have h1 : ((sQuad z x).natAbs : ℝ) ≤ 2 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) := by
      exact_mod_cast hS_le_nat
    have h2 : 2 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ≤ 2 * (L ^ 5) ^ 2 * L ^ 4 := by
      have hx2 : (MaxNorm2 x : ℝ) ^ 2 ≤ (L ^ 5) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hX_le 2
      exact mul_le_mul (by linarith) hZ_le (by positivity) (by positivity)
    have h3 : 2 * (L ^ 5) ^ 2 * L ^ 4 ≤ 2 * L ^ 15 := by
      have : L ^ 14 ≤ L ^ 15 := by
        rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ L ^ 14 by positivity]
      linarith [show 2 * (L ^ 5) ^ 2 * L ^ 4 = 2 * L ^ 14 by ring]
    exact h1.trans (h2.trans h3)
  have htau_le : (((sQuad z x).natAbs.divisors.card : ℝ)) ≤
      2 * divisorsPow10Const * L * Real.sqrt L := by
    have hp10 := divisors_card_pow10_le hS1
    have hC1 : 1 ≤ divisorsPow10Const := divisorsPow10Const_ge_one
    have hbase_pos : 0 ≤ 2 * divisorsPow10Const * L * Real.sqrt L := by positivity
    have hpow_le : (((sQuad z x).natAbs.divisors.card : ℝ) ^ 10) ≤
        (2 * divisorsPow10Const * L * Real.sqrt L) ^ 10 := by
      have hc_pow : 2 * divisorsPow10Const ≤ (2 * divisorsPow10Const) ^ 10 := by
        have hge1 : (1 : ℝ) ≤ 2 * divisorsPow10Const := by linarith
        simpa using pow_le_pow_right₀ hge1 (by norm_num : 1 ≤ 10)
      have hL_pow : (L * Real.sqrt L) ^ 10 = L ^ 15 := by
        rw [mul_pow, show (Real.sqrt L) ^ 10 = ((Real.sqrt L) ^ 2) ^ 5 by ring,
          Real.sq_sqrt hL_pos.le]
        ring
      calc (((sQuad z x).natAbs.divisors.card : ℝ) ^ 10)
          ≤ divisorsPow10Const * (2 * L ^ 15) :=
            hp10.trans (mul_le_mul_of_nonneg_left hS_le_L15 (by linarith))
        _ = (2 * divisorsPow10Const) * L ^ 15 := by ring
        _ ≤ ((2 * divisorsPow10Const) ^ 10) * (L * Real.sqrt L) ^ 10 := by
            rw [hL_pow]; exact mul_le_mul_of_nonneg_right hc_pow (by positivity)
        _ = (2 * divisorsPow10Const * L * Real.sqrt L) ^ 10 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) hbase_pos hpow_le
  have hlog_fac :
      1 + Real.log (max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) /
        ((sQuad z x).natAbs : ℝ)) 1) ≤ 40 * Real.sqrt L := by
    have hS_ge1 : (1 : ℝ) ≤ ((sQuad z x).natAbs : ℝ) := by exact_mod_cast hS1
    have hmax_le : max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) /
        ((sQuad z x).natAbs : ℝ)) 1 ≤ 4 * L ^ 14 := by
      refine max_le ?_ (by
        have : (1 : ℝ) ≤ L ^ 14 := one_le_pow₀ (by linarith)
        linarith)
      calc (4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) / ((sQuad z x).natAbs : ℝ)
          ≤ (4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hS_ge1
        _ ≤ 4 * (L ^ 5) ^ 2 * L ^ 4 := by
            rw [div_one]
            have hx2 : (MaxNorm2 x : ℝ) ^ 2 ≤ (L ^ 5) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hX_le 2
            exact mul_le_mul (by linarith) hZ_le (by positivity) (by positivity)
        _ = 4 * L ^ 14 := by ring
    have hLL_ge0 : 0 ≤ LL := by
      rw [← hLL_eq]; exact Real.log_nonneg (by linarith)
    have hLL_ge1 : 1 ≤ LL := by
      rw [← hLL_eq, Real.le_log_iff_exp_le hL_pos]
      linarith [exp_one_lt_three]
    have hlog14 : 1 + Real.log (4 * L ^ 14) ≤ 20 * LL := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hLL_eq]
      push_cast; linarith
    calc 1 + Real.log (max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ)) /
            ((sQuad z x).natAbs : ℝ)) 1)
        ≤ 1 + Real.log (4 * L ^ 14) :=
          add_le_add_right
            (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le) 1
      _ ≤ 20 * LL := hlog14
      _ ≤ 20 * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hLL_le_2sqrtL (by norm_num)
      _ = 40 * Real.sqrt L := by ring
  have hfib := card_y_fiber_folded_le hx_can hz_can hsx hBnat_pos
  have hB_pos : 0 < B := lt_of_lt_of_le (by exact_mod_cast hBnat_pos) hBnat_le
  calc ((yFiberFolded x z B_nat).card : ℝ)
      ≤ 40 * (2 * divisorsPow10Const * L * Real.sqrt L) *
          (B / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2)) *
          (40 * Real.sqrt L) := by
        have hB_div : (B_nat : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) ≤
            B / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hBnat_le (by positivity)
        have h1 : 40 * (((sQuad z x).natAbs.divisors.card : ℝ)) ≤
            40 * (2 * divisorsPow10Const * L * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left htau_le (by norm_num)
        have h2 := mul_le_mul h1 hB_div (by positivity)
          (by have := divisorsPow10Const_ge_one; positivity)
        exact hfib.trans (mul_le_mul h2 hlog_fac
          (add_nonneg zero_le_one (Real.log_nonneg (le_max_right _ _)))
          (by have := divisorsPow10Const_ge_one; positivity))
    _ = (3200 * divisorsPow10Const * B * (L * (Real.sqrt L ^ 2))) *
          ((1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
        ring
    _ = (3200 * divisorsPow10Const * B * L ^ 2) *
          ((1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
        rw [Real.sq_sqrt hL_pos.le]; ring

private lemma large_x_per_z_yFiberFolded_sum_le
    {B L LL : ℝ} {B_nat X_cut : ℕ} {z : ℤ × ℤ}
    (hB_pos : 0 < B) (hL_ge16 : 16 ≤ L) (hLL_ge2 : 2 ≤ LL)
    (hlog4_le2 : Real.log 4 ≤ 2) (hlog8_le3 : Real.log 8 ≤ 3)
    (hL_eq : Real.log B = L) (hLL_eq : Real.log L = LL)
    (hBnat_le : (B_nat : ℝ) ≤ B) (hBnat_pos : 1 ≤ B_nat)
    (hXcut_half : (L ^ 5) / 2 ≤ (X_cut : ℝ))
    (hz_can : IsCanon2 z) (hnsq : ¬ IsSquare (z.1 * z.2))
    (hZ_le : (MaxNorm2 z : ℝ) ≤ L ^ 4) :
    (∑ x ∈ (intBox2 B_nat).filter
        (fun x => IsCanon2 x ∧ X_cut < MaxNorm2 x ∧ MaxNorm2 x * MaxNorm2 z ≤ B_nat),
      ((yFiberFolded x z B_nat).card : ℝ)) ≤
      (265420800 * B * L ^ 2 * LL) * (badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) +
      (6881280 * B) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hz1_ne : z.1 ≠ 0 := fun h0 => hnsq ⟨0, by simp [h0]⟩
  have hz2_ne : z.2 ≠ 0 := fun h0 => hnsq ⟨0, by simp [h0]⟩
  let Z := MaxNorm2 z
  have hZ1 : 1 ≤ Z := hz_can.maxNorm2_pos
  have hZ_ne : (Z : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ1
    exact this.ne'
  let M_X : ℕ := Nat.floor (2 * Real.log (B_nat : ℝ)) + 2
  have hMX_le : (M_X : ℝ) ≤ 3 * L := by
    have hfl : (Nat.floor (2 * Real.log (B_nat : ℝ)) : ℝ) ≤ 2 * Real.log (B_nat : ℝ) :=
      Nat.floor_le (mul_nonneg (by norm_num)
        (Real.log_nonneg (by exact_mod_cast hBnat_pos)))
    have hlogB : Real.log (B_nat : ℝ) ≤ L :=
      hL_eq ▸ Real.log_le_log (by exact_mod_cast hBnat_pos) hBnat_le
    have hcast : (M_X : ℝ) = (Nat.floor (2 * Real.log (B_nat : ℝ)) : ℝ) + 2 := Nat.cast_add _ _
    rw [hcast]; linarith
  have hLog4B_le : 1 + Real.log (4 * (B_nat : ℝ)) ≤ 4 * L := by
    have hBnat_ne : (B_nat : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (B_nat : ℝ) := by exact_mod_cast hBnat_pos
      exact this.ne'
    rw [Real.log_mul (by norm_num) hBnat_ne]
    have hlogB : Real.log (B_nat : ℝ) ≤ L :=
      hL_eq ▸ Real.log_le_log (by exact_mod_cast hBnat_pos) hBnat_le
    linarith
  have hLogZ_le : 5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ)) ≤ 12 * LL := by
    have hprod_pos : 1 ≤ (z.1 * z.2).natAbs := Int.natAbs_pos.mpr (mul_ne_zero hz1_ne hz2_ne)
    have hprod_le : ((z.1 * z.2).natAbs : ℝ) ≤ L ^ 8 := by
      have hnat : (z.1 * z.2).natAbs ≤ Z ^ 2 := by
        rw [Int.natAbs_mul, sq]
        exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
      calc ((z.1 * z.2).natAbs : ℝ) ≤ (Z : ℝ) ^ 2 := by exact_mod_cast hnat
        _ ≤ (L ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hZ_le 2
        _ = L ^ 8 := by ring
    calc 5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))
        ≤ 5 + Real.log (4 * L ^ 8) :=
          add_le_add_right (Real.log_le_log
            (by exact_mod_cast Nat.mul_pos (by norm_num) hprod_pos)
            (mul_le_mul_of_nonneg_left hprod_le (by norm_num))) 5
      _ = 5 + Real.log 4 + 8 * LL := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hLL_eq]
          push_cast; ring
      _ ≤ 12 * LL := by linarith
  let XZ := (intBox2 B_nat).filter
    fun x => IsCanon2 x ∧ X_cut < MaxNorm2 x ∧ MaxNorm2 x * Z ≤ B_nat
  let M_filt := (Finset.range M_X).filter fun m => X_cut < 2 ^ (m + 1) ∧ 2 ^ m * Z ≤ B_nat
  let XShell (m : ℕ) := XZ.filter fun x => 2 ^ m ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 ^ (m + 1)
  have hcover_m : XZ ⊆ M_filt.biUnion XShell := by
    intro x hx
    obtain ⟨hx_box, _, hx_gt, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨m, hm_r, hm_lo, hm_hi⟩ :=
      exists_dyadic_nat_shell (Nat.zero_lt_of_lt hx_gt) (mem_intBox2_iff.mp hx_box)
    exact Finset.mem_biUnion.mpr
      ⟨m, Finset.mem_filter.mpr ⟨hm_r, hx_gt.trans hm_hi,
        (Nat.mul_le_mul_right Z hm_lo).trans hxz⟩,
       Finset.mem_filter.mpr ⟨hx, hm_lo, hm_hi⟩⟩
  have hdisj_m : Set.PairwiseDisjoint (↑M_filt) XShell := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp hx1
    obtain ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hshell_m_bound : ∀ m ∈ M_filt,
      (∑ x ∈ XShell m, ((yFiberFolded x z B_nat).card : ℝ)) ≤
        (88473600 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
        (2293760 * B / L ^ 2) * ((1 : ℝ) / (Z : ℝ) ^ 2) := by
    intro m hm
    obtain ⟨_, hm_gt, hm_XZ⟩ := Finset.mem_filter.mp hm
    let X₀ : ℕ := 2 ^ m
    have hX₀_pos : 1 ≤ X₀ := Nat.one_le_pow m 2 (by norm_num)
    have hX₀_ne : (X₀ : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀_pos
      exact this.ne'
    have hX₀_r_ge : (L ^ 5) / 4 ≤ (X₀ : ℝ) := by
      have h1 : (X_cut : ℝ) < 2 * (X₀ : ℝ) := by
        have : X_cut < 2 * X₀ := by simpa [X₀, pow_succ'] using hm_gt
        exact_mod_cast this
      linarith
    have hinv_X₀ : (1 : ℝ) / (X₀ : ℝ) ≤ 4 / L ^ 5 := by
      have hX₀_pos_r : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀_pos
      rw [div_le_div_iff₀ hX₀_pos_r (by positivity)]
      linarith
    let K_m := Nat.floor (2 * Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ)) + 2
    have hKm_le : (K_m : ℝ) ≤ 6 * L := by
      have h8_pos : 1 ≤ 8 * X₀ ^ 2 * Z :=
        Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos hX₀_pos)) hZ1
      have h8_le : ((8 * X₀ ^ 2 * Z : ℕ) : ℝ) ≤ 8 * B ^ 2 := by
        have hnat : 8 * X₀ ^ 2 * Z ≤ 8 * B_nat ^ 2 := by
          have hX₀_le_B : X₀ ≤ B_nat := (Nat.le_mul_of_pos_right _ hZ1).trans hm_XZ
          calc 8 * X₀ ^ 2 * Z = 8 * X₀ * (X₀ * Z) := by ring
            _ ≤ 8 * B_nat * B_nat :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 8 hX₀_le_B) hm_XZ
            _ = 8 * B_nat ^ 2 := by ring
        calc ((8 * X₀ ^ 2 * Z : ℕ) : ℝ) ≤ 8 * (B_nat : ℝ) ^ 2 := by exact_mod_cast hnat
          _ ≤ 8 * B ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hBnat_le 2) (by norm_num)
      have hlog_m : Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ) ≤ 3 + 2 * L := by
        calc Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ)
            ≤ Real.log (8 * B ^ 2) :=
              Real.log_le_log (by exact_mod_cast h8_pos) h8_le
          _ = Real.log 8 + 2 * L := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hL_eq]
              push_cast; rfl
          _ ≤ 3 + 2 * L := by linarith
      have hfl : (Nat.floor (2 * Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ)) : ℝ) ≤
          2 * Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ) :=
        Nat.floor_le (mul_nonneg (by norm_num)
          (Real.log_nonneg (by exact_mod_cast h8_pos)))
      have hKm_cast : (K_m : ℝ) =
          (Nat.floor (2 * Real.log ((8 * X₀ ^ 2 * Z : ℕ) : ℝ)) : ℝ) + 2 := Nat.cast_add _ _
      rw [hKm_cast]; linarith
    have hKm_prod : (K_m : ℝ) * ((K_m : ℝ) + 2) ≤ 64 * L ^ 2 := by
      calc (K_m : ℝ) * ((K_m : ℝ) + 2)
          ≤ (6 * L) * (6 * L + 2 * L) :=
            mul_le_mul hKm_le (by linarith) (by positivity) (by positivity)
        _ ≤ 64 * L ^ 2 := by linarith [sq_nonneg L]
    have hsub_prim : XShell m ⊆ (intBox2 (2 * X₀)).filter (fun x => Int.gcd x.1 x.2 = 1) := by
      intro x hx
      obtain ⟨hxL, _, hhi⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hx_can, _, _⟩ := Finset.mem_filter.mp hxL
      have hle2 : MaxNorm2 x ≤ 2 * X₀ := by
        have : 2 ^ (m + 1) = 2 * X₀ := by dsimp [X₀]; rw [pow_succ']
        omega
      exact Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hle2, hx_can.1⟩
    have hpt_m : ∀ x ∈ XShell m,
        ((yFiberFolded x z B_nat).card : ℝ) ≤
          (40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
            (((sQuad z x).natAbs.divisors.card : ℝ) *
              (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
                ((sQuad z x).natAbs : ℝ)) 1))) := by
      intro x hx
      obtain ⟨hxL, hlo, hhi⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hx_can, _, _⟩ := Finset.mem_filter.mp hxL
      have hsx : sQuad z x ≠ 0 := sQuad_ne_zero_of_not_isSquare hx_can.ne_zero hnsq
      have hfib := card_y_fiber_folded_le hx_can hz_can hsx hBnat_pos
      have hX_lo_r : (X₀ : ℝ) ≤ (MaxNorm2 x : ℝ) := by exact_mod_cast hlo
      have hX_hi_r : (MaxNorm2 x : ℝ) ≤ 2 * (X₀ : ℝ) := by
        have : MaxNorm2 x ≤ 2 * X₀ := by
          have : 2 ^ (m + 1) = 2 * X₀ := by dsimp [X₀]; rw [pow_succ']
          omega
        exact_mod_cast this
      have hdiv_le : (B_nat : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * (Z : ℝ) ^ 2) ≤
          B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2) := by
        calc (B_nat : ℝ) / ((MaxNorm2 x : ℝ) ^ 2 * (Z : ℝ) ^ 2)
            ≤ B / ((MaxNorm2 x : ℝ) ^ 2 * (Z : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hBnat_le (by positivity)
          _ ≤ B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2) := by
              refine div_le_div_of_nonneg_left hB_pos.le (by positivity) ?_
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) hX_lo_r 2) (by positivity)
      have hlog_le :
          1 + Real.log (max ((4 * (MaxNorm2 x : ℝ) ^ 2 * (Z : ℝ)) /
            ((sQuad z x).natAbs : ℝ)) 1) ≤
          1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
            ((sQuad z x).natAbs : ℝ)) 1) := by
        refine add_le_add_right (Real.log_le_log
          (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (max_le_max_right 1 ?_)) 1
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hx2 : (MaxNorm2 x : ℝ) ^ 2 ≤ 4 * (X₀ : ℝ) ^ 2 := by
          calc (MaxNorm2 x : ℝ) ^ 2 ≤ (2 * (X₀ : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hX_hi_r 2
            _ = 4 * (X₀ : ℝ) ^ 2 := by ring
        have hx2Z := mul_le_mul_of_nonneg_right hx2 (Nat.cast_nonneg Z)
        linarith
      calc ((yFiberFolded x z B_nat).card : ℝ)
          ≤ 40 * (((sQuad z x).natAbs.divisors.card : ℝ)) *
              (B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
              (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
                ((sQuad z x).natAbs : ℝ)) 1)) := by
            have h1 := mul_le_mul_of_nonneg_left hdiv_le
              (by positivity : (0 : ℝ) ≤ 40 * ((sQuad z x).natAbs.divisors.card : ℝ))
            exact hfib.trans (mul_le_mul h1 hlog_le
              (add_nonneg zero_le_one (Real.log_nonneg (le_max_right _ _))) (by positivity))
        _ = (40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
              (((sQuad z x).natAbs.divisors.card : ℝ) *
                (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
                  ((sQuad z x).natAbs : ℝ)) 1))) := by ring
    have hprim : (∑ x ∈ (intBox2 (2 * X₀)).filter (fun x => Int.gcd x.1 x.2 = 1),
          ((sQuad z x).natAbs.divisors.card : ℝ) *
            (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
              ((sQuad z x).natAbs : ℝ)) 1))) ≤
        46080 * (X₀ : ℝ) ^ 2 * badDivZ z *
          (5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))) *
          (1 + Real.log (4 * (B_nat : ℝ))) +
        1536 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * (1 + Real.log (4 * (B_nat : ℝ))) +
        32 * ((K_m : ℝ) * ((K_m : ℝ) + 2)) * (1 + Real.log (4 * (B_nat : ℝ))) := by
      simpa only [badDivZ] using
        large_x_dyadic_shell_prim_le hz_can.1 hz1_ne hz2_ne hnsq hX₀_pos hBnat_pos hm_XZ
    have hsum_prim :
        (∑ x ∈ XShell m,
          (((sQuad z x).natAbs.divisors.card : ℝ) *
            (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
              ((sQuad z x).natAbs : ℝ)) 1)))) ≤
        (2211840 * (X₀ : ℝ) ^ 2 * badDivZ z * L * LL) +
        (14336 * (X₀ : ℝ) * L ^ 3) := by
      have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub_prim fun x _ _ =>
        mul_nonneg (Nat.cast_nonneg ((sQuad z x).natAbs.divisors.card))
          (add_nonneg zero_le_one (Real.log_nonneg (le_max_right
            ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) / ((sQuad z x).natAbs : ℝ)) 1)))
      have hBad_nn : 0 ≤ badDivZ z := badDivZ_nonneg z
      have hsqrtZ_le : Real.sqrt (Z : ℝ) ≤ L ^ 2 := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ L ^ 2)]
        exact Real.sqrt_le_sqrt (by linarith [show (L ^ 2) ^ 2 = L ^ 4 by ring])
      have hX₀_ge1 : (1 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX₀_pos
      have hLog4B_nn : 0 ≤ 1 + Real.log (4 * (B_nat : ℝ)) := by
        have hc : (1 : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hBnat_pos
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (B_nat : ℝ) by linarith)]
      have hterm1 :
          46080 * (X₀ : ℝ) ^ 2 * badDivZ z *
            (5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))) *
            (1 + Real.log (4 * (B_nat : ℝ))) ≤
          2211840 * (X₀ : ℝ) ^ 2 * badDivZ z * L * LL := by
        have h1 : (5 + Real.log (4 * ((z.1 * z.2).natAbs : ℝ))) *
            (1 + Real.log (4 * (B_nat : ℝ))) ≤ (12 * LL) * (4 * L) :=
          mul_le_mul hLogZ_le hLog4B_le hLog4B_nn (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 46080 * (X₀ : ℝ) ^ 2) hBad_nn)
        linarith
      have hterm2 :
          1536 * (X₀ : ℝ) * Real.sqrt (Z : ℝ) * (1 + Real.log (4 * (B_nat : ℝ))) ≤
          6144 * (X₀ : ℝ) * L ^ 3 := by
        have h1 : Real.sqrt (Z : ℝ) * (1 + Real.log (4 * (B_nat : ℝ))) ≤ L ^ 2 * (4 * L) :=
          mul_le_mul hsqrtZ_le hLog4B_le hLog4B_nn (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1536 * (X₀ : ℝ))
        linarith
      have hterm3 :
          32 * ((K_m : ℝ) * ((K_m : ℝ) + 2)) * (1 + Real.log (4 * (B_nat : ℝ))) ≤
          8192 * (X₀ : ℝ) * L ^ 3 := by
        have h1 : ((K_m : ℝ) * ((K_m : ℝ) + 2)) * (1 + Real.log (4 * (B_nat : ℝ))) ≤
            (64 * L ^ 2) * (4 * L) :=
          mul_le_mul hKm_prod hLog4B_le hLog4B_nn (by positivity)
        calc 32 * ((K_m : ℝ) * ((K_m : ℝ) + 2)) * (1 + Real.log (4 * (B_nat : ℝ)))
            ≤ 32 * ((64 * L ^ 2) * (4 * L)) := by linarith
          _ = (8192 * L ^ 3) * 1 := by ring
          _ ≤ (8192 * L ^ 3) * (X₀ : ℝ) :=
              mul_le_mul_of_nonneg_left hX₀_ge1 (by positivity)
          _ = 8192 * (X₀ : ℝ) * L ^ 3 := by ring
      exact hsub_sum.trans (hprim.trans (by linarith))
    calc (∑ x ∈ XShell m, ((yFiberFolded x z B_nat).card : ℝ))
        ≤ (40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
            ((2211840 * (X₀ : ℝ) ^ 2 * badDivZ z * L * LL) +
              (14336 * (X₀ : ℝ) * L ^ 3)) := by
          calc (∑ x ∈ XShell m, ((yFiberFolded x z B_nat).card : ℝ))
              ≤ ∑ x ∈ XShell m,
                  ((40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
                    (((sQuad z x).natAbs.divisors.card : ℝ) *
                      (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
                        ((sQuad z x).natAbs : ℝ)) 1)))) :=
                Finset.sum_le_sum hpt_m
            _ = (40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
                  (∑ x ∈ XShell m,
                    (((sQuad z x).natAbs.divisors.card : ℝ) *
                      (1 + Real.log (max ((16 * (X₀ : ℝ) ^ 2 * (Z : ℝ)) /
                        ((sQuad z x).natAbs : ℝ)) 1)))) := by
                rw [← Finset.mul_sum]
            _ ≤ (40 * B / ((X₀ : ℝ) ^ 2 * (Z : ℝ) ^ 2)) *
                  ((2211840 * (X₀ : ℝ) ^ 2 * badDivZ z * L * LL) +
                    (14336 * (X₀ : ℝ) * L ^ 3)) :=
                mul_le_mul_of_nonneg_left hsum_prim (by positivity)
      _ = (88473600 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
          (573440 * B * L ^ 3 / (Z : ℝ) ^ 2) * ((1 : ℝ) / (X₀ : ℝ)) := by
          field_simp [hX₀_ne, hZ_ne]; ring
      _ ≤ (88473600 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
          (573440 * B * L ^ 3 / (Z : ℝ) ^ 2) * (4 / L ^ 5) :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left hinv_X₀ (by positivity)) _
      _ = (88473600 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
          (2293760 * B / L ^ 2) * ((1 : ℝ) / (Z : ℝ) ^ 2) := by
          field_simp [hL_pos.ne', hZ_ne]; ring
  have hcard_Mfilt : (M_filt.card : ℝ) ≤ 3 * L := by
    have h1 : (M_filt.card : ℝ) ≤ (M_X : ℝ) := by
      have : M_filt.card ≤ (Finset.range M_X).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simpa using (show (M_filt.card : ℝ) ≤ ((Finset.range M_X).card : ℝ) by exact_mod_cast this)
    exact h1.trans hMX_le
  calc (∑ x ∈ XZ, ((yFiberFolded x z B_nat).card : ℝ))
      ≤ ∑ x ∈ M_filt.biUnion XShell, ((yFiberFolded x z B_nat).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover_m fun _ _ _ => by positivity
    _ = ∑ m ∈ M_filt, ∑ x ∈ XShell m, ((yFiberFolded x z B_nat).card : ℝ) :=
        Finset.sum_biUnion hdisj_m
    _ ≤ ∑ _m ∈ M_filt,
          ((88473600 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
            (2293760 * B / L ^ 2) * ((1 : ℝ) / (Z : ℝ) ^ 2)) :=
        Finset.sum_le_sum hshell_m_bound
    _ = (M_filt.card : ℝ) *
          ((88473600 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
            (2293760 * B / L ^ 2) * ((1 : ℝ) / (Z : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * L) *
          ((88473600 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
            (2293760 * B / L ^ 2) * ((1 : ℝ) / (Z : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_right hcard_Mfilt ?_
        have := badDivZ_nonneg z
        positivity
    _ ≤ (265420800 * B * L ^ 2 * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
        (6881280 * B) * ((1 : ℝ) / (Z : ℝ) ^ 2) := by
        have hL_div : (3 * L) * (2293760 * B / L ^ 2) = (6881280 * B) / L := by
          field_simp [hL_pos.ne']; ring
        have hdiv_le1 : (6881280 * B) / L ≤ 6881280 * B :=
          div_le_self (by positivity) (by linarith)
        have hmul_z := mul_le_mul_of_nonneg_right hdiv_le1
          (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (Z : ℝ) ^ 2)
        calc (3 * L) *
              ((88473600 * B * L * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
                (2293760 * B / L ^ 2) * ((1 : ℝ) / (Z : ℝ) ^ 2))
            = (265420800 * B * L ^ 2 * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
                ((3 * L) * (2293760 * B / L ^ 2)) * ((1 : ℝ) / (Z : ℝ) ^ 2) := by ring
          _ = (265420800 * B * L ^ 2 * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
                ((6881280 * B) / L) * ((1 : ℝ) / (Z : ℝ) ^ 2) := by rw [hL_div]
          _ ≤ (265420800 * B * L ^ 2 * LL) * (badDivZ z / (Z : ℝ) ^ 2) +
                (6881280 * B) * ((1 : ℝ) / (Z : ℝ) ^ 2) := add_le_add le_rfl hmul_z

private lemma sum_badDivZ_div_maxNorm2_sq_le
    {L LL : ℝ} {Z_cut : ℕ}
    (hLL_ge2 : 2 ≤ LL) (hLL_eq : Real.log L = LL)
    (hZcut_pos : 1 ≤ Z_cut) (hZcut_le : (Z_cut : ℝ) ≤ L ^ 4) :
    (∑ z ∈ (intBox2 Z_cut).filter (fun z => IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2)),
      badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) ≤
      1440 * divisorsPow10Const * LL := by
  let Z_set := (intBox2 Z_cut).filter fun z => IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2)
  let N_Z : ℕ := Nat.floor (2 * Real.log (Z_cut : ℝ)) + 2
  have hNZ_le : (N_Z : ℝ) ≤ 10 * LL := by
    have hfl : (Nat.floor (2 * Real.log (Z_cut : ℝ)) : ℝ) ≤ 2 * Real.log (Z_cut : ℝ) :=
      Nat.floor_le (mul_nonneg (by norm_num)
        (Real.log_nonneg (by exact_mod_cast hZcut_pos)))
    have hlogZ : Real.log (Z_cut : ℝ) ≤ 4 * LL := by
      calc Real.log (Z_cut : ℝ) ≤ Real.log (L ^ 4) :=
            Real.log_le_log (by exact_mod_cast hZcut_pos) hZcut_le
        _ = 4 * LL := by rw [Real.log_pow, hLL_eq]; push_cast; rfl
    have hcast : (N_Z : ℝ) = (Nat.floor (2 * Real.log (Z_cut : ℝ)) : ℝ) + 2 := Nat.cast_add _ _
    rw [hcast]; linarith
  let ZShell (n : ℕ) := Z_set.filter fun z => 2 ^ n ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 ^ (n + 1)
  have hcover_n : Z_set ⊆ (Finset.range N_Z).biUnion ZShell := by
    intro z hz
    obtain ⟨hz_box, hz_can, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨n, hn_r, hn_lo, hn_hi⟩ :=
      exists_dyadic_nat_shell hz_can.maxNorm2_pos (mem_intBox2_iff.mp hz_box)
    exact Finset.mem_biUnion.mpr ⟨n, hn_r, Finset.mem_filter.mpr ⟨hz, hn_lo, hn_hi⟩⟩
  have hdisj_n : Set.PairwiseDisjoint (↑(Finset.range N_Z)) ZShell := by
    intro n₁ _ n₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp hz1
    obtain ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp hz2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (n₁ + 1) ≤ 2 ^ n₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (n₂ + 1) ≤ 2 ^ n₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hshell_n_bound : ∀ n ∈ Finset.range N_Z,
      (∑ z ∈ ZShell n, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) ≤
        144 * divisorsPow10Const := by
    intro n _
    have hsub_box : ZShell n ⊆
        (intBox2 (2 ^ (n + 1))).filter (fun z => Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0) := by
      intro z hz
      obtain ⟨hzS, _, hhi⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hz_can, hnsq⟩ := Finset.mem_filter.mp hzS
      exact Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hhi.le, hz_can.1,
        fun h0 => hnsq ⟨0, by simp [h0]⟩, fun h0 => hnsq ⟨0, by simp [h0]⟩⟩
    calc (∑ z ∈ ZShell n, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2))
        ≤ ∑ z ∈ ZShell n, badDivZ z / (((2 ^ n : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hlo : ((2 ^ n : ℕ) : ℝ) ≤ (MaxNorm2 z : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hz).2.1
          have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
            exact_mod_cast (Nat.one_le_pow n 2 (by norm_num))
          exact div_le_div_of_nonneg_left (badDivZ_nonneg z) (by positivity)
            (pow_le_pow_left₀ h2n_pos.le hlo 2)
      _ = (∑ z ∈ ZShell n, badDivZ z) / (((2 ^ n : ℕ) : ℝ) ^ 2) := by
          rw [Finset.sum_div]
      _ ≤ (36 * divisorsPow10Const * ((2 ^ (n + 1) : ℕ) : ℝ) ^ 2) /
            (((2 ^ n : ℕ) : ℝ) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h1 : (∑ z ∈ ZShell n, badDivZ z) ≤
              ∑ z ∈ (intBox2 (2 ^ (n + 1))).filter
                  (fun z => Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0),
                badDivZ z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun z _ _ => badDivZ_nonneg z
          exact h1.trans (by simpa only [badDivZ] using sum_badDivSum_box_le (2 ^ (n + 1)))
      _ = 144 * divisorsPow10Const := by
          have h2ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
          push_cast; rw [pow_succ]; field_simp [h2ne]; ring
  calc (∑ z ∈ Z_set, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2))
      ≤ ∑ z ∈ (Finset.range N_Z).biUnion ZShell, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover_n fun z _ _ =>
          div_nonneg (badDivZ_nonneg z) (by positivity)
    _ = ∑ n ∈ Finset.range N_Z, ∑ z ∈ ZShell n, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2) :=
        Finset.sum_biUnion hdisj_n
    _ ≤ ∑ _n ∈ Finset.range N_Z, (144 * divisorsPow10Const) :=
        Finset.sum_le_sum hshell_n_bound
    _ = (N_Z : ℝ) * (144 * divisorsPow10Const) := by simp
    _ ≤ (10 * LL) * (144 * divisorsPow10Const) := by
        refine mul_le_mul_of_nonneg_right hNZ_le ?_
        have := divisorsPow10Const_ge_one; positivity
    _ = 1440 * divisorsPow10Const * LL := by ring

private lemma card_small_z_openTriples_le_large_B :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, Real.exp 16 ≤ B →
      (((openTriplesFinset B).filter fun t =>
          (MaxNorm2 t.2.2 : ℝ) ≤ (Real.log B) ^ 4).card : ℝ) ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  let C_small : ℝ := 13824000 * divisorsPow10Const
  let C_main : ℝ := 382205952000 * divisorsPow10Const
  let C_bdy : ℝ := 412876800
  refine ⟨2 * (C_small + C_main + C_bdy) + 1, ?_, ?_⟩
  · have h1 : 1 ≤ divisorsPow10Const := divisorsPow10Const_ge_one
    dsimp [C_small, C_main, C_bdy]; positivity
  intro B hB_exp
  have hB_ge17 : 17 ≤ B := by
    linarith [Real.add_one_le_exp (16 : ℝ)]
  have hB_pos : 0 < B := by linarith
  let L : ℝ := Real.log B
  have hL_ge16 : 16 ≤ L := by
    dsimp [L]
    rw [← Real.log_exp 16]
    exact Real.log_le_log (Real.exp_pos 16) hB_exp
  have hL_pos : 0 < L := by linarith
  let LL : ℝ := Real.log L
  have hLL_ge2 : 2 ≤ LL := by
    dsimp [LL]
    rw [Real.le_log_iff_exp_le hL_pos]
    have hexp2 : Real.exp 2 < 9 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]; nlinarith [exp_one_lt_three, Real.exp_pos 1]
    linarith
  have hLL_pos : 0 < LL := by linarith
  have hLL_le_2sqrtL : LL ≤ 2 * Real.sqrt L := by
    have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hlog_sq : LL = 2 * Real.log (Real.sqrt L) := by
      dsimp [LL]
      conv_lhs => rw [← Real.sq_sqrt hL_pos.le, Real.log_pow]
      norm_num
    have hsub1 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hlog4_le2 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [h4, Real.log_pow]; push_cast; linarith
  have hlog8_le3 : Real.log 8 ≤ 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [h8, Real.log_pow]; push_cast; linarith
  let B_nat : ℕ := Nat.floor B
  have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hBnat_pos : 1 ≤ B_nat := Nat.le_floor (by norm_num; linarith)
  let Z_cut : ℕ := Nat.floor (L ^ 4)
  have hZcut_le : (Z_cut : ℝ) ≤ L ^ 4 := Nat.floor_le (by positivity)
  have hZcut_pos : 1 ≤ Z_cut :=
    Nat.le_floor (by simpa using (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L) (n := 4)))
  let X_cut : ℕ := Nat.floor (L ^ 5)
  have hXcut_le : (X_cut : ℝ) ≤ L ^ 5 := Nat.floor_le (by positivity)
  have hXcut_pos : 1 ≤ X_cut :=
    Nat.le_floor (by simpa using (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L) (n := 5)))
  have hXcut_half : (L ^ 5) / 2 ≤ (X_cut : ℝ) := by
    have hgt : L ^ 5 - 1 < (X_cut : ℝ) := by
      dsimp [X_cut]; linarith [Nat.lt_floor_add_one (L ^ 5)]
    have hL5_ge : (2 : ℝ) ≤ L ^ 5 := by
      have : (16 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL_ge16 5
      linarith
    linarith
  -- Step 1: Fold `x ↔ y`
  let T_smallZ := (openTriplesFinset B).filter fun t => (MaxNorm2 t.2.2 : ℝ) ≤ L ^ 4
  let T_fold := T_smallZ.filter fun t => MaxNorm2 t.1 ≤ MaxNorm2 t.2.1
  have hfold_card : (T_smallZ.card : ℝ) ≤ 2 * (T_fold.card : ℝ) := by
    let T_gt := T_smallZ.filter fun t => ¬ MaxNorm2 t.1 ≤ MaxNorm2 t.2.1
    have hsum_eq : T_smallZ.card = T_fold.card + T_gt.card :=
      (Finset.card_filter_add_card_filter_not
        (s := T_smallZ) (fun t => MaxNorm2 t.1 ≤ MaxNorm2 t.2.1)).symm
    have hgt_le : T_gt.card ≤ T_fold.card := by
      refine Finset.card_le_card_of_injOn (fun t => (t.2.1, t.1, t.2.2)) ?_ ?_
      · intro ⟨x, y, z⟩ ht
        obtain ⟨htS, hnot⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
        obtain ⟨hopB, hz_le⟩ := Finset.mem_filter.mp htS
        obtain ⟨⟨hx, hy, hz, hF1, hnsq⟩, hchart⟩ := mem_openTriplesFinset_iff.mp hopB
        have hF1' : F1Int y x ≠ 0 := by rw [F1Int_swap]; exact neg_ne_zero.mpr hF1
        have hop' : IsOpenTriple y x z := ⟨hy, hx, hz, hF1', hnsq⟩
        have hchart' : (chartHeightNat y x z : ℝ) ≤ B := by
          rwa [chartHeightNat_swap]
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨mem_openTriplesFinset_iff.mpr ⟨hop', hchart'⟩, hz_le⟩,
           by dsimp at hnot ⊢; omega⟩)
      · rintro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ heq
        dsimp at heq
        obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        rfl
    have hnat : T_smallZ.card ≤ 2 * T_fold.card := by omega
    exact_mod_cast hnat
  -- Step 2: Split `T_fold` into `X_small` and `XZ_large z`
  let Z_set := (intBox2 Z_cut).filter fun z => IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2)
  let X_small := (intBox2 X_cut).filter fun x => IsCanon2 x
  let XZ_large (z : ℤ × ℤ) := (intBox2 B_nat).filter fun x =>
    IsCanon2 x ∧ X_cut < MaxNorm2 x ∧ MaxNorm2 x * MaxNorm2 z ≤ B_nat
  let triplesOf (z x : ℤ × ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
    (yFiberFolded x z B_nat).image fun y => (x, y, z)
  have hT_fold_sub : T_fold ⊆
      (Z_set.biUnion fun z => X_small.biUnion fun x => triplesOf z x) ∪
      (Z_set.biUnion fun z => (XZ_large z).biUnion fun x => triplesOf z x) := by
    intro ⟨x, y, z⟩ ht
    obtain ⟨htS, hxy_le⟩ := Finset.mem_filter.mp ht
    obtain ⟨hopB, hz_le_r⟩ := Finset.mem_filter.mp htS
    obtain ⟨⟨hx, hy, hz, hF1, hnsq⟩, hchart_r⟩ := mem_openTriplesFinset_iff.mp hopB
    dsimp at hz_le_r hxy_le
    have hchart_nat : chartHeightNat x y z ≤ B_nat := Nat.le_floor hchart_r
    have hz_cut : MaxNorm2 z ≤ Z_cut := Nat.le_floor hz_le_r
    have hz_mem : z ∈ Z_set :=
      Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hz_cut, hz, hnsq⟩
    have hprod_le : MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 ≤ B_nat :=
      (prod_maxNorm2_le_chartHeightNat hF1).trans hchart_nat
    have hx1 : 1 ≤ MaxNorm2 x := hx.maxNorm2_pos
    have hy1 : 1 ≤ MaxNorm2 y := hy.maxNorm2_pos
    have hz1 : 1 ≤ MaxNorm2 z := hz.maxNorm2_pos
    have hy_max : MaxNorm2 y ≤ B_nat := by
      have : MaxNorm2 y ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
        calc MaxNorm2 y = 1 * MaxNorm2 y * 1 := by ring
          _ ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hx1) (Nat.one_le_pow 2 _ hz1)
      exact this.trans hprod_le
    have hy_fib : y ∈ yFiberFolded x z B_nat :=
      Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hy_max, hy, hxy_le, hF1, hchart_nat⟩
    have ht_mem : (x, y, z) ∈ triplesOf z x :=
      Finset.mem_image.mpr ⟨y, hy_fib, rfl⟩
    have hxz_le : MaxNorm2 x * MaxNorm2 z ≤ B_nat := by
      have : MaxNorm2 x * MaxNorm2 z ≤ MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by
        calc MaxNorm2 x * MaxNorm2 z = (MaxNorm2 x * 1) * (MaxNorm2 z * 1) := by ring
          _ ≤ (MaxNorm2 x * MaxNorm2 y) * (MaxNorm2 z * MaxNorm2 z) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hy1) (Nat.mul_le_mul_left _ hz1)
          _ = MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 := by ring
      exact this.trans hprod_le
    have hx_max : MaxNorm2 x ≤ B_nat := (Nat.le_mul_of_pos_right _ hz1).trans hxz_le
    by_cases hx_sm : MaxNorm2 x ≤ X_cut
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨z, hz_mem, Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hx_sm, hx⟩, ht_mem⟩⟩
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨z, hz_mem, Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_filter.mpr
          ⟨mem_intBox2_iff.mpr hx_max, hx, lt_of_not_ge hx_sm, hxz_le⟩, ht_mem⟩⟩
  have hT_fold_bound : (T_fold.card : ℝ) ≤
      (∑ z ∈ Z_set, ∑ x ∈ X_small, ((yFiberFolded x z B_nat).card : ℝ)) +
      (∑ z ∈ Z_set, ∑ x ∈ XZ_large z, ((yFiberFolded x z B_nat).card : ℝ)) := by
    have hnat : T_fold.card ≤
        (∑ z ∈ Z_set, ∑ x ∈ X_small, (yFiberFolded x z B_nat).card) +
        (∑ z ∈ Z_set, ∑ x ∈ XZ_large z, (yFiberFolded x z B_nat).card) := by
      calc T_fold.card
          ≤ ((Z_set.biUnion fun z => X_small.biUnion fun x => triplesOf z x) ∪
              (Z_set.biUnion fun z => (XZ_large z).biUnion fun x => triplesOf z x)).card :=
            Finset.card_le_card hT_fold_sub
        _ ≤ (Z_set.biUnion fun z => X_small.biUnion fun x => triplesOf z x).card +
            (Z_set.biUnion fun z => (XZ_large z).biUnion fun x => triplesOf z x).card :=
            Finset.card_union_le _ _
        _ ≤ (∑ z ∈ Z_set, (X_small.biUnion fun x => triplesOf z x).card) +
            (∑ z ∈ Z_set, ((XZ_large z).biUnion fun x => triplesOf z x).card) :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ ≤ (∑ z ∈ Z_set, ∑ x ∈ X_small, (yFiberFolded x z B_nat).card) +
            (∑ z ∈ Z_set, ∑ x ∈ XZ_large z, (yFiberFolded x z B_nat).card) := by
            refine Nat.add_le_add (Finset.sum_le_sum fun z _ => ?_) (Finset.sum_le_sum fun z _ => ?_)
            · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => Finset.card_image_le)
            · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => Finset.card_image_le)
    exact_mod_cast hnat
  have hsum_X_inv : (∑ x ∈ X_small, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) ≤ 72 * LL := by
    have hsub : X_small ⊆ (intBox2 X_cut).filter (fun x => 1 ≤ MaxNorm2 x) := fun x hx => by
      obtain ⟨hb, hc⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hb, hc.maxNorm2_pos⟩
    have hlogX : 1 + Real.log (X_cut : ℝ) ≤ 6 * LL := by
      have hX_pos : (0 : ℝ) < (X_cut : ℝ) := by exact_mod_cast hXcut_pos
      calc 1 + Real.log (X_cut : ℝ)
          ≤ 1 + Real.log (L ^ 5) := add_le_add_right (Real.log_le_log hX_pos hXcut_le) 1
        _ = 1 + 5 * LL := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ 6 * LL := by linarith
    calc (∑ x ∈ X_small, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2))
        ≤ ∑ x ∈ (intBox2 X_cut).filter (fun x => 1 ≤ MaxNorm2 x),
            (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 12 * (1 + Real.log (X_cut : ℝ)) := sum_inv_maxNorm2_sq_box_le hXcut_pos
      _ ≤ 12 * (6 * LL) := mul_le_mul_of_nonneg_left hlogX (by norm_num)
      _ = 72 * LL := by ring
  have hsum_Z_inv : (∑ z ∈ Z_set, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) ≤ 60 * LL := by
    have hsub : Z_set ⊆ (intBox2 Z_cut).filter (fun z => 1 ≤ MaxNorm2 z) := fun z hz => by
      obtain ⟨hb, hc, _⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hb, hc.maxNorm2_pos⟩
    have hlogZ : 1 + Real.log (Z_cut : ℝ) ≤ 5 * LL := by
      have hZ_pos : (0 : ℝ) < (Z_cut : ℝ) := by exact_mod_cast hZcut_pos
      calc 1 + Real.log (Z_cut : ℝ)
          ≤ 1 + Real.log (L ^ 4) := add_le_add_right (Real.log_le_log hZ_pos hZcut_le) 1
        _ = 1 + 4 * LL := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ 5 * LL := by linarith
    calc (∑ z ∈ Z_set, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2))
        ≤ ∑ z ∈ (intBox2 Z_cut).filter (fun z => 1 ≤ MaxNorm2 z),
            (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 12 * (1 + Real.log (Z_cut : ℝ)) := sum_inv_maxNorm2_sq_box_le hZcut_pos
      _ ≤ 12 * (5 * LL) := mul_le_mul_of_nonneg_left hlogZ (by norm_num)
      _ = 60 * LL := by ring
  -- Step 3: Small-`X` bound
  have hSmall_X_total :
      (∑ z ∈ Z_set, ∑ x ∈ X_small, ((yFiberFolded x z B_nat).card : ℝ)) ≤
        C_small * B * L ^ 2 * LL ^ 2 := by
    have hpt : ∀ z ∈ Z_set, ∀ x ∈ X_small,
        ((yFiberFolded x z B_nat).card : ℝ) ≤
          (3200 * divisorsPow10Const * B * L ^ 2) *
            ((1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
      intro z hz x hx
      obtain ⟨hz_box, hz_can, hnsq⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx_box, hx_can⟩ := Finset.mem_filter.mp hx
      exact small_x_yFiberFolded_pointwise_le hL_ge16 hLL_le_2sqrtL hlog4_le2 rfl
        hBnat_le hBnat_pos hz_can hx_can hnsq
        ((show (MaxNorm2 z : ℝ) ≤ (Z_cut : ℝ) by exact_mod_cast mem_intBox2_iff.mp hz_box).trans hZcut_le)
        ((show (MaxNorm2 x : ℝ) ≤ (X_cut : ℝ) by exact_mod_cast mem_intBox2_iff.mp hx_box).trans hXcut_le)
    calc (∑ z ∈ Z_set, ∑ x ∈ X_small, ((yFiberFolded x z B_nat).card : ℝ))
        ≤ ∑ z ∈ Z_set, ∑ x ∈ X_small,
            ((3200 * divisorsPow10Const * B * L ^ 2) *
              ((1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2)) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2))) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun x hx => hpt z hz x hx
      _ = ∑ z ∈ Z_set,
            (((3200 * divisorsPow10Const * B * L ^ 2) *
              (∑ x ∈ X_small, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2))) *
              ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2))) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ((3200 * divisorsPow10Const * B * L ^ 2) *
            (∑ x ∈ X_small, (1 : ℝ) / ((MaxNorm2 x : ℝ) ^ 2))) *
            (∑ z ∈ Z_set, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((3200 * divisorsPow10Const * B * L ^ 2) * (72 * LL)) * (60 * LL) := by
          have hC_nn : 0 ≤ 3200 * divisorsPow10Const * B * L ^ 2 := by
            have := divisorsPow10Const_ge_one; positivity
          have h1 := mul_le_mul_of_nonneg_left hsum_X_inv hC_nn
          exact mul_le_mul h1 hsum_Z_inv (Finset.sum_nonneg fun _ _ => by positivity)
            (by positivity)
      _ = C_small * B * L ^ 2 * LL ^ 2 := by dsimp [C_small]; ring
  -- Step 4: Large-`X` bound
  have hLarge_X_total :
      (∑ z ∈ Z_set, ∑ x ∈ XZ_large z, ((yFiberFolded x z B_nat).card : ℝ)) ≤
        (C_main + C_bdy) * B * L ^ 2 * LL ^ 2 := by
    have hz_large : ∀ z ∈ Z_set,
        (∑ x ∈ XZ_large z, ((yFiberFolded x z B_nat).card : ℝ)) ≤
          (265420800 * B * L ^ 2 * LL) * (badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) +
          (6881280 * B) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
      intro z hz
      obtain ⟨hz_box, hz_can, hnsq⟩ := Finset.mem_filter.mp hz
      exact large_x_per_z_yFiberFolded_sum_le hB_pos hL_ge16 hLL_ge2 hlog4_le2 hlog8_le3
        rfl rfl hBnat_le hBnat_pos hXcut_half hz_can hnsq
        ((show (MaxNorm2 z : ℝ) ≤ (Z_cut : ℝ) by exact_mod_cast mem_intBox2_iff.mp hz_box).trans hZcut_le)
    have hsum_Z_BadDiv :
        (∑ z ∈ Z_set, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) ≤
          1440 * divisorsPow10Const * LL :=
      sum_badDivZ_div_maxNorm2_sq_le hLL_ge2 rfl hZcut_pos hZcut_le
    calc (∑ z ∈ Z_set, ∑ x ∈ XZ_large z, ((yFiberFolded x z B_nat).card : ℝ))
        ≤ ∑ z ∈ Z_set,
            ((265420800 * B * L ^ 2 * LL) * (badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) +
              (6881280 * B) * ((1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2))) :=
          Finset.sum_le_sum hz_large
      _ = (265420800 * B * L ^ 2 * LL) *
            (∑ z ∈ Z_set, badDivZ z / ((MaxNorm2 z : ℝ) ^ 2)) +
          (6881280 * B) *
            (∑ z ∈ Z_set, (1 : ℝ) / ((MaxNorm2 z : ℝ) ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (265420800 * B * L ^ 2 * LL) * (1440 * divisorsPow10Const * LL) +
          (6881280 * B) * (60 * LL) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hsum_Z_BadDiv (by positivity))
            (mul_le_mul_of_nonneg_left hsum_Z_inv (by positivity))
      _ ≤ C_main * B * L ^ 2 * LL ^ 2 + C_bdy * B * L ^ 2 * LL ^ 2 := by
          refine add_le_add (by dsimp [C_main]; linarith) ?_
          have h1_le_L2LL : 1 ≤ L ^ 2 * LL := by
            have : (16 : ℝ) ^ 2 * 2 ≤ L ^ 2 * LL :=
              mul_le_mul (pow_le_pow_left₀ (by norm_num) hL_ge16 2) hLL_ge2
                (by norm_num) (by positivity)
            linarith
          calc (6881280 * B) * (60 * LL)
              = (C_bdy * B * LL) * 1 := by dsimp [C_bdy]; ring
            _ ≤ (C_bdy * B * LL) * (L ^ 2 * LL) :=
                mul_le_mul_of_nonneg_left h1_le_L2LL (by dsimp [C_bdy]; positivity)
            _ = C_bdy * B * L ^ 2 * LL ^ 2 := by ring
      _ = (C_main + C_bdy) * B * L ^ 2 * LL ^ 2 := by ring
  -- Combine Small-`X` and Large-`X`
  calc (T_smallZ.card : ℝ)
      ≤ 2 * (T_fold.card : ℝ) := hfold_card
    _ ≤ 2 * ((∑ z ∈ Z_set, ∑ x ∈ X_small, ((yFiberFolded x z B_nat).card : ℝ)) +
          (∑ z ∈ Z_set, ∑ x ∈ XZ_large z, ((yFiberFolded x z B_nat).card : ℝ))) :=
        mul_le_mul_of_nonneg_left hT_fold_bound (by norm_num)
    _ ≤ 2 * (C_small * B * L ^ 2 * LL ^ 2 + (C_main + C_bdy) * B * L ^ 2 * LL ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hSmall_X_total hLarge_X_total) (by norm_num)
    _ ≤ (2 * (C_small + C_main + C_bdy) + 1) * B * L ^ 2 * LL ^ 2 := by
        have hpos_rhs : 0 ≤ B * L ^ 2 * LL ^ 2 := by positivity
        linarith

/-- **Small-`z` Slab Bound for Smooth Fano Threefold No. 4-3**:
The number of open torsor triples `(x, y, z) ∈ openTriplesFinset B` in the small-base slab
`MaxNorm2 z ≤ (log B)⁴` is `O(B (log B)² (log log B)²)` for all `B ≥ 3`. -/
theorem card_small_z_openTriples_le :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 3 ≤ B →
      (((openTriplesFinset B).filter fun t =>
          (MaxNorm2 t.2.2 : ℝ) ≤ (Real.log B) ^ 4).card : ℝ) ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := card_small_z_openTriples_le_large_B
  let N₀ : ℝ := ((openTriplesFinset (Real.exp 16)).card : ℝ)
  have hll3_pos : 0 < Real.log (Real.log 3) := log_log_pos_of_three_le le_rfl
  let C₂ : ℝ := (N₀ + 1) / (3 * (Real.log (Real.log 3)) ^ 2)
  have hC₂_pos : 0 < C₂ := by dsimp [C₂, N₀]; positivity
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, ?_⟩
  intro B hB3
  have hB_pos : 0 < B := by linarith
  have hL_gt1 : 1 < Real.log B := one_lt_log_of_three_le hB3
  have hLL_pos : 0 < Real.log (Real.log B) := log_log_pos_of_three_le hB3
  by_cases hlarge : Real.exp 16 ≤ B
  · calc (((openTriplesFinset B).filter fun t =>
            (MaxNorm2 t.2.2 : ℝ) ≤ (Real.log B) ^ 4).card : ℝ)
        ≤ C₁ * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := hC₁ B hlarge
      _ ≤ max C₁ C₂ * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
          have : C₁ ≤ max C₁ C₂ := le_max_left _ _
          nlinarith [show 0 ≤ B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 by positivity]
  · have hBle : B ≤ Real.exp 16 := le_of_not_ge hlarge
    have hsub : (openTriplesFinset B).filter
        (fun t => (MaxNorm2 t.2.2 : ℝ) ≤ (Real.log B) ^ 4) ⊆
        openTriplesFinset (Real.exp 16) := by
      intro t ht
      obtain ⟨hop, hchart⟩ := mem_openTriplesFinset_iff.mp (Finset.mem_filter.mp ht).1
      exact mem_openTriplesFinset_iff.mpr ⟨hop, hchart.trans hBle⟩
    have hcard_le : (((openTriplesFinset B).filter fun t =>
        (MaxNorm2 t.2.2 : ℝ) ≤ (Real.log B) ^ 4).card : ℝ) ≤ N₀ := by
      dsimp [N₀]; exact_mod_cast Finset.card_le_card hsub
    have hll_mono : Real.log (Real.log 3) ≤ Real.log (Real.log B) :=
      Real.log_le_log (one_lt_log_of_three_le le_rfl |>.trans' zero_lt_one)
        (Real.log_le_log (by norm_num) hB3)
    have hrhs_ge : 3 * (Real.log (Real.log 3)) ^ 2 ≤
        B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
      have hL2 : (1 : ℝ) ≤ (Real.log B) ^ 2 := by nlinarith
      have hLL2 : (Real.log (Real.log 3)) ^ 2 ≤ (Real.log (Real.log B)) ^ 2 :=
        pow_le_pow_left₀ hll3_pos.le hll_mono 2
      have hBL2 : (3 : ℝ) ≤ B * (Real.log B) ^ 2 := by nlinarith
      exact mul_le_mul hBL2 hLL2 (by positivity) (by positivity)
    calc (((openTriplesFinset B).filter fun t =>
            (MaxNorm2 t.2.2 : ℝ) ≤ (Real.log B) ^ 4).card : ℝ)
        ≤ N₀ := hcard_le
      _ ≤ C₂ * (3 * (Real.log (Real.log 3)) ^ 2) := by
          dsimp [C₂]
          rw [div_mul_cancel₀ _ (by positivity)]
          linarith
      _ ≤ C₂ * (B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2) :=
          mul_le_mul_of_nonneg_left hrhs_ge hC₂_pos.le
      _ ≤ max C₁ C₂ * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
          have : C₂ ≤ max C₁ C₂ := le_max_right _ _
          nlinarith [show 0 ≤ B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 by positivity]

end TruthMines.Results.FanoThreefold43Manin
end
