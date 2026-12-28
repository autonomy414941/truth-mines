module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.Results.QuinticDelPezzoOneThreeManin.InnerSieve

/-!
# Outer Box Lattice Sieve, Pentagon Riemann Sum, and Chamber / Full-Surface Asymptotics

Building on `InnerSieve.lean`, this module completes the proof of the quantitative Manin–Peyre
asymptotic for non-split `(1, 3)` smooth quintic del Pezzo surfaces `S_c` (`NoRatRoot c`):

1. **Section 1 — Unified Outer Box Congruence Sieve**:
   Splits `boxCenterSieveSum ch c B` into the symmetric `Half A` (`w₁` small) and `Half B`
   (`w₂ = |f_c(z)| / w₁` small, via `innerSieveComplete_comm`) window sums, truncates the outer
   divisor `d ≤ ⌊(log B)^60⌋₊` and outer primitivity Möbius variable `q_p ≤ ⌊(log B)^180⌋₊`,
   applies `card_filter_dvd_evalCubic_eq_sum` and `abs_card_shifted_square_congruence_sub_le`
   on each scaled grid box, and completes the outer densities via `innerK2Complete_eq`,
   `outer_sieveWeight_completion`, and `abs_sum_sieveWeight_div_interval_approx`.
2. **Section 2 — 2D Midpoint Riemann Sum and Pentagon Integral (`5 / 24`)**:
   Evaluates the horizontal `i`-sum against `∫ u : ℝ, chamberKernelSlice ch c u = tauInfty c`
   (bounding the cusp sublevel neighborhoods via dyadic shells of
   `exists_cubic_sublevel_three_intervals`) and the vertical `(k, j)`-sum against the three-piece
   pentagon logarithmic integral `(3 / 32) + (5 / 18 - 7 / 32) + (1 / 2 - 4 / 9) = 5 / 24`.
3. **Section 3 — Chamber (`5 / 48`) and Full-Surface (`5 / 24 = alphaPeyre`) Asymptotics**:
   Combines `card_primChamber_eq` (`4`-to-`1`) and `card_openPoints_eq_add_chambers` to prove
   `chamberOne_asymptotic_error`, `chamberTwo_asymptotic_error`, and `manin_peyre_error_all`
   for all `B ≥ 16`.
-/

open Finset Real MeasureTheory Filter
open scoped BigOperators ArithmeticFunction.Moebius Topology

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-! ### Section 1: Unified Outer Box Congruence Sieve -/

/-- Nonnegative logarithmic window length `log (max W_lo W_hi) - log W_lo`. -/
def logPosRatio (W_lo W_hi : ℝ) : ℝ :=
  Real.log (max W_lo W_hi) - Real.log W_lo

lemma logPosRatio_nonneg {W_lo : ℝ} (hW : 0 < W_lo) (W_hi : ℝ) :
    0 ≤ logPosRatio W_lo W_hi :=
  sub_nonneg.mpr (Real.log_le_log hW (le_max_left W_lo W_hi))

lemma logPosRatio_of_le {W_lo W_hi : ℝ} (hle : W_lo ≤ W_hi) :
    logPosRatio W_lo W_hi = Real.log W_hi - Real.log W_lo := by
  unfold logPosRatio; rw [max_eq_right hle]

lemma logPosRatio_of_lt {W_lo W_hi : ℝ} (hlt : W_hi < W_lo) :
    logPosRatio W_lo W_hi = 0 := by
  unfold logPosRatio; rw [max_eq_left hlt.le, sub_self]

/-- Unified single-window inner completed sieve sum on a grid box `q`. -/
def boxWindowInnerSum (c : CubicCoeffs) (B : ℝ) (q : GridBox) (W_lo W_hi : ℝ) : ℝ :=
  ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
    ∑ m ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
        (fun m : ℕ => W_lo ≤ (m : ℝ) ∧ (m : ℝ) ≤ W_hi),
      innerSieveComplete m ((evalCubic c z.1 z.2).natAbs / m)

lemma boxWindowInnerSum_of_lt (c : CubicCoeffs) (B : ℝ) (q : GridBox)
    {W_lo W_hi : ℝ} (hlt : W_hi < W_lo) :
    boxWindowInnerSum c B q W_lo W_hi = 0 := by
  unfold boxWindowInnerSum
  refine Finset.sum_eq_zero fun z _ => ?_
  have hemp : ((evalCubic c z.1 z.2).natAbs.divisors).filter
      (fun m : ℕ => W_lo ≤ (m : ℝ) ∧ (m : ℝ) ≤ W_hi) = ∅ := by
    ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, h1, h2⟩; linarith
  rw [hemp, Finset.sum_empty]

/-- Exact decomposition of `boxCenterSieveSum ch c B` into the unified `Half A` (`[wALo, wAHi]`)
and `Half B` (`[wBLo, wBHi]`, via `innerSieveComplete_comm`) window sums on each `q ∈ goodBoxes c B`. -/
theorem boxCenterSieveSum_eq_add_windows (ch : Bool) {c : CubicCoeffs}
    (hc : NoRatRoot c) {B : ℝ} (hB : B0Base c ≤ B) :
    boxCenterSieveSum ch c B =
      ∑ q ∈ goodBoxes c B,
        (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
          (boxWindowInnerSum c B q (wALo B (boxYCenter B q)) (wAHi B (boxYCenter B q)) +
            boxWindowInnerSum c B q (wBLo B (boxYCenter B q)) (wBHi B (boxYCenter B q))) := by
  unfold boxCenterSieveSum boxWindowInnerSum
  refine Finset.sum_congr rfl fun q hq => ?_
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨hz_box, hz_p⟩ := Finset.mem_filter.mp hz
  have hdisj := (goodBox_point_invariants hB hq hz_box).2.2.2.2.2.2.2
  unfold activeDivisors
  rw [Finset.sum_union hdisj]
  congr 1
  set M_z : ℕ := (evalCubic c z.1 z.2).natAbs
  have hM_pos : 1 ≤ M_z :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (evalCubic_ne_zero_of_noRatRoot hc
      (fun h0 => by rw [h0] at hz_p; exact absurd hz_p (by decide))))
  unfold halfBDivisors
  refine Finset.sum_bij
    (fun w₁ _ => M_z / w₁)
    (fun w₁ hw₁ => ?_)
    (fun w₁ hw₁ w₂ hw₂ heq => ?_)
    (fun m hm => ?_)
    (fun w₁ hw₁ => ?_)
  · obtain ⟨hdiv, hlo, hhi⟩ := Finset.mem_filter.mp hw₁
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hdiv), by omega⟩,
        hlo, hhi⟩
  · have hd₁ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hw₁).1
    have hd₂ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hw₂).1
    have hq_pos : 1 ≤ M_z / w₁ :=
      Nat.div_pos (Nat.le_of_dvd hM_pos hd₁) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hw₁).1)
    apply Nat.eq_of_mul_eq_mul_right hq_pos
    rw [Nat.mul_div_cancel' hd₁, heq, Nat.mul_div_cancel' hd₂]
  · obtain ⟨hdiv, hlo, hhi⟩ := Finset.mem_filter.mp hm
    have hd := Nat.dvd_of_mem_divisors hdiv
    have hm_pos := Nat.pos_of_mem_divisors hdiv
    set w₁ := M_z / m
    have hw₁_dvd : w₁ ∣ M_z := Nat.div_dvd_of_dvd hd
    have hw₁_pos : 1 ≤ w₁ := Nat.div_pos (Nat.le_of_dvd hM_pos hd) hm_pos
    have hq_eq : M_z / w₁ = m := by
      apply Nat.eq_of_mul_eq_mul_left hw₁_pos
      rw [Nat.mul_div_cancel' hw₁_dvd, Nat.div_mul_cancel hd]
    exact ⟨w₁, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hw₁_dvd, by omega⟩, by rwa [hq_eq], by rwa [hq_eq]⟩, hq_eq⟩
  · have hdiv := (Finset.mem_filter.mp hw₁).1
    have hd := Nat.dvd_of_mem_divisors hdiv
    have hw₁_pos := Nat.pos_of_mem_divisors hdiv
    have hq_pos : 1 ≤ M_z / w₁ := Nat.div_pos (Nat.le_of_dvd hM_pos hd) hw₁_pos
    have hqq : M_z / (M_z / w₁) = w₁ := by
      apply Nat.eq_of_mul_eq_mul_right hq_pos
      rw [Nat.div_mul_cancel (Nat.div_dvd_of_dvd hd), Nat.mul_div_cancel' hd]
    rw [hqq]
    exact innerSieveComplete_comm (by omega) (by omega)

private lemma half_le_log_two_ls : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he1 : Real.exp 1 ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
    have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp (-1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
        _ = Real.exp (-1 : ℝ) := by rw [sq, ← Real.exp_add]; norm_num
    rw [Real.exp_neg] at hsq
    have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 4) (Real.exp_pos 1)).mp hsq
    norm_num at this; exact this
  have hlog4 : 1 ≤ Real.log 4 := by
    have := Real.log_le_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at this
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

/-- Lower bound `Y / (16 * (log B)^400) ≤ boxSide B q.k` on every good box `q ∈ goodBoxes c B`. -/
lemma goodBox_side_ge {c : CubicCoeffs} {B : ℝ} (hB : B0Base c ≤ B)
    {q : GridBox} (hq : q ∈ goodBoxes c B) :
    boxYCenter B q / (16 * (Real.log B) ^ 400) ≤ (boxSide B q.k : ℝ) := by
  obtain ⟨hL100, _, _⟩ := log_ge_of_B0Base hB
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  obtain ⟨hq_band, _, _⟩ := Finset.mem_filter.mp hq
  obtain ⟨hk_mem, hj_lt, _, _⟩ := mem_allBandBoxes.mp hq_band
  have hk_r : rGrid B ≤ q.k :=
    (Nat.le_add_right _ 10).trans ((rGrid_le_kLo B).trans (Finset.mem_Icc.mp hk_mem).1)
  have hby_hi := (boxY_bounds_of_lt hk_r hj_lt).2
  have hY_le : boxYCenter B q ≤ ((2 ^ (q.k + 1) : ℕ) : ℝ) := by
    unfold boxYCenter
    have : (boxYLo B q : ℝ) + (boxSide B q.k : ℝ) ≤ ((2 ^ (q.k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hby_hi
    have hS_nn : (0 : ℝ) ≤ (boxSide B q.k : ℝ) := Nat.cast_nonneg _
    linarith
  have hmul : ((2 ^ rGrid B : ℕ) : ℝ) * (boxSide B q.k : ℝ) = ((2 ^ q.k : ℕ) : ℝ) := by
    exact_mod_cast two_pow_rGrid_mul_boxSide hk_r
  have hr_hi : ((2 ^ rGrid B : ℕ) : ℝ) ≤ 8 * L ^ 400 := by
    unfold rGrid
    set x : ℝ := 400 * Real.log L / Real.log 2
    have hLL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hx_nn : 0 ≤ x := div_nonneg (by positivity) (Real.log_pos one_lt_two).le
    have hceil_lt : (Nat.ceil x : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_nn).le
    have hpow_eq : ((2 ^ (Nat.ceil x + 2) : ℕ) : ℝ) = 4 * Real.exp ((Nat.ceil x : ℝ) * Real.log 2) := by
      rw [pow_add, Nat.cast_mul, show ((2 ^ 2 : ℕ) : ℝ) = 4 by norm_num, mul_comm,
        Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]
      ring_nf
    rw [hpow_eq]
    have hexp_le : Real.exp ((Nat.ceil x : ℝ) * Real.log 2) ≤ 2 * L ^ 400 := by
      have h1 : (Nat.ceil x : ℝ) * Real.log 2 ≤ (x + 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hceil_lt (Real.log_pos one_lt_two).le
      have h2 : (x + 1) * Real.log 2 = 400 * Real.log L + Real.log 2 := by
        dsimp [x]; field_simp [(Real.log_pos one_lt_two).ne']
      calc Real.exp ((Nat.ceil x : ℝ) * Real.log 2)
          ≤ Real.exp (400 * Real.log L + Real.log 2) := Real.exp_le_exp.mpr (h2 ▸ h1)
        _ = Real.exp (400 * Real.log L) * Real.exp (Real.log 2) := Real.exp_add _ _
        _ = 2 * L ^ 400 := by
            rw [Real.exp_log zero_lt_two, mul_comm _ 2,
              show (400 : ℝ) * Real.log L = Real.log (L ^ 400) by rw [Real.log_pow]; push_cast; rfl,
              Real.exp_log (pow_pos hL_pos 400)]
    linarith
  rw [div_le_iff₀ (by positivity)]
  calc boxYCenter B q ≤ ((2 ^ (q.k + 1) : ℕ) : ℝ) := hY_le
    _ = 2 * ((2 ^ q.k : ℕ) : ℝ) := by rw [pow_succ]; push_cast; ring
    _ = 2 * (((2 ^ rGrid B : ℕ) : ℝ) * (boxSide B q.k : ℝ)) := by rw [hmul]
    _ ≤ 2 * ((8 * L ^ 400) * (boxSide B q.k : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hr_hi (Nat.cast_nonneg _)) zero_le_two
    _ = (boxSide B q.k : ℝ) * (16 * L ^ 400) := by ring

private lemma nat_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih => rw [pow_succ]; omega

/-- Pointwise divisor bound `#(n.divisors) ≤ C_d8 * n ^ (1 / 8)` for all `n ≥ 1`. -/
private lemma divisors_card_le_rpow_eighth :
    ∃ C_d8 : ℝ, 1 ≤ C_d8 ∧ ∀ n : ℕ, 1 ≤ n →
      ((#(n.divisors) : ℕ) : ℝ) ≤ C_d8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
  let S_small : Finset ℕ := (Finset.range 257).filter Nat.Prime
  let C_d8 : ℝ := ((∏ _p ∈ S_small, (32 : ℕ) : ℕ) : ℝ)
  have hC_ge1 : 1 ≤ C_d8 := Nat.one_le_cast.mpr (Finset.one_le_prod fun _ _ => by norm_num)
  refine ⟨C_d8, hC_ge1, fun n hn => ?_⟩
  have hmult : ∀ m : ℕ, m ≠ 0 →
      ((#(m.divisors) : ℕ) : ℝ) ≤
        ((∏ _p ∈ m.primeFactors ∩ S_small, (32 : ℕ) : ℕ) : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ) := by
    intro m
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero => intro h; exact (h rfl).elim
    | one =>
      intro _
      simp
    | prime_pow p k hp hk =>
      intro _
      have hcard : #((p ^ k).divisors) = k + 1 := by
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      rw [hcard, Nat.primeFactors_prime_pow hk.ne' hp]
      have hpk_rpow : (((p ^ k : ℕ) : ℝ)) ^ (1 / 8 : ℝ) = ((p : ℝ) ^ (1 / 8 : ℝ)) ^ k := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k,
          ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm (k : ℝ) (1 / 8 : ℝ),
          Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
      rw [hpk_rpow]
      by_cases hlt : p < 257
      · have hp_in : p ∈ S_small := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩
        have hinter : ({p} : Finset ℕ) ∩ S_small = {p} :=
          Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hp_in)
        rw [hinter, Finset.prod_singleton, Nat.cast_ofNat]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have h2_le_p : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ k ≤ ((p : ℝ) ^ (1 / 8 : ℝ)) ^ k :=
          pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow zero_le_two hp2 (by norm_num)) k
        have hlog2 := half_le_log_two_ls
        have hk_bd : ((k + 1 : ℕ) : ℝ) ≤ 32 * ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ k := by
          have hexp_eq : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ k = Real.exp ((k : ℝ) * Real.log 2 / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
              Real.rpow_def_of_pos zero_lt_two]
            ring_nf
          rw [hexp_eq]
          have h1 := Real.add_one_le_exp ((k : ℝ) * Real.log 2 / 8)
          have h2 : (k : ℝ) * (1 / 2) / 8 ≤ (k : ℝ) * Real.log 2 / 8 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k))
              (by norm_num)
          push_cast; linarith
        exact hk_bd.trans (mul_le_mul_of_nonneg_left h2_le_p (by norm_num))
      · have hp_not : p ∉ S_small := fun hm =>
          hlt (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
        have hinter : ({p} : Finset ℕ) ∩ S_small = ∅ :=
          Finset.singleton_inter_of_notMem hp_not
        rw [hinter, Finset.prod_empty, Nat.cast_one, one_mul]
        have hp256 : (256 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 256 ≤ p)
        have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
          have h256_eq : (2 : ℝ) = (256 : ℝ) ^ (1 / 8 : ℝ) := by
            have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
            rw [this, ← Real.rpow_natCast 2 8, ← Real.rpow_mul zero_le_two]; norm_num
          rw [h256_eq]
          exact Real.rpow_le_rpow (by norm_num) hp256 (by norm_num)
        calc ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr (nat_succ_le_two_pow k)
          _ = (2 : ℝ) ^ k := Nat.cast_pow 2 k
          _ ≤ ((p : ℝ) ^ (1 / 8 : ℝ)) ^ k := pow_le_pow_left₀ zero_le_two h2_le k
    | coprime a b ha hb hcop iha ihb =>
      intro _
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hdiv_mul : #((a * b).divisors) = #(a.divisors) * #(b.divisors) := by
        rw [Nat.card_divisors (mul_ne_zero ha0 hb0), Nat.card_divisors ha0, Nat.card_divisors hb0,
          Nat.primeFactors_mul ha0 hb0, Finset.prod_union hcop.disjoint_primeFactors,
          Nat.factorization_mul ha0 hb0]
        congr 1
        · refine Finset.prod_congr rfl fun p hp => ?_
          have hnb : p ∉ b.primeFactors :=
            Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
          have hfb0 : b.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
          simp [hfb0]
        · refine Finset.prod_congr rfl fun p hp => ?_
          have hna : p ∉ a.primeFactors :=
            Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
          have hfa0 : a.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
          simp [hfa0]
      have hpf_union : (a * b).primeFactors ∩ S_small =
          (a.primeFactors ∩ S_small) ∪ (b.primeFactors ∩ S_small) := by
        rw [Nat.primeFactors_mul ha0 hb0, Finset.union_inter_distrib_right]
      have hpf_disj : Disjoint (a.primeFactors ∩ S_small) (b.primeFactors ∩ S_small) :=
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          hcop.disjoint_primeFactors
      rw [hdiv_mul, Nat.cast_mul, hpf_union, Finset.prod_union hpf_disj, Nat.cast_mul,
        Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
      calc ((#(a.divisors) : ℕ) : ℝ) * ((#(b.divisors) : ℕ) : ℝ)
          ≤ (((∏ _p ∈ a.primeFactors ∩ S_small, (32 : ℕ) : ℕ) : ℝ) * (a : ℝ) ^ (1 / 8 : ℝ)) *
              (((∏ _p ∈ b.primeFactors ∩ S_small, (32 : ℕ) : ℕ) : ℝ) * (b : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul (iha ha0) (ihb hb0) (Nat.cast_nonneg _) (by positivity)
        _ = (((∏ _p ∈ a.primeFactors ∩ S_small, (32 : ℕ) : ℕ) : ℝ) *
              ((∏ _p ∈ b.primeFactors ∩ S_small, (32 : ℕ) : ℕ) : ℝ)) *
              ((a : ℝ) ^ (1 / 8 : ℝ) * (b : ℝ) ^ (1 / 8 : ℝ)) := by ring
  refine (hmult n (by omega)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Nat.cast_le.mpr
    (Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right fun _ _ _ => by norm_num)

/-- CRT lift bound on cubic roots modulo `M' * h` constrained by a primitive linear congruence
modulo `M'`: at most `C_lift * (#h.divisors)²` roots `t ∈ cubicRootsModFinset c (M' * h)` can
satisfy `(M' : ℤ) ∣ (u.1 - t * u.2)` when `IsPrim2 u`. -/
private lemma card_cubicRootsMod_lift_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_lift : ℝ, 1 ≤ C_lift ∧
      ∀ {M' h : ℕ}, 1 ≤ M' → 1 ≤ h → ∀ {u : ℤ × ℤ}, IsPrim2 u →
        ((#((cubicRootsModFinset c (M' * h)).filter
            (fun t : ℕ => (M' : ℤ) ∣ (u.1 - (t : ℤ) * u.2))) : ℕ) : ℝ) ≤
          C_lift * ((#(h.divisors) : ℕ) : ℝ) ^ 2 := by
  have hdisc_ne := discCubic_ne_zero hc
  let S_bad : Finset ℕ := (discCubic c).natAbs.primeFactors
  let badFac (p : ℕ) : ℕ := p ^ (2 * padicValNat p (discCubic c).natAbs + 1)
  let C_lift : ℝ := ((∏ p ∈ S_bad, badFac p : ℕ) : ℝ)
  have hbad_ge1 : ∀ p ∈ S_bad, 1 ≤ badFac p := fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have hC_ge1 : 1 ≤ C_lift := Nat.one_le_cast.mpr (Finset.one_le_prod hbad_ge1)
  refine ⟨C_lift, hC_ge1, fun {M' h} hM' hh {u} hu_prim => ?_⟩
  set M : ℕ := M' * h
  have hM_pos : 1 ≤ M := Nat.mul_pos hM' hh
  set R : Finset ℕ := (cubicRootsModFinset c M).filter
    (fun t : ℕ => (M' : ℤ) ∣ (u.1 - (t : ℤ) * u.2))
  by_cases hemp : R = ∅
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have ht₀_cong : (M' : ℤ) ∣ (u.1 - (t₀ : ℤ) * u.2) := (Finset.mem_filter.mp ht₀).2
    have hcop_u2 : Nat.Coprime u.2.natAbs M' := by
      set d := Nat.gcd u.2.natAbs M'
      have hd_u2 : (d : ℤ) ∣ u.2 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hd_M' : (d : ℤ) ∣ (M' : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have hd_diff : (d : ℤ) ∣ (u.1 - (t₀ : ℤ) * u.2) := dvd_trans hd_M' ht₀_cong
      have hd_u1 : (d : ℤ) ∣ u.1 := by
        have := dvd_add hd_diff (dvd_mul_of_dvd_right hd_u2 (t₀ : ℤ))
        rwa [sub_add_cancel] at this
      have hd_gcd : d ∣ Nat.gcd u.1.natAbs u.2.natAbs :=
        Nat.dvd_gcd (Int.natCast_dvd.mp hd_u1) (Nat.gcd_dvd_left _ _)
      have hu1 : Nat.gcd u.1.natAbs u.2.natAbs = 1 := hu_prim
      rw [hu1] at hd_gcd
      exact Nat.dvd_one.mp hd_gcd
    have ht_eq_mod : ∀ t ∈ R, (M' : ℤ) ∣ ((t : ℤ) - (t₀ : ℤ)) := by
      intro t ht
      have ht_cong : (M' : ℤ) ∣ (u.1 - (t : ℤ) * u.2) := (Finset.mem_filter.mp ht).2
      have hsub : (M' : ℤ) ∣ (((t : ℤ) - (t₀ : ℤ)) * u.2) := by
        have h1 := dvd_sub ht₀_cong ht_cong
        rwa [show (u.1 - (t₀ : ℤ) * u.2) - (u.1 - (t : ℤ) * u.2) =
          ((t : ℤ) - (t₀ : ℤ)) * u.2 by ring] at h1
      have hnat : M' ∣ ((t : ℤ) - (t₀ : ℤ)).natAbs * u.2.natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hsub
      exact Int.natCast_dvd.mpr (hcop_u2.symm.dvd_of_dvd_mul_right hnat)
    let P_M : Finset ℕ := M.primeFactors
    let eOf (p : ℕ) : ℕ := p ^ (M.factorization p)
    let F (p : ℕ) : Finset ℕ :=
      if p ∈ h.primeFactors then cubicRootsModFinset c (eOf p) else {t₀ % eOf p}
    have hcard_R_le : #R ≤ #(Finset.pi P_M F) := by
      refine Finset.card_le_card_of_injOn
        (fun t => fun p _ => t % eOf p)
        (fun t ht => ?_)
        (fun t₁ ht₁ t₂ ht₂ heq => ?_)
      · have ht_mem := Finset.mem_coe.mp ht
        have ht_root : (M : ℤ) ∣ evalCubic c (t : ℤ) 1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ht_mem).1).2
        refine Finset.mem_coe.mpr (Finset.mem_pi.mpr fun p hp => ?_)
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hep_pos : 1 ≤ eOf p := Nat.one_le_pow _ _ hp_pr.pos
        have hep_dvd_M : eOf p ∣ M := Nat.ordProj_dvd M p
        dsimp only [F]
        by_cases hph : p ∈ h.primeFactors
        · rw [ite_eq_left hph]
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hep_pos), ?_⟩
          have hdvd_ep : ((eOf p : ℕ) : ℤ) ∣ evalCubic c (t : ℤ) 1 :=
            dvd_trans (Int.natCast_dvd_natCast.mpr hep_dvd_M) ht_root
          have hmod_dvd : ((eOf p : ℕ) : ℤ) ∣ ((t : ℤ) - ((t % eOf p : ℕ) : ℤ)) := by
            refine ⟨(t / eOf p : ℕ), ?_⟩
            have hdiv := (Nat.div_add_mod t (eOf p)).symm
            have hcast : (t : ℤ) = ((eOf p : ℕ) : ℤ) * ((t / eOf p : ℕ) : ℤ) +
                ((t % eOf p : ℕ) : ℤ) := by exact_mod_cast hdiv
            linarith
          have hcub_diff : ((eOf p : ℕ) : ℤ) ∣
              (evalCubic c (t : ℤ) 1 - evalCubic c ((t % eOf p : ℕ) : ℤ) 1) := by
            obtain ⟨q_m, hq_m⟩ := hmod_dvd
            refine ⟨q_m * (((t : ℤ) ^ 2 + (t : ℤ) * ((t % eOf p : ℕ) : ℤ) +
              ((t % eOf p : ℕ) : ℤ) ^ 2) + c.a1 * ((t : ℤ) + ((t % eOf p : ℕ) : ℤ)) + c.a2), ?_⟩
            unfold evalCubic
            calc ((t : ℤ) ^ 3 + c.a1 * (t : ℤ) ^ 2 * 1 + c.a2 * (t : ℤ) * 1 ^ 2 + c.a3 * 1 ^ 3) -
                  (((t % eOf p : ℕ) : ℤ) ^ 3 + c.a1 * ((t % eOf p : ℕ) : ℤ) ^ 2 * 1 +
                    c.a2 * ((t % eOf p : ℕ) : ℤ) * 1 ^ 2 + c.a3 * 1 ^ 3)
                = ((t : ℤ) - ((t % eOf p : ℕ) : ℤ)) *
                    (((t : ℤ) ^ 2 + (t : ℤ) * ((t % eOf p : ℕ) : ℤ) +
                      ((t % eOf p : ℕ) : ℤ) ^ 2) +
                      c.a1 * ((t : ℤ) + ((t % eOf p : ℕ) : ℤ)) + c.a2) := by ring
              _ = _ := by rw [hq_m]; ring
          have := dvd_sub hdvd_ep hcub_diff
          rwa [sub_sub_cancel] at this
        · rw [ite_eq_right hph, Finset.mem_singleton]
          have hfh0 : h.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
          have hfM_eq : M.factorization p = M'.factorization p := by
            dsimp [M]
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hfh0, add_zero]
          have hep_dvd_M' : eOf p ∣ M' := by
            dsimp [eOf]; rw [hfM_eq]; exact Nat.ordProj_dvd M' p
          have hdvd_diff : ((eOf p : ℕ) : ℤ) ∣ ((t : ℤ) - (t₀ : ℤ)) :=
            dvd_trans (Int.natCast_dvd_natCast.mpr hep_dvd_M') (ht_eq_mod t ht_mem)
          exact Int.natCast_modEq_iff.mp ((Int.modEq_iff_dvd.mpr hdvd_diff).symm)
      · have ht₁_lt : t₁ < M :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).1).1
        have ht₂_lt : t₂ < M :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).1).1
        have hp_dvd : ∀ p ∈ P_M, ((eOf p : ℕ) : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ)) := by
          intro p hp
          have hp_eq : t₁ % eOf p = t₂ % eOf p := congrFun (congrFun heq p) hp
          have hmod_int : ((t₁ : ℤ) ≡ (t₂ : ℤ) [ZMOD ((eOf p : ℕ) : ℤ)]) :=
            Int.natCast_modEq_iff.mpr hp_eq
          exact Int.modEq_iff_dvd.mp hmod_int.symm
        have hcop_pair : (P_M : Set ℕ).Pairwise (fun p q => IsCoprime ((eOf p : ℕ) : ℤ) ((eOf q : ℕ) : ℤ)) := by
          intro p hp q hq hne
          exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
            (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _).isCoprime
        have hprod_dvd_z : (∏ p ∈ P_M, ((eOf p : ℕ) : ℤ)) ∣ ((t₁ : ℤ) - (t₂ : ℤ)) :=
          Finset.prod_dvd_of_coprime hcop_pair hp_dvd
        have hprod_eq_M : (∏ p ∈ P_M, eOf p) = M := by
          dsimp [P_M, eOf]
          clear * - hM_pos
          have hm0 : M ≠ 0 := by omega
          revert hm0
          clear hM_pos
          induction M using Nat.recOnPosPrimePosCoprime with
          | zero => intro h; exact (h rfl).elim
          | one => intro _; simp
          | prime_pow p k hp hk =>
            intro _
            rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton,
              hp.factorization_pow, Finsupp.single_eq_same]
          | coprime a b ha hb hcop iha ihb =>
            intro _
            have ha0 : a ≠ 0 := by omega
            have hb0 : b ≠ 0 := by omega
            rw [Nat.primeFactors_mul ha0 hb0, Finset.prod_union hcop.disjoint_primeFactors,
              Nat.factorization_mul ha0 hb0]
            have h1 : (∏ p ∈ a.primeFactors, p ^ (a.factorization p + b.factorization p)) = a := by
              refine (Finset.prod_congr rfl fun p hp => ?_).trans (iha ha0)
              have hnb : p ∉ b.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
              have hfb0 : b.factorization p = 0 :=
                Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
              simp [hfb0]
            have h2 : (∏ p ∈ b.primeFactors, p ^ (a.factorization p + b.factorization p)) = b := by
              refine (Finset.prod_congr rfl fun p hp => ?_).trans (ihb hb0)
              have hna : p ∉ a.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
              have hfa0 : a.factorization p = 0 :=
                Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
              simp [hfa0]
            simp only [Finsupp.add_apply]
            rw [h1, h2]
        rw [← Nat.cast_prod, hprod_eq_M] at hprod_dvd_z
        have hprod_dvd : M ∣ ((t₁ : ℤ) - (t₂ : ℤ)).natAbs := Int.natCast_dvd.mp hprod_dvd_z
        have hdiff_lt : ((t₁ : ℤ) - (t₂ : ℤ)).natAbs < M := by omega
        have hdiff0 : ((t₁ : ℤ) - (t₂ : ℤ)).natAbs = 0 :=
          Nat.eq_zero_of_dvd_of_lt hprod_dvd hdiff_lt
        omega
    rw [Finset.card_pi] at hcard_R_le
    have hcard_r : ((#R : ℕ) : ℝ) ≤ ((∏ p ∈ P_M, #(F p) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard_R_le
    refine hcard_r.trans ?_
    have hp_bd : ∀ p ∈ P_M,
        #(F p) ≤
          (if p ∈ S_bad then badFac p else 1) *
            (if p ∈ h.primeFactors then (h.factorization p + 1) ^ 2 else 1) := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hep_pos : 1 ≤ eOf p := Nat.one_le_pow _ _ hp_pr.pos
      dsimp only [F]
      by_cases hph : p ∈ h.primeFactors
      · rw [ite_eq_left hph, ite_eq_left hph, card_cubicRootsModFinset c hep_pos]
        have hfp_ge1 : 1 ≤ h.factorization p :=
          Nat.one_le_iff_ne_zero.mpr
            (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
        have hsq_ge4 : 4 ≤ (h.factorization p + 1) ^ 2 := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ (h.factorization p + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        by_cases hp_bad : p ∈ S_bad
        · rw [ite_eq_left hp_bad]
          have hnu_le := nuCubic_prime_pow_le hc hp_pr (M.factorization p)
          calc nuCubic c (eOf p) ≤ badFac p * 1 := by rw [mul_one]; exact hnu_le
            _ ≤ badFac p * (h.factorization p + 1) ^ 2 :=
                Nat.mul_le_mul_left _ (by omega)
        · rw [ite_eq_right hp_bad, one_mul]
          have hnot_dvd : ¬ p ∣ (discCubic c).natAbs := fun hdvd =>
            hp_bad (Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, Int.natAbs_ne_zero.mpr hdisc_ne⟩)
          have hcop_disc : Nat.Coprime p (discCubic c).natAbs :=
            hp_pr.coprime_iff_not_dvd.mpr hnot_dvd
          have hM_fp_pos : 1 ≤ M.factorization p := by
            dsimp [M]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
            omega
          have hnu_eq : nuCubic c (eOf p) = nuCubic c p :=
            nuCubic_prime_pow_of_coprime_disc c hp_pr hcop_disc hM_fp_pos
          have hnu3 : nuCubic c (eOf p) ≤ 3 := by
            rw [hnu_eq]; exact nuCubic_prime_le_three c hp_pr
          omega
      · rw [ite_eq_right hph, ite_eq_right hph, Finset.card_singleton, mul_one]
        by_cases hp_bad : p ∈ S_bad
        · rw [ite_eq_left hp_bad]; exact hbad_ge1 p hp_bad
        · rw [ite_eq_right hp_bad]
    have hprod_le_nat :
        (∏ p ∈ P_M, #(F p)) ≤ (∏ p ∈ S_bad, badFac p) * (#(h.divisors)) ^ 2 := by
      refine (Finset.prod_le_prod hp_bd).trans ?_
      rw [Finset.prod_mul_distrib]
      have h1 : (∏ p ∈ P_M, if p ∈ S_bad then badFac p else 1) ≤ ∏ p ∈ S_bad, badFac p := by
        rw [← Finset.prod_filter]
        exact Finset.prod_le_prod_of_subset_of_one_le
          (fun p hp => (Finset.mem_filter.mp hp).2)
          (fun p hp _ => hbad_ge1 p hp)
      have h2 :
          (∏ p ∈ P_M, if p ∈ h.primeFactors then (h.factorization p + 1) ^ 2 else 1) =
            (#(h.divisors)) ^ 2 := by
        rw [← Finset.prod_filter]
        have hsub_h : h.primeFactors ⊆ P_M :=
          Nat.primeFactors_mono (Nat.dvd_mul_left h M') (by omega)
        have hfilt_eq : P_M.filter (fun p => p ∈ h.primeFactors) = h.primeFactors := by
          ext p; simp only [Finset.mem_filter]; exact ⟨fun h1 => h1.2, fun h1 => ⟨hsub_h h1, h1⟩⟩
        rw [hfilt_eq, Nat.card_divisors (by omega : h ≠ 0), Finset.prod_pow]
      rw [h2]
      exact Nat.mul_le_mul_right _ h1
    calc ((∏ p ∈ P_M, #(F p) : ℕ) : ℝ)
        ≤ (((∏ p ∈ S_bad, badFac p) * (#(h.divisors)) ^ 2 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hprod_le_nat
      _ = C_lift * ((#(h.divisors) : ℕ) : ℝ) ^ 2 := by
          rw [Nat.cast_mul, Nat.cast_pow]

/-- Dyadic summatory tail `∑_{g = T + 1}^N g ^ (-11 / 8) ≤ 32 * T ^ (-3 / 8)` for `T ≥ 1`. -/
private lemma sum_rpow_neg_eleven_eighths_tail_le {T N : ℕ} (hT : 1 ≤ T) :
    (∑ g ∈ Finset.Icc (T + 1) N, (g : ℝ) ^ (-(11 / 8 : ℝ))) ≤
      32 * (T : ℝ) ^ (-(3 / 8 : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  by_cases hle : T + 1 ≤ N
  · set K : ℕ := Nat.log 2 N + 1
    set j₀ : ℕ := Nat.log 2 T
    let blk (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))
    have hcov : Finset.Icc (T + 1) N ⊆ (Finset.Icc j₀ K).biUnion blk := by
      intro g hg
      obtain ⟨hg_lo, hg_hi⟩ := Finset.mem_Icc.mp hg
      set j : ℕ := Nat.log 2 g
      have hj_lo : j₀ ≤ j := Nat.log_mono_right (by omega : T ≤ g)
      have hj_hi : j ≤ K := (Nat.log_mono_right hg_hi).trans (Nat.le_add_right _ 1)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩,
        Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by norm_num) g⟩⟩
    set r : ℝ := (2 : ℝ) ^ (-(3 / 8 : ℝ))
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_lt1 : r < 1 := by
      dsimp [r]
      rw [Real.rpow_neg zero_le_two]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
    have hblk_bd : ∀ j : ℕ,
        (∑ g ∈ blk j, (g : ℝ) ^ (-(11 / 8 : ℝ))) ≤ r ^ j := by
      intro j
      have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hpt : ∀ g ∈ blk j, (g : ℝ) ^ (-(11 / 8 : ℝ)) ≤ ((2 ^ j : ℕ) : ℝ) ^ (-(11 / 8 : ℝ)) :=
        fun g hg => Real.rpow_le_rpow_of_nonpos h2j_pos
          (Nat.cast_le.mpr (Finset.mem_Ico.mp hg).1) (by norm_num)
      calc ∑ g ∈ blk j, (g : ℝ) ^ (-(11 / 8 : ℝ))
          ≤ ∑ _g ∈ blk j, ((2 ^ j : ℕ) : ℝ) ^ (-(11 / 8 : ℝ)) := Finset.sum_le_sum hpt
        _ = ((#(blk j) : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-(11 / 8 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = r ^ j := by
            have hcard : #(blk j) = 2 ^ j := by
              dsimp [blk]; rw [Nat.card_Ico, pow_succ]; omega
            rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
            dsimp [r]
            calc (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-(11 / 8 : ℝ))
                = ((2 : ℝ) ^ j) ^ (1 : ℝ) * ((2 : ℝ) ^ j) ^ (-(11 / 8 : ℝ)) := by
                  rw [Real.rpow_one]
              _ = ((2 : ℝ) ^ j) ^ (-(3 / 8 : ℝ)) := by
                  rw [← Real.rpow_add (by positivity)]; norm_num
              _ = ((2 : ℝ) ^ (-(3 / 8 : ℝ))) ^ j := by
                  rw [← Real.rpow_natCast 2 j, ← Real.rpow_natCast _ j,
                    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm]
    have hbiU_le : (∑ g ∈ (Finset.Icc j₀ K).biUnion blk, (g : ℝ) ^ (-(11 / 8 : ℝ))) ≤
        ∑ j ∈ Finset.Icc j₀ K, ∑ g ∈ blk j, (g : ℝ) ^ (-(11 / 8 : ℝ)) := by
      classical
      let fn : ℕ → ℝ := fun g => (g : ℝ) ^ (-(11 / 8 : ℝ))
      change (∑ g ∈ (Finset.Icc j₀ K).biUnion blk, fn g) ≤
        ∑ j ∈ Finset.Icc j₀ K, ∑ g ∈ blk j, fn g
      induction (Finset.Icc j₀ K) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have huni := Finset.sum_union_inter (s₁ := blk a) (s₂ := s.biUnion blk) (f := fn)
        have hinter_nn : 0 ≤ ∑ g ∈ blk a ∩ s.biUnion blk, fn g :=
          Finset.sum_nonneg fun g _ => Real.rpow_nonneg (Nat.cast_nonneg g) _
        linarith
    have hj₀_le : j₀ ≤ K := (Nat.log_mono_right (by omega : T ≤ N)).trans (Nat.le_add_right _ 1)
    have hgeom_shift : (∑ j ∈ Finset.Icc j₀ K, r ^ j) ≤ (1 / (1 - r)) * r ^ j₀ := by
      let emb : ℕ ↪ ℕ := ⟨fun m => j₀ + m, fun _ _ h => Nat.add_left_cancel h⟩
      have hmap : Finset.Icc j₀ K = (Finset.range (K - j₀ + 1)).map emb := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨j - j₀, by omega, ?_⟩
          change j₀ + (j - j₀) = j; omega
        · rintro ⟨m, hm, heq⟩
          change j₀ + m = j at heq
          omega
      rw [hmap, Finset.sum_map]
      have hrew : ∀ m ∈ Finset.range (K - j₀ + 1), r ^ (emb m) = r ^ j₀ * r ^ m := fun m _ => by
        change r ^ (j₀ + m) = r ^ j₀ * r ^ m; exact pow_add r j₀ m
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, mul_comm (r ^ j₀),
        geom_sum_eq (by linarith : r ≠ 1)]
      have hneg : (r ^ (K - j₀ + 1) - 1) / (r - 1) = (1 - r ^ (K - j₀ + 1)) / (1 - r) := by
        have : r - 1 ≠ 0 := by linarith
        have : 1 - r ≠ 0 := by linarith
        field_simp; ring
      rw [hneg]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_pos.le j₀)
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (K - j₀ + 1)])
        (by linarith)
    have hr_inv_le : 1 / (1 - r) ≤ 16 := by
      have hr_le : r ≤ 15 / 16 := by
        have h8 : r ^ 8 ≤ (15 / 16 : ℝ) ^ 8 := by
          have hr8 : r ^ 8 = (1 / 8 : ℝ) := by
            dsimp [r]
            rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul zero_le_two]
            norm_num
          rw [hr8]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by norm_num) h8
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hrj0_le : r ^ j₀ ≤ 2 * (T : ℝ) ^ (-(3 / 8 : ℝ)) := by
      have hT_lt : (T : ℝ) < 2 * ((2 ^ j₀ : ℕ) : ℝ) := by
        have : T < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
        rw [pow_succ, mul_comm] at this
        exact_mod_cast this
      have hrj0_eq : r ^ j₀ = (((2 ^ j₀ : ℕ) : ℝ)) ^ (-(3 / 8 : ℝ)) := by
        dsimp [r]
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast _ j₀, ← Real.rpow_mul zero_le_two,
          mul_comm (-(3 / 8 : ℝ)) (j₀ : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
      rw [hrj0_eq]
      calc (((2 ^ j₀ : ℕ) : ℝ)) ^ (-(3 / 8 : ℝ))
          ≤ ((T : ℝ) / 2) ^ (-(3 / 8 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        _ = (T : ℝ) ^ (-(3 / 8 : ℝ)) * ((1 / 2 : ℝ) ^ (-(3 / 8 : ℝ))) := by
            rw [div_eq_mul_one_div, Real.mul_rpow hT_pos.le (by norm_num)]
        _ ≤ 2 * (T : ℝ) ^ (-(3 / 8 : ℝ)) := by
            have h2 : (1 / 2 : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 2 := by
              have heq : (1 / 2 : ℝ) ^ (-(3 / 8 : ℝ)) = (2 : ℝ) ^ (3 / 8 : ℝ) := by
                rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg_one,
                  ← Real.rpow_mul zero_le_two]; norm_num
              rw [heq]
              calc (2 : ℝ) ^ (3 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
                _ = 2 := Real.rpow_one 2
            linarith [mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hT_pos.le (-(3 / 8 : ℝ)))]
    calc ∑ g ∈ Finset.Icc (T + 1) N, (g : ℝ) ^ (-(11 / 8 : ℝ))
        ≤ ∑ g ∈ (Finset.Icc j₀ K).biUnion blk, (g : ℝ) ^ (-(11 / 8 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov
            (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ∑ j ∈ Finset.Icc j₀ K, ∑ g ∈ blk j, (g : ℝ) ^ (-(11 / 8 : ℝ)) := hbiU_le
      _ ≤ ∑ j ∈ Finset.Icc j₀ K, r ^ j := Finset.sum_le_sum fun j _ => hblk_bd j
      _ ≤ (1 / (1 - r)) * r ^ j₀ := hgeom_shift
      _ ≤ 16 * (2 * (T : ℝ) ^ (-(3 / 8 : ℝ))) :=
          mul_le_mul hr_inv_le hrj0_le (pow_nonneg hr_pos.le j₀) (by norm_num)
      _ = 32 * (T : ℝ) ^ (-(3 / 8 : ℝ)) := by ring
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
    positivity

/-- Dyadic summatory bound `∑_{q = 1}^T q ^ (-2 / 3) ≤ 8 * T ^ (1 / 3)` for `T ≥ 1`. -/
private lemma sum_rpow_neg_two_thirds_le {T : ℕ} (hT : 1 ≤ T) :
    (∑ q ∈ Finset.Icc 1 T, (q : ℝ) ^ (-(2 / 3 : ℝ))) ≤
      8 * (T : ℝ) ^ (1 / 3 : ℝ) := by
  set J : ℕ := Nat.log 2 T
  let blk (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  have hcov : Finset.Icc 1 T ⊆ (Finset.range (J + 1)).biUnion blk := by
    intro q hq
    obtain ⟨hq1, hqT⟩ := Finset.mem_Icc.mp hq
    set j : ℕ := Nat.log 2 q
    exact Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hqT)),
      Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
        Nat.lt_pow_succ_log_self (by norm_num) q⟩⟩
  set r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hr_gt1 : 1 < r := Real.one_lt_rpow one_lt_two (by norm_num)
  have hblk_bd : ∀ j : ℕ, (∑ q ∈ blk j, (q : ℝ) ^ (-(2 / 3 : ℝ))) ≤ r ^ j := by
    intro j
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hpt : ∀ q ∈ blk j, (q : ℝ) ^ (-(2 / 3 : ℝ)) ≤ ((2 ^ j : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) :=
      fun q hq => Real.rpow_le_rpow_of_nonpos h2j_pos
        (Nat.cast_le.mpr (Finset.mem_Ico.mp hq).1) (by norm_num)
    calc ∑ q ∈ blk j, (q : ℝ) ^ (-(2 / 3 : ℝ))
        ≤ ∑ _q ∈ blk j, ((2 ^ j : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := Finset.sum_le_sum hpt
      _ = ((#(blk j) : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = r ^ j := by
          have hcard : #(blk j) = 2 ^ j := by
            dsimp [blk]; rw [Nat.card_Ico, pow_succ]; omega
          rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
          dsimp [r]
          calc (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ))
              = ((2 : ℝ) ^ j) ^ (1 : ℝ) * ((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) := by rw [Real.rpow_one]
            _ = ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
            _ = ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ j := by
                rw [← Real.rpow_natCast 2 j, ← Real.rpow_natCast _ j,
                  ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm]
  have hbiU_le : (∑ q ∈ (Finset.range (J + 1)).biUnion blk, (q : ℝ) ^ (-(2 / 3 : ℝ))) ≤
      ∑ j ∈ Finset.range (J + 1), ∑ q ∈ blk j, (q : ℝ) ^ (-(2 / 3 : ℝ)) := by
    classical
    let fn : ℕ → ℝ := fun q => (q : ℝ) ^ (-(2 / 3 : ℝ))
    change (∑ q ∈ (Finset.range (J + 1)).biUnion blk, fn q) ≤
      ∑ j ∈ Finset.range (J + 1), ∑ q ∈ blk j, fn q
    induction (Finset.range (J + 1)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have huni := Finset.sum_union_inter (s₁ := blk a) (s₂ := s.biUnion blk) (f := fn)
      have hinter_nn : 0 ≤ ∑ q ∈ blk a ∩ s.biUnion blk, fn q :=
        Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg q) _
      linarith
  have hr_rat : r / (r - 1) ≤ 8 := by
    have hr_ge : (5 / 4 : ℝ) ≤ r := by
      have h3 : (5 / 4 : ℝ) ^ 3 ≤ r ^ 3 := by
        have hr3 : r ^ 3 = 2 := by
          dsimp [r]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul zero_le_two]; norm_num
        rw [hr3]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by linarith) h3
    have hr_le : r ≤ 2 := by
      dsimp [r]
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hrJ_le : r ^ J ≤ (T : ℝ) ^ (1 / 3 : ℝ) := by
    have hrJ_eq : r ^ J = (((2 ^ J : ℕ) : ℝ)) ^ (1 / 3 : ℝ) := by
      dsimp [r]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast _ J, ← Real.rpow_mul zero_le_two,
        mul_comm (1 / 3 : ℝ) (J : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
    rw [hrJ_eq]
    exact Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))) (by norm_num)
  calc ∑ q ∈ Finset.Icc 1 T, (q : ℝ) ^ (-(2 / 3 : ℝ))
      ≤ ∑ q ∈ (Finset.range (J + 1)).biUnion blk, (q : ℝ) ^ (-(2 / 3 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov
          (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ∑ j ∈ Finset.range (J + 1), ∑ q ∈ blk j, (q : ℝ) ^ (-(2 / 3 : ℝ)) := hbiU_le
    _ ≤ ∑ j ∈ Finset.range (J + 1), r ^ j := Finset.sum_le_sum fun j _ => hblk_bd j
    _ = (r ^ (J + 1) - 1) / (r - 1) := geom_sum_eq hr_gt1.ne' _
    _ ≤ (r * r ^ J) / (r - 1) :=
        div_le_div_of_nonneg_right (by rw [pow_succ']; linarith) (by linarith)
    _ = (r / (r - 1)) * r ^ J := by ring
    _ ≤ 8 * (T : ℝ) ^ (1 / 3 : ℝ) :=
        mul_le_mul hr_rat hrJ_le (pow_nonneg (by linarith) J) (by norm_num)


private lemma abs_moebius_le_one_ls (n : ℕ) : |((μ n : ℤ) : ℝ)| ≤ 1 := by
  have h : |μ n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast h

private lemma sum_moebius_divisors_real_ls {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ)) = if n = 1 then 1 else 0 := by
  have h_int : (∑ d ∈ n.divisors, (μ d : ℤ)) = if n = 1 then 1 else 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at hmul
    by_cases h1 : n = 1
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      simpa [ArithmeticFunction.one_apply, h1] using hmul
  have hr := congrArg (Int.cast : ℤ → ℝ) h_int
  rw [Int.cast_sum] at hr
  by_cases h1 : n = 1
  · subst h1; simp
  · simpa [h1] using hr

private lemma div_gcd_dvd_iff_dvd_mul_ls {a b d : ℕ} (ha : 1 ≤ a) :
    a / Nat.gcd b a ∣ d ↔ a ∣ b * d := by
  set g := Nat.gcd b a
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right b a) ha
  have ha_eq : (a / g) * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_right b a)
  have hb_eq : (b / g) * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b a)
  have hcop : Nat.Coprime (a / g) (b / g) := by
    have h1 := Nat.gcd_div (Nat.gcd_dvd_left b a) (Nat.gcd_dvd_right b a)
    rw [Nat.div_self hg_pos] at h1
    exact Nat.coprime_comm.mp h1
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(b / g) * q, ?_⟩
    calc b * ((a / g) * q) = ((b / g) * g) * ((a / g) * q) := by rw [hb_eq]
      _ = ((a / g) * g) * ((b / g) * q) := by ring
      _ = a * ((b / g) * q) := by rw [ha_eq]
  · intro hdvd
    have h1 : (a / g) * g ∣ g * ((b / g) * d) := by
      have hr : g * ((b / g) * d) = b * d := by
        calc g * ((b / g) * d) = ((b / g) * g) * d := by ring
          _ = b * d := by rw [hb_eq]
      rwa [ha_eq, hr]
    rw [mul_comm (a / g) g] at h1
    exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp h1)

private lemma dvd_and_dvd_div_iff_mul_dvd_ls {w₁ k₁ N : ℕ} (hw₁ : 1 ≤ w₁) :
    (w₁ ∣ N ∧ k₁ ∣ N / w₁) ↔ w₁ * k₁ ∣ N := by
  constructor
  · rintro ⟨hd1, q, hq⟩
    refine ⟨q, ?_⟩
    calc N = w₁ * (N / w₁) := (Nat.mul_div_cancel' hd1).symm
      _ = w₁ * (k₁ * q) := by rw [hq]
      _ = (w₁ * k₁) * q := by ring
  · rintro ⟨q, rfl⟩
    refine ⟨⟨k₁ * q, by ring⟩, ⟨q, ?_⟩⟩
    rw [mul_assoc, Nat.mul_div_cancel_left _ hw₁]

private lemma sum_nuCubic_rpow_neg_third_le_ls {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_13 : ℝ, 0 < C_13 ∧ ∀ D : ℕ, 1 ≤ D →
      (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) ≤
        C_13 * (D : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨C_ν1, hCν1_pos, hsum_ν1⟩ := sum_nuCubic_le hc
  set r : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hr_gt1 : 1 < r := Real.one_lt_rpow one_lt_two (by norm_num)
  let C_13 : ℝ := 2 * C_ν1 * (r / (r - 1))
  have hC13_pos : 0 < C_13 :=
    mul_pos (mul_pos (by norm_num) hCν1_pos) (div_pos (by linarith) (by linarith))
  refine ⟨C_13, hC13_pos, fun D hD => ?_⟩
  set J : ℕ := Nat.log 2 D
  let blk (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  have hcov : Finset.Icc 1 D ⊆ (Finset.range (J + 1)).biUnion blk := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    set j : ℕ := Nat.log 2 d
    exact Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hdD)),
      Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
        Nat.lt_pow_succ_log_self (by norm_num) d⟩⟩
  have hblk_bd : ∀ j : ℕ,
      (∑ d ∈ blk j, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) ≤ 2 * C_ν1 * r ^ j := by
    intro j
    have hterm : ∀ d ∈ blk j,
        (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) ≤
          (nuCubic c d : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (1 / 3 : ℝ) := fun d hd =>
      div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Finset.mem_Ico.mp hd).1) (by norm_num))
    calc (∑ d ∈ blk j, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ))
        ≤ ∑ d ∈ blk j, (nuCubic c d : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (∑ d ∈ blk j, (nuCubic c d : ℝ)) / ((2 ^ j : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (∑ d ∈ Finset.Icc 1 (2 ^ (j + 1)), (nuCubic c d : ℝ)) /
            ((2 ^ j : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro d hd; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hd
          have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      _ ≤ (C_ν1 * ((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
          div_le_div_of_nonneg_right (hsum_ν1 (2 ^ (j + 1)) Nat.one_le_two_pow)
            (Real.rpow_nonneg (by positivity) _)
      _ = 2 * C_ν1 * r ^ j := by
          push_cast
          have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hrj : r ^ j = ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) := by
            dsimp [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
              mul_comm (2 / 3 : ℝ) (j : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          have hsplit : (2 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add h2j_pos]; norm_num
          rw [pow_succ, hrj]
          conv_lhs => rw [show C_ν1 * ((2 : ℝ) ^ j * 2) =
            2 * C_ν1 * (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ j) ^ (2 / 3 : ℝ)) by
              rw [← hsplit]; ring]
          have h13_ne : ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h2j_pos _).ne'
          field_simp [h13_ne]
  have hbiU_le :
      (∑ d ∈ (Finset.range (J + 1)).biUnion blk, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)) ≤
        ∑ j ∈ Finset.range (J + 1), ∑ d ∈ blk j, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) := by
    classical
    let fn : ℕ → ℝ := fun d => (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ)
    change (∑ d ∈ (Finset.range (J + 1)).biUnion blk, fn d) ≤
      ∑ j ∈ Finset.range (J + 1), ∑ d ∈ blk j, fn d
    induction (Finset.range (J + 1)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have huni := Finset.sum_union_inter (s₁ := blk a) (s₂ := s.biUnion blk) (f := fn)
      have hinter_nn : 0 ≤ ∑ d ∈ blk a ∩ s.biUnion blk, fn d :=
        Finset.sum_nonneg fun d _ => by dsimp [fn]; positivity
      linarith
  have hgeom : (∑ j ∈ Finset.range (J + 1), r ^ j) ≤ (r / (r - 1)) * (D : ℝ) ^ (2 / 3 : ℝ) := by
    rw [geom_sum_eq hr_gt1.ne']
    have hrJ1 : r ^ (J + 1) - 1 ≤ r * r ^ J := by rw [pow_succ']; linarith
    have hrJ_le : r ^ J ≤ (D : ℝ) ^ (2 / 3 : ℝ) := by
      have hrJ_eq : r ^ J = (((2 ^ J : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
        dsimp [r]; push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          mul_comm (2 / 3 : ℝ) (J : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
      rw [hrJ_eq]
      exact Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))) (by norm_num)
    calc (r ^ (J + 1) - 1) / (r - 1) ≤ (r * r ^ J) / (r - 1) :=
          div_le_div_of_nonneg_right hrJ1 (by linarith)
      _ = (r / (r - 1)) * r ^ J := by ring
      _ ≤ (r / (r - 1)) * (D : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hrJ_le (div_nonneg (by linarith) (by linarith))
  calc (∑ d ∈ Finset.Icc 1 D, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ))
      ≤ ∑ d ∈ (Finset.range (J + 1)).biUnion blk, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ Finset.range (J + 1), ∑ d ∈ blk j, (nuCubic c d : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) :=
        hbiU_le
    _ ≤ ∑ j ∈ Finset.range (J + 1), 2 * C_ν1 * r ^ j := Finset.sum_le_sum fun j _ => hblk_bd j
    _ = 2 * C_ν1 * ∑ j ∈ Finset.range (J + 1), r ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * C_ν1 * ((r / (r - 1)) * (D : ℝ) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C_13 * (D : ℝ) ^ (2 / 3 : ℝ) := by dsimp [C_13]; ring

/-- Convergent summatory bound `∑_{r = 1}^N nuCubic c r / r ^ (3 / 2) ≤ C_32`. -/
private lemma sum_nuCubic_rpow_neg_three_halves_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_32 : ℝ, 0 < C_32 ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ r ∈ Finset.Icc 1 N, (nuCubic c r : ℝ) / (r : ℝ) ^ (3 / 2 : ℝ)) ≤ C_32 := by
  obtain ⟨C_ν1, hCν1_pos, hsum_ν1⟩ := sum_nuCubic_le hc
  set q_r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hq_pos : 0 < q_r := by dsimp [q_r]; positivity
  have hq_lt1 : q_r < 1 := by
    dsimp [q_r]; rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
  let C_32 : ℝ := 2 * C_ν1 / (1 - q_r)
  refine ⟨C_32, div_pos (by positivity) (by linarith), fun N hN => ?_⟩
  set J : ℕ := Nat.log 2 N
  let blk (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  have hcov : Finset.Icc 1 N ⊆ (Finset.range (J + 1)).biUnion blk := by
    intro r hr
    obtain ⟨hr1, hrN⟩ := Finset.mem_Icc.mp hr
    set j : ℕ := Nat.log 2 r
    exact Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hrN)),
      Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
        Nat.lt_pow_succ_log_self (by norm_num) r⟩⟩
  have hblk_bd : ∀ j : ℕ,
      (∑ r ∈ blk j, (nuCubic c r : ℝ) / (r : ℝ) ^ (3 / 2 : ℝ)) ≤ 2 * C_ν1 * q_r ^ j := by
    intro j
    have hterm : ∀ r ∈ blk j,
        (nuCubic c r : ℝ) / (r : ℝ) ^ (3 / 2 : ℝ) ≤
          (nuCubic c r : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ) := fun r hr =>
      div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Finset.mem_Ico.mp hr).1) (by norm_num))
    calc (∑ r ∈ blk j, (nuCubic c r : ℝ) / (r : ℝ) ^ (3 / 2 : ℝ))
        ≤ ∑ r ∈ blk j, (nuCubic c r : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (∑ r ∈ blk j, (nuCubic c r : ℝ)) / ((2 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (∑ r ∈ Finset.Icc 1 (2 ^ (j + 1)), (nuCubic c r : ℝ)) /
            ((2 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro r hr; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hr
          have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      _ ≤ (C_ν1 * ((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_right (hsum_ν1 (2 ^ (j + 1)) Nat.one_le_two_pow)
            (Real.rpow_nonneg (by positivity) _)
      _ = 2 * C_ν1 * q_r ^ j := by
          push_cast
          have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hqj : q_r ^ j = ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) := by
            dsimp [q_r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
              mul_comm (-(1 / 2 : ℝ)) (j : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          have hsplit : ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) =
              (2 : ℝ) ^ j := by
            rw [← Real.rpow_add h2j_pos]; norm_num
          rw [pow_succ, hqj, div_eq_iff (Real.rpow_pos_of_pos h2j_pos _).ne']
          calc C_ν1 * ((2 : ℝ) ^ j * 2) = 2 * C_ν1 * (2 : ℝ) ^ j := by ring
            _ = 2 * C_ν1 * (((2 : ℝ) ^ j) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ))) := by
                rw [hsplit]
            _ = 2 * C_ν1 * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ) := by
                ring
  have hbiU_le :
      (∑ r ∈ (Finset.range (J + 1)).biUnion blk, (nuCubic c r : ℝ) / (r : ℝ) ^ (3 / 2 : ℝ)) ≤
        ∑ j ∈ Finset.range (J + 1), ∑ r ∈ blk j, (nuCubic c r : ℝ) / (r : ℝ) ^ (3 / 2 : ℝ) := by
    classical
    let fn : ℕ → ℝ := fun r => (nuCubic c r : ℝ) / (r : ℝ) ^ (3 / 2 : ℝ)
    change (∑ r ∈ (Finset.range (J + 1)).biUnion blk, fn r) ≤
      ∑ j ∈ Finset.range (J + 1), ∑ r ∈ blk j, fn r
    induction (Finset.range (J + 1)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have huni := Finset.sum_union_inter (s₁ := blk a) (s₂ := s.biUnion blk) (f := fn)
      have hinter_nn : 0 ≤ ∑ r ∈ blk a ∩ s.biUnion blk, fn r :=
        Finset.sum_nonneg fun r _ => by dsimp [fn]; positivity
      linarith
  have hgeom : (∑ j ∈ Finset.range (J + 1), q_r ^ j) ≤ 1 / (1 - q_r) := by
    rw [geom_sum_eq (by linarith : q_r ≠ 1)]
    have hneg : (q_r ^ (J + 1) - 1) / (q_r - 1) = (1 - q_r ^ (J + 1)) / (1 - q_r) := by
      have : q_r - 1 ≠ 0 := by linarith
      have : 1 - q_r ≠ 0 := by linarith
      field_simp; ring
    rw [hneg]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le (J + 1)]) (by linarith)
  calc (∑ r ∈ Finset.Icc 1 N, (nuCubic c r : ℝ) / (r : ℝ) ^ (3 / 2 : ℝ))
      ≤ ∑ r ∈ (Finset.range (J + 1)).biUnion blk, (nuCubic c r : ℝ) / (r : ℝ) ^ (3 / 2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ Finset.range (J + 1), ∑ r ∈ blk j, (nuCubic c r : ℝ) / (r : ℝ) ^ (3 / 2 : ℝ) :=
        hbiU_le
    _ ≤ ∑ j ∈ Finset.range (J + 1), 2 * C_ν1 * q_r ^ j := Finset.sum_le_sum fun j _ => hblk_bd j
    _ = 2 * C_ν1 * ∑ j ∈ Finset.range (J + 1), q_r ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * C_ν1 * (1 / (1 - q_r)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C_32 := by dsimp [C_32]; ring

private lemma sum_divisors_rpow_neg_half_mul_le {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (∑ r ∈ (m * d).divisors, (r : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      (d : ℝ) * ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let φ (r : ℕ) : ℕ × ℕ := (Nat.gcd r m, r / Nat.gcd r m)
  have hφ_mem : ∀ r ∈ (m * d).divisors, φ r ∈ m.divisors ×ˢ d.divisors := by
    intro r hr
    have hr_dvd : r ∣ m * d := Nat.dvd_of_mem_divisors hr
    have hr_pos : 1 ≤ r := Nat.pos_of_mem_divisors hr
    set g := Nat.gcd r m
    have hg_m : g ∣ m := Nat.gcd_dvd_right r m
    have hg_r : g ∣ r := Nat.gcd_dvd_left r m
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_r hr_pos
    have hq_d : r / g ∣ d := by
      have hcop : Nat.Coprime (r / g) (m / g) := by
        have h1 := Nat.gcd_div hg_r hg_m
        rwa [Nat.div_self hg_pos] at h1
      have hmul_dvd : (r / g) * g ∣ ((m / g) * d) * g := by
        rw [Nat.div_mul_cancel hg_r, show ((m / g) * d) * g = ((m / g) * g) * d by ring,
          Nat.div_mul_cancel hg_m]
        exact hr_dvd
      exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_right hg_pos).mp hmul_dvd)
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hg_m, by omega⟩, Nat.mem_divisors.mpr ⟨hq_d, by omega⟩⟩
  have hφ_inj : ∀ r₁ ∈ (m * d).divisors, ∀ r₂ ∈ (m * d).divisors, φ r₁ = φ r₂ → r₁ = r₂ := by
    intro r₁ _ r₂ _ heq
    have e1 : Nat.gcd r₁ m = Nat.gcd r₂ m := (Prod.mk.inj heq).1
    have e2 : r₁ / Nat.gcd r₁ m = r₂ / Nat.gcd r₂ m := (Prod.mk.inj heq).2
    calc r₁ = (r₁ / Nat.gcd r₁ m) * Nat.gcd r₁ m := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      _ = (r₂ / Nat.gcd r₂ m) * Nat.gcd r₂ m := by rw [e2, e1]
      _ = r₂ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  let emb_img := (m * d).divisors.image φ
  have himg_sub : emb_img ⊆ m.divisors ×ˢ d.divisors := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact hφ_mem r hr
  have hpt : ∀ r ∈ (m * d).divisors,
      (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((φ r).1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro r hr
    have hr_pos : 1 ≤ r := Nat.pos_of_mem_divisors hr
    have hg_le : Nat.gcd r m ≤ r := Nat.le_of_dvd hr_pos (Nat.gcd_dvd_left r m)
    have hg_pos : 1 ≤ Nat.gcd r m := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left r m) hr_pos
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hg_pos) (Nat.cast_le.mpr hg_le)
      (by norm_num)
  calc ∑ r ∈ (m * d).divisors, (r : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ ∑ r ∈ (m * d).divisors, ((φ r).1 : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum hpt
    _ = ∑ p ∈ emb_img, (p.1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => (p.1 : ℝ) ^ (-(1 / 2 : ℝ)))
          (fun r₁ h₁ r₂ h₂ h => hφ_inj r₁ h₁ r₂ h₂ h)).symm
    _ ≤ ∑ p ∈ m.divisors ×ˢ d.divisors, (p.1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub
          (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ))) * ((#(d.divisors) : ℕ) : ℝ) := by
        rw [Finset.sum_product]
        have hc : ∀ r₁ ∈ m.divisors,
            (∑ _r₂ ∈ d.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ))) =
              (r₁ : ℝ) ^ (-(1 / 2 : ℝ)) * ((#(d.divisors) : ℕ) : ℝ) := fun r₁ _ => by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
    _ ≤ (d : ℝ) * ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have hsub_d : d.divisors ⊆ Finset.Icc 1 d := fun x hx =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hx,
            Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)⟩
        have hcard_d : #(d.divisors) ≤ d :=
          (Finset.card_le_card hsub_d).trans (by rw [Nat.card_Icc]; omega)
        exact_mod_cast hcard_d

/-- Scaling bijection `z = q_p • u` on `boxFinset B q` for a fixed linear congruence
`(M : ℤ) ∣ (z.1 - t * z.2)`. -/
private lemma card_box_cong_div_qp_eq (B : ℝ) (q : GridBox) {M q_p : ℕ}
    (hM : 1 ≤ M) (hqp : 1 ≤ q_p) (t : ℤ) :
    #(((boxFinset B q).filter (fun z => (M : ℤ) ∣ (z.1 - t * z.2))).filter
        (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) =
      #((sqBoxFinset ((boxXLo B q : ℝ) / (q_p : ℝ)) ((boxYLo B q : ℝ) / (q_p : ℝ))
          (((boxSide B q.k - 1 : ℕ) : ℝ) / (q_p : ℝ))).filter
        (fun u => ((M / Nat.gcd q_p M : ℕ) : ℤ) ∣ (u.1 - t * u.2))) := by
  have hqp_r_pos : (0 : ℝ) < (q_p : ℝ) := Nat.cast_pos.mpr hqp
  have hqp_z_ne : (q_p : ℤ) ≠ 0 := by omega
  refine Finset.card_bij
    (fun z _ => (z.1 / (q_p : ℤ), z.2 / (q_p : ℤ)))
    (fun z hz => ?_)
    (fun z₁ h₁ z₂ h₂ heq => ?_)
    (fun u hu => ?_)
  · obtain ⟨hz_c, hd1, hd2⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz_box, hcong⟩ := Finset.mem_filter.mp hz_c
    unfold boxFinset at hz_box
    obtain ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩ := mem_sqBoxFinset.mp hz_box
    set u : ℤ × ℤ := (z.1 / (q_p : ℤ), z.2 / (q_p : ℤ))
    have hz1 : (q_p : ℤ) * u.1 = z.1 := Int.mul_ediv_cancel' hd1
    have hz2 : (q_p : ℤ) * u.2 = z.2 := Int.mul_ediv_cancel' hd2
    have hzr1 : (q_p : ℝ) * (u.1 : ℝ) = (z.1 : ℝ) := by exact_mod_cast hz1
    have hzr2 : (q_p : ℝ) * (u.2 : ℝ) = (z.2 : ℝ) := by exact_mod_cast hz2
    have hu_sq : u ∈ sqBoxFinset ((boxXLo B q : ℝ) / (q_p : ℝ)) ((boxYLo B q : ℝ) / (q_p : ℝ))
        (((boxSide B q.k - 1 : ℕ) : ℝ) / (q_p : ℝ)) := by
      refine mem_sqBoxFinset.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [div_le_iff₀ hqp_r_pos, mul_comm]; linarith
      · rw [← add_div, le_div_iff₀ hqp_r_pos, mul_comm]; linarith
      · rw [div_le_iff₀ hqp_r_pos, mul_comm]; linarith
      · rw [← add_div, le_div_iff₀ hqp_r_pos, mul_comm]; linarith
    have hcong_u : ((M / Nat.gcd q_p M : ℕ) : ℤ) ∣ (u.1 - t * u.2) := by
      have h1 : (M : ℤ) ∣ (q_p : ℤ) * (u.1 - t * u.2) := by
        have hr : (q_p : ℤ) * (u.1 - t * u.2) = z.1 - t * z.2 := by
          rw [← hz1, ← hz2]; ring
        rwa [hr]
      have hnat : M ∣ q_p * (u.1 - t * u.2).natAbs := by
        have := Int.natCast_dvd.mp h1
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact Int.natCast_dvd.mpr ((div_gcd_dvd_iff_dvd_mul_ls hM).mpr hnat)
    exact Finset.mem_filter.mpr ⟨hu_sq, hcong_u⟩
  · obtain ⟨_, hd1₁, hd2₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨_, hd1₂, hd2₂⟩ := Finset.mem_filter.mp h₂
    have e1 := (Prod.mk.inj heq).1
    have e2 := (Prod.mk.inj heq).2
    apply Prod.ext
    · rw [← Int.mul_ediv_cancel' hd1₁, e1, Int.mul_ediv_cancel' hd1₂]
    · rw [← Int.mul_ediv_cancel' hd2₁, e2, Int.mul_ediv_cancel' hd2₂]
  · obtain ⟨hu_sq, hcong_u⟩ := Finset.mem_filter.mp hu
    obtain ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩ := mem_sqBoxFinset.mp hu_sq
    set z : ℤ × ℤ := ((q_p : ℤ) * u.1, (q_p : ℤ) * u.2)
    have hzr1 : (z.1 : ℝ) = (q_p : ℝ) * (u.1 : ℝ) := by dsimp [z]; push_cast; ring
    have hzr2 : (z.2 : ℝ) = (q_p : ℝ) * (u.2 : ℝ) := by dsimp [z]; push_cast; ring
    have hz_box : z ∈ boxFinset B q := by
      unfold boxFinset
      refine mem_sqBoxFinset.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have := (div_le_iff₀ hqp_r_pos).mp hx_lo; linarith
      · rw [← add_div, le_div_iff₀ hqp_r_pos] at hx_hi; linarith
      · have := (div_le_iff₀ hqp_r_pos).mp hy_lo; linarith
      · rw [← add_div, le_div_iff₀ hqp_r_pos] at hy_hi; linarith
    have hcong : (M : ℤ) ∣ (z.1 - t * z.2) := by
      have hnat : M ∣ q_p * (u.1 - t * u.2).natAbs :=
        (div_gcd_dvd_iff_dvd_mul_ls hM).mp (Int.natCast_dvd.mp hcong_u)
      have hz_int : (M : ℤ) ∣ (q_p : ℤ) * (u.1 - t * u.2) := by
        apply Int.natCast_dvd.mpr
        rwa [Int.natAbs_mul, Int.natAbs_natCast]
      have hr : z.1 - t * z.2 = (q_p : ℤ) * (u.1 - t * u.2) := by dsimp [z]; ring
      rwa [hr]
    refine ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hz_box, hcong⟩, ⟨u.1, rfl⟩, ⟨u.2, rfl⟩⟩, ?_⟩
    apply Prod.ext <;> dsimp [z] <;> exact Int.mul_ediv_cancel_left _ hqp_z_ne

set_option maxHeartbeats 800000 in
/-- Pointwise good-box congruence sieve comparison (`W_lo ≤ W_hi`): evaluates the truncated
outer Möbius/divisor sum on `boxFinset B q` against
`eulerProductAdic c * (boxSide B q.k : ℝ)² * logPosRatio W_lo W_hi` within
`C_box * (boxSide B q.k : ℝ)²`. -/
private lemma abs_box_truncMoebius_sub_logPosRatio_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_box : ℝ, 0 < C_box ∧
      ∀ {B : ℝ}, B0Base c ≤ B →
        ∀ {q : GridBox}, q ∈ goodBoxes c B →
          ∀ {W_lo W_hi : ℝ}, 1 ≤ W_lo → W_lo ≤ W_hi →
            W_hi ≤ (boxYCenter B q) ^ (3 / 2 : ℝ) / (Real.log B) ^ 750 →
            let L := Real.log B
            let T_out := max 1 (Nat.floor (L ^ 60))
            let T_prim := max 1 (Nat.floor (L ^ 180))
            |(∑ m ∈ Finset.Icc (Nat.ceil W_lo) (Nat.floor W_hi),
                innerBase m * ∑ d ∈ Finset.Icc 1 T_out,
                  gammaInner m d * ∑ t ∈ cubicRootsModFinset c (m * d),
                    ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                      ((#(((boxFinset B q).filter
                          (fun z => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                          (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ)) -
              eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 * logPosRatio W_lo W_hi| ≤
              C_box * (boxSide B q.k : ℝ) ^ 2 := by
  obtain ⟨C_sub, hCsub_ge1, hsub_mul⟩ := exists_nuCubic_mul_le hc
  obtain ⟨C_ν1, hCν1_pos, hsum_ν1⟩ := sum_nuCubic_le hc
  obtain ⟨C_νi, hCνi_pos, hsum_νi⟩ := sum_nuCubic_div_interval_le hc
  obtain ⟨C_13, hC13_pos, hsum_13⟩ := sum_nuCubic_rpow_neg_third_le_ls hc
  obtain ⟨C_32, hC32_pos, hsum_32⟩ := sum_nuCubic_rpow_neg_three_halves_le hc
  obtain ⟨C_out, hCout_pos, hout_comp⟩ := (outer_sieveWeight_completion hc).2
  obtain ⟨C_int, hCint_pos, hint_sw⟩ := abs_sum_sieveWeight_div_interval_approx hc
  have hκ_pos := eulerProductAdic_pos hc
  have hCsub_pos : (0 : ℝ) < (C_sub : ℝ) := Nat.cast_pos.mpr hCsub_ge1
  let K_cs : ℝ := (coeffSum c) ^ (1 / 3 : ℝ)
  have hKcs_pos : 0 < K_cs := Real.rpow_pos_of_pos (coeffSum_pos c) _
  let C_box : ℝ :=
    (C_sub : ℝ) * C_ν1 * C_νi * 65536 +
      (C_sub : ℝ) * K_cs * C_13 * C_νi * 600000 +
      (C_sub : ℝ) ^ 2 * C_32 * C_νi * C_νi * 1000 +
      4 * C_out * C_νi +
      C_int + 128 * eulerProductAdic c + 1
  refine ⟨C_box, by positivity,
    fun {B} hB {q} hq {W_lo W_hi} hW_lo1 hW_ord hW_hi_ub => ?_⟩
  obtain ⟨hL100, _, _⟩ := log_ge_of_B0Base hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  set Y : ℝ := boxYCenter B q
  set S_nat : ℕ := boxSide B q.k
  set S : ℝ := (S_nat : ℝ)
  set s₀ : ℝ := ((S_nat - 1 : ℕ) : ℝ)
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hz0_mem : (boxXLo B q, (boxYLo B q : ℤ)) ∈ boxFinset B q := by
    have hS1 : 1 ≤ S_nat := by
      change 1 ≤ boxSide B q.k; unfold boxSide
      exact Nat.one_le_pow _ _ zero_lt_two
    exact mem_boxFinset_int.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
  obtain ⟨⟨hS_1024, _⟩, ⟨hY_lo, hY_hi⟩, _, _, _, _, _, _⟩ :=
    goodBox_point_invariants hB hq hz0_mem
  have hS_ge_Y : Y / (16 * L ^ 400) ≤ S := goodBox_side_ge hB hq
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  have hS_pos : 0 < S := by linarith
  have hS_nat_ge1 : 1 ≤ S_nat := by
    have : (1 : ℝ) ≤ (S_nat : ℝ) := by change 1024 ≤ (S_nat : ℝ) at hS_1024; linarith
    exact_mod_cast this
  have hs0_eq : s₀ = S - 1 := by
    dsimp [s₀, S]; rw [Nat.cast_sub hS_nat_ge1, Nat.cast_one]
  have hs0_nn : 0 ≤ s₀ := by rw [hs0_eq]; linarith
  have hs0_le_S : s₀ ≤ S := by rw [hs0_eq]; linarith
  have hs0_sq_le : s₀ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs0_nn hs0_le_S 2
  set T_out : ℕ := max 1 (Nat.floor (L ^ 60))
  set T_prim : ℕ := max 1 (Nat.floor (L ^ 180))
  have hTout_pos : 1 ≤ T_out := le_max_left 1 _
  have hTprim_pos : 1 ≤ T_prim := le_max_left 1 _
  have hTout_le : (T_out : ℝ) ≤ L ^ 60 := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (one_le_pow₀ hL1) (Nat.floor_le (by positivity))
  have hTprim_le : (T_prim : ℝ) ≤ L ^ 180 := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (one_le_pow₀ hL1) (Nat.floor_le (by positivity))
  have hTout_ge : (1 / 2 : ℝ) * L ^ 60 ≤ (T_out : ℝ) := by
    have h2 : (2 : ℝ) ≤ L ^ 60 :=
      (by linarith : (2 : ℝ) ≤ L ^ 1).trans (pow_le_pow_right₀ hL1 (by norm_num))
    have hlt := (Nat.lt_floor_add_one (L ^ 60)).le
    have hle_T : ((Nat.floor (L ^ 60) : ℕ) : ℝ) ≤ (T_out : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  have hTprim_ge : (1 / 2 : ℝ) * L ^ 180 ≤ (T_prim : ℝ) := by
    have h2 : (2 : ℝ) ≤ L ^ 180 :=
      (by linarith : (2 : ℝ) ≤ L ^ 1).trans (pow_le_pow_right₀ hL1 (by norm_num))
    have hlt := (Nat.lt_floor_add_one (L ^ 180)).le
    have hle_T : ((Nat.floor (L ^ 180) : ℕ) : ℝ) ≤ (T_prim : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  have hTout_rpow : (T_out : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * L ^ (-30 : ℝ) := by
    calc (T_out : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ ((1 / 2 : ℝ) * L ^ 60) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hTout_ge (by norm_num)
      _ = (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (L ^ (60 : ℕ)) ^ (-(1 / 2 : ℝ)) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * L ^ (-30 : ℝ) := by
          have h1 : (L ^ (60 : ℕ)) ^ (-(1 / 2 : ℝ)) = L ^ (-30 : ℝ) := by
            rw [← Real.rpow_natCast L 60, ← Real.rpow_mul hL_pos.le]; norm_num
          have h2 : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
            have heq : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg_one,
                ← Real.rpow_mul zero_le_two]; norm_num
            rw [heq]
            exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
              (Real.rpow_one 2).le
          rw [h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hTprim_rpow : (T_prim : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * L ^ (-90 : ℝ) := by
    calc (T_prim : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ ((1 / 2 : ℝ) * L ^ 180) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hTprim_ge (by norm_num)
      _ = (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (L ^ (180 : ℕ)) ^ (-(1 / 2 : ℝ)) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * L ^ (-90 : ℝ) := by
          have h1 : (L ^ (180 : ℕ)) ^ (-(1 / 2 : ℝ)) = L ^ (-90 : ℝ) := by
            rw [← Real.rpow_natCast L 180, ← Real.rpow_mul hL_pos.le]; norm_num
          have h2 : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
            have heq : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg_one,
                ← Real.rpow_mul zero_le_two]; norm_num
            rw [heq]
            exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
              (Real.rpow_one 2).le
          rw [h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hlog_Tout : 1 + Real.log (T_out : ℝ) ≤ 61 * L := by
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hTout_pos) hTout_le
    rw [Real.log_pow] at hlog
    have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    have : ((60 : ℕ) : ℝ) * Real.log L ≤ 60 * L := by push_cast; linarith
    linarith
  have hWhi_le_B : W_hi ≤ B := by
    have hY_le_sqB : Y ≤ Real.sqrt B :=
      hY_hi.trans (div_le_self (Real.sqrt_nonneg B) (one_le_pow₀ hL1))
    have hY1 : 1 ≤ Y := (one_le_pow₀ hL1).trans hY_lo
    have hY32_le : Y ^ (3 / 2 : ℝ) ≤ Y ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
      rwa [Real.rpow_ofNat] at h
    calc W_hi ≤ Y ^ (3 / 2 : ℝ) / L ^ 750 := hW_hi_ub
      _ ≤ Y ^ (3 / 2 : ℝ) := div_le_self (by positivity) (one_le_pow₀ hL1)
      _ ≤ Y ^ 2 := hY32_le
      _ ≤ (Real.sqrt B) ^ 2 := pow_le_pow_left₀ hY_pos.le hY_le_sqB 2
      _ = B := Real.sq_sqrt hB_pos.le
  have hlog_Whi : 1 + Real.log W_hi - Real.log W_lo ≤ 2 * L := by
    have h1 : Real.log W_hi ≤ L :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (hW_lo1.trans hW_ord)) hWhi_le_B
    have h2 : 0 ≤ Real.log W_lo := Real.log_nonneg hW_lo1
    linarith
  set N_lo : ℕ := Nat.ceil W_lo
  set N_hi : ℕ := Nat.floor W_hi
  have hNlo_ge1 : 1 ≤ N_lo := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hNhi_ge1 : 1 ≤ N_hi := Nat.le_floor (by exact_mod_cast (hW_lo1.trans hW_ord))
  have hNhi_le_Whi : (N_hi : ℝ) ≤ W_hi := Nat.floor_le (by linarith)
  have hsum_d_nu : (∑ d ∈ Finset.Icc 1 T_out, (nuCubic c d : ℝ) / (d : ℝ)) ≤ 61 * C_νi * L := by
    have h1 := hsum_νi (R_lo := (1 : ℝ)) (R_hi := (T_out : ℝ)) le_rfl (by exact_mod_cast hTout_pos)
    simp only [Nat.ceil_one, Nat.floor_natCast, Real.log_one, sub_zero] at h1
    calc (∑ d ∈ Finset.Icc 1 T_out, (nuCubic c d : ℝ) / (d : ℝ))
        ≤ C_νi * (1 + Real.log (T_out : ℝ)) := h1
      _ ≤ C_νi * (61 * L) := mul_le_mul_of_nonneg_left hlog_Tout hCνi_pos.le
      _ = 61 * C_νi * L := by ring
  let S_lat : ℝ :=
    ∑ m ∈ Finset.Icc N_lo N_hi, innerBase m *
      ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
        ∑ t ∈ cubicRootsModFinset c (m * d),
          ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
            ((#(((boxFinset B q).filter
                (fun z => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ)
  let S_vol1 : ℝ :=
    s₀ ^ 2 * ∑ m ∈ Finset.Icc N_lo N_hi, innerBase m *
      ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
        (((nuCubic c (m * d) : ℝ) / ((m * d : ℕ) : ℝ)) *
          ∑ q_p ∈ Finset.Icc 1 T_prim, innerK2Term (m * d) q_p)
  let S_vol2 : ℝ :=
    s₀ ^ 2 * ∑ m ∈ Finset.Icc N_lo N_hi, innerBase m *
      ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d * outerPrimCubicDensity c (m * d)
  let S_vol3 : ℝ :=
    s₀ ^ 2 * ∑ m ∈ Finset.Icc N_lo N_hi, sieveWeight c m / (m : ℝ)
  let S_vol4 : ℝ := eulerProductAdic c * s₀ ^ 2 * logPosRatio W_lo W_hi
  let S_target : ℝ := eulerProductAdic c * S ^ 2 * logPosRatio W_lo W_hi
  -- Step A: `|S_lat - S_vol1|`
  have hStepA : |S_lat - S_vol1| ≤
      ((C_sub : ℝ) * C_ν1 * C_νi * 65536 + (C_sub : ℝ) * K_cs * C_13 * C_νi * 600000) * S ^ 2 := by
    have hSvol1_expand : S_vol1 =
        ∑ m ∈ Finset.Icc N_lo N_hi, innerBase m *
          ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
            ∑ t ∈ cubicRootsModFinset c (m * d),
              ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                ((s₀ / (q_p : ℝ)) ^ 2 / (((m * d) / Nat.gcd q_p (m * d) : ℕ) : ℝ)) := by
      dsimp [S_vol1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_pos : 1 ≤ m := hNlo_ge1.trans (Finset.mem_Icc.mp hm).1
      rw [← mul_assoc, mul_comm (s₀ ^ 2), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [← mul_assoc, mul_comm (s₀ ^ 2), mul_assoc]
      congr 1
      set M := m * d
      have hM_pos : 1 ≤ M := Nat.mul_pos hm_pos hd_pos
      have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      rw [Finset.sum_const, card_cubicRootsModFinset c hM_pos, nsmul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q_p hqp => ?_
      have hqp_pos : 1 ≤ q_p := (Finset.mem_Icc.mp hqp).1
      have hqp_ne : q_p ≠ 0 := by omega
      have hqp_r_pos : (0 : ℝ) < (q_p : ℝ) := Nat.cast_pos.mpr hqp_pos
      set g := Nat.gcd q_p M
      have hg_dvd : g ∣ M := Nat.gcd_dvd_right q_p M
      have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd hM_pos
      have hg_r_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
      have hMq_cast : ((M / g : ℕ) : ℝ) = (M : ℝ) / (g : ℝ) := by
        rw [eq_div_iff hg_r_pos.ne']
        exact_mod_cast Nat.div_mul_cancel hg_dvd
      change s₀ ^ 2 * (((nuCubic c M : ℝ) / (M : ℝ)) * innerK2Term M q_p) =
        (nuCubic c M : ℝ) * (((μ q_p : ℤ) : ℝ) * ((s₀ / (q_p : ℝ)) ^ 2 / ((M / g : ℕ) : ℝ)))
      rw [hMq_cast]
      unfold innerK2Term
      simp only [hqp_ne, ↓reduceIte]
      change s₀ ^ 2 * (((nuCubic c M : ℝ) / (M : ℝ)) * (((μ q_p : ℤ) : ℝ) * (g : ℝ) / (q_p : ℝ) ^ 2)) =
        (nuCubic c M : ℝ) * (((μ q_p : ℤ) : ℝ) * ((s₀ / (q_p : ℝ)) ^ 2 / ((M : ℝ) / (g : ℝ))))
      field_simp [hqp_r_pos.ne', hM_r_pos.ne', hg_r_pos.ne']
    rw [hSvol1_expand, ← Finset.sum_sub_distrib]
    have hm_pt : ∀ m ∈ Finset.Icc N_lo N_hi,
        |innerBase m * ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
            ∑ t ∈ cubicRootsModFinset c (m * d),
              ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                ((#(((boxFinset B q).filter
                    (fun z => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                    (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ) -
          innerBase m * ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
            ∑ t ∈ cubicRootsModFinset c (m * d),
              ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                ((s₀ / (q_p : ℝ)) ^ 2 / (((m * d) / Nat.gcd q_p (m * d) : ℕ) : ℝ))| ≤
        61 * (C_sub : ℝ) * C_νi * L ^ 181 * (nuCubic c m : ℝ) +
          3500 * (C_sub : ℝ) * K_cs * C_νi * S * L ^ 61 *
            ((nuCubic c m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) := by
      intro m hm
      have hm_pos : 1 ≤ m := hNlo_ge1.trans (Finset.mem_Icc.mp hm).1
      rw [← mul_sub, abs_mul, abs_of_pos (innerBase_pos m)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (innerBase_le_one m)).trans ?_
      rw [← Finset.sum_sub_distrib]
      have hd_pt : ∀ d ∈ Finset.Icc 1 T_out,
          |gammaInner m d * ∑ t ∈ cubicRootsModFinset c (m * d),
              ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                ((#(((boxFinset B q).filter
                    (fun z => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                    (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ) -
            gammaInner m d * ∑ t ∈ cubicRootsModFinset c (m * d),
              ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                ((s₀ / (q_p : ℝ)) ^ 2 / (((m * d) / Nat.gcd q_p (m * d) : ℕ) : ℝ))| ≤
          (C_sub : ℝ) * (nuCubic c m : ℝ) * ((nuCubic c d : ℝ) / (d : ℝ)) *
            ((T_prim : ℝ) +
              7 * K_cs * (S / (m : ℝ) ^ (1 / 3 : ℝ)) *
                ∑ q_p ∈ Finset.Icc 1 T_prim, (q_p : ℝ) ^ (-(2 / 3 : ℝ))) := by
        intro d hd
        have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        set M := m * d
        have hM_pos : 1 ≤ M := Nat.mul_pos hm_pos hd_pos
        rw [← mul_sub, abs_mul]
        have hg_le := abs_gammaInner_le_inv m (by omega : d ≠ 0)
        have ht_pt : ∀ t ∈ cubicRootsModFinset c M,
            |∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                ((#(((boxFinset B q).filter
                    (fun z => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                    (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ) -
              ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                ((s₀ / (q_p : ℝ)) ^ 2 / ((M / Nat.gcd q_p M : ℕ) : ℝ))| ≤
            (T_prim : ℝ) +
              7 * K_cs * (S / (m : ℝ) ^ (1 / 3 : ℝ)) *
                ∑ q_p ∈ Finset.Icc 1 T_prim, (q_p : ℝ) ^ (-(2 / 3 : ℝ)) := by
          intro t ht
          have ht_root : (M : ℤ) ∣ evalCubic c (t : ℤ) 1 := (Finset.mem_filter.mp ht).2
          rw [← Finset.sum_sub_distrib]
          have hqp_pt : ∀ q_p ∈ Finset.Icc 1 T_prim,
              |((μ q_p : ℤ) : ℝ) *
                  ((#(((boxFinset B q).filter
                      (fun z => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                      (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ) -
                ((μ q_p : ℤ) : ℝ) *
                  ((s₀ / (q_p : ℝ)) ^ 2 / ((M / Nat.gcd q_p M : ℕ) : ℝ))| ≤
              1 + (7 * K_cs * (S / (m : ℝ) ^ (1 / 3 : ℝ))) * (q_p : ℝ) ^ (-(2 / 3 : ℝ)) := by
            intro q_p hqp
            have hqp_pos : 1 ≤ q_p := (Finset.mem_Icc.mp hqp).1
            have hqp_r_pos : (0 : ℝ) < (q_p : ℝ) := Nat.cast_pos.mpr hqp_pos
            rw [← mul_sub, abs_mul]
            refine (mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one_ls q_p)).trans ?_
            rw [card_box_cong_div_qp_eq B q hM_pos hqp_pos (t : ℤ)]
            set g := Nat.gcd q_p M
            have hg_dvd_M : g ∣ M := Nat.gcd_dvd_right q_p M
            have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd_M hM_pos
            set M' := M / g
            have hM'_pos : 1 ≤ M' := Nat.div_pos (Nat.le_of_dvd hM_pos hg_dvd_M) hg_pos
            have hM'_dvd_M : M' ∣ M := Nat.div_dvd_of_dvd hg_dvd_M
            have ht_root' : (M' : ℤ) ∣ evalCubic c (t : ℤ) 1 :=
              dvd_trans (Int.natCast_dvd_natCast.mpr hM'_dvd_M) ht_root
            have hlat := abs_card_shifted_square_congruence_sub_le hc
              (a := (boxXLo B q : ℝ) / (q_p : ℝ)) (b := (boxYLo B q : ℝ) / (q_p : ℝ))
              (s := s₀ / (q_p : ℝ)) (div_nonneg hs0_nn hqp_r_pos.le) hM'_pos ht_root'
            refine hlat.trans (add_le_add le_rfl ?_)
            have hM'_ge : (m : ℝ) / (q_p : ℝ) ≤ (M' : ℝ) := by
              rw [div_le_iff₀ hqp_r_pos]
              have hg_le_qp : g ≤ q_p := Nat.le_of_dvd hqp_pos (Nat.gcd_dvd_left q_p M)
              have hm_le_M : m ≤ M' * g := by
                rw [Nat.div_mul_cancel hg_dvd_M]
                exact Nat.le_mul_of_pos_right m hd_pos
              have : m ≤ M' * q_p := hm_le_M.trans (Nat.mul_le_mul_left M' hg_le_qp)
              exact_mod_cast this
            have hM'_rpow_ge : ((m : ℝ) / (q_p : ℝ)) ^ (1 / 3 : ℝ) ≤ (M' : ℝ) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hM'_ge (by norm_num)
            have hrat_le : (s₀ / (q_p : ℝ)) / (M' : ℝ) ^ (1 / 3 : ℝ) ≤
                (S / (m : ℝ) ^ (1 / 3 : ℝ)) * (q_p : ℝ) ^ (-(2 / 3 : ℝ)) := by
              have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
              calc (s₀ / (q_p : ℝ)) / (M' : ℝ) ^ (1 / 3 : ℝ)
                  ≤ (S / (q_p : ℝ)) / ((m : ℝ) / (q_p : ℝ)) ^ (1 / 3 : ℝ) :=
                    div_le_div₀ (by positivity)
                      (div_le_div_of_nonneg_right hs0_le_S hqp_r_pos.le)
                      (Real.rpow_pos_of_pos (div_pos hm_r_pos hqp_r_pos) _)
                      hM'_rpow_ge
                _ = (S / (m : ℝ) ^ (1 / 3 : ℝ)) *
                      ((q_p : ℝ) ^ (1 / 3 : ℝ) * (q_p : ℝ) ^ (-1 : ℝ)) := by
                    rw [Real.div_rpow hm_r_pos.le hqp_r_pos.le, Real.rpow_neg_one]
                    have hm13_ne : (m : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_r_pos _).ne'
                    have hq13_ne : (q_p : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hqp_r_pos _).ne'
                    field_simp [hqp_r_pos.ne', hm13_ne, hq13_ne]
                _ = (S / (m : ℝ) ^ (1 / 3 : ℝ)) * (q_p : ℝ) ^ (-(2 / 3 : ℝ)) := by
                    rw [← Real.rpow_add hqp_r_pos]; norm_num
            calc 7 * K_cs * ((s₀ / (q_p : ℝ)) / (M' : ℝ) ^ (1 / 3 : ℝ))
                ≤ 7 * K_cs * ((S / (m : ℝ) ^ (1 / 3 : ℝ)) * (q_p : ℝ) ^ (-(2 / 3 : ℝ))) :=
                  mul_le_mul_of_nonneg_left hrat_le (by positivity)
              _ = (7 * K_cs * (S / (m : ℝ) ^ (1 / 3 : ℝ))) * (q_p : ℝ) ^ (-(2 / 3 : ℝ)) := by ring
          refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hqp_pt)).trans ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        have hsum_t := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ht_pt)
        rw [Finset.sum_const, card_cubicRootsModFinset c hM_pos, nsmul_eq_mul] at hsum_t
        have hnu_md : (nuCubic c M : ℝ) ≤ (C_sub : ℝ) * (nuCubic c m : ℝ) * (nuCubic c d : ℝ) := by
          exact_mod_cast hsub_mul hm_pos hd_pos
        calc |gammaInner m d| *
              |∑ t ∈ cubicRootsModFinset c M,
                  (∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                    ((#(((boxFinset B q).filter
                        (fun z => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                        (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ) -
                  ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                    ((s₀ / (q_p : ℝ)) ^ 2 / ((M / Nat.gcd q_p M : ℕ) : ℝ)))|
            ≤ (1 / (d : ℝ)) * (((C_sub : ℝ) * (nuCubic c m : ℝ) * (nuCubic c d : ℝ)) *
                ((T_prim : ℝ) +
                  7 * K_cs * (S / (m : ℝ) ^ (1 / 3 : ℝ)) *
                    ∑ q_p ∈ Finset.Icc 1 T_prim, (q_p : ℝ) ^ (-(2 / 3 : ℝ)))) :=
              mul_le_mul hg_le
                (hsum_t.trans (mul_le_mul_of_nonneg_right hnu_md
                  (add_nonneg (Nat.cast_nonneg _)
                    (mul_nonneg (by positivity)
                      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)))))
                (abs_nonneg _) (by positivity)
          _ = (C_sub : ℝ) * (nuCubic c m : ℝ) * ((nuCubic c d : ℝ) / (d : ℝ)) *
                ((T_prim : ℝ) +
                  7 * K_cs * (S / (m : ℝ) ^ (1 / 3 : ℝ)) *
                    ∑ q_p ∈ Finset.Icc 1 T_prim, (q_p : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
      have hsum_d := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hd_pt)
      have hfactor_d :
          (∑ d ∈ Finset.Icc 1 T_out,
            (C_sub : ℝ) * (nuCubic c m : ℝ) * ((nuCubic c d : ℝ) / (d : ℝ)) *
              ((T_prim : ℝ) +
                7 * K_cs * (S / (m : ℝ) ^ (1 / 3 : ℝ)) *
                  ∑ q_p ∈ Finset.Icc 1 T_prim, (q_p : ℝ) ^ (-(2 / 3 : ℝ)))) =
          ((C_sub : ℝ) * (nuCubic c m : ℝ) *
            ((T_prim : ℝ) +
              7 * K_cs * (S / (m : ℝ) ^ (1 / 3 : ℝ)) *
                ∑ q_p ∈ Finset.Icc 1 T_prim, (q_p : ℝ) ^ (-(2 / 3 : ℝ)))) *
            ∑ d ∈ Finset.Icc 1 T_out, (nuCubic c d : ℝ) / (d : ℝ) := by
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_; ring
      rw [hfactor_d] at hsum_d
      have hqp_23 : (∑ q_p ∈ Finset.Icc 1 T_prim, (q_p : ℝ) ^ (-(2 / 3 : ℝ))) ≤ 8 * L ^ 60 := by
        refine (sum_rpow_neg_two_thirds_le hTprim_pos).trans ?_
        have : (T_prim : ℝ) ^ (1 / 3 : ℝ) ≤ L ^ 60 := by
          calc (T_prim : ℝ) ^ (1 / 3 : ℝ) ≤ (L ^ (180 : ℕ)) ^ (1 / 3 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hTprim_le (by norm_num)
            _ = L ^ 60 := by
                rw [← Real.rpow_natCast L 180, ← Real.rpow_mul hL_pos.le,
                  show ((180 : ℕ) : ℝ) * (1 / 3 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left this (by norm_num)
      refine hsum_d.trans ?_
      have hprod_le := mul_le_mul
        (mul_le_mul_of_nonneg_left
          (add_le_add hTprim_le
            (mul_le_mul_of_nonneg_left hqp_23
              (by positivity : 0 ≤ 7 * K_cs * (S / (m : ℝ) ^ (1 / 3 : ℝ)))))
          (by positivity : 0 ≤ (C_sub : ℝ) * (nuCubic c m : ℝ)))
        hsum_d_nu
        (Finset.sum_nonneg fun _ _ => by positivity)
        (by positivity)
      refine hprod_le.trans ?_
      have hrew_r :
          (C_sub : ℝ) * (nuCubic c m : ℝ) *
              (L ^ 180 + 7 * K_cs * (S / (m : ℝ) ^ (1 / 3 : ℝ)) * (8 * L ^ 60)) *
              (61 * C_νi * L) =
            61 * (C_sub : ℝ) * C_νi * L ^ 181 * (nuCubic c m : ℝ) +
              3416 * (C_sub : ℝ) * K_cs * C_νi * S * L ^ 61 *
                ((nuCubic c m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) := by ring
      rw [hrew_r]
      have : 0 ≤ (C_sub : ℝ) * K_cs * C_νi * S * L ^ 61 *
          ((nuCubic c m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) := by positivity
      linarith
    have hsum_m := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm_pt)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_m
    have hsub_m : Finset.Icc N_lo N_hi ⊆ Finset.Icc 1 N_hi :=
      Finset.Icc_subset_Icc hNlo_ge1 le_rfl
    have hm1 : (∑ m ∈ Finset.Icc N_lo N_hi, (nuCubic c m : ℝ)) ≤ C_ν1 * W_hi :=
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun _ _ _ => Nat.cast_nonneg _).trans
        (hsum_ν1 N_hi hNhi_ge1)).trans (mul_le_mul_of_nonneg_left hNhi_le_Whi hCν1_pos.le)
    have hm2 : (∑ m ∈ Finset.Icc N_lo N_hi, (nuCubic c m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) ≤
        C_13 * W_hi ^ (2 / 3 : ℝ) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun _ _ _ => by positivity).trans
        (hsum_13 N_hi hNhi_ge1)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hNhi_le_Whi (by norm_num)) hC13_pos.le)
    have hW_S2 : L ^ 181 * W_hi ≤ 256 * S ^ 2 := by
      have hY2_le : Y ^ 2 ≤ 256 * L ^ 800 * S ^ 2 := by
        have h1 : Y ≤ 16 * L ^ 400 * S := by
          have := (div_le_iff₀ (by positivity : 0 < 16 * L ^ 400)).mp hS_ge_Y
          linarith
        calc Y ^ 2 ≤ (16 * L ^ 400 * S) ^ 2 := pow_le_pow_left₀ hY_pos.le h1 2
          _ = 256 * L ^ 800 * S ^ 2 := by ring
      have hY12_ge : L ^ 600 ≤ Y ^ (1 / 2 : ℝ) := by
        calc L ^ 600 = (L ^ (1200 : ℕ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast L 1200, ← Real.rpow_mul hL_pos.le]; norm_num
          _ ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hY_lo (by norm_num)
      have hY32_split : Y ^ (3 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y ^ 2 := by
        rw [← Real.rpow_add hY_pos, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_ofNat]
      calc L ^ 181 * W_hi ≤ L ^ 181 * (Y ^ (3 / 2 : ℝ) / L ^ 750) :=
            mul_le_mul_of_nonneg_left hW_hi_ub (by positivity)
        _ = (Y ^ (3 / 2 : ℝ) * L ^ 600) / L ^ 1169 := by field_simp [hL_pos.ne']
        _ ≤ (Y ^ (3 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) / L ^ 1169 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hY12_ge (by positivity)) (by positivity)
        _ = Y ^ 2 / L ^ 1169 := by rw [hY32_split]
        _ ≤ (256 * L ^ 800 * S ^ 2) / L ^ 1169 :=
            div_le_div_of_nonneg_right hY2_le (by positivity)
        _ = 256 * S ^ 2 / L ^ 369 := by field_simp [hL_pos.ne']
        _ ≤ 256 * S ^ 2 := div_le_self (by positivity) (one_le_pow₀ hL1)
    have hW23_S : S * L ^ 61 * W_hi ^ (2 / 3 : ℝ) ≤ 16 * S ^ 2 := by
      have hY_le_S : Y ≤ 16 * L ^ 400 * S := by
        have := (div_le_iff₀ (by positivity : 0 < 16 * L ^ 400)).mp hS_ge_Y
        linarith
      have hWhi_23 : W_hi ^ (2 / 3 : ℝ) ≤ Y / L ^ 500 := by
        calc W_hi ^ (2 / 3 : ℝ) ≤ (Y ^ (3 / 2 : ℝ) / L ^ (750 : ℕ)) ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow (by linarith) hW_hi_ub (by norm_num)
          _ = (Y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) / (L ^ (750 : ℕ)) ^ (2 / 3 : ℝ) :=
              Real.div_rpow (by positivity) (by positivity) (2 / 3 : ℝ)
          _ = Y / L ^ 500 := by
              have h1 : (Y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = Y := by
                rw [← Real.rpow_mul hY_pos.le]; norm_num
              have h2 : (L ^ (750 : ℕ)) ^ (2 / 3 : ℝ) = L ^ 500 := by
                rw [← Real.rpow_natCast L 750, ← Real.rpow_mul hL_pos.le,
                  show ((750 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((500 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              rw [h1, h2]
      calc S * L ^ 61 * W_hi ^ (2 / 3 : ℝ)
          ≤ S * L ^ 61 * (Y / L ^ 500) :=
            mul_le_mul_of_nonneg_left hWhi_23 (by positivity)
        _ ≤ S * L ^ 61 * ((16 * L ^ 400 * S) / L ^ 500) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY_le_S (by positivity))
              (by positivity)
        _ = 16 * S ^ 2 / L ^ 39 := by field_simp [hL_pos.ne']
        _ ≤ 16 * S ^ 2 := div_le_self (by positivity) (one_le_pow₀ hL1)
    have hbA1 : 61 * (C_sub : ℝ) * C_νi * L ^ 181 * ∑ m ∈ Finset.Icc N_lo N_hi, (nuCubic c m : ℝ) ≤
        (C_sub : ℝ) * C_ν1 * C_νi * 65536 * S ^ 2 := by
      calc 61 * (C_sub : ℝ) * C_νi * L ^ 181 * ∑ m ∈ Finset.Icc N_lo N_hi, (nuCubic c m : ℝ)
          ≤ 61 * (C_sub : ℝ) * C_νi * L ^ 181 * (C_ν1 * W_hi) :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = 61 * (C_sub : ℝ) * C_ν1 * C_νi * (L ^ 181 * W_hi) := by ring
        _ ≤ 61 * (C_sub : ℝ) * C_ν1 * C_νi * (256 * S ^ 2) :=
            mul_le_mul_of_nonneg_left hW_S2 (by positivity)
        _ ≤ (C_sub : ℝ) * C_ν1 * C_νi * 65536 * S ^ 2 := by
            have : (0 : ℝ) ≤ (C_sub : ℝ) * C_ν1 * C_νi * S ^ 2 := by positivity
            linarith
    have hbA2 : 3500 * (C_sub : ℝ) * K_cs * C_νi * S * L ^ 61 *
          ∑ m ∈ Finset.Icc N_lo N_hi, (nuCubic c m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ) ≤
        (C_sub : ℝ) * K_cs * C_13 * C_νi * 600000 * S ^ 2 := by
      calc 3500 * (C_sub : ℝ) * K_cs * C_νi * S * L ^ 61 *
            ∑ m ∈ Finset.Icc N_lo N_hi, (nuCubic c m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)
          ≤ 3500 * (C_sub : ℝ) * K_cs * C_νi * S * L ^ 61 * (C_13 * W_hi ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hm2 (by positivity)
        _ = 3500 * (C_sub : ℝ) * K_cs * C_13 * C_νi * (S * L ^ 61 * W_hi ^ (2 / 3 : ℝ)) := by ring
        _ ≤ 3500 * (C_sub : ℝ) * K_cs * C_13 * C_νi * (16 * S ^ 2) :=
            mul_le_mul_of_nonneg_left hW23_S (by positivity)
        _ ≤ (C_sub : ℝ) * K_cs * C_13 * C_νi * 600000 * S ^ 2 := by
            have : (0 : ℝ) ≤ (C_sub : ℝ) * K_cs * C_13 * C_νi * S ^ 2 := by positivity
            linarith
    refine hsum_m.trans ?_
    calc _ ≤ (C_sub : ℝ) * C_ν1 * C_νi * 65536 * S ^ 2 +
            (C_sub : ℝ) * K_cs * C_13 * C_νi * 600000 * S ^ 2 := add_le_add hbA1 hbA2
      _ = ((C_sub : ℝ) * C_ν1 * C_νi * 65536 +
            (C_sub : ℝ) * K_cs * C_13 * C_νi * 600000) * S ^ 2 := by ring
  -- Step B: `|S_vol1 - S_vol2|`
  have hStepB : |S_vol1 - S_vol2| ≤
      ((C_sub : ℝ) ^ 2 * C_32 * C_νi * C_νi * 1000) * S ^ 2 := by
    dsimp [S_vol1, S_vol2]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (sq_nonneg s₀)]
    have hm_pt : ∀ m ∈ Finset.Icc N_lo N_hi,
        |innerBase m * ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
            (((nuCubic c (m * d) : ℝ) / ((m * d : ℕ) : ℝ)) *
              ∑ q_p ∈ Finset.Icc 1 T_prim, innerK2Term (m * d) q_p) -
          innerBase m * ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
            outerPrimCubicDensity c (m * d)| ≤
        (4 * (C_sub : ℝ) * 61 * C_νi * L ^ (-29 : ℝ)) *
          (((nuCubic c m : ℝ) / (m : ℝ)) *
            ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ))) := by
      intro m hm
      have hm_pos : 1 ≤ m := hNlo_ge1.trans (Finset.mem_Icc.mp hm).1
      rw [← mul_sub, abs_mul, abs_of_pos (innerBase_pos m)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (innerBase_le_one m)).trans ?_
      rw [← Finset.sum_sub_distrib]
      have hd_pt : ∀ d ∈ Finset.Icc 1 T_out,
          |gammaInner m d * (((nuCubic c (m * d) : ℝ) / ((m * d : ℕ) : ℝ)) *
              ∑ q_p ∈ Finset.Icc 1 T_prim, innerK2Term (m * d) q_p) -
            gammaInner m d * outerPrimCubicDensity c (m * d)| ≤
          (4 * (C_sub : ℝ) * L ^ (-30 : ℝ) *
            (((nuCubic c m : ℝ) / (m : ℝ)) *
              ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ)))) *
            ((nuCubic c d : ℝ) / (d : ℝ)) := by
        intro d hd
        have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        set M := m * d
        have hM_pos : 1 ≤ M := Nat.mul_pos hm_pos hd_pos
        have hM_ne : M ≠ 0 := by omega
        have hout_eq : outerPrimCubicDensity c M =
            ((nuCubic c M : ℝ) / (M : ℝ)) * innerK2Complete M := by
          unfold outerPrimCubicDensity
          rw [ite_eq_right hM_ne, innerK2Complete_eq hM_ne]
          ring
        rw [hout_eq, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (nuCubic c M : ℝ) / (M : ℝ))]
        have hg_le := abs_gammaInner_le_inv m (by omega : d ≠ 0)
        have hnu_md : (nuCubic c M : ℝ) / (M : ℝ) ≤
            (C_sub : ℝ) * ((nuCubic c m : ℝ) / (m : ℝ)) * ((nuCubic c d : ℝ) / (d : ℝ)) := by
          have h1 : (nuCubic c M : ℝ) ≤ (C_sub : ℝ) * (nuCubic c m : ℝ) * (nuCubic c d : ℝ) := by
            exact_mod_cast hsub_mul hm_pos hd_pos
          dsimp [M]; push_cast
          calc (nuCubic c (m * d) : ℝ) / ((m : ℝ) * (d : ℝ))
              ≤ ((C_sub : ℝ) * (nuCubic c m : ℝ) * (nuCubic c d : ℝ)) / ((m : ℝ) * (d : ℝ)) :=
                div_le_div_of_nonneg_right h1 (by positivity)
            _ = (C_sub : ℝ) * ((nuCubic c m : ℝ) / (m : ℝ)) * ((nuCubic c d : ℝ) / (d : ℝ)) := by
                field_simp [(Nat.cast_pos.mpr hm_pos).ne', (Nat.cast_pos.mpr hd_pos).ne']
        have hk2_err := abs_sum_innerK2_sub_le hM_pos hTprim_pos
        have hdiv_rpow := sum_divisors_rpow_neg_half_mul_le hm_pos hd_pos
        have hd_div_1 : (1 / (d : ℝ)) * (d : ℝ) = 1 :=
          one_div_mul_cancel (Nat.cast_pos.mpr hd_pos).ne'
        have hk2_bd : |(∑ q_p ∈ Finset.Icc 1 T_prim, innerK2Term M q_p) - innerK2Complete M| ≤
            4 * L ^ (-30 : ℝ) * (d : ℝ) * ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have h90_30 : L ^ (-90 : ℝ) ≤ L ^ (-30 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          calc |(∑ q_p ∈ Finset.Icc 1 T_prim, innerK2Term M q_p) - innerK2Complete M|
              ≤ 2 * (2 * L ^ (-90 : ℝ)) * ((d : ℝ) * ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ))) :=
                hk2_err.trans (mul_le_mul
                  (mul_le_mul_of_nonneg_left hTprim_rpow zero_le_two)
                  hdiv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
                  (by positivity))
            _ = 4 * L ^ (-90 : ℝ) * ((d : ℝ) * ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
            _ ≤ 4 * L ^ (-30 : ℝ) * ((d : ℝ) * ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h90_30 (by norm_num))
                  (by positivity)
            _ = 4 * L ^ (-30 : ℝ) * (d : ℝ) * ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
        calc |gammaInner m d| * (((nuCubic c M : ℝ) / (M : ℝ)) *
              |(∑ q_p ∈ Finset.Icc 1 T_prim, innerK2Term M q_p) - innerK2Complete M|)
            ≤ (1 / (d : ℝ)) * (((C_sub : ℝ) * ((nuCubic c m : ℝ) / (m : ℝ)) *
                ((nuCubic c d : ℝ) / (d : ℝ))) *
                (4 * L ^ (-30 : ℝ) * (d : ℝ) * ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ)))) :=
              mul_le_mul hg_le
                (mul_le_mul hnu_md hk2_bd (abs_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = ((1 / (d : ℝ)) * (d : ℝ)) *
                ((4 * (C_sub : ℝ) * L ^ (-30 : ℝ) *
                  (((nuCubic c m : ℝ) / (m : ℝ)) *
                    ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ)))) *
                  ((nuCubic c d : ℝ) / (d : ℝ))) := by ring
          _ = (4 * (C_sub : ℝ) * L ^ (-30 : ℝ) *
                (((nuCubic c m : ℝ) / (m : ℝ)) *
                  ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ)))) *
                ((nuCubic c d : ℝ) / (d : ℝ)) := by rw [hd_div_1, one_mul]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hd_pt)).trans ?_
      rw [← Finset.mul_sum]
      calc (4 * (C_sub : ℝ) * L ^ (-30 : ℝ) *
              (((nuCubic c m : ℝ) / (m : ℝ)) *
                ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ)))) *
              ∑ d ∈ Finset.Icc 1 T_out, (nuCubic c d : ℝ) / (d : ℝ)
          ≤ (4 * (C_sub : ℝ) * L ^ (-30 : ℝ) *
              (((nuCubic c m : ℝ) / (m : ℝ)) *
                ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ)))) * (61 * C_νi * L) :=
            mul_le_mul_of_nonneg_left hsum_d_nu (by positivity)
        _ = (4 * (C_sub : ℝ) * 61 * C_νi * (L ^ (-30 : ℝ) * L)) *
              (((nuCubic c m : ℝ) / (m : ℝ)) *
                ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = (4 * (C_sub : ℝ) * 61 * C_νi * L ^ (-29 : ℝ)) *
              (((nuCubic c m : ℝ) / (m : ℝ)) *
                ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ))) := by
            have : L ^ (-30 : ℝ) * L = L ^ (-29 : ℝ) := by
              calc L ^ (-30 : ℝ) * L = L ^ (-30 : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = L ^ (-29 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
            rw [this]
    have hm_double :
        (∑ m ∈ Finset.Icc N_lo N_hi,
          ((nuCubic c m : ℝ) / (m : ℝ)) * ∑ r₁ ∈ m.divisors, (r₁ : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        2 * (C_sub : ℝ) * C_32 * C_νi * L := by
      have hsub_m : Finset.Icc N_lo N_hi ⊆ Finset.Icc 1 N_hi :=
        Finset.Icc_subset_Icc hNlo_ge1 le_rfl
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun _ _ _ => by positivity).trans ?_
      simp_rw [Finset.mul_sum]
      let S_pairs := (Finset.Icc 1 N_hi).sigma (fun m => m.divisors)
      rw [← Finset.sum_sigma (f := fun mr : Σ _ : ℕ, ℕ =>
        ((nuCubic c mr.1 : ℝ) / (mr.1 : ℝ)) * (mr.2 : ℝ) ^ (-(1 / 2 : ℝ)))]
      let ψ (mr : Σ _ : ℕ, ℕ) : ℕ × ℕ := (mr.2, mr.1 / mr.2)
      have hψ_mem : ∀ mr ∈ S_pairs, ψ mr ∈ Finset.Icc 1 N_hi ×ˢ Finset.Icc 1 N_hi := by
        intro mr hmr
        obtain ⟨hm_Icc, hr_div⟩ := Finset.mem_sigma.mp hmr
        obtain ⟨hm1, hm_hi⟩ := Finset.mem_Icc.mp hm_Icc
        have hr_pos := Nat.pos_of_mem_divisors hr_div
        have hr_dvd := Nat.dvd_of_mem_divisors hr_div
        have hr_le : mr.2 ≤ mr.1 := Nat.le_of_dvd hm1 hr_dvd
        have hq_pos : 1 ≤ mr.1 / mr.2 := Nat.div_pos hr_le hr_pos
        have hq_le : mr.1 / mr.2 ≤ N_hi := (Nat.div_le_self _ _).trans hm_hi
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le.trans hm_hi⟩, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩⟩
      have hψ_inj : ∀ a ∈ S_pairs, ∀ b ∈ S_pairs, ψ a = ψ b → a = b := by
        rintro ⟨m₁, r₁⟩ ha ⟨m₂, r₂⟩ hb heq
        have hr_eq : r₁ = r₂ := (Prod.mk.inj heq).1
        have hq_eq : m₁ / r₁ = m₂ / r₂ := (Prod.mk.inj heq).2
        subst hr_eq
        have hd₁ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp ha).2
        have hd₂ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hb).2
        have hm_eq : m₁ = m₂ := by
          calc m₁ = (m₁ / r₁) * r₁ := (Nat.div_mul_cancel hd₁).symm
            _ = (m₂ / r₁) * r₁ := by rw [hq_eq]
            _ = m₂ := Nat.div_mul_cancel hd₂
        subst hm_eq; rfl
      have hpt_mr : ∀ mr ∈ S_pairs,
          ((nuCubic c mr.1 : ℝ) / (mr.1 : ℝ)) * (mr.2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            (C_sub : ℝ) * ((nuCubic c (ψ mr).1 : ℝ) / ((ψ mr).1 : ℝ) ^ (3 / 2 : ℝ)) *
              ((nuCubic c (ψ mr).2 : ℝ) / ((ψ mr).2 : ℝ)) := by
        rintro ⟨m, r₁⟩ hmr
        obtain ⟨hm_Icc, hr_div⟩ := Finset.mem_sigma.mp hmr
        have hm1 := (Finset.mem_Icc.mp hm_Icc).1
        have hr_pos := Nat.pos_of_mem_divisors hr_div
        have hr_dvd := Nat.dvd_of_mem_divisors hr_div
        set k := m / r₁
        have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hm1 hr_dvd) hr_pos
        have hmk : r₁ * k = m := Nat.mul_div_cancel' hr_dvd
        have hnu_mk : (nuCubic c m : ℝ) ≤ (C_sub : ℝ) * (nuCubic c r₁ : ℝ) * (nuCubic c k : ℝ) := by
          rw [← hmk]; exact_mod_cast hsub_mul hr_pos hk_pos
        have hr_r_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr hr_pos
        have hm_cast : (m : ℝ) = (r₁ : ℝ) * (k : ℝ) := by exact_mod_cast hmk.symm
        have hr_pow : (r₁ : ℝ) ^ (-(1 / 2 : ℝ)) / (r₁ : ℝ) = 1 / (r₁ : ℝ) ^ (3 / 2 : ℝ) := by
          rw [div_eq_div_iff hr_r_pos.ne' (Real.rpow_pos_of_pos hr_r_pos _).ne', one_mul,
            ← Real.rpow_add hr_r_pos]; norm_num
        dsimp [ψ, k]
        calc ((nuCubic c m : ℝ) / (m : ℝ)) * (r₁ : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ (((C_sub : ℝ) * (nuCubic c r₁ : ℝ) * (nuCubic c k : ℝ)) / ((r₁ : ℝ) * (k : ℝ))) *
                (r₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [hm_cast]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hnu_mk (by positivity)) (by positivity)
          _ = (C_sub : ℝ) * (nuCubic c r₁ : ℝ) * ((r₁ : ℝ) ^ (-(1 / 2 : ℝ)) / (r₁ : ℝ)) *
                ((nuCubic c k : ℝ) / (k : ℝ)) := by ring
          _ = (C_sub : ℝ) * ((nuCubic c r₁ : ℝ) / (r₁ : ℝ) ^ (3 / 2 : ℝ)) *
                ((nuCubic c k : ℝ) / (k : ℝ)) := by rw [hr_pow]; ring
      let g_prod (p : ℕ × ℕ) : ℝ :=
        (C_sub : ℝ) * ((nuCubic c p.1 : ℝ) / (p.1 : ℝ) ^ (3 / 2 : ℝ)) *
          ((nuCubic c p.2 : ℝ) / (p.2 : ℝ))
      have hsum_k : (∑ k ∈ Finset.Icc 1 N_hi, (nuCubic c k : ℝ) / (k : ℝ)) ≤ 2 * C_νi * L := by
        have h1 := hsum_νi (R_lo := (1 : ℝ)) (R_hi := (N_hi : ℝ)) le_rfl (by exact_mod_cast hNhi_ge1)
        simp only [Nat.ceil_one, Nat.floor_natCast, Real.log_one, sub_zero] at h1
        have hlogN : 1 + Real.log (N_hi : ℝ) ≤ 2 * L := by
          have := Real.log_le_log (Nat.cast_pos.mpr hNhi_ge1) (hNhi_le_Whi.trans hWhi_le_B)
          dsimp [L]; linarith
        exact h1.trans (by calc C_νi * (1 + Real.log (N_hi : ℝ)) ≤ C_νi * (2 * L) :=
              mul_le_mul_of_nonneg_left hlogN hCνi_pos.le
          _ = 2 * C_νi * L := by ring)
      calc ∑ mr ∈ S_pairs, ((nuCubic c mr.1 : ℝ) / (mr.1 : ℝ)) * (mr.2 : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ ∑ mr ∈ S_pairs, g_prod (ψ mr) := Finset.sum_le_sum hpt_mr
        _ = ∑ p ∈ S_pairs.image ψ, g_prod p :=
            (Finset.sum_image (fun a ha b hb h => hψ_inj a ha b hb h)).symm
        _ ≤ ∑ p ∈ Finset.Icc 1 N_hi ×ˢ Finset.Icc 1 N_hi, g_prod p :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun p hp => by obtain ⟨mr, hmr, rfl⟩ := Finset.mem_image.mp hp; exact hψ_mem mr hmr)
              (fun _ _ _ => by dsimp [g_prod]; positivity)
        _ = (C_sub : ℝ) * (∑ r₁ ∈ Finset.Icc 1 N_hi, (nuCubic c r₁ : ℝ) / (r₁ : ℝ) ^ (3 / 2 : ℝ)) *
              (∑ k ∈ Finset.Icc 1 N_hi, (nuCubic c k : ℝ) / (k : ℝ)) := by
            dsimp [g_prod]
            rw [Finset.sum_product]
            have hrow : ∀ r₁ ∈ Finset.Icc 1 N_hi,
                (∑ k ∈ Finset.Icc 1 N_hi,
                  (C_sub : ℝ) * ((nuCubic c r₁ : ℝ) / (r₁ : ℝ) ^ (3 / 2 : ℝ)) *
                    ((nuCubic c k : ℝ) / (k : ℝ))) =
                ((C_sub : ℝ) * ((nuCubic c r₁ : ℝ) / (r₁ : ℝ) ^ (3 / 2 : ℝ))) *
                  ∑ k ∈ Finset.Icc 1 N_hi, (nuCubic c k : ℝ) / (k : ℝ) := fun r₁ _ =>
              (Finset.mul_sum _ _ _).symm
            rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
        _ ≤ (C_sub : ℝ) * C_32 * (2 * C_νi * L) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (hsum_32 N_hi hNhi_ge1) hCsub_pos.le)
              hsum_k (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 2 * (C_sub : ℝ) * C_32 * C_νi * L := by ring
    have hL28 : L ^ (-29 : ℝ) * L ≤ 1 := by
      calc L ^ (-29 : ℝ) * L = L ^ (-29 : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (-28 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = 1 := Real.rpow_zero L
    have hsum_m := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm_pt)
    rw [← Finset.mul_sum] at hsum_m
    calc s₀ ^ 2 * |∑ m ∈ Finset.Icc N_lo N_hi,
            (innerBase m * ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
                (((nuCubic c (m * d) : ℝ) / ((m * d : ℕ) : ℝ)) *
                  ∑ q_p ∈ Finset.Icc 1 T_prim, innerK2Term (m * d) q_p) -
              innerBase m * ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
                outerPrimCubicDensity c (m * d))|
        ≤ S ^ 2 * ((4 * (C_sub : ℝ) * 61 * C_νi * L ^ (-29 : ℝ)) *
            (2 * (C_sub : ℝ) * C_32 * C_νi * L)) :=
          mul_le_mul hs0_sq_le
            (hsum_m.trans (mul_le_mul_of_nonneg_left hm_double (by positivity)))
            (abs_nonneg _) (sq_nonneg S)
      _ = 488 * (C_sub : ℝ) ^ 2 * C_32 * C_νi * C_νi * S ^ 2 * (L ^ (-29 : ℝ) * L) := by ring
      _ ≤ 488 * (C_sub : ℝ) ^ 2 * C_32 * C_νi * C_νi * S ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hL28 (by positivity)
      _ ≤ ((C_sub : ℝ) ^ 2 * C_32 * C_νi * C_νi * 1000) * S ^ 2 := by
          have : (0 : ℝ) ≤ (C_sub : ℝ) ^ 2 * C_32 * C_νi * C_νi * S ^ 2 := by positivity
          linarith
  -- Step C: `|S_vol2 - S_vol3|` (`d > T_out` completion via `outer_sieveWeight_completion`)
  have hStepC : |S_vol2 - S_vol3| ≤ (4 * C_out * C_νi) * S ^ 2 := by
    dsimp [S_vol2, S_vol3]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (sq_nonneg s₀)]
    have hm_pt : ∀ m ∈ Finset.Icc N_lo N_hi,
        |(innerBase m * ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d * outerPrimCubicDensity c (m * d)) -
          sieveWeight c m / (m : ℝ)| ≤
        (2 * C_out * L ^ (-30 : ℝ)) * ((nuCubic c m : ℝ) / (m : ℝ)) := by
      intro m hm
      have hm_pos : 1 ≤ m := hNlo_ge1.trans (Finset.mem_Icc.mp hm).1
      calc |(innerBase m * ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d * outerPrimCubicDensity c (m * d)) -
              sieveWeight c m / (m : ℝ)|
          ≤ C_out * ((nuCubic c m : ℝ) / (m : ℝ)) * (T_out : ℝ) ^ (-(1 / 2 : ℝ)) :=
            hout_comp hm_pos hTout_pos
        _ ≤ C_out * ((nuCubic c m : ℝ) / (m : ℝ)) * (2 * L ^ (-30 : ℝ)) :=
            mul_le_mul_of_nonneg_left hTout_rpow (by positivity)
        _ = (2 * C_out * L ^ (-30 : ℝ)) * ((nuCubic c m : ℝ) / (m : ℝ)) := by ring
    have hsum_m := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm_pt)
    rw [← Finset.mul_sum] at hsum_m
    have hsum_m_nu : (∑ m ∈ Finset.Icc N_lo N_hi, (nuCubic c m : ℝ) / (m : ℝ)) ≤ 2 * C_νi * L :=
      (hsum_νi hW_lo1 hW_ord).trans (by
        calc C_νi * (1 + Real.log W_hi - Real.log W_lo) ≤ C_νi * (2 * L) :=
              mul_le_mul_of_nonneg_left hlog_Whi hCνi_pos.le
          _ = 2 * C_νi * L := by ring)
    have hL29 : L ^ (-30 : ℝ) * L ≤ 1 := by
      calc L ^ (-30 : ℝ) * L = L ^ (-30 : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (-29 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = 1 := Real.rpow_zero L
    calc s₀ ^ 2 * |∑ m ∈ Finset.Icc N_lo N_hi,
            ((innerBase m * ∑ d ∈ Finset.Icc 1 T_out,
              gammaInner m d * outerPrimCubicDensity c (m * d)) -
              sieveWeight c m / (m : ℝ))|
        ≤ S ^ 2 * ((2 * C_out * L ^ (-30 : ℝ)) * (2 * C_νi * L)) :=
          mul_le_mul hs0_sq_le
            (hsum_m.trans (mul_le_mul_of_nonneg_left hsum_m_nu (by positivity)))
            (abs_nonneg _) (sq_nonneg S)
      _ = (4 * C_out * C_νi) * S ^ 2 * (L ^ (-30 : ℝ) * L) := by ring
      _ ≤ (4 * C_out * C_νi) * S ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hL29 (by positivity)
      _ = (4 * C_out * C_νi) * S ^ 2 := mul_one _
  -- Step D: `|S_vol3 - S_vol4|` (`m`-sum evaluation via `abs_sum_sieveWeight_div_interval_approx`)
  have hStepD : |S_vol3 - S_vol4| ≤ C_int * S ^ 2 := by
    dsimp [S_vol3, S_vol4]
    rw [logPosRatio_of_le hW_ord,
      show eulerProductAdic c * s₀ ^ 2 * (Real.log W_hi - Real.log W_lo) =
        s₀ ^ 2 * (eulerProductAdic c * (Real.log W_hi - Real.log W_lo)) by ring,
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg s₀), mul_comm]
    exact mul_le_mul (hint_sw hW_lo1 hW_ord) hs0_sq_le (sq_nonneg s₀) hCint_pos.le
  -- Step E: `|S_vol4 - S_target|` (`(S - 1)² → S²`)
  have hStepE : |S_vol4 - S_target| ≤ (128 * eulerProductAdic c) * S ^ 2 := by
    dsimp [S_vol4, S_target]
    have hdiff_s : |s₀ ^ 2 - S ^ 2| ≤ 2 * S := by
      rw [hs0_eq, show (S - 1) ^ 2 - S ^ 2 = -(2 * S - 1) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
      linarith
    have h2S_L : 2 * S * (2 * L) ≤ 128 * S ^ 2 := by
      have hS_ge_L : L ^ 800 / 16 ≤ S := by
        have : L ^ 800 / 16 = L ^ 1200 / (16 * L ^ 400) := by field_simp [hL_pos.ne']
        rw [this]
        exact (div_le_div_of_nonneg_right hY_lo (by positivity)).trans hS_ge_Y
      have h4L_le : 4 * L ≤ 128 * S := by
        calc 4 * L ≤ 4 * L ^ 800 :=
              mul_le_mul_of_nonneg_left
                (by simpa only [pow_one] using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 800))
                (by norm_num)
          _ ≤ 8 * L ^ 800 := by linarith [pow_pos hL_pos 800]
          _ = 128 * (L ^ 800 / 16) := by ring
          _ ≤ 128 * S := mul_le_mul_of_nonneg_left hS_ge_L (by norm_num)
      calc 2 * S * (2 * L) = (4 * L) * S := by ring
        _ ≤ (128 * S) * S := mul_le_mul_of_nonneg_right h4L_le hS_pos.le
        _ = 128 * S ^ 2 := by ring
    have hlog_le : logPosRatio W_lo W_hi ≤ 2 * L := by
      rw [logPosRatio_of_le hW_ord]; linarith
    have hlog_nn : 0 ≤ logPosRatio W_lo W_hi := logPosRatio_nonneg (by linarith) W_hi
    rw [show eulerProductAdic c * s₀ ^ 2 * logPosRatio W_lo W_hi -
          eulerProductAdic c * S ^ 2 * logPosRatio W_lo W_hi =
        eulerProductAdic c * ((s₀ ^ 2 - S ^ 2) * logPosRatio W_lo W_hi) by ring,
      abs_mul, abs_mul, abs_of_pos hκ_pos, abs_of_nonneg hlog_nn]
    calc eulerProductAdic c * (|s₀ ^ 2 - S ^ 2| * logPosRatio W_lo W_hi)
        ≤ eulerProductAdic c * ((2 * S) * (2 * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdiff_s hlog_le hlog_nn (by positivity)) hκ_pos.le
      _ ≤ eulerProductAdic c * (128 * S ^ 2) :=
          mul_le_mul_of_nonneg_left h2S_L hκ_pos.le
      _ = (128 * eulerProductAdic c) * S ^ 2 := by ring
  -- Combine Steps A–E
  have htri : |S_lat - S_target| ≤
      |S_lat - S_vol1| + |S_vol1 - S_vol2| + |S_vol2 - S_vol3| +
        |S_vol3 - S_vol4| + |S_vol4 - S_target| := by
    have hsplit : S_lat - S_target =
        (S_lat - S_vol1) + (S_vol1 - S_vol2) + (S_vol2 - S_vol3) +
          (S_vol3 - S_vol4) + (S_vol4 - S_target) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact abs_add_le _ _
  refine htri.trans ?_
  have hsum5 := add_le_add (add_le_add (add_le_add (add_le_add hStepA hStepB) hStepC) hStepD) hStepE
  refine hsum5.trans ?_
  dsimp [C_box]
  have : 0 ≤ S ^ 2 := sq_nonneg S
  linarith

/-! ### Section 1C: Global Good-Box Window Sieve & Reduction to `boxMainSum` -/

/-- Total logarithmic active-divisor window length on a box with center height `Y`. -/
def boxWLen (B Y : ℝ) : ℝ :=
  logPosRatio (wALo B Y) (wAHi B Y) + logPosRatio (wBLo B Y) (wBHi B Y)

lemma boxWLen_nonneg {B Y : ℝ} (hL : 1 ≤ Real.log B) :
    0 ≤ boxWLen B Y := by
  have hA : 0 < wALo B Y := lt_of_lt_of_le
    (by positivity : (0 : ℝ) < (Real.log B) ^ 240) (le_max_left _ _)
  have hB : 0 < wBLo B Y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact add_nonneg (logPosRatio_nonneg hA _) (logPosRatio_nonneg hB _)

/-- Main 2D Riemann-sum target for `boxCenterSieveSum ch c B`. -/
def boxMainSum (ch : Bool) (c : CubicCoeffs) (B : ℝ) : ℝ :=
  eulerProductAdic c * B *
    ∑ q ∈ goodBoxes c B,
      ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
        chamberKernelSlice ch c (boxSlope B q) *
        boxWLen B (boxYCenter B q)

private lemma divisors_mul_card_le_ls {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    #((a * b).divisors) ≤ #(a.divisors) * #(b.divisors) := by
  let φ (m : ℕ) : ℕ × ℕ := (Nat.gcd a m, m / Nat.gcd a m)
  have hmem : ∀ m ∈ (a * b).divisors, φ m ∈ a.divisors ×ˢ b.divisors := by
    intro m hm
    have hm_pos := Nat.pos_of_mem_divisors hm
    have hm_dvd := Nat.dvd_of_mem_divisors hm
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left a m, by omega⟩,
        Nat.mem_divisors.mpr ⟨(div_gcd_dvd_iff_dvd_mul_ls hm_pos).mpr hm_dvd, by omega⟩⟩
  have hinj : Set.InjOn φ ((a * b).divisors : Set ℕ) := by
    intro m₁ _ m₂ _ heq
    have h1 : Nat.gcd a m₁ = Nat.gcd a m₂ := (Prod.mk.inj heq).1
    have h2 : m₁ / Nat.gcd a m₁ = m₂ / Nat.gcd a m₂ := (Prod.mk.inj heq).2
    calc m₁ = Nat.gcd a m₁ * (m₁ / Nat.gcd a m₁) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right a m₁)).symm
      _ = Nat.gcd a m₂ * (m₂ / Nat.gcd a m₂) := by rw [h2, h1]
      _ = m₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a m₂)
  simpa only [Finset.card_product] using Finset.card_le_card_of_injOn φ hmem hinj

private lemma tau3Nat_eq_sum_div_divisors_ls {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ n.divisors, #((n / m).divisors)) = tau3Nat n := by
  unfold tau3Nat
  refine Finset.sum_bij (fun m _ => n / m)
    (fun m hm => Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm), by omega⟩)
    (fun m₁ hm₁ m₂ hm₂ heq => ?_)
    (fun d hd => ?_)
    (fun _ _ => rfl)
  · have hd₁ := Nat.dvd_of_mem_divisors hm₁
    have hd₂ := Nat.dvd_of_mem_divisors hm₂
    have hq_pos : 1 ≤ n / m₁ :=
      Nat.div_pos (Nat.le_of_dvd hn hd₁) (Nat.pos_of_mem_divisors hm₁)
    apply Nat.eq_of_mul_eq_mul_right hq_pos
    rw [Nat.mul_div_cancel' hd₁, heq, Nat.mul_div_cancel' hd₂]
  · have hd_dvd := Nat.dvd_of_mem_divisors hd
    have hd_pos := Nat.pos_of_mem_divisors hd
    have hq_dvd : (n / d) ∣ n := Nat.div_dvd_of_dvd hd_dvd
    have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
    have hqq : n / (n / d) = d := by
      apply Nat.eq_of_mul_eq_mul_left hq_pos
      rw [Nat.mul_div_cancel' hq_dvd, Nat.div_mul_cancel hd_dvd]
    exact ⟨n / d, Nat.mem_divisors.mpr ⟨hq_dvd, by omega⟩, hqq⟩

private lemma outerZShell_disjoint_two_pow_ls {a₁ a₂ : ℕ} (hne : a₁ ≠ a₂) :
    Disjoint (outerZShell (2 ^ a₁)) (outerZShell (2 ^ a₂)) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨_, h1_lo, h1_hi⟩ := mem_outerZShell.mp hu₁
  obtain ⟨_, h2_lo, h2_hi⟩ := mem_outerZShell.mp hu₂
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · have hp : 2 * 2 ^ a₁ ≤ 2 ^ a₂ := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hlt)
      rwa [pow_succ, mul_comm] at this
    omega
  · exact hne rfl
  · have hp : 2 * 2 ^ a₂ ≤ 2 ^ a₁ := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hgt)
      rwa [pow_succ, mul_comm] at this
    omega

/-- Dyadic summatory bound `∑_{a = 0}^{⌊log₂ ⌊B⌋₊⌋ + 1} ∑_{u ∈ outerZShell (2^a)} τ₃(|f_c(u)|) / H(u)² ≤ C_sh * (log B)³`
for all `B ≥ 16`. -/
private lemma sum_outerZShell_Icc_tau3_div_sq_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_sh : ℝ, 0 < C_sh ∧ ∀ {B : ℝ}, 16 ≤ B →
      (∑ a ∈ Finset.Icc 0 (Nat.log 2 (Nat.floor B) + 1),
        ∑ u ∈ outerZShell (2 ^ a),
          (tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) / (height2 u : ℝ) ^ 2) ≤
        C_sh * (Real.log B) ^ 3 := by
  obtain ⟨C_τ3, hCτ3_pos, hsum_τ3⟩ := sum_tau3_cubic_le hc
  refine ⟨256 * C_τ3, by positivity, fun {B} hB16 => ?_⟩
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  have hlog2 := half_le_log_two_ls
  have hL_ge2 : 2 ≤ L := by
    have h16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hB16
    have h16_eq : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hL_pos : 0 < L := by linarith
  set a_max : ℕ := Nat.log 2 (Nat.floor B) + 1
  have ha_bd : ∀ a ∈ Finset.Icc 0 a_max,
      (∑ u ∈ outerZShell (2 ^ a),
        (tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) / (height2 u : ℝ) ^ 2) ≤
        64 * C_τ3 * L ^ 2 := by
    intro a ha
    have ha_hi : a ≤ a_max := (Finset.mem_Icc.mp ha).2
    have h2a_pos : 1 ≤ 2 * 2 ^ a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2a_le_8B : ((2 * 2 ^ a : ℕ) : ℝ) ≤ 8 * B := by
      rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · norm_num; linarith
      · have hfl_pos : 1 ≤ Nat.floor B := Nat.le_floor (by push_cast; linarith)
        have ha_sub : a - 1 ≤ Nat.log 2 (Nat.floor B) := by dsimp [a_max] at ha_hi; omega
        have hpow_le : 2 ^ (a - 1) ≤ Nat.floor B :=
          (Nat.pow_le_pow_right (by norm_num) ha_sub).trans (Nat.pow_log_le_self 2 (by omega))
        have hmul4 : 2 * 2 ^ a = 4 * 2 ^ (a - 1) := by
          cases a with
          | zero => omega
          | succ n => simp [pow_succ]; ring
        rw [hmul4, Nat.cast_mul, Nat.cast_ofNat]
        have : ((2 ^ (a - 1) : ℕ) : ℝ) ≤ B :=
          (Nat.cast_le.mpr hpow_le).trans (Nat.floor_le hB_pos.le)
        linarith
    have hlog_2a : 1 + Real.log ((2 * 2 ^ a : ℕ) : ℝ) ≤ 4 * L := by
      have h1 : Real.log ((2 * 2 ^ a : ℕ) : ℝ) ≤ Real.log (8 * B) :=
        Real.log_le_log (by exact_mod_cast h2a_pos) h2a_le_8B
      rw [Real.log_mul (by norm_num) hB_pos.ne'] at h1
      have hlog8 : Real.log 8 ≤ L :=
        (Real.log_le_log (by norm_num) (by norm_num : (8 : ℝ) ≤ 16)).trans
          (Real.log_le_log (by norm_num) hB16)
      linarith
    have hu_pt : ∀ u ∈ outerZShell (2 ^ a),
        (tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) / (height2 u : ℝ) ^ 2 ≤
          (1 / ((2 ^ a : ℕ) : ℝ) ^ 2) * (tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) := by
      intro u hu
      have hlo : ((2 ^ a : ℕ) : ℝ) ≤ (height2 u : ℝ) :=
        Nat.cast_le.mpr (mem_outerZShell.mp hu).2.1
      have h2a_r_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
      rw [div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos h2a_r_pos) (pow_le_pow_left₀ h2a_r_pos.le hlo 2))
        (Nat.cast_nonneg _)
    calc ∑ u ∈ outerZShell (2 ^ a),
          (tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) / (height2 u : ℝ) ^ 2
        ≤ ∑ u ∈ outerZShell (2 ^ a),
            (1 / ((2 ^ a : ℕ) : ℝ) ^ 2) * (tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) :=
          Finset.sum_le_sum hu_pt
      _ = (1 / ((2 ^ a : ℕ) : ℝ) ^ 2) *
            ∑ u ∈ outerZShell (2 ^ a), (tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / ((2 ^ a : ℕ) : ℝ) ^ 2) *
            (C_τ3 * ((2 * 2 ^ a : ℕ) : ℝ) ^ 2 *
              (1 + Real.log ((2 * 2 ^ a : ℕ) : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
            (fun _ _ _ => Nat.cast_nonneg _)).trans (hsum_τ3 (2 * 2 ^ a) h2a_pos)
          obtain ⟨hp, _, hhi⟩ := mem_outerZShell.mp hu
          have h1 : u.1.natAbs ≤ 2 * 2 ^ a := (le_max_left _ _).trans hhi.le
          have h2 : u.2.natAbs ≤ 2 * 2 ^ a := (le_max_right _ _).trans hhi.le
          have hi1 : |u.1| ≤ ((2 * 2 ^ a : ℕ) : ℤ) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast h1
          have hi2 : |u.2| ≤ ((2 * 2 ^ a : ℕ) : ℤ) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast h2
          exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hi1),
              Finset.mem_Icc.mpr (abs_le.mp hi2)⟩, hp⟩
      _ ≤ (1 / ((2 ^ a : ℕ) : ℝ) ^ 2) *
            (C_τ3 * (4 * ((2 ^ a : ℕ) : ℝ) ^ 2) * (4 * L) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsq : ((2 * 2 ^ a : ℕ) : ℝ) ^ 2 = 4 * ((2 ^ a : ℕ) : ℝ) ^ 2 := by
            push_cast; ring
          rw [hsq]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀
              (by linarith [Real.log_nonneg (by exact_mod_cast h2a_pos : (1 : ℝ) ≤ ((2 * 2 ^ a : ℕ) : ℝ))])
              hlog_2a 2)
            (by positivity)
      _ = 64 * C_τ3 * L ^ 2 := by
          have h2a_ne : ((2 ^ a : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h2a_ne]; ring
  have hamax_le : ((a_max + 1 : ℕ) : ℝ) ≤ 4 * L := by
    have hfl_pos : 1 ≤ Nat.floor B := Nat.le_floor (by push_cast; linarith)
    have hpow_le : ((2 ^ Nat.log 2 (Nat.floor B) : ℕ) : ℝ) ≤ B :=
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le hB_pos.le)
    have hlog_le : (Nat.log 2 (Nat.floor B) : ℝ) * Real.log 2 ≤ L := by
      have h := Real.log_le_log (by positivity) hpow_le
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    have hn_le : (Nat.log 2 (Nat.floor B) : ℝ) ≤ 2 * L := by
      have hnn : (0 : ℝ) ≤ (Nat.log 2 (Nat.floor B) : ℝ) := Nat.cast_nonneg _
      calc (Nat.log 2 (Nat.floor B) : ℝ)
          = 2 * ((Nat.log 2 (Nat.floor B) : ℝ) * (1 / 2)) := by ring
        _ ≤ 2 * ((Nat.log 2 (Nat.floor B) : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2 hnn) zero_le_two
        _ ≤ 2 * L := mul_le_mul_of_nonneg_left hlog_le zero_le_two
    dsimp [a_max]; push_cast; linarith
  calc ∑ a ∈ Finset.Icc 0 a_max,
        ∑ u ∈ outerZShell (2 ^ a),
          (tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) / (height2 u : ℝ) ^ 2
      ≤ ∑ _a ∈ Finset.Icc 0 a_max, (64 * C_τ3 * L ^ 2) := Finset.sum_le_sum ha_bd
    _ = ((a_max + 1 : ℕ) : ℝ) * (64 * C_τ3 * L ^ 2) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
    _ ≤ (4 * L) * (64 * C_τ3 * L ^ 2) :=
        mul_le_mul_of_nonneg_right hamax_le (by positivity)
    _ = (256 * C_τ3) * L ^ 3 := by ring

/-- Uniform box-weight majorant `(B / Y²) * chamberKernelSlice ch c (boxSlope B q) ≤ 16 * C_slice * B * (log B)^39 / H(z)²`
and height bound `2 ≤ height2 z ≤ ⌊B⌋₊` for every `z ∈ boxFinset B q` (`q ∈ goodBoxes c B`, `B ≥ B0Base c`). -/
private lemma goodBox_weight_and_height_bounds {c : CubicCoeffs} :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ {B : ℝ}, B0Base c ≤ B →
        ∀ (ch : Bool) {q : GridBox}, q ∈ goodBoxes c B →
          ∀ {z : ℤ × ℤ}, z ∈ boxFinset B q →
            (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) ≤
              C_w * B * (Real.log B) ^ 39 / (height2 z : ℝ) ^ 2 ∧
            1 ≤ z.2 ∧ 2 ≤ height2 z ∧ height2 z ≤ Nat.floor B := by
  obtain ⟨C_slice, hCs_pos, hslice_le, _⟩ := exists_chamberKernelSlice_le c
  refine ⟨16 * C_slice, by positivity, fun {B} hB ch {q} hq {z} hz => ?_⟩
  obtain ⟨hL100, _, _⟩ := log_ge_of_B0Base hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  set Y : ℝ := boxYCenter B q
  set u₀ : ℝ := boxSlope B q
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨_, ⟨hY_lo, hY_hi⟩, ⟨hz2_lo, _, _⟩, _, _, _, ⟨hht_lo, hht_hi⟩, _⟩ :=
    goodBox_point_invariants hB hq hz
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  obtain ⟨_, hu0_le, hfu0_ge⟩ := Finset.mem_filter.mp hq
  have hfu0_pos : 0 < |realCubic c u₀ 1| := lt_of_lt_of_le (by positivity) hfu0_ge
  have hfu0_ne : realCubic c u₀ 1 ≠ 0 := abs_pos.mp hfu0_pos
  have hsl_bd : chamberKernelSlice ch c u₀ ≤ C_slice * L ^ 13 := by
    have h1 : |realCubic c u₀ 1| ^ (-2 / 3 : ℝ) ≤ L ^ 8 := by
      calc |realCubic c u₀ 1| ^ (-2 / 3 : ℝ)
          ≤ (L ^ (-12 : ℝ)) ^ (-2 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hfu0_ge (by norm_num)
        _ = L ^ 8 := by
            rw [← Real.rpow_mul hL_pos.le,
              show (-12 : ℝ) * (-2 / 3 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : (max |u₀| 1) ^ (1 / 3 : ℝ) ≤ L ^ 5 := by
      have hmax : max |u₀| 1 ≤ L ^ 15 :=
        (max_le hu0_le (one_le_pow₀ hL1)).trans (pow_le_pow_right₀ hL1 (by norm_num))
      calc (max |u₀| 1) ^ (1 / 3 : ℝ)
          ≤ (L ^ (15 : ℕ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hmax (by norm_num)
        _ = L ^ 5 := by
            rw [← Real.rpow_natCast L 15, ← Real.rpow_mul hL_pos.le,
              show ((15 : ℕ) : ℝ) * (1 / 3 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc chamberKernelSlice ch c u₀
        ≤ C_slice * |realCubic c u₀ 1| ^ (-2 / 3 : ℝ) * (max |u₀| 1) ^ (1 / 3 : ℝ) :=
          hslice_le ch hfu0_ne
      _ ≤ C_slice * L ^ 8 * L ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hCs_pos.le) h2 (by positivity) (by positivity)
      _ = C_slice * L ^ 13 := by ring
  have hL1200_ge4 : (4 : ℝ) ≤ L ^ 1200 :=
    (by linarith : (4 : ℝ) ≤ L ^ 1).trans (pow_le_pow_right₀ hL1 (by norm_num))
  have hz2_ge1 : (1 : ℤ) ≤ z.2 := by
    have : (1 : ℝ) ≤ (z.2 : ℝ) := by linarith
    exact_mod_cast this
  have hZ_ge2 : 2 ≤ height2 z := by
    have : (2 : ℝ) ≤ (height2 z : ℝ) := by linarith
    exact_mod_cast this
  have hZ_pos : (0 : ℝ) < (height2 z : ℝ) := by
    have : (0 : ℕ) < height2 z := by omega
    exact_mod_cast this
  have hY_inv : 1 / Y ^ 2 ≤ 16 * L ^ 26 / (height2 z : ℝ) ^ 2 := by
    have hsq : (height2 z : ℝ) ^ 2 ≤ (4 * L ^ 13 * Y) ^ 2 :=
      pow_le_pow_left₀ hZ_pos.le hht_hi 2
    rw [div_le_div_iff₀ (sq_pos_of_pos hY_pos) (sq_pos_of_pos hZ_pos)]
    linarith [show (4 * L ^ 13 * Y) ^ 2 = 16 * L ^ 26 * Y ^ 2 by ring]
  have hwt : (B / Y ^ 2) * chamberKernelSlice ch c u₀ ≤
      16 * C_slice * B * L ^ 39 / (height2 z : ℝ) ^ 2 := by
    calc (B / Y ^ 2) * chamberKernelSlice ch c u₀
        = B * (1 / Y ^ 2) * chamberKernelSlice ch c u₀ := by ring
      _ ≤ B * (16 * L ^ 26 / (height2 z : ℝ) ^ 2) * (C_slice * L ^ 13) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hY_inv hB_pos.le)
            hsl_bd (chamberKernelSlice_nonneg ch c u₀) (by positivity)
      _ = (16 * C_slice) * B * L ^ 39 / (height2 z : ℝ) ^ 2 := by ring
  have hZ_le_B : height2 z ≤ Nat.floor B := by
    refine Nat.le_floor ?_
    have h4L : 4 * L ^ 13 ≤ L ^ 1200 := by
      have h4 : (4 : ℝ) ≤ L ^ 7 :=
        (by linarith : (4 : ℝ) ≤ L ^ 1).trans (pow_le_pow_right₀ hL1 (by norm_num))
      calc 4 * L ^ 13 ≤ L ^ 7 * L ^ 13 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = L ^ 20 * 1 := by ring
        _ ≤ L ^ 20 * L ^ 1180 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by positivity)
        _ = L ^ 1200 := by ring
    have hsqrt_le : Real.sqrt B ≤ B := by
      have h1B : 1 ≤ Real.sqrt B := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      calc Real.sqrt B = Real.sqrt B * 1 := (mul_one _).symm
        _ ≤ Real.sqrt B * Real.sqrt B := mul_le_mul_of_nonneg_left h1B (Real.sqrt_nonneg B)
        _ = B := Real.mul_self_sqrt hB_pos.le
    calc (height2 z : ℝ) ≤ 4 * L ^ 13 * Y := hht_hi
      _ ≤ 4 * L ^ 13 * (Real.sqrt B / L ^ 1200) :=
          mul_le_mul_of_nonneg_left hY_hi (by positivity)
      _ = Real.sqrt B * (4 * L ^ 13 / L ^ 1200) := by ring
      _ ≤ Real.sqrt B * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hL_pos 1200)).mpr h4L)
            (Real.sqrt_nonneg B)
      _ ≤ B := by rwa [mul_one]
  exact ⟨hwt, hz2_ge1, hZ_ge2, hZ_le_B⟩

set_option maxHeartbeats 800000 in
/-- Unified global good-box window sieve comparison across all `q ∈ goodBoxes c B`:
for any lower/upper window functions `W_lo W_hi : GridBox → ℝ` satisfying `1 ≤ W_lo q` and
`min (W_lo q) (W_hi q) ≤ (boxYCenter B q)^(3/2) / (log B)^750` (specifically `W_hi q ≤ Y^(3/2)/(log B)^750`
whenever `W_lo q ≤ W_hi q`), evaluates `boxWindowInnerSum c B q (W_lo q) (W_hi q)` against
`eulerProductAdic c * (boxSide B q.k : ℝ)² * logPosRatio (W_lo q) (W_hi q)`. -/
private lemma abs_goodBoxes_window_sieve_sub_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_win : ℝ, 0 < C_win ∧
      ∀ (ch : Bool) {B : ℝ}, B0Base c ≤ B →
        ∀ (W_lo W_hi : GridBox → ℝ),
          (∀ q ∈ goodBoxes c B, 1 ≤ W_lo q) →
          (∀ q ∈ goodBoxes c B, W_lo q ≤ W_hi q →
            W_hi q ≤ (boxYCenter B q) ^ (3 / 2 : ℝ) / (Real.log B) ^ 750) →
          |(∑ q ∈ goodBoxes c B,
              (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
                boxWindowInnerSum c B q (W_lo q) (W_hi q)) -
            (∑ q ∈ goodBoxes c B,
              (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
                (eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 * logPosRatio (W_lo q) (W_hi q)))| ≤
            C_win * B * ((Real.log B) ^ (-18 : ℝ) +
              ∑ q ∈ goodBoxes c B,
                ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
                  chamberKernelSlice ch c (boxSlope B q)) := by
  obtain ⟨C_box, hCbox_pos, hbox_approx⟩ := abs_box_truncMoebius_sub_logPosRatio_le hc
  obtain ⟨C_w, hCw_pos, hwt_bd⟩ := goodBox_weight_and_height_bounds (c := c)
  obtain ⟨C_sh, hCsh_pos, hsh_bd⟩ := sum_outerZShell_Icc_tau3_div_sq_le hc
  obtain ⟨C_d8, hCd8_ge1, hd8_bd⟩ := divisors_card_le_rpow_eighth
  obtain ⟨C_lift, hClift_ge1, hlift_bd⟩ := card_cubicRootsMod_lift_le hc
  let C_win : ℝ := 2 * C_w * C_sh + 64 * C_w * C_lift * C_d8 ^ 5 * C_sh + C_box + 1
  refine ⟨C_win, by positivity, fun ch {B} hB W_lo W_hi hW_lo1 hW_hi_ub => ?_⟩
  obtain ⟨hL100, _, _⟩ := log_ge_of_B0Base hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set T_out : ℕ := max 1 (Nat.floor (L ^ 60))
  set T_prim : ℕ := max 1 (Nat.floor (L ^ 180))
  have hTout_pos : 1 ≤ T_out := le_max_left 1 _
  have hTprim_pos : 1 ≤ T_prim := le_max_left 1 _
  have hTout_ge : (1 / 2 : ℝ) * L ^ 60 ≤ (T_out : ℝ) := by
    have h2 : (2 : ℝ) ≤ L ^ 60 :=
      (by linarith : (2 : ℝ) ≤ L ^ 1).trans (pow_le_pow_right₀ hL1 (by norm_num))
    have hlt := (Nat.lt_floor_add_one (L ^ 60)).le
    have hle_T : ((Nat.floor (L ^ 60) : ℕ) : ℝ) ≤ (T_out : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  have hTprim_ge : (1 / 2 : ℝ) * L ^ 180 ≤ (T_prim : ℝ) := by
    have h2 : (2 : ℝ) ≤ L ^ 180 :=
      (by linarith : (2 : ℝ) ≤ L ^ 1).trans (pow_le_pow_right₀ hL1 (by norm_num))
    have hlt := (Nat.lt_floor_add_one (L ^ 180)).le
    have hle_T : ((Nat.floor (L ^ 180) : ℕ) : ℝ) ≤ (T_prim : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  have hTout_inv : 1 / (T_out : ℝ) ≤ 2 * L ^ (-60 : ℝ) := by
    have h1 : 1 / (T_out : ℝ) ≤ 1 / ((1 / 2 : ℝ) * L ^ 60) :=
      one_div_le_one_div_of_le (by positivity) hTout_ge
    refine h1.trans (le_of_eq ?_)
    rw [show (-60 : ℝ) = -((60 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
    field_simp [hL_pos.ne']
  have hTprim_38 : (T_prim : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 2 * L ^ (-(135 / 2 : ℝ)) := by
    calc (T_prim : ℝ) ^ (-(3 / 8 : ℝ))
        ≤ ((1 / 2 : ℝ) * L ^ 180) ^ (-(3 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hTprim_ge (by norm_num)
      _ = (1 / 2 : ℝ) ^ (-(3 / 8 : ℝ)) * (L ^ (180 : ℕ)) ^ (-(3 / 8 : ℝ)) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * L ^ (-(135 / 2 : ℝ)) := by
          have h1 : (L ^ (180 : ℕ)) ^ (-(3 / 8 : ℝ)) = L ^ (-(135 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast L 180, ← Real.rpow_mul hL_pos.le]; norm_num
          have h2 : (1 / 2 : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 2 := by
            have heq : (1 / 2 : ℝ) ^ (-(3 / 8 : ℝ)) = (2 : ℝ) ^ (3 / 8 : ℝ) := by
              rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg_one,
                ← Real.rpow_mul zero_le_two]; norm_num
            rw [heq]
            exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (3 / 8 : ℝ) ≤ 1)).trans
              (Real.rpow_one 2).le
          rw [h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  -- Restrict to ordered boxes `G_ord = (goodBoxes c B).filter (fun q => W_lo q ≤ W_hi q)`
  let G_ord : Finset GridBox := (goodBoxes c B).filter (fun q => W_lo q ≤ W_hi q)
  let wt (q : GridBox) : ℝ := (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q)
  have hwt_nn : ∀ q : GridBox, 0 ≤ wt q := fun q =>
    mul_nonneg (div_nonneg hB_pos.le (sq_nonneg _)) (chamberKernelSlice_nonneg ch c _)
  have hrestrict :
      (∑ q ∈ goodBoxes c B, wt q * boxWindowInnerSum c B q (W_lo q) (W_hi q)) -
        (∑ q ∈ goodBoxes c B,
          wt q * (eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 * logPosRatio (W_lo q) (W_hi q))) =
      ∑ q ∈ G_ord, wt q *
        (boxWindowInnerSum c B q (W_lo q) (W_hi q) -
          eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 * logPosRatio (W_lo q) (W_hi q)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hle : W_lo q ≤ W_hi q
    · simp only [hle, ↓reduceIte]; ring
    · push Not at hle
      simp only [not_le_of_gt hle, ↓reduceIte,
        boxWindowInnerSum_of_lt c B q hle, logPosRatio_of_lt hle, mul_zero, sub_self]
  rw [hrestrict]
  -- Intermediate box sums on `q ∈ G_ord`:
  -- `S_prim q`: `d ≤ T_out` truncated sum over `z ∈ (boxFinset B q).filter IsPrim2`
  -- `S_moeb q`: `d ≤ T_out`, `q_p ≤ T_prim` truncated Möbius sum over `z ∈ boxFinset B q`
  let S_prim (q : GridBox) : ℝ :=
    ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
      ∑ m ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
          (fun m : ℕ => W_lo q ≤ (m : ℝ) ∧ (m : ℝ) ≤ W_hi q),
        innerBase m * ∑ d ∈ (((evalCubic c z.1 z.2).natAbs / m).divisors).filter
            (fun d : ℕ => d ≤ T_out),
          gammaInner m d
  let S_moeb (q : GridBox) : ℝ :=
    ∑ m ∈ Finset.Icc (Nat.ceil (W_lo q)) (Nat.floor (W_hi q)),
      innerBase m * ∑ d ∈ Finset.Icc 1 T_out,
        gammaInner m d * ∑ t ∈ cubicRootsModFinset c (m * d),
          ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
            ((#(((boxFinset B q).filter
                (fun z => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ)
  set a_max : ℕ := Nat.log 2 (Nat.floor B) + 1
  -- Step 1 (`d > T_out` tail across `q ∈ G_ord`)
  have hStep1 :
      |∑ q ∈ G_ord, wt q * (boxWindowInnerSum c B q (W_lo q) (W_hi q) - S_prim q)| ≤
        (2 * C_w * C_sh) * B * L ^ (-18 : ℝ) := by
    have hpt_qz : ∀ q ∈ G_ord, ∀ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
        wt q * |(∑ m ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
              (fun m : ℕ => W_lo q ≤ (m : ℝ) ∧ (m : ℝ) ≤ W_hi q),
            innerSieveComplete m ((evalCubic c z.1 z.2).natAbs / m)) -
          (∑ m ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
              (fun m : ℕ => W_lo q ≤ (m : ℝ) ∧ (m : ℝ) ≤ W_hi q),
            innerBase m * ∑ d ∈ (((evalCubic c z.1 z.2).natAbs / m).divisors).filter
                (fun d : ℕ => d ≤ T_out),
              gammaInner m d)| ≤
          2 * C_w * B * L ^ (-21 : ℝ) *
            ((tau3Nat (evalCubic c z.1 z.2).natAbs : ℝ) / (height2 z : ℝ) ^ 2) := by
      intro q hqG z hz_f
      have hq : q ∈ goodBoxes c B := (Finset.mem_filter.mp hqG).1
      obtain ⟨hz_box, hz_p⟩ := Finset.mem_filter.mp hz_f
      obtain ⟨hwt_z, hz2_ge1, _, _⟩ := hwt_bd hB ch hq hz_box
      set M_z : ℕ := (evalCubic c z.1 z.2).natAbs
      have hMz_pos : 1 ≤ M_z :=
        Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (evalCubic_ne_zero_of_noRatRoot hc
          (fun h0 => by rw [h0] at hz2_ge1; norm_num at hz2_ge1)))
      rw [← Finset.sum_sub_distrib]
      have hm_pt : ∀ m ∈ (M_z.divisors).filter (fun m : ℕ => W_lo q ≤ (m : ℝ) ∧ (m : ℝ) ≤ W_hi q),
          |innerSieveComplete m (M_z / m) -
            innerBase m * ∑ d ∈ ((M_z / m).divisors).filter (fun d : ℕ => d ≤ T_out),
              gammaInner m d| ≤
          (1 / (T_out : ℝ)) * ((#((M_z / m).divisors) : ℕ) : ℝ) := by
        intro m hm
        have hm_pos : 1 ≤ m := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1
        rw [innerSieveComplete_eq_divisor_sum (by omega : m ≠ 0), ← mul_sub,
          abs_mul, abs_of_pos (innerBase_pos m)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (innerBase_le_one m)).trans ?_
        have hsplit_d :
            (∑ d ∈ (M_z / m).divisors, gammaInner m d) -
              (∑ d ∈ ((M_z / m).divisors).filter (fun d : ℕ => d ≤ T_out), gammaInner m d) =
            ∑ d ∈ ((M_z / m).divisors).filter (fun d : ℕ => ¬ (d ≤ T_out)), gammaInner m d :=
          sub_eq_of_eq_add' (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit_d]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ d ∈ ((M_z / m).divisors).filter (fun d : ℕ => ¬ (d ≤ T_out)), |gammaInner m d|
            ≤ ∑ _d ∈ ((M_z / m).divisors).filter (fun d : ℕ => ¬ (d ≤ T_out)), (1 / (T_out : ℝ)) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd_gt : T_out < d := Nat.lt_of_not_le (Finset.mem_filter.mp hd).2
              exact (abs_gammaInner_le_inv m (by omega)).trans
                (one_div_le_one_div_of_le (Nat.cast_pos.mpr hTout_pos)
                  (Nat.cast_le.mpr hd_gt.le))
          _ = ((#(((M_z / m).divisors).filter (fun d : ℕ => ¬ (d ≤ T_out))) : ℕ) : ℝ) *
                (1 / (T_out : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((#((M_z / m).divisors) : ℕ) : ℝ) * (1 / (T_out : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
          _ = (1 / (T_out : ℝ)) * ((#((M_z / m).divisors) : ℕ) : ℝ) := mul_comm _ _
      have hsum_m :
          |∑ m ∈ (M_z.divisors).filter (fun m : ℕ => W_lo q ≤ (m : ℝ) ∧ (m : ℝ) ≤ W_hi q),
            (innerSieveComplete m (M_z / m) -
              innerBase m * ∑ d ∈ ((M_z / m).divisors).filter (fun d : ℕ => d ≤ T_out),
                gammaInner m d)| ≤
          2 * L ^ (-60 : ℝ) * (tau3Nat M_z : ℝ) := by
        refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm_pt)).trans ?_
        rw [← Finset.mul_sum]
        have hsub_div :
            (∑ m ∈ (M_z.divisors).filter (fun m : ℕ => W_lo q ≤ (m : ℝ) ∧ (m : ℝ) ≤ W_hi q),
              ((#((M_z / m).divisors) : ℕ) : ℝ)) ≤ (tau3Nat M_z : ℝ) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
          exact_mod_cast (tau3Nat_eq_sum_div_divisors_ls hMz_pos).le
        exact mul_le_mul hTout_inv hsub_div (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (by positivity)
      calc wt q * |∑ m ∈ (M_z.divisors).filter (fun m : ℕ => W_lo q ≤ (m : ℝ) ∧ (m : ℝ) ≤ W_hi q),
              (innerSieveComplete m (M_z / m) -
                innerBase m * ∑ d ∈ ((M_z / m).divisors).filter (fun d : ℕ => d ≤ T_out),
                  gammaInner m d)|
          ≤ (C_w * B * L ^ 39 / (height2 z : ℝ) ^ 2) * (2 * L ^ (-60 : ℝ) * (tau3Nat M_z : ℝ)) :=
            mul_le_mul hwt_z hsum_m (abs_nonneg _) (by positivity)
        _ = 2 * C_w * B * (L ^ (39 : ℕ) * L ^ (-60 : ℝ)) *
              ((tau3Nat M_z : ℝ) / (height2 z : ℝ) ^ 2) := by ring
        _ = 2 * C_w * B * L ^ (-21 : ℝ) * ((tau3Nat M_z : ℝ) / (height2 z : ℝ) ^ 2) := by
            rw [← Real.rpow_natCast L 39, ← Real.rpow_add hL_pos]; norm_num
    have hdisj_G : (G_ord : Set GridBox).PairwiseDisjoint
        (fun q => (boxFinset B q).filter (fun z => IsPrim2 z)) := by
      intro q₁ hq₁ q₂ hq₂ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (boxFinset_disjoint
          (Finset.mem_of_mem_filter q₁ (Finset.mem_of_mem_filter q₁ hq₁))
          (Finset.mem_of_mem_filter q₂ (Finset.mem_of_mem_filter q₂ hq₂)) hne)
    let U_G := G_ord.biUnion (fun q => (boxFinset B q).filter (fun z => IsPrim2 z))
    have hU_sub : U_G ⊆ (Finset.Icc 0 a_max).biUnion (fun a => outerZShell (2 ^ a)) := by
      intro z hz
      obtain ⟨q, hqG, hz_f⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hz_box, hz_p⟩ := Finset.mem_filter.mp hz_f
      obtain ⟨_, _, hZ_ge2, hZ_le_B⟩ := hwt_bd hB ch (Finset.mem_filter.mp hqG).1 hz_box
      set a := Nat.log 2 (height2 z)
      exact Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_Icc.mpr ⟨Nat.zero_le a,
          (Nat.log_mono_right hZ_le_B).trans (Nat.le_add_right _ 1)⟩,
          mem_outerZShell.mpr ⟨hz_p, Nat.pow_log_le_self 2 (by omega),
            by simpa [pow_succ, mul_comm] using
              Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (height2 z)⟩⟩
    have hdisj_sh : (Finset.Icc 0 a_max : Set ℕ).PairwiseDisjoint
        (fun a => outerZShell (2 ^ a)) := fun _ _ _ _ hne => outerZShell_disjoint_two_pow_ls hne
    calc |∑ q ∈ G_ord, wt q * (boxWindowInnerSum c B q (W_lo q) (W_hi q) - S_prim q)|
        ≤ ∑ q ∈ G_ord, wt q * |boxWindowInnerSum c B q (W_lo q) (W_hi q) - S_prim q| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          rw [abs_mul, abs_of_nonneg (hwt_nn q)]
      _ ≤ ∑ q ∈ G_ord, ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
            2 * C_w * B * L ^ (-21 : ℝ) *
              ((tau3Nat (evalCubic c z.1 z.2).natAbs : ℝ) / (height2 z : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun q hqG => ?_
          dsimp only [boxWindowInnerSum, S_prim]
          rw [← Finset.sum_sub_distrib]
          exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hwt_nn q)).trans
            ((Finset.mul_sum _ _ _).le.trans (Finset.sum_le_sum fun z hz => hpt_qz q hqG z hz))
      _ = (2 * C_w * B * L ^ (-21 : ℝ)) *
            ∑ z ∈ U_G, (tau3Nat (evalCubic c z.1 z.2).natAbs : ℝ) / (height2 z : ℝ) ^ 2 := by
          rw [← Finset.sum_biUnion hdisj_G, ← Finset.mul_sum]
      _ ≤ (2 * C_w * B * L ^ (-21 : ℝ)) *
            ∑ a ∈ Finset.Icc 0 a_max,
              ∑ u ∈ outerZShell (2 ^ a),
                (tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) / (height2 u : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_biUnion hdisj_sh]
          exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun _ _ _ => by positivity
      _ ≤ (2 * C_w * B * L ^ (-21 : ℝ)) * (C_sh * L ^ 3) :=
          mul_le_mul_of_nonneg_left (hsh_bd hB16) (by positivity)
      _ = (2 * C_w * C_sh) * B * (L ^ (-21 : ℝ) * L ^ (3 : ℕ)) := by ring
      _ = (2 * C_w * C_sh) * B * L ^ (-18 : ℝ) := by
          rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL_pos]; norm_num
  -- Step 2 (`1_{IsPrim2 z}` vs `∑_{q_p ≤ T_prim} μ(q_p)` swap across `q ∈ G_ord`)
  have hStep2 :
      |∑ q ∈ G_ord, wt q * (S_prim q - S_moeb q)| ≤
        (64 * C_w * C_lift * C_d8 ^ 5 * C_sh) * B * L ^ (-18 : ℝ) := by
    have hpt_q : ∀ q ∈ G_ord,
        wt q * |S_prim q - S_moeb q| ≤
          ∑ z ∈ (boxFinset B q).filter (fun z => T_prim < Nat.gcd z.1.natAbs z.2.natAbs),
            (C_w * C_lift * C_d8 ^ 5 * B * L ^ 39) *
              ((Nat.gcd z.1.natAbs z.2.natAbs : ℝ) ^ (-(11 / 8 : ℝ)) *
                ((tau3Nat (evalCubic c (z.1 / (Nat.gcd z.1.natAbs z.2.natAbs : ℤ))
                    (z.2 / (Nat.gcd z.1.natAbs z.2.natAbs : ℤ))).natAbs : ℝ) /
                  (height2 (z.1 / (Nat.gcd z.1.natAbs z.2.natAbs : ℤ),
                    z.2 / (Nat.gcd z.1.natAbs z.2.natAbs : ℤ)) : ℝ) ^ 2)) := by
      intro q hqG
      obtain ⟨hq, hW_ord⟩ := Finset.mem_filter.mp hqG
      have hW1 : 1 ≤ W_lo q := hW_lo1 q hq
      set N_lo : ℕ := Nat.ceil (W_lo q)
      set N_hi : ℕ := Nat.floor (W_hi q)
      have hNlo_ge1 : 1 ≤ N_lo :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hW1)).ne'
      -- Rewrite `S_prim q` into `(m, d, t)` sum matching `S_moeb q`
      have hSprim_eq :
          S_prim q =
            ∑ m ∈ Finset.Icc N_lo N_hi,
              innerBase m * ∑ d ∈ Finset.Icc 1 T_out,
                gammaInner m d * ∑ t ∈ cubicRootsModFinset c (m * d),
                  ((#(((boxFinset B q).filter (fun z => IsPrim2 z)).filter
                      (fun z => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ) := by
        dsimp only [S_prim]
        have hz_rew : ∀ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
            (∑ m ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
                (fun m : ℕ => W_lo q ≤ (m : ℝ) ∧ (m : ℝ) ≤ W_hi q),
              innerBase m * ∑ d ∈ (((evalCubic c z.1 z.2).natAbs / m).divisors).filter
                  (fun d : ℕ => d ≤ T_out),
                gammaInner m d) =
            ∑ m ∈ Finset.Icc N_lo N_hi,
              innerBase m * ∑ d ∈ Finset.Icc 1 T_out,
                gammaInner m d *
                  (if ((m * d : ℕ) : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) := by
          intro z hz
          have hz_box := (Finset.mem_filter.mp hz).1
          have hz2_ge1 := (hwt_bd hB ch hq hz_box).2.1
          set M_z := (evalCubic c z.1 z.2).natAbs
          have hMz_ne : M_z ≠ 0 :=
            Int.natAbs_ne_zero.mpr (evalCubic_ne_zero_of_noRatRoot hc
              (fun h0 => by rw [h0] at hz2_ge1; norm_num at hz2_ge1))
          have hm_set :
              (M_z.divisors).filter (fun m : ℕ => W_lo q ≤ (m : ℝ) ∧ (m : ℝ) ≤ W_hi q) =
                (Finset.Icc N_lo N_hi).filter (fun m : ℕ => m ∣ M_z) := by
            ext m
            simp only [Finset.mem_filter, Nat.mem_divisors, hMz_ne, ne_eq, not_false_eq_true,
              and_true, Finset.mem_Icc]
            exact ⟨fun ⟨hdv, h1, h2⟩ => ⟨⟨Nat.ceil_le.mpr h1,
                Nat.le_floor (by exact_mod_cast h2)⟩, hdv⟩,
              fun ⟨⟨h1, h2⟩, hdv⟩ => ⟨hdv, (Nat.le_ceil _).trans (by exact_mod_cast h1),
                (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith))⟩⟩
          rw [hm_set, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm1 : 1 ≤ m := hNlo_ge1.trans (Finset.mem_Icc.mp hm).1
          by_cases hmdv : m ∣ M_z
          · simp only [hmdv, ↓reduceIte]
            congr 1
            have hqm_ne : M_z / m ≠ 0 :=
              (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hMz_ne) hmdv) hm1).ne'
            have hd_set :
                ((M_z / m).divisors).filter (fun d : ℕ => d ≤ T_out) =
                  (Finset.Icc 1 T_out).filter (fun d : ℕ => d ∣ M_z / m) := by
              ext d
              simp only [Finset.mem_filter, Nat.mem_divisors, hqm_ne, ne_eq, not_false_eq_true,
                and_true, Finset.mem_Icc]
              exact ⟨fun ⟨hdv, hle⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hqm_ne),
                  hle⟩, hdv⟩,
                fun ⟨⟨_, hle⟩, hdv⟩ => ⟨hdv, hle⟩⟩
            rw [hd_set, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            have hiff : d ∣ M_z / m ↔ ((m * d : ℕ) : ℤ) ∣ evalCubic c z.1 z.2 := by
              rw [Int.ofNat_dvd_left, ← dvd_and_dvd_div_iff_mul_dvd_ls hm1]
              exact ⟨fun h => ⟨hmdv, h⟩, fun h => h.2⟩
            by_cases hd2 : d ∣ M_z / m
            · rw [ite_eq_left hd2, ite_eq_left (hiff.mp hd2), mul_one]
            · have hnd : ¬ (((m * d : ℕ) : ℤ) ∣ evalCubic c z.1 z.2) := fun h => hd2 (hiff.mpr h)
              rw [ite_eq_right hd2, ite_eq_right hnd, mul_zero]
          · simp only [hmdv, ↓reduceIte]
            have h0 : ∀ d ∈ Finset.Icc 1 T_out,
                gammaInner m d * (if ((m * d : ℕ) : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) = 0 := by
              intro d _
              have hnd : ¬ (((m * d : ℕ) : ℤ) ∣ evalCubic c z.1 z.2) := by
                rw [Int.ofNat_dvd_left, ← dvd_and_dvd_div_iff_mul_dvd_ls hm1]
                exact fun h => hmdv h.1
              rw [ite_eq_right hnd, mul_zero]
            rw [Finset.sum_eq_zero h0, mul_zero]
        rw [Finset.sum_congr rfl hz_rew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := hNlo_ge1.trans (Finset.mem_Icc.mp hm).1
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [← Finset.mul_sum]
        congr 1
        have hcard_eq :
            (∑ x ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
              if ((m * d : ℕ) : ℤ) ∣ evalCubic c x.1 x.2 then (1 : ℝ) else 0) =
            ((#(((boxFinset B q).filter (fun z => IsPrim2 z)).filter
              (fun z => ((m * d : ℕ) : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hcard_eq, card_filter_dvd_evalCubic_eq_sum c (Nat.mul_pos hm1 hd1)
          (fun _ hz => (Finset.mem_filter.mp hz).2), Nat.cast_sum]
      -- Swap `z ∈ boxFinset B q` to the outside of `S_prim q - S_moeb q`
      let moebTail (z : ℤ × ℤ) : ℝ :=
        (if IsPrim2 z then (1 : ℝ) else 0) -
          ∑ q_p ∈ (Finset.Icc 1 T_prim).filter
              (fun q_p : ℕ => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2),
            ((μ q_p : ℤ) : ℝ)
      let zInner (z : ℤ × ℤ) : ℝ :=
        ∑ m ∈ Finset.Icc N_lo N_hi,
          innerBase m * ∑ d ∈ Finset.Icc 1 T_out,
            gammaInner m d *
              ((#((cubicRootsModFinset c (m * d)).filter
                  (fun t : ℕ => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)
      have hdiff_swap :
          S_prim q - S_moeb q =
            ∑ z ∈ boxFinset B q, moebTail z * zInner z := by
        rw [hSprim_eq]
        dsimp only [S_moeb, zInner]
        have hpt_mdt : ∀ (M t : ℕ),
            ((#(((boxFinset B q).filter (fun z => IsPrim2 z)).filter
                (fun z => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ) -
              ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                ((#(((boxFinset B q).filter
                    (fun z => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                    (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ) =
            ∑ z ∈ boxFinset B q,
              if (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2) then moebTail z else 0 := by
          intro M t
          have hc1 :
              ((#(((boxFinset B q).filter (fun z => IsPrim2 z)).filter
                  (fun z => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ) =
              ∑ z ∈ boxFinset B q,
                if (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2) then
                  (if IsPrim2 z then (1 : ℝ) else 0)
                else 0 := by
            rw [Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases h1 : (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2) <;> by_cases h2 : IsPrim2 z <;>
              simp [h1, h2]
          have hc2 :
              ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                ((#(((boxFinset B q).filter
                    (fun z => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                    (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ) =
              ∑ z ∈ boxFinset B q,
                if (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2) then
                  ∑ q_p ∈ (Finset.Icc 1 T_prim).filter
                      (fun q_p : ℕ => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2),
                    ((μ q_p : ℤ) : ℝ)
                else 0 := by
            have hqp_pt : ∀ q_p ∈ Finset.Icc 1 T_prim,
                ((μ q_p : ℤ) : ℝ) *
                  ((#(((boxFinset B q).filter
                      (fun z => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                      (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ) =
                ∑ z ∈ boxFinset B q,
                  if (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2) then
                    (if (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2 then ((μ q_p : ℤ) : ℝ) else 0)
                  else 0 := by
              intro q_p _
              rw [Finset.filter_filter]
              have hcard_r :
                  ((#((boxFinset B q).filter (fun z => ((M : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) ∧
                    ((q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2))) : ℕ) : ℝ) =
                  ∑ z ∈ boxFinset B q,
                    if ((M : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) ∧ ((q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2) then
                      (1 : ℝ)
                    else 0 := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [hcard_r, Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases h1 : (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2) <;>
                by_cases h2 : (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2 <;> simp [h1, h2]
            rw [Finset.sum_congr rfl hqp_pt, Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases h1 : (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2)
            · simp only [h1, ↓reduceIte, Finset.sum_filter]
            · simp [h1]
          rw [hc1, hc2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h1 : (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2) <;> simp [h1, moebTail]
        rw [← Finset.sum_sub_distrib]
        have hm_eq : ∀ m ∈ Finset.Icc N_lo N_hi,
            innerBase m * (∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
              ∑ t ∈ cubicRootsModFinset c (m * d),
                ((#(((boxFinset B q).filter (fun z => IsPrim2 z)).filter
                    (fun z => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)) -
            innerBase m * (∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
              ∑ t ∈ cubicRootsModFinset c (m * d),
                ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                  ((#(((boxFinset B q).filter
                      (fun z => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                      (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ)) =
            ∑ z ∈ boxFinset B q, moebTail z *
              (innerBase m * ∑ d ∈ Finset.Icc 1 T_out, gammaInner m d *
                ((#((cubicRootsModFinset c (m * d)).filter
                    (fun t : ℕ => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)) := by
          intro m _
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          have hd_eq : ∀ d ∈ Finset.Icc 1 T_out,
              gammaInner m d * (∑ t ∈ cubicRootsModFinset c (m * d),
                ((#(((boxFinset B q).filter (fun z => IsPrim2 z)).filter
                    (fun z => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)) -
              gammaInner m d * (∑ t ∈ cubicRootsModFinset c (m * d),
                ∑ q_p ∈ Finset.Icc 1 T_prim, ((μ q_p : ℤ) : ℝ) *
                  ((#(((boxFinset B q).filter
                      (fun z => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))).filter
                      (fun z => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2)) : ℕ) : ℝ)) =
              ∑ z ∈ boxFinset B q, moebTail z *
                (gammaInner m d *
                  ((#((cubicRootsModFinset c (m * d)).filter
                      (fun t : ℕ => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)) := by
            intro d _
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            simp_rw [hpt_mdt (m * d)]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            have ht_sum :
                (∑ t ∈ cubicRootsModFinset c (m * d),
                  if ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2) then moebTail z else 0) =
                moebTail z *
                  ((#((cubicRootsModFinset c (m * d)).filter
                      (fun t : ℕ => ((m * d : ℕ) : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [ht_sum]; ring
          rw [Finset.sum_congr rfl hd_eq, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum]; ring
        rw [Finset.sum_congr rfl hm_eq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum]
      -- Show `moebTail z = 0` whenever `g_z ≤ T_prim`
      have hmoeb_zero : ∀ z ∈ boxFinset B q,
          Nat.gcd z.1.natAbs z.2.natAbs ≤ T_prim → moebTail z = 0 := by
        intro z hz hg_le
        have hz2_ge1 := (hwt_bd hB ch hq hz).2.1
        set g := Nat.gcd z.1.natAbs z.2.natAbs
        have hg_pos : 1 ≤ g :=
          Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) (Int.natAbs_pos.mpr (by omega))
        have hflt : (Finset.Icc 1 T_prim).filter
            (fun q_p : ℕ => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2) = g.divisors := by
          ext q_p
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors,
            show g ≠ 0 by omega, ne_eq, not_false_eq_true, and_true, Int.ofNat_dvd_left]
          constructor
          · rintro ⟨_, h1, h2⟩; exact Nat.dvd_gcd h1 h2
          · intro hdv
            exact ⟨⟨Nat.pos_of_dvd_of_pos hdv hg_pos, (Nat.le_of_dvd hg_pos hdv).trans hg_le⟩,
              hdv.trans (Nat.gcd_dvd_left _ _), hdv.trans (Nat.gcd_dvd_right _ _)⟩
        dsimp [moebTail]
        rw [hflt, sum_moebius_divisors_real_ls hg_pos]
        have hp_iff : IsPrim2 z ↔ g = 1 := Iff.rfl
        by_cases hg1 : g = 1 <;> simp [hp_iff, hg1]
      rw [hdiff_swap, ← Finset.sum_filter_add_sum_filter_not (boxFinset B q)
        (fun z => T_prim < Nat.gcd z.1.natAbs z.2.natAbs)]
      have hzero_le :
          ∑ z ∈ (boxFinset B q).filter (fun z => ¬ (T_prim < Nat.gcd z.1.natAbs z.2.natAbs)),
            moebTail z * zInner z = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        obtain ⟨hz_b, hle⟩ := Finset.mem_filter.mp hz
        rw [hmoeb_zero z hz_b (Nat.le_of_not_lt hle), zero_mul]
      rw [hzero_le, add_zero]
      refine ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hwt_nn q)).trans
        (Finset.mul_sum _ _ _).le).trans ?_
      -- Pointwise bound on `z ∈ boxFinset B q` with `g_z > T_prim`
      refine Finset.sum_le_sum fun z hz_f => ?_
      obtain ⟨hz_box, hg_gt⟩ := Finset.mem_filter.mp hz_f
      obtain ⟨hwt_z, hz2_ge1, _, _⟩ := hwt_bd hB ch hq hz_box
      set g : ℕ := Nat.gcd z.1.natAbs z.2.natAbs
      have hg_pos : 1 ≤ g := by omega
      have hg_gt1 : 1 < g := lt_of_le_of_lt hTprim_pos hg_gt
      have hmoeb_bd : |moebTail z| ≤ ((#(g.divisors) : ℕ) : ℝ) := by
        have hnp : ¬ IsPrim2 z := by change ¬ (g = 1); omega
        dsimp [moebTail]
        rw [ite_eq_right hnp, zero_sub, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsub_g : (Finset.Icc 1 T_prim).filter
            (fun q_p : ℕ => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2) ⊆ g.divisors := by
          intro q_p hqp
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hqp
          rw [Int.ofNat_dvd_left] at h1 h2
          exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h1 h2, by omega⟩
        calc ∑ q_p ∈ (Finset.Icc 1 T_prim).filter
                (fun q_p : ℕ => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2), |((μ q_p : ℤ) : ℝ)|
            ≤ ∑ _q_p ∈ (Finset.Icc 1 T_prim).filter
                (fun q_p : ℕ => (q_p : ℤ) ∣ z.1 ∧ (q_p : ℤ) ∣ z.2), (1 : ℝ) :=
              Finset.sum_le_sum fun q_p _ => abs_moebius_le_one_ls q_p
          _ ≤ ∑ _q_p ∈ g.divisors, (1 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_g fun _ _ _ => zero_le_one
          _ = ((#(g.divisors) : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      -- Primitive quotient `u = (z.1 / g, z.2 / g)`
      set u : ℤ × ℤ := (z.1 / (g : ℤ), z.2 / (g : ℤ))
      have hg_z1 : (g : ℤ) ∣ z.1 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
      have hg_z2 : (g : ℤ) ∣ z.2 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
      have hz1_eq : z.1 = (g : ℤ) * u.1 := (Int.mul_ediv_cancel' hg_z1).symm
      have hz2_eq : z.2 = (g : ℤ) * u.2 := (Int.mul_ediv_cancel' hg_z2).symm
      have hu1_abs : z.1.natAbs = g * u.1.natAbs := by
        have := congrArg Int.natAbs hz1_eq
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have hu2_abs : z.2.natAbs = g * u.2.natAbs := by
        have := congrArg Int.natAbs hz2_eq
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have hu_prim : IsPrim2 u := by
        unfold IsPrim2
        have hmul : g * Nat.gcd u.1.natAbs u.2.natAbs = g * 1 := by
          rw [← Nat.gcd_mul_left, ← hu1_abs, ← hu2_abs, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
      have hht_eq : height2 z = g * height2 u := by
        unfold height2; rw [hu1_abs, hu2_abs, Nat.mul_max_mul_left]
      have hu_ht_pos : 1 ≤ height2 u := height2_pos_of_isPrim2 hu_prim
      set M_u : ℕ := (evalCubic c u.1 u.2).natAbs
      have hMu_pos : 1 ≤ M_u :=
        Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr
          (evalCubic_ne_zero_of_noRatRoot hc
            (fun h0 => by rw [h0] at hu_prim; exact absurd hu_prim (by decide))))
      -- Bound `|zInner z|` via `(m, d) ↦ ((h, M'), m)`
      have hzInner_bd :
          |zInner z| ≤
            C_lift * ((#(g.divisors) : ℕ) : ℝ) ^ 4 * (tau3Nat M_u : ℝ) := by
        dsimp [zInner]
        let rCard (M : ℕ) : ℕ :=
          #((cubicRootsModFinset c M).filter
              (fun t : ℕ => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2)))
        have h1 :
            |∑ m ∈ Finset.Icc N_lo N_hi,
              innerBase m * ∑ d ∈ Finset.Icc 1 T_out,
                gammaInner m d * ((rCard (m * d) : ℕ) : ℝ)| ≤
            ∑ md ∈ (Finset.Icc N_lo N_hi ×ˢ Finset.Icc 1 T_out).filter
                (fun md : ℕ × ℕ => 0 < rCard (md.1 * md.2)),
              ((rCard (md.1 * md.2) : ℕ) : ℝ) := by
          have hm_le : ∀ m ∈ Finset.Icc N_lo N_hi,
              |innerBase m * ∑ d ∈ Finset.Icc 1 T_out,
                gammaInner m d * ((rCard (m * d) : ℕ) : ℝ)| ≤
              ∑ d ∈ Finset.Icc 1 T_out, ((rCard (m * d) : ℕ) : ℝ) := by
            intro m _
            rw [abs_mul, abs_of_pos (innerBase_pos m)]
            refine (mul_le_of_le_one_left (abs_nonneg _) (innerBase_le_one m)).trans ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
            have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            rw [abs_mul, abs_of_nonneg (a := ((rCard (m * d) : ℕ) : ℝ)) (Nat.cast_nonneg _)]
            have hg1 : |gammaInner m d| ≤ 1 :=
              (abs_gammaInner_le_inv m (by omega)).trans
                (div_le_one_of_le₀ (Nat.one_le_cast.mpr hd_pos) (Nat.cast_nonneg d))
            exact mul_le_of_le_one_left (Nat.cast_nonneg _) hg1
          refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm_le)).trans ?_
          rw [← Finset.sum_product']
          refine le_of_eq ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun md _ => ?_
          by_cases hp : 0 < rCard (md.1 * md.2)
          · rw [ite_eq_left hp]
          · have h0 : rCard (md.1 * md.2) = 0 := by omega
            rw [ite_eq_right hp, h0, Nat.cast_zero]
        let S_md := (Finset.Icc N_lo N_hi ×ˢ Finset.Icc 1 T_out).filter
          (fun md : ℕ × ℕ => 0 < rCard (md.1 * md.2))
        let T_tri := (g.divisors ×ˢ M_u.divisors).sigma
          (fun hM : ℕ × ℕ => (hM.2 * hM.1).divisors)
        let ψ_md (md : ℕ × ℕ) : Σ _ : ℕ × ℕ, ℕ :=
          ⟨(Nat.gcd g (md.1 * md.2), (md.1 * md.2) / Nat.gcd g (md.1 * md.2)), md.1⟩
        have hψ_props : ∀ md ∈ S_md,
            ψ_md md ∈ T_tri ∧
            ((rCard (md.1 * md.2) : ℕ) : ℝ) ≤
              C_lift * ((#((Nat.gcd g (md.1 * md.2)).divisors) : ℕ) : ℝ) ^ 2 := by
          intro md hmd
          obtain ⟨hprod, hpos_r⟩ := Finset.mem_filter.mp hmd
          obtain ⟨hm_mem, hd_mem⟩ := Finset.mem_product.mp hprod
          have hm1 : 1 ≤ md.1 := hNlo_ge1.trans (Finset.mem_Icc.mp hm_mem).1
          have hd1 : 1 ≤ md.2 := (Finset.mem_Icc.mp hd_mem).1
          set M := md.1 * md.2
          have hM_pos : 1 ≤ M := Nat.mul_pos hm1 hd1
          set h := Nat.gcd g M
          have hh_pos : 1 ≤ h := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left g M) hg_pos
          set M' := M / h
          have hM'_pos : 1 ≤ M' :=
            Nat.div_pos (Nat.le_of_dvd hM_pos (Nat.gcd_dvd_right g M)) hh_pos
          have hM_eq : M' * h = M := Nat.div_mul_cancel (Nat.gcd_dvd_right g M)
          have hcop_gh : Nat.Coprime (g / h) M' := by
            have h1 := Nat.gcd_div (Nat.gcd_dvd_left g M) (Nat.gcd_dvd_right g M)
            rwa [Nat.div_self hh_pos] at h1
          have hr_sub :
              (cubicRootsModFinset c M).filter
                (fun t : ℕ => (M : ℤ) ∣ (z.1 - (t : ℤ) * z.2)) ⊆
              (cubicRootsModFinset c (M' * h)).filter
                (fun t : ℕ => (M' : ℤ) ∣ (u.1 - (t : ℤ) * u.2)) := by
            intro t ht
            obtain ⟨ht_root, ht_cong⟩ := Finset.mem_filter.mp ht
            refine Finset.mem_filter.mpr ⟨by rwa [hM_eq], ?_⟩
            have hg_eq : ((g / h : ℕ) : ℤ) * (h : ℤ) = (g : ℤ) := by
              exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left g M)
            have hM_eq_z : (M' : ℤ) * (h : ℤ) = (M : ℤ) := by exact_mod_cast hM_eq
            have hcong2 : ((M' : ℤ) * (h : ℤ)) ∣
                ((h : ℤ) * (((g / h : ℕ) : ℤ) * (u.1 - (t : ℤ) * u.2))) := by
              rw [hM_eq_z]
              have hrew : (h : ℤ) * (((g / h : ℕ) : ℤ) * (u.1 - (t : ℤ) * u.2)) =
                  z.1 - (t : ℤ) * z.2 := by
                calc (h : ℤ) * (((g / h : ℕ) : ℤ) * (u.1 - (t : ℤ) * u.2))
                    = (((g / h : ℕ) : ℤ) * (h : ℤ)) * (u.1 - (t : ℤ) * u.2) := by ring
                  _ = (g : ℤ) * (u.1 - (t : ℤ) * u.2) := by rw [hg_eq]
                  _ = z.1 - (t : ℤ) * z.2 := by rw [hz1_eq, hz2_eq]; ring
              rwa [hrew]
            rw [mul_comm (M' : ℤ) (h : ℤ)] at hcong2
            have hcong3 : (M' : ℤ) ∣ ((g / h : ℕ) : ℤ) * (u.1 - (t : ℤ) * u.2) :=
              (Int.mul_dvd_mul_iff_left (by positivity : (h : ℤ) ≠ 0)).mp hcong2
            exact hcop_gh.symm.isCoprime.dvd_of_dvd_mul_left hcong3
          obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hpos_r
          have ht₀' := hr_sub ht₀
          obtain ⟨ht₀_root, ht₀_u⟩ := Finset.mem_filter.mp ht₀'
          have hM'_dvd_rt : (M' : ℤ) ∣ evalCubic c (t₀ : ℤ) 1 := by
            have hM_dvd_rt : ((M' * h : ℕ) : ℤ) ∣ evalCubic c (t₀ : ℤ) 1 := by
              unfold cubicRootsModFinset at ht₀_root
              exact (Finset.mem_filter.mp ht₀_root).2
            exact dvd_trans ⟨(h : ℤ), by push_cast; ring⟩ hM_dvd_rt
          have hM'_dvd_fu : (M' : ℤ) ∣ evalCubic c u.1 u.2 := by
            have h1 := evalCubic_congr_of_dvd_sub c ht₀_u
            have h2 : (M' : ℤ) ∣ u.2 ^ 3 * evalCubic c (t₀ : ℤ) 1 :=
              dvd_mul_of_dvd_right hM'_dvd_rt _
            have h3 := dvd_add h1 h2
            rwa [sub_add_cancel] at h3
          have hM'_mem : M' ∈ M_u.divisors :=
            Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hM'_dvd_fu, by omega⟩
          have hh_mem : h ∈ g.divisors :=
            Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left g M, by omega⟩
          have hm_div : md.1 ∈ (M' * h).divisors :=
            Nat.mem_divisors.mpr ⟨by rw [hM_eq]; exact ⟨md.2, rfl⟩, by rw [hM_eq]; omega⟩
          refine ⟨Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hh_mem, hM'_mem⟩, hm_div⟩, ?_⟩
          exact (Nat.cast_le.mpr (Finset.card_le_card hr_sub)).trans
            (hlift_bd hM'_pos hh_pos hu_prim)
        have hψ_inj : ∀ a ∈ S_md, ∀ b ∈ S_md, ψ_md a = ψ_md b → a = b := by
          rintro ⟨m₁, d₁⟩ ha ⟨m₂, d₂⟩ hb heq
          have hpair_eq : (Nat.gcd g (m₁ * d₁), (m₁ * d₁) / Nat.gcd g (m₁ * d₁)) =
              (Nat.gcd g (m₂ * d₂), (m₂ * d₂) / Nat.gcd g (m₂ * d₂)) :=
            congrArg Sigma.fst heq
          have hm_eq : m₁ = m₂ := by
            have h1 := (Sigma.mk.inj_iff.mp heq).2
            exact eq_of_heq h1
          subst hm_eq
          have hprod_eq : m₁ * d₁ = m₁ * d₂ := by
            calc m₁ * d₁ = ((m₁ * d₁) / Nat.gcd g (m₁ * d₁)) * Nat.gcd g (m₁ * d₁) :=
                  (Nat.div_mul_cancel (Nat.gcd_dvd_right g (m₁ * d₁))).symm
              _ = ((m₁ * d₂) / Nat.gcd g (m₁ * d₂)) * Nat.gcd g (m₁ * d₂) := by
                  rw [(Prod.mk.inj hpair_eq).2, (Prod.mk.inj hpair_eq).1]
              _ = m₁ * d₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right g (m₁ * d₂))
          have hm1_pos : 1 ≤ m₁ :=
            hNlo_ge1.trans (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1).1
          exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hm1_pos hprod_eq)
        refine h1.trans ?_
        let f_tri (x : Σ _ : ℕ × ℕ, ℕ) : ℝ := C_lift * ((#(x.1.1.divisors) : ℕ) : ℝ) ^ 2
        have hClift_nn : 0 ≤ C_lift := (zero_lt_one.trans_le hClift_ge1).le
        calc ∑ md ∈ S_md, ((rCard (md.1 * md.2) : ℕ) : ℝ)
            ≤ ∑ md ∈ S_md, f_tri (ψ_md md) :=
              Finset.sum_le_sum fun md hmd => (hψ_props md hmd).2
          _ = ∑ x ∈ S_md.image ψ_md, f_tri x :=
              (Finset.sum_image (fun a ha b hb h => hψ_inj a ha b hb h)).symm
          _ ≤ ∑ x ∈ T_tri, f_tri x :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun x hx => by obtain ⟨md, hmd, rfl⟩ := Finset.mem_image.mp hx; exact (hψ_props md hmd).1)
                (fun _ _ _ => mul_nonneg hClift_nn (sq_nonneg _))
          _ = ∑ hM ∈ g.divisors ×ˢ M_u.divisors,
                ((#((hM.2 * hM.1).divisors) : ℕ) : ℝ) *
                  (C_lift * ((#(hM.1.divisors) : ℕ) : ℝ) ^ 2) := by
              dsimp only [T_tri, f_tri]
              rw [Finset.sum_sigma]
              refine Finset.sum_congr rfl fun hM _ => ?_
              dsimp only
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ hM ∈ g.divisors ×ˢ M_u.divisors,
                ((( #(hM.2.divisors) : ℕ) : ℝ) * ((#(g.divisors) : ℕ) : ℝ)) *
                  (C_lift * ((#(g.divisors) : ℕ) : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun hM hhM => ?_
              obtain ⟨hh_div, hM'_div⟩ := Finset.mem_product.mp hhM
              have hh_pos := Nat.pos_of_mem_divisors hh_div
              have hM'_pos := Nat.pos_of_mem_divisors hM'_div
              have hh_sub : hM.1.divisors ⊆ g.divisors := fun d hd =>
                Nat.mem_divisors.mpr
                  ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.dvd_of_mem_divisors hh_div), by omega⟩
              have hh_le : ((#(hM.1.divisors) : ℕ) : ℝ) ≤ ((#(g.divisors) : ℕ) : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card hh_sub)
              have hmul_le : ((#((hM.2 * hM.1).divisors) : ℕ) : ℝ) ≤
                  ((#(hM.2.divisors) : ℕ) : ℝ) * ((#(g.divisors) : ℕ) : ℝ) :=
                (Nat.cast_le.mpr (divisors_mul_card_le_ls hM'_pos hh_pos)).trans
                  (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hh_le (Nat.cast_nonneg _))
              exact mul_le_mul hmul_le
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hh_le 2)
                  hClift_nn)
                (mul_nonneg hClift_nn (sq_nonneg _))
                (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ = C_lift * ((#(g.divisors) : ℕ) : ℝ) ^ 4 * (tau3Nat M_u : ℝ) := by
              rw [Finset.sum_product]
              have hrow : ∀ h ∈ g.divisors,
                  (∑ M' ∈ M_u.divisors,
                    (((#(M'.divisors) : ℕ) : ℝ) * ((#(g.divisors) : ℕ) : ℝ)) *
                      (C_lift * ((#(g.divisors) : ℕ) : ℝ) ^ 2)) =
                  (C_lift * ((#(g.divisors) : ℕ) : ℝ) ^ 3) * (tau3Nat M_u : ℝ) := by
                intro _ _
                have hτ : (∑ M' ∈ M_u.divisors, ((#(M'.divisors) : ℕ) : ℝ)) = (tau3Nat M_u : ℝ) := by
                  unfold tau3Nat; push_cast; rfl
                calc _ = ∑ M' ∈ M_u.divisors,
                      (C_lift * ((#(g.divisors) : ℕ) : ℝ) ^ 3) * ((#(M'.divisors) : ℕ) : ℝ) :=
                        Finset.sum_congr rfl fun _ _ => by ring
                  _ = (C_lift * ((#(g.divisors) : ℕ) : ℝ) ^ 3) * (tau3Nat M_u : ℝ) := by
                        rw [← Finset.mul_sum, hτ]
              rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]; ring
      -- Combine `wt q`, `|moebTail z|`, `|zInner z|`, and `#g.divisors ≤ C_d8 * g^(1/8)`
      have hdiv_g5 : ((#(g.divisors) : ℕ) : ℝ) ^ 5 ≤ C_d8 ^ 5 * (g : ℝ) ^ (5 / 8 : ℝ) := by
        calc ((#(g.divisors) : ℕ) : ℝ) ^ 5
            ≤ (C_d8 * (g : ℝ) ^ (1 / 8 : ℝ)) ^ 5 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hd8_bd g hg_pos) 5
          _ = C_d8 ^ 5 * ((g : ℝ) ^ (1 / 8 : ℝ)) ^ (5 : ℕ) := by ring
          _ = C_d8 ^ 5 * (g : ℝ) ^ (5 / 8 : ℝ) := by
              rw [← Real.rpow_natCast ((g : ℝ) ^ (1 / 8 : ℝ)) 5,
                ← Real.rpow_mul (Nat.cast_nonneg g)]; norm_num
      have hg_r_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
      have hg_pow : (g : ℝ) ^ (5 / 8 : ℝ) / (g : ℝ) ^ 2 = (g : ℝ) ^ (-(11 / 8 : ℝ)) := by
        rw [div_eq_iff (sq_pos_of_pos hg_r_pos).ne', ← Real.rpow_natCast (g : ℝ) 2,
          ← Real.rpow_add hg_r_pos]; norm_num
      have hht_sq : (height2 z : ℝ) ^ 2 = (g : ℝ) ^ 2 * (height2 u : ℝ) ^ 2 := by
        rw [hht_eq, Nat.cast_mul]; ring
      rw [abs_mul]
      calc wt q * (|moebTail z| * |zInner z|)
          ≤ (C_w * B * L ^ 39 / (height2 z : ℝ) ^ 2) *
              (((#(g.divisors) : ℕ) : ℝ) *
                (C_lift * ((#(g.divisors) : ℕ) : ℝ) ^ 4 * (tau3Nat M_u : ℝ))) :=
            mul_le_mul hwt_z
              (mul_le_mul hmoeb_bd hzInner_bd (abs_nonneg _) (Nat.cast_nonneg _))
              (by positivity) (by positivity)
        _ = (C_w * C_lift * B * L ^ 39 / (height2 z : ℝ) ^ 2) *
              ((#(g.divisors) : ℕ) : ℝ) ^ 5 * (tau3Nat M_u : ℝ) := by ring
        _ ≤ (C_w * C_lift * B * L ^ 39 / (height2 z : ℝ) ^ 2) *
              (C_d8 ^ 5 * (g : ℝ) ^ (5 / 8 : ℝ)) * (tau3Nat M_u : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv_g5 (by positivity)) (Nat.cast_nonneg _)
        _ = (C_w * C_lift * C_d8 ^ 5 * B * L ^ 39) *
              (((g : ℝ) ^ (5 / 8 : ℝ) / (g : ℝ) ^ 2) *
                ((tau3Nat M_u : ℝ) / (height2 u : ℝ) ^ 2)) := by
            rw [hht_sq]
            have hu_ne : (height2 u : ℝ) ^ 2 ≠ 0 := by positivity
            have hg_ne : (g : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [hu_ne, hg_ne]
        _ = (C_w * C_lift * C_d8 ^ 5 * B * L ^ 39) *
              ((g : ℝ) ^ (-(11 / 8 : ℝ)) *
                ((tau3Nat M_u : ℝ) / (height2 u : ℝ) ^ 2)) := by rw [hg_pow]
    -- Sum Step 2 over `q ∈ G_ord` via injective map `z ↦ (g_z, u_z)`
    have hdisj_G2 : (G_ord : Set GridBox).PairwiseDisjoint
        (fun q => (boxFinset B q).filter (fun z => T_prim < Nat.gcd z.1.natAbs z.2.natAbs)) := by
      intro q₁ hq₁ q₂ hq₂ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (boxFinset_disjoint
          (Finset.mem_of_mem_filter q₁ (Finset.mem_of_mem_filter q₁ hq₁))
          (Finset.mem_of_mem_filter q₂ (Finset.mem_of_mem_filter q₂ hq₂)) hne)
    let U_big := G_ord.biUnion
      (fun q => (boxFinset B q).filter (fun z => T_prim < Nat.gcd z.1.natAbs z.2.natAbs))
    let U_shells := (Finset.Icc 0 a_max).biUnion (fun a => outerZShell (2 ^ a))
    let decom (z : ℤ × ℤ) : ℕ × (ℤ × ℤ) :=
      let g := Nat.gcd z.1.natAbs z.2.natAbs
      (g, (z.1 / (g : ℤ), z.2 / (g : ℤ)))
    have hdecom_mem : ∀ z ∈ U_big,
        decom z ∈ Finset.Icc (T_prim + 1) (Nat.floor B) ×ˢ U_shells := by
      intro z hz
      obtain ⟨q, hqG, hz_f⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hz_box, hg_gt⟩ := Finset.mem_filter.mp hz_f
      obtain ⟨_, hz2_ge1, _, hZ_le_B⟩ := hwt_bd hB ch (Finset.mem_filter.mp hqG).1 hz_box
      set g := Nat.gcd z.1.natAbs z.2.natAbs
      have hg_pos : 1 ≤ g := by omega
      set u : ℤ × ℤ := (z.1 / (g : ℤ), z.2 / (g : ℤ))
      have hz1_eq : z.1 = (g : ℤ) * u.1 :=
        (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))).symm
      have hz2_eq : z.2 = (g : ℤ) * u.2 :=
        (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))).symm
      have hu1_abs : z.1.natAbs = g * u.1.natAbs := by
        have := congrArg Int.natAbs hz1_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have hu2_abs : z.2.natAbs = g * u.2.natAbs := by
        have := congrArg Int.natAbs hz2_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have hu_prim : IsPrim2 u := by
        unfold IsPrim2
        have hmul : g * Nat.gcd u.1.natAbs u.2.natAbs = g * 1 := by
          rw [← Nat.gcd_mul_left, ← hu1_abs, ← hu2_abs, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
      have hht_eq : height2 z = g * height2 u := by
        unfold height2; rw [hu1_abs, hu2_abs, Nat.mul_max_mul_left]
      have hu_ht_pos : 1 ≤ height2 u := height2_pos_of_isPrim2 hu_prim
      have hg_le_B : g ≤ Nat.floor B :=
        (Nat.le_mul_of_pos_right g hu_ht_pos).trans (hht_eq ▸ hZ_le_B)
      have hu_le_B : height2 u ≤ Nat.floor B :=
        (Nat.le_mul_of_pos_left (height2 u) hg_pos).trans (hht_eq ▸ hZ_le_B)
      set a := Nat.log 2 (height2 u)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hg_gt, hg_le_B⟩,
          Finset.mem_biUnion.mpr ⟨a,
            Finset.mem_Icc.mpr ⟨Nat.zero_le a,
              (Nat.log_mono_right hu_le_B).trans (Nat.le_add_right _ 1)⟩,
            mem_outerZShell.mpr ⟨hu_prim, Nat.pow_log_le_self 2 (by omega),
              by simpa [pow_succ, mul_comm] using
                Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (height2 u)⟩⟩⟩
    have hdecom_inj : ∀ z₁ ∈ U_big, ∀ z₂ ∈ U_big, decom z₁ = decom z₂ → z₁ = z₂ := by
      intro z₁ _ z₂ _ heq
      have hg_eq : Nat.gcd z₁.1.natAbs z₁.2.natAbs = Nat.gcd z₂.1.natAbs z₂.2.natAbs :=
        (Prod.mk.inj heq).1
      have hu_eq := (Prod.mk.inj heq).2
      have h1 : z₁.1 = z₂.1 := by
        calc z₁.1 = (Nat.gcd z₁.1.natAbs z₁.2.natAbs : ℤ) *
              (z₁.1 / (Nat.gcd z₁.1.natAbs z₁.2.natAbs : ℤ)) :=
              (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))).symm
          _ = (Nat.gcd z₂.1.natAbs z₂.2.natAbs : ℤ) *
              (z₂.1 / (Nat.gcd z₂.1.natAbs z₂.2.natAbs : ℤ)) := by
              rw [(Prod.mk.inj hu_eq).1, hg_eq]
          _ = z₂.1 := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
      have h2 : z₁.2 = z₂.2 := by
        calc z₁.2 = (Nat.gcd z₁.1.natAbs z₁.2.natAbs : ℤ) *
              (z₁.2 / (Nat.gcd z₁.1.natAbs z₁.2.natAbs : ℤ)) :=
              (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))).symm
          _ = (Nat.gcd z₂.1.natAbs z₂.2.natAbs : ℤ) *
              (z₂.2 / (Nat.gcd z₂.1.natAbs z₂.2.natAbs : ℤ)) := by
              rw [(Prod.mk.inj hu_eq).2, hg_eq]
          _ = z₂.2 := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))
      exact Prod.ext h1 h2
    let F_gu (gu : ℕ × (ℤ × ℤ)) : ℝ :=
      (gu.1 : ℝ) ^ (-(11 / 8 : ℝ)) *
        ((tau3Nat (evalCubic c gu.2.1 gu.2.2).natAbs : ℝ) / (height2 gu.2 : ℝ) ^ 2)
    have hdisj_sh : (Finset.Icc 0 a_max : Set ℕ).PairwiseDisjoint
        (fun a => outerZShell (2 ^ a)) := fun _ _ _ _ hne => outerZShell_disjoint_two_pow_ls hne
    have hsum_gu :
        (∑ z ∈ U_big, F_gu (decom z)) ≤ 64 * C_sh * L ^ (-(129 / 2 : ℝ)) := by
      calc ∑ z ∈ U_big, F_gu (decom z)
          = ∑ gu ∈ U_big.image decom, F_gu gu :=
            (Finset.sum_image (fun a ha b hb h => hdecom_inj a ha b hb h)).symm
        _ ≤ ∑ gu ∈ Finset.Icc (T_prim + 1) (Nat.floor B) ×ˢ U_shells, F_gu gu :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun gu hgu => by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hgu; exact hdecom_mem z hz)
              (fun _ _ _ => by dsimp [F_gu]; positivity)
        _ = (∑ g ∈ Finset.Icc (T_prim + 1) (Nat.floor B), (g : ℝ) ^ (-(11 / 8 : ℝ))) *
              (∑ u ∈ U_shells, (tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) / (height2 u : ℝ) ^ 2) := by
            dsimp [F_gu]
            rw [Finset.sum_product]
            have hrow : ∀ g ∈ Finset.Icc (T_prim + 1) (Nat.floor B),
                (∑ u ∈ U_shells, (g : ℝ) ^ (-(11 / 8 : ℝ)) *
                  ((tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) / (height2 u : ℝ) ^ 2)) =
                (g : ℝ) ^ (-(11 / 8 : ℝ)) *
                  ∑ u ∈ U_shells, (tau3Nat (evalCubic c u.1 u.2).natAbs : ℝ) / (height2 u : ℝ) ^ 2 :=
              fun _ _ => (Finset.mul_sum _ _ _).symm
            rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul]
        _ ≤ (32 * (2 * L ^ (-(135 / 2 : ℝ)))) * (C_sh * L ^ 3) := by
            refine mul_le_mul
              ((sum_rpow_neg_eleven_eighths_tail_le hTprim_pos).trans
                (mul_le_mul_of_nonneg_left hTprim_38 (by norm_num)))
              ?_ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            dsimp [U_shells]; rw [Finset.sum_biUnion hdisj_sh]; exact hsh_bd hB16
        _ = 64 * C_sh * (L ^ (-(135 / 2 : ℝ)) * L ^ (3 : ℕ)) := by ring
        _ = 64 * C_sh * L ^ (-(129 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL_pos]; norm_num
    have hexp_le : L ^ (39 : ℕ) * L ^ (-(129 / 2 : ℝ)) ≤ L ^ (-18 : ℝ) := by
      rw [← Real.rpow_natCast L 39, ← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc |∑ q ∈ G_ord, wt q * (S_prim q - S_moeb q)|
        ≤ ∑ q ∈ G_ord, wt q * |S_prim q - S_moeb q| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          rw [abs_mul, abs_of_nonneg (hwt_nn q)]
      _ ≤ ∑ q ∈ G_ord,
            ∑ z ∈ (boxFinset B q).filter (fun z => T_prim < Nat.gcd z.1.natAbs z.2.natAbs),
              (C_w * C_lift * C_d8 ^ 5 * B * L ^ 39) * F_gu (decom z) :=
          Finset.sum_le_sum hpt_q
      _ = (C_w * C_lift * C_d8 ^ 5 * B * L ^ 39) * ∑ z ∈ U_big, F_gu (decom z) := by
          rw [← Finset.sum_biUnion hdisj_G2, ← Finset.mul_sum]
      _ ≤ (C_w * C_lift * C_d8 ^ 5 * B * L ^ 39) * (64 * C_sh * L ^ (-(129 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_gu (by positivity)
      _ = (64 * C_w * C_lift * C_d8 ^ 5 * C_sh) * B *
            (L ^ (39 : ℕ) * L ^ (-(129 / 2 : ℝ))) := by ring
      _ ≤ (64 * C_w * C_lift * C_d8 ^ 5 * C_sh) * B * L ^ (-18 : ℝ) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  -- Step 3 (box congruence sieve on `q ∈ G_ord`)
  have hStep3 :
      |∑ q ∈ G_ord, wt q *
          (S_moeb q - eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 * logPosRatio (W_lo q) (W_hi q))| ≤
        C_box * B *
          ∑ q ∈ goodBoxes c B,
            ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
              chamberKernelSlice ch c (boxSlope B q) := by
    have hq_pt3 : ∀ q ∈ G_ord,
        |wt q * (S_moeb q - eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 * logPosRatio (W_lo q) (W_hi q))| ≤
          wt q * (C_box * (boxSide B q.k : ℝ) ^ 2) := by
      intro q hqG
      obtain ⟨hq, hord⟩ := Finset.mem_filter.mp hqG
      rw [abs_mul, abs_of_nonneg (hwt_nn q)]
      exact mul_le_mul_of_nonneg_left
        (hbox_approx hB hq (hW_lo1 q hq) hord (hW_hi_ub q hq hord))
        (hwt_nn q)
    calc |∑ q ∈ G_ord, wt q *
            (S_moeb q - eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 * logPosRatio (W_lo q) (W_hi q))|
        ≤ ∑ q ∈ G_ord, wt q * (C_box * (boxSide B q.k : ℝ) ^ 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hq_pt3)
      _ ≤ ∑ q ∈ goodBoxes c B, wt q * (C_box * (boxSide B q.k : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun q _ _ => mul_nonneg (hwt_nn q) (by positivity))
      _ = C_box * B *
            ∑ q ∈ goodBoxes c B,
              ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
                chamberKernelSlice ch c (boxSlope B q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          dsimp [wt]; ring
  -- Combine Steps 1, 2, 3
  have hsplit3 :
      (∑ q ∈ G_ord, wt q *
        (boxWindowInnerSum c B q (W_lo q) (W_hi q) -
          eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 * logPosRatio (W_lo q) (W_hi q))) =
      (∑ q ∈ G_ord, wt q * (boxWindowInnerSum c B q (W_lo q) (W_hi q) - S_prim q)) +
        (∑ q ∈ G_ord, wt q * (S_prim q - S_moeb q)) +
        (∑ q ∈ G_ord, wt q *
          (S_moeb q - eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 * logPosRatio (W_lo q) (W_hi q))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hsplit3]
  have htri :
      |(∑ q ∈ G_ord, wt q * (boxWindowInnerSum c B q (W_lo q) (W_hi q) - S_prim q)) +
          (∑ q ∈ G_ord, wt q * (S_prim q - S_moeb q)) +
          (∑ q ∈ G_ord, wt q *
            (S_moeb q - eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 * logPosRatio (W_lo q) (W_hi q)))| ≤
      (2 * C_w * C_sh) * B * L ^ (-18 : ℝ) +
        (64 * C_w * C_lift * C_d8 ^ 5 * C_sh) * B * L ^ (-18 : ℝ) +
        C_box * B *
          ∑ q ∈ goodBoxes c B,
            ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
              chamberKernelSlice ch c (boxSlope B q) :=
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hStep1 hStep2) hStep3)
  refine htri.trans ?_
  have hS_nn : 0 ≤ ∑ q ∈ goodBoxes c B,
      ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
        chamberKernelSlice ch c (boxSlope B q) :=
    Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) (chamberKernelSlice_nonneg ch c _)
  have hBL_nn : 0 ≤ B * L ^ (-18 : ℝ) := by positivity
  have hBS_nn : 0 ≤ B * ∑ q ∈ goodBoxes c B,
      ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
        chamberKernelSlice ch c (boxSlope B q) := mul_nonneg hB_pos.le hS_nn
  have hexp_C :
      C_win * B * (L ^ (-18 : ℝ) +
        ∑ q ∈ goodBoxes c B,
          ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
            chamberKernelSlice ch c (boxSlope B q)) =
      (2 * C_w * C_sh) * B * L ^ (-18 : ℝ) +
        (64 * C_w * C_lift * C_d8 ^ 5 * C_sh) * B * L ^ (-18 : ℝ) +
        C_box * B *
          (∑ q ∈ goodBoxes c B,
            ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
              chamberKernelSlice ch c (boxSlope B q)) +
        (C_box + 1) * (B * L ^ (-18 : ℝ)) +
        (2 * C_w * C_sh + 64 * C_w * C_lift * C_d8 ^ 5 * C_sh + 1) *
          (B * ∑ q ∈ goodBoxes c B,
            ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
              chamberKernelSlice ch c (boxSlope B q)) := by
    dsimp [C_win]; ring
  have hex1 : 0 ≤ (C_box + 1) * (B * L ^ (-18 : ℝ)) := by positivity
  have hex2 : 0 ≤ (2 * C_w * C_sh + 64 * C_w * C_lift * C_d8 ^ 5 * C_sh + 1) *
      (B * ∑ q ∈ goodBoxes c B,
        ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
          chamberKernelSlice ch c (boxSlope B q)) := by positivity
  rw [hexp_C]
  linarith

/-- Global outer box sieve reduction from `boxCenterSieveSum ch c B` to `boxMainSum ch c B`. -/
theorem abs_boxCenterSieveSum_sub_boxMainSum_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_s1 : ℝ, 0 < C_s1 ∧
      ∀ (ch : Bool) {B : ℝ}, B0Base c ≤ B →
        |boxCenterSieveSum ch c B - boxMainSum ch c B| ≤
          C_s1 * B * ((Real.log B) ^ (-18 : ℝ) +
            ∑ q ∈ goodBoxes c B,
              ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
                chamberKernelSlice ch c (boxSlope B q)) := by
  obtain ⟨C_win, hCwin_pos, hwin⟩ := abs_goodBoxes_window_sieve_sub_le hc
  refine ⟨2 * C_win, by positivity, fun ch {B} hB => ?_⟩
  obtain ⟨hL100, _, _⟩ := log_ge_of_B0Base hB
  have hL1 : 1 ≤ Real.log B := by linarith
  have hA := hwin ch hB
    (fun q => wALo B (boxYCenter B q))
    (fun q => wAHi B (boxYCenter B q))
    (fun q _ => (one_le_pow₀ hL1).trans (le_max_left _ _))
    (fun _ _ _ => le_rfl)
  have hB_win := hwin ch hB
    (fun q => wBLo B (boxYCenter B q))
    (fun q => wBHi B (boxYCenter B q))
    (fun _ _ => le_max_left 1 _)
    (fun _ _ _ => min_le_left _ _)
  have hdecomp :
      boxCenterSieveSum ch c B - boxMainSum ch c B =
        ((∑ q ∈ goodBoxes c B,
            (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
              boxWindowInnerSum c B q (wALo B (boxYCenter B q)) (wAHi B (boxYCenter B q))) -
          (∑ q ∈ goodBoxes c B,
            (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
              (eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 *
                logPosRatio (wALo B (boxYCenter B q)) (wAHi B (boxYCenter B q))))) +
        ((∑ q ∈ goodBoxes c B,
            (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
              boxWindowInnerSum c B q (wBLo B (boxYCenter B q)) (wBHi B (boxYCenter B q))) -
          (∑ q ∈ goodBoxes c B,
            (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
              (eulerProductAdic c * (boxSide B q.k : ℝ) ^ 2 *
                logPosRatio (wBLo B (boxYCenter B q)) (wBHi B (boxYCenter B q))))) := by
    rw [boxCenterSieveSum_eq_add_windows ch hc hB]
    unfold boxMainSum boxWLen
    conv_lhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    conv_rhs => rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hdecomp]
  calc _ ≤ C_win * B * ((Real.log B) ^ (-18 : ℝ) +
            ∑ q ∈ goodBoxes c B,
              ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
                chamberKernelSlice ch c (boxSlope B q)) +
          C_win * B * ((Real.log B) ^ (-18 : ℝ) +
            ∑ q ∈ goodBoxes c B,
              ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
                chamberKernelSlice ch c (boxSlope B q)) :=
        (abs_add_le _ _).trans (add_le_add hA hB_win)
    _ = (2 * C_win) * B * ((Real.log B) ^ (-18 : ℝ) +
          ∑ q ∈ goodBoxes c B,
            ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
              chamberKernelSlice ch c (boxSlope B q)) := by ring

/-! ### Section 2: 2D Midpoint Riemann Sum & Pentagon Integral (`5 / 24`) -/

private lemma abs_max_sub_max_le_ls (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  rw [abs_le]; constructor
  · have h : max a₂ b₂ ≤ max a₁ b₁ + (|a₁ - a₂| + |b₁ - b₂|) :=
      max_le
        (by linarith [neg_le_abs (a₁ - a₂), le_max_left a₁ b₁, abs_nonneg (b₁ - b₂)])
        (by linarith [neg_le_abs (b₁ - b₂), le_max_right a₁ b₁, abs_nonneg (a₁ - a₂)])
    linarith
  · have h : max a₁ b₁ ≤ max a₂ b₂ + (|a₁ - a₂| + |b₁ - b₂|) :=
      max_le
        (by linarith [le_abs_self (a₁ - a₂), le_max_left a₂ b₂, abs_nonneg (b₁ - b₂)])
        (by linarith [le_abs_self (b₁ - b₂), le_max_right a₂ b₂, abs_nonneg (a₁ - a₂)])
    linarith

private lemma abs_min_sub_min_le_ls (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have h : min a₁ b₁ - min a₂ b₂ = -(max (-a₁) (-b₁) - max (-a₂) (-b₂)) := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [h, abs_neg]
  refine (abs_max_sub_max_le_ls (-a₁) (-b₁) (-a₂) (-b₂)).trans (le_of_eq ?_)
  rw [show -a₁ - -a₂ = -(a₁ - a₂) by ring, show -b₁ - -b₂ = -(b₁ - b₂) by ring,
    abs_neg, abs_neg]

private lemma integrable_chamberKernelSlice (ch : Bool) {c : CubicCoeffs} (hc : NoRatRoot c) :
    Integrable (chamberKernelSlice ch c) := by
  have hpk := integrable_pairKernel hc
  cases ch
  · exact hpk.integral_prod_left
  · exact hpk.integral_prod_right

private lemma integrable_max_abs_one_inv_sq_ls :
    Integrable (fun u' : ℝ => (max |u'| 1) ^ (-2 : ℝ)) := by
  have hcont : Continuous (fun u' : ℝ => (max |u'| 1) ^ (-2 : ℝ)) :=
    Continuous.rpow_const ((continuous_abs).max continuous_const)
      (fun _ => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))))
  have hIcc : IntegrableOn (fun u' : ℝ => (max |u'| 1) ^ (-2 : ℝ)) (Set.Icc (-1 : ℝ) 1) :=
    hcont.integrableOn_Icc
  have hIoi : IntegrableOn (fun u' : ℝ => (max |u'| 1) ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
      (fun u' hu' => ?_) measurableSet_Ioi
    have h1 : 1 ≤ |u'| := le_trans (le_of_lt hu') (le_abs_self _)
    rw [max_eq_left h1, abs_of_pos (zero_lt_one.trans hu')]
  have hIio : IntegrableOn (fun u' : ℝ => (max |u'| 1) ^ (-2 : ℝ)) (Set.Iio (-1 : ℝ)) := by
    have hneg : IntegrableOn (fun t : ℝ => (-t) ^ (-2 : ℝ)) (Set.Iio (-1 : ℝ)) := by
      have himg : (- ·) '' (Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
        ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
      rw [← himg]
      refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
        (fun t : ℝ => (-t) ^ (-2 : ℝ))).mpr ?_
      simpa using integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    refine hneg.congr_fun (fun t ht => ?_) measurableSet_Iio
    have ht1 : t < -1 := ht
    rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
  have huniv : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 : Set ℝ) = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge t (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union hIcc).union hIoi

private lemma abs_pairDenom_affine_sub_le_ls (c : CubicCoeffs) {x₁ y₁ x₂ y₂ M : ℝ}
    (hM : 1 ≤ M) (hx₁ : |x₁| ≤ M) (hy₁ : |y₁| ≤ M) (hx₂ : |x₂| ≤ M) (hy₂ : |y₂| ≤ M) :
    |pairDenom c (x₁, 1) (y₁, 1) - pairDenom c (x₂, 1) (y₂, 1)| ≤
      32 * coeffSum c * M ^ 3 * (|x₁ - x₂| + |y₁ - y₂|) := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hK1 : 1 ≤ coeffSum c := one_le_coeffSum c
  have hK_pos : 0 < coeffSum c := coeffSum_pos c
  have hM2_ge1 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hM_le_M2 : M ≤ M ^ 2 := by
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * M := mul_le_mul_of_nonneg_left hM hM_pos.le
      _ = M ^ 2 := (sq M).symm
  have hM2_le_M3 : M ^ 2 ≤ M ^ 3 := by
    calc M ^ 2 = M ^ 2 * 1 := (mul_one _).symm
      _ ≤ M ^ 2 * M := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = M ^ 3 := by ring
  let A (x y : ℝ) : ℝ := |y - x| * max |x| 1
  let Q (x y : ℝ) : ℝ :=
    y * x ^ 2 + ((c.a1 : ℝ) * x ^ 2 + (c.a2 : ℝ) * x * 1 + (c.a3 : ℝ) * 1 ^ 2)
  let F (x y : ℝ) : ℝ := max (A x y) |Q x y|
  let G (y : ℝ) : ℝ := max |y| 1
  have hpd : ∀ x y : ℝ, pairDenom c (x, 1) (y, 1) = F x y * G y := by
    intro x y; unfold pairDenom; simp [F, A, Q, G]
  rw [hpd x₁ y₁, hpd x₂ y₂]
  have hG_le : ∀ {y : ℝ}, |y| ≤ M → 0 ≤ G y ∧ G y ≤ M := fun hy =>
    ⟨le_trans zero_le_one (le_max_right _ _), max_le hy hM⟩
  have hG_diff : |G y₁ - G y₂| ≤ |y₁ - y₂| := by
    have h1 := abs_max_sub_max_le_ls |y₁| 1 |y₂| 1
    rw [sub_self, abs_zero, add_zero] at h1
    exact h1.trans (abs_abs_sub_abs_le y₁ y₂)
  have hA_le : ∀ {x y : ℝ}, |x| ≤ M → |y| ≤ M → A x y ≤ 2 * coeffSum c * M ^ 3 := by
    intro x y hx hy
    have h1 : |y - x| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
    calc A x y ≤ (2 * M) * M :=
          mul_le_mul h1 (max_le hx hM) (le_trans zero_le_one (le_max_right _ _)) (by positivity)
      _ = 2 * 1 * M ^ 2 := by ring
      _ ≤ 2 * coeffSum c * M ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK1 (by norm_num)) hM2_le_M3
            (by positivity) (by positivity)
  have hQ_le : ∀ {x y : ℝ}, |x| ≤ M → |y| ≤ M → |Q x y| ≤ 2 * coeffSum c * M ^ 3 := by
    intro x y hx hy
    have hx2 : |x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h1 : |y * x ^ 2| ≤ M ^ 3 := by
      rw [abs_mul, abs_pow]
      calc |y| * |x| ^ 2 ≤ M * M ^ 2 := mul_le_mul hy hx2 (by positivity) hM_pos.le
        _ = M ^ 3 := by ring
    have h2 : |(c.a1 : ℝ) * x ^ 2 + (c.a2 : ℝ) * x * 1 + (c.a3 : ℝ) * 1 ^ 2| ≤
        coeffSum c * M ^ 3 := by
      calc |(c.a1 : ℝ) * x ^ 2 + (c.a2 : ℝ) * x * 1 + (c.a3 : ℝ) * 1 ^ 2|
          ≤ |(c.a1 : ℝ) * x ^ 2| + |(c.a2 : ℝ) * x * 1| + |(c.a3 : ℝ) * 1 ^ 2| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |(c.a1 : ℝ)| * |x| ^ 2 + |(c.a2 : ℝ)| * |x| + |(c.a3 : ℝ)| := by
            simp [abs_mul, abs_pow]
        _ ≤ |(c.a1 : ℝ)| * M ^ 3 + |(c.a2 : ℝ)| * M ^ 3 + |(c.a3 : ℝ)| * M ^ 3 :=
            add_le_add
              (add_le_add
                (mul_le_mul_of_nonneg_left (hx2.trans hM2_le_M3) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (hx.trans (hM_le_M2.trans hM2_le_M3)) (abs_nonneg _)))
              (by
                calc |(c.a3 : ℝ)| = |(c.a3 : ℝ)| * 1 := (mul_one _).symm
                  _ ≤ |(c.a3 : ℝ)| * M ^ 3 :=
                      mul_le_mul_of_nonneg_left (hM2_ge1.trans hM2_le_M3) (abs_nonneg _))
        _ = (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * M ^ 3 := by ring
        _ ≤ coeffSum c * M ^ 3 :=
            mul_le_mul_of_nonneg_right (by unfold coeffSum; linarith) (by positivity)
    calc |Q x y| ≤ |y * x ^ 2| + |(c.a1 : ℝ) * x ^ 2 + (c.a2 : ℝ) * x * 1 + (c.a3 : ℝ) * 1 ^ 2| :=
          abs_add_le _ _
      _ ≤ 1 * M ^ 3 + coeffSum c * M ^ 3 := by rw [one_mul]; exact add_le_add h1 h2
      _ ≤ coeffSum c * M ^ 3 + coeffSum c * M ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_right hK1 (by positivity)) le_rfl
      _ = 2 * coeffSum c * M ^ 3 := by ring
  have hF_le : F x₂ y₂ ≤ 2 * coeffSum c * M ^ 3 := max_le (hA_le hx₂ hy₂) (hQ_le hx₂ hy₂)
  have hA_diff : |A x₁ y₁ - A x₂ y₂| ≤ 4 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|) := by
    have hsplit : A x₁ y₁ - A x₂ y₂ =
        (|y₁ - x₁| - |y₂ - x₂|) * max |x₁| 1 + |y₂ - x₂| * (max |x₁| 1 - max |x₂| 1) := by
      dsimp only [A]; ring
    have hd1 : |(|y₁ - x₁| - |y₂ - x₂|)| ≤ |x₁ - x₂| + |y₁ - y₂| := by
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rw [show (y₁ - x₁) - (y₂ - x₂) = (y₁ - y₂) + (x₂ - x₁) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_sub_comm x₂ x₁]; linarith
    have hd2 : |max |x₁| 1 - max |x₂| 1| ≤ |x₁ - x₂| := by
      have hm := abs_max_sub_max_le_ls |x₁| 1 |x₂| 1
      rw [sub_self, abs_zero, add_zero] at hm
      exact hm.trans (abs_abs_sub_abs_le x₁ x₂)
    have hyx2 : |y₂ - x₂| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
    rw [hsplit]
    calc |(|y₁ - x₁| - |y₂ - x₂|) * max |x₁| 1 + |y₂ - x₂| * (max |x₁| 1 - max |x₂| 1)|
        ≤ |(|y₁ - x₁| - |y₂ - x₂|) * max |x₁| 1| + |(|y₂ - x₂| * (max |x₁| 1 - max |x₂| 1))| :=
          abs_add_le _ _
      _ = |(|y₁ - x₁| - |y₂ - x₂|)| * max |x₁| 1 + |y₂ - x₂| * |max |x₁| 1 - max |x₂| 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (le_trans zero_le_one (le_max_right |x₁| 1)), abs_abs]
      _ ≤ (|x₁ - x₂| + |y₁ - y₂|) * M + (2 * M) * |x₁ - x₂| :=
          add_le_add
            (mul_le_mul hd1 (max_le hx₁ hM) (by positivity) (by positivity))
            (mul_le_mul hyx2 hd2 (abs_nonneg _) (by positivity))
      _ ≤ 4 * 1 * M * (|x₁ - x₂| + |y₁ - y₂|) := by
          have : 0 ≤ M * |y₁ - y₂| := mul_nonneg hM_pos.le (abs_nonneg _)
          have : 0 ≤ M * |x₁ - x₂| := mul_nonneg hM_pos.le (abs_nonneg _)
          linarith
      _ ≤ 4 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hK1 (by norm_num)) hM_le_M2
              hM_pos.le (by positivity))
            (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hQ_diff : |Q x₁ y₁ - Q x₂ y₂| ≤ 6 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|) := by
    have hsplit : Q x₁ y₁ - Q x₂ y₂ =
        (y₁ - y₂) * x₁ ^ 2 +
          (x₁ - x₂) * (y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ)) := by
      dsimp only [Q]; ring
    have hx1_sq : |x₁ ^ 2| ≤ coeffSum c * M ^ 2 := by
      rw [abs_pow]
      calc |x₁| ^ 2 = 1 * |x₁| ^ 2 := (one_mul _).symm
        _ ≤ coeffSum c * M ^ 2 :=
            mul_le_mul hK1 (pow_le_pow_left₀ (abs_nonneg _) hx₁ 2) (by positivity) hK_pos.le
    have hcoef2 : |y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ)| ≤
        5 * coeffSum c * M ^ 2 := by
      have hxx : |x₁ + x₂| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
      have ha1 : |(c.a1 : ℝ)| ≤ coeffSum c := by
        unfold coeffSum; linarith [abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
      have ha2 : |(c.a2 : ℝ)| ≤ coeffSum c := by
        unfold coeffSum; linarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a3 : ℝ)]
      calc |y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ)|
          ≤ |y₂ * (x₁ + x₂)| + |(c.a1 : ℝ) * (x₁ + x₂)| + |(c.a2 : ℝ)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |y₂| * |x₁ + x₂| + |(c.a1 : ℝ)| * |x₁ + x₂| + |(c.a2 : ℝ)| := by
            simp [abs_mul]
        _ ≤ M * (2 * M) + coeffSum c * (2 * M) + coeffSum c :=
            add_le_add
              (add_le_add
                (mul_le_mul hy₂ hxx (abs_nonneg _) hM_pos.le)
                (mul_le_mul ha1 hxx (abs_nonneg _) hK_pos.le))
              ha2
        _ ≤ 2 * coeffSum c * M ^ 2 + 2 * coeffSum c * M ^ 2 + coeffSum c * M ^ 2 := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · calc M * (2 * M) = 2 * 1 * M ^ 2 := by ring
                _ ≤ 2 * coeffSum c * M ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1 (by norm_num))
                      (by positivity)
            · calc coeffSum c * (2 * M) = 2 * coeffSum c * M := by ring
                _ ≤ 2 * coeffSum c * M ^ 2 :=
                    mul_le_mul_of_nonneg_left hM_le_M2 (by positivity)
            · calc coeffSum c = coeffSum c * 1 := (mul_one _).symm
                _ ≤ coeffSum c * M ^ 2 := mul_le_mul_of_nonneg_left hM2_ge1 hK_pos.le
        _ = 5 * coeffSum c * M ^ 2 := by ring
    rw [hsplit]
    calc |(y₁ - y₂) * x₁ ^ 2 +
            (x₁ - x₂) * (y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ))|
        ≤ |(y₁ - y₂) * x₁ ^ 2| +
            |(x₁ - x₂) * (y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ))| :=
          abs_add_le _ _
      _ = |y₁ - y₂| * |x₁ ^ 2| +
            |x₁ - x₂| * |y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |y₁ - y₂| * (coeffSum c * M ^ 2) + |x₁ - x₂| * (5 * coeffSum c * M ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hx1_sq (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hcoef2 (abs_nonneg _))
      _ ≤ 6 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|) := by
          have : 0 ≤ coeffSum c * M ^ 2 * |y₁ - y₂| := by positivity
          have : 0 ≤ coeffSum c * M ^ 2 * |x₁ - x₂| := by positivity
          linarith
  have hF_diff : |F x₁ y₁ - F x₂ y₂| ≤ 10 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|) := by
    have hm := abs_max_sub_max_le_ls (A x₁ y₁) |Q x₁ y₁| (A x₂ y₂) |Q x₂ y₂|
    have hqa : |(|Q x₁ y₁| - |Q x₂ y₂|)| ≤ |Q x₁ y₁ - Q x₂ y₂| := abs_abs_sub_abs_le _ _
    linarith
  have hFG_split : F x₁ y₁ * G y₁ - F x₂ y₂ * G y₂ =
      (F x₁ y₁ - F x₂ y₂) * G y₁ + F x₂ y₂ * (G y₁ - G y₂) := by ring
  rw [hFG_split]
  have hF2_nn : 0 ≤ F x₂ y₂ := le_max_of_le_right (abs_nonneg _)
  calc |(F x₁ y₁ - F x₂ y₂) * G y₁ + F x₂ y₂ * (G y₁ - G y₂)|
      ≤ |(F x₁ y₁ - F x₂ y₂) * G y₁| + |F x₂ y₂ * (G y₁ - G y₂)| := abs_add_le _ _
    _ = |F x₁ y₁ - F x₂ y₂| * G y₁ + F x₂ y₂ * |G y₁ - G y₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hG_le hy₁).1, abs_of_nonneg hF2_nn]
    _ ≤ (10 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|)) * M +
          (2 * coeffSum c * M ^ 3) * |y₁ - y₂| :=
        add_le_add
          (mul_le_mul hF_diff (hG_le hy₁).2 (hG_le hy₁).1 (by positivity))
          (mul_le_mul hF_le hG_diff (abs_nonneg _) (by positivity))
    _ ≤ 32 * coeffSum c * M ^ 3 * (|x₁ - x₂| + |y₁ - y₂|) := by
        have : 0 ≤ coeffSum c * M ^ 3 * |x₁ - x₂| := by positivity
        have : 0 ≤ coeffSum c * M ^ 3 * |y₁ - y₂| := by positivity
        linarith

/-- General real-slope variation of `chamberKernelSlice ch c` between any two points `u₁, u₂`
in the good-box regime `|u| ≤ 2 * L ^ 13`, `|f_c(u, 1)| ≥ (1 / 2) * L ^ (-12)`,
`|u₁ - u₂| ≤ L ^ (-385)`. -/
private lemma abs_chamberKernelSlice_sub_of_bounds (ch : Bool) {c : CubicCoeffs} {L u₁ u₂ : ℝ}
    (hL100 : 100 ≤ L) (hcoeff : 16 * coeffSum c + 16 * coeffBoundLb c ≤ L)
    (hu₁_le : |u₁| ≤ 2 * L ^ 13) (hu₂_le : |u₂| ≤ 2 * L ^ 13)
    (hfu₁_lo : (1 / 2 : ℝ) * L ^ (-12 : ℝ) ≤ |realCubic c u₁ 1|)
    (hfu₂_lo : (1 / 2 : ℝ) * L ^ (-12 : ℝ) ≤ |realCubic c u₂ 1|)
    (hsl_diff : |u₁ - u₂| ≤ L ^ (-385 : ℝ)) :
    |chamberKernelSlice ch c u₁ - chamberKernelSlice ch c u₂| ≤ 8 * L ^ (-45 : ℝ) := by
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hclb_pos : 0 < coeffBoundLb c := coeffBoundLb_pos c
  have hcs_pos : 0 < coeffSum c := coeffSum_pos c
  have h4clb_le : 4 * coeffBoundLb c ≤ L := by linarith
  have h64cs_le : 64 * coeffSum c ≤ 4 * L := by linarith
  set R : ℝ := L ^ 71
  have hR_ge1 : 1 ≤ R := one_le_pow₀ hL1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have h2L13_le_R : 2 * L ^ 13 ≤ R := by
    have h2 : (2 : ℝ) ≤ L ^ 58 :=
      (by linarith : (2 : ℝ) ≤ L ^ 1).trans (pow_le_pow_right₀ hL1 (by norm_num))
    calc 2 * L ^ 13 ≤ L ^ 58 * L ^ 13 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = R := by dsimp only [R]; ring
  let kOf (v u' : ℝ) : ℝ := (chamberDenom ch c (v, 1) (u', 1))⁻¹
  have hk_slice : ∀ v : ℝ, chamberKernelSlice ch c v = ∫ u' : ℝ, kOf v u' := by
    intro v; cases ch <;> rfl
  have hk_bounds : ∀ {v : ℝ}, |v| ≤ 2 * L ^ 13 → (1 / 2 : ℝ) * L ^ (-12 : ℝ) ≤ |realCubic c v 1| →
      (∀ u' : ℝ, (L ^ 26)⁻¹ ≤ chamberDenom ch c (v, 1) (u', 1) ∧
        0 ≤ kOf v u' ∧ kOf v u' ≤ L ^ 26 * (max |u'| 1) ^ (-2 : ℝ)) ∧
      Integrable (kOf v) := by
    intro v hv_le hfv_lo
    have hmax_v : max |v| 1 ≤ 2 * L ^ 13 := max_le hv_le (by
      have : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ hL1
      linarith)
    have hpt : ∀ u' : ℝ, (L ^ 26)⁻¹ ≤ chamberDenom ch c (v, 1) (u', 1) ∧
        0 ≤ kOf v u' ∧ kOf v u' ≤ L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) := by
      intro u'
      have hU'1 : 1 ≤ max |u'| 1 := le_max_right _ _
      have hU'pos : 0 < max |u'| 1 := zero_lt_one.trans_le hU'1
      have hlb0 := norm_sq_mul_cubic_le_chamberDenom ch c (v, 1) (u', 1)
      dsimp only at hlb0
      rw [abs_one] at hlb0
      have h1 : (max |u'| 1) ^ 2 * ((1 / 2 : ℝ) * L ^ (-12 : ℝ)) ≤
          (4 * coeffBoundLb c * L ^ 13) * ((1 / 2 : ℝ) * chamberDenom ch c (v, 1) (u', 1)) := by
        have ha : (max |u'| 1) ^ 2 * ((1 / 2 : ℝ) * L ^ (-12 : ℝ)) ≤
            (max |u'| 1) ^ 2 * |realCubic c v 1| :=
          mul_le_mul_of_nonneg_left hfv_lo (by positivity)
        have hb : coeffBoundLb c * max |v| 1 * chamberDenom ch c (v, 1) (u', 1) ≤
            coeffBoundLb c * (2 * L ^ 13) * chamberDenom ch c (v, 1) (u', 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_v hclb_pos.le)
            (chamberDenom_nonneg ch c _ _)
        have hc_eq : coeffBoundLb c * (2 * L ^ 13) * chamberDenom ch c (v, 1) (u', 1) =
            (4 * coeffBoundLb c * L ^ 13) * ((1 / 2 : ℝ) * chamberDenom ch c (v, 1) (u', 1)) := by ring
        linarith
      have h2 : (max |u'| 1) ^ 2 * L ^ (-12 : ℝ) ≤ L ^ 14 * chamberDenom ch c (v, 1) (u', 1) := by
        have h4L : (4 * coeffBoundLb c * L ^ 13) ≤ L ^ 14 := by
          calc 4 * coeffBoundLb c * L ^ 13 ≤ L * L ^ 13 :=
                mul_le_mul_of_nonneg_right h4clb_le (by positivity)
            _ = L ^ 14 := by ring
        have hd_nn : 0 ≤ (1 / 2 : ℝ) * chamberDenom ch c (v, 1) (u', 1) :=
          mul_nonneg (by norm_num) (chamberDenom_nonneg ch c _ _)
        have hstep := h1.trans (mul_le_mul_of_nonneg_right h4L hd_nn)
        linarith
      have h3 : (max |u'| 1) ^ 2 / L ^ 26 ≤ chamberDenom ch c (v, 1) (u', 1) := by
        rw [div_le_iff₀ (by positivity)]
        have hpow : L ^ (-12 : ℝ) * L ^ 26 = L ^ 14 := by
          rw [← Real.rpow_natCast L 26, ← Real.rpow_add hL_pos,
            show (-12 : ℝ) + ((26 : ℕ) : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc (max |u'| 1) ^ 2 = ((max |u'| 1) ^ 2 * L ^ (-12 : ℝ)) * L ^ 26 / L ^ 14 := by
              rw [mul_assoc, hpow]; field_simp [hL_pos.ne']
          _ ≤ (L ^ 14 * chamberDenom ch c (v, 1) (u', 1)) * L ^ 26 / L ^ 14 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
                (by positivity)
          _ = chamberDenom ch c (v, 1) (u', 1) * L ^ 26 := by field_simp [hL_pos.ne']
      have hlb : (L ^ 26)⁻¹ ≤ chamberDenom ch c (v, 1) (u', 1) := by
        calc (L ^ 26)⁻¹ = 1 ^ 2 / L ^ 26 := by ring
          _ ≤ (max |u'| 1) ^ 2 / L ^ 26 :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le_one hU'1 2) (by positivity)
          _ ≤ chamberDenom ch c (v, 1) (u', 1) := h3
      have hk_nn : 0 ≤ kOf v u' := inv_nonneg.mpr (chamberDenom_nonneg ch c _ _)
      have hk_ub : kOf v u' ≤ L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) := by
        dsimp only [kOf]
        have hinv := inv_anti₀ (div_pos (sq_pos_of_pos hU'pos) (by positivity)) h3
        rw [inv_div] at hinv
        refine hinv.trans (le_of_eq ?_)
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hU'pos.le,
          Real.rpow_natCast, div_eq_mul_inv]
      exact ⟨hlb, hk_nn, hk_ub⟩
    have hcont_k : Continuous (kOf v) := by
      have hcont_pd : ∀ g : ℝ → ℝ × ℝ, Continuous g →
          Continuous (fun u' : ℝ => chamberDenom ch c (v, 1) (g u')) := by
        intro g hg
        cases ch <;> unfold chamberDenom pairDenom <;> dsimp only <;> fun_prop
      exact Continuous.inv₀ (hcont_pd (fun u' => (u', 1)) (by fun_prop))
        (fun u' => ne_of_gt (lt_of_lt_of_le (by positivity) (hpt u').1))
    have hint_k : Integrable (kOf v) :=
      (integrable_max_abs_one_inv_sq_ls.const_mul (L ^ 26)).mono' hcont_k.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u' => by
          rw [Real.norm_of_nonneg (hpt u').2.1]; exact (hpt u').2.2)
    exact ⟨hpt, hint_k⟩
  obtain ⟨hpt_1, hint_1⟩ := hk_bounds hu₁_le hfu₁_lo
  obtain ⟨hpt_2, hint_2⟩ := hk_bounds hu₂_le hfu₂_lo
  rw [hk_slice u₁, hk_slice u₂, ← integral_sub hint_1 hint_2, ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  simp_rw [Real.norm_eq_abs]
  have hint_diff : Integrable (fun u' : ℝ => |kOf u₁ u' - kOf u₂ u'|) := (hint_1.sub hint_2).abs
  have huniv_R : (Set.Iio (-R) ∪ Set.Icc (-R) R ∪ Set.Ioi R : Set ℝ) = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge t (-R) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t R with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  have hd1 : Disjoint (Set.Iio (-R) ∪ Set.Icc (-R) R) (Set.Ioi R) := by
    rw [Set.disjoint_left]
    rintro t (ht | ht) hgt
    · change t < -R at ht; change R < t at hgt; linarith
    · exact not_lt_of_ge ht.2 hgt
  have hd2 : Disjoint (Set.Iio (-R)) (Set.Icc (-R) R) := by
    rw [Set.disjoint_left]; intro t hlt hge; exact not_le_of_gt hlt hge.1
  rw [← MeasureTheory.setIntegral_univ, ← huniv_R,
    setIntegral_union hd1 measurableSet_Ioi
      (hint_diff.integrableOn.union hint_diff.integrableOn) hint_diff.integrableOn,
    setIntegral_union hd2 measurableSet_Icc hint_diff.integrableOn hint_diff.integrableOn]
  have htail_Ioi : (∫ t in Set.Ioi R, (max |t| 1) ^ (-2 : ℝ)) = R⁻¹ := by
    have heq_r : Set.EqOn (fun t : ℝ => (max |t| 1) ^ (-2 : ℝ))
        (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi R) := fun t ht => by
      have htR : R < t := ht
      dsimp only
      rw [abs_of_pos (hR_pos.trans htR), max_eq_left (hR_ge1.trans htR.le)]
    rw [setIntegral_congr_fun measurableSet_Ioi heq_r,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR_pos,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  have htail_Iio : (∫ t in Set.Iio (-R), (max |t| 1) ^ (-2 : ℝ)) = R⁻¹ := by
    have himg : (- ·) '' (Set.Ioi R) = Set.Iio (-R) := by
      ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    simpa using htail_Ioi
  have hpt_tail : ∀ u' : ℝ, |kOf u₁ u' - kOf u₂ u'| ≤
      2 * L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) := fun u' => by
    calc |kOf u₁ u' - kOf u₂ u'|
        ≤ |kOf u₁ u'| + |kOf u₂ u'| := abs_sub _ _
      _ = kOf u₁ u' + kOf u₂ u' := by
          rw [abs_of_nonneg (hpt_1 u').2.1, abs_of_nonneg (hpt_2 u').2.1]
      _ ≤ L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) + L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) :=
          add_le_add (hpt_1 u').2.2 (hpt_2 u').2.2
      _ = 2 * L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) := by ring
  have hIoi_bd : (∫ u' in Set.Ioi R, |kOf u₁ u' - kOf u₂ u'|) ≤ 2 * L ^ (-45 : ℝ) := by
    calc (∫ u' in Set.Ioi R, |kOf u₁ u' - kOf u₂ u'|)
        ≤ ∫ u' in Set.Ioi R, 2 * L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) :=
          setIntegral_mono_on hint_diff.integrableOn
            (integrable_max_abs_one_inv_sq_ls.const_mul _).integrableOn measurableSet_Ioi
            (fun u' _ => hpt_tail u')
      _ = 2 * L ^ 26 * ∫ u' in Set.Ioi R, (max |u'| 1) ^ (-2 : ℝ) := integral_const_mul _ _
      _ = 2 * L ^ 26 * R⁻¹ := by rw [htail_Ioi]
      _ = 2 * L ^ (-45 : ℝ) := by
          dsimp only [R]
          rw [show (-45 : ℝ) = -((45 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
            Real.rpow_natCast]
          field_simp [hL_pos.ne']
  have hIio_bd : (∫ u' in Set.Iio (-R), |kOf u₁ u' - kOf u₂ u'|) ≤ 2 * L ^ (-45 : ℝ) := by
    calc (∫ u' in Set.Iio (-R), |kOf u₁ u' - kOf u₂ u'|)
        ≤ ∫ u' in Set.Iio (-R), 2 * L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) :=
          setIntegral_mono_on hint_diff.integrableOn
            (integrable_max_abs_one_inv_sq_ls.const_mul _).integrableOn measurableSet_Iio
            (fun u' _ => hpt_tail u')
      _ = 2 * L ^ 26 * ∫ u' in Set.Iio (-R), (max |u'| 1) ^ (-2 : ℝ) := integral_const_mul _ _
      _ = 2 * L ^ 26 * R⁻¹ := by rw [htail_Iio]
      _ = 2 * L ^ (-45 : ℝ) := by
          dsimp only [R]
          rw [show (-45 : ℝ) = -((45 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
            Real.rpow_natCast]
          field_simp [hL_pos.ne']
  have hIcc_bd : (∫ u' in Set.Icc (-R) R, |kOf u₁ u' - kOf u₂ u'|) ≤ 4 * L ^ (-45 : ℝ) := by
    have hpt_mid : ∀ u' ∈ Set.Icc (-R) R,
        |kOf u₁ u' - kOf u₂ u'| ≤ 32 * coeffSum c * R ^ 3 * L ^ 52 * L ^ (-385 : ℝ) := by
      intro u' hu'
      have hu'_abs : |u'| ≤ R := abs_le.mpr hu'
      have hu₁_R : |u₁| ≤ R := hu₁_le.trans h2L13_le_R
      have hu₂_R : |u₂| ≤ R := hu₂_le.trans h2L13_le_R
      set D₁ := chamberDenom ch c (u₁, 1) (u', 1)
      set D₂ := chamberDenom ch c (u₂, 1) (u', 1)
      have hD₁_lb : (L ^ 26)⁻¹ ≤ D₁ := (hpt_1 u').1
      have hD₂_lb : (L ^ 26)⁻¹ ≤ D₂ := (hpt_2 u').1
      have hD₁_pos : 0 < D₁ := lt_of_lt_of_le (by positivity) hD₁_lb
      have hD₂_pos : 0 < D₂ := lt_of_lt_of_le (by positivity) hD₂_lb
      have hD_diff : |D₁ - D₂| ≤ 32 * coeffSum c * R ^ 3 * L ^ (-385 : ℝ) := by
        cases ch
        · dsimp only [D₁, D₂, chamberDenom]
          have hpd := abs_pairDenom_affine_sub_le_ls c hR_ge1 hu₁_R hu'_abs hu₂_R hu'_abs
          rw [sub_self, abs_zero, add_zero] at hpd
          exact hpd.trans (mul_le_mul_of_nonneg_left hsl_diff (by positivity))
        · dsimp only [D₁, D₂, chamberDenom]
          have hpd := abs_pairDenom_affine_sub_le_ls c hR_ge1 hu'_abs hu₁_R hu'_abs hu₂_R
          rw [sub_self, abs_zero, zero_add] at hpd
          exact hpd.trans (mul_le_mul_of_nonneg_left hsl_diff (by positivity))
      have hinv_diff : |D₁⁻¹ - D₂⁻¹| = |D₁ - D₂| / (D₁ * D₂) := by
        have h1 : D₁⁻¹ - D₂⁻¹ = (D₂ - D₁) / (D₁ * D₂) := by
          field_simp [hD₁_pos.ne', hD₂_pos.ne']
        rw [h1, abs_div, abs_sub_comm, abs_of_pos (mul_pos hD₁_pos hD₂_pos)]
      have hprod_lb : (L ^ 52)⁻¹ ≤ D₁ * D₂ := by
        calc (L ^ 52)⁻¹ = (L ^ 26)⁻¹ * (L ^ 26)⁻¹ := by
              rw [← mul_inv]; congr 1; ring
          _ ≤ D₁ * D₂ := mul_le_mul hD₁_lb hD₂_lb (by positivity) hD₁_pos.le
      dsimp only [kOf]
      change |D₁⁻¹ - D₂⁻¹| ≤ _
      rw [hinv_diff]
      calc |D₁ - D₂| / (D₁ * D₂)
          ≤ (32 * coeffSum c * R ^ 3 * L ^ (-385 : ℝ)) / (L ^ 52)⁻¹ :=
            div_le_div₀ (by positivity) hD_diff (by positivity) hprod_lb
        _ = 32 * coeffSum c * R ^ 3 * L ^ 52 * L ^ (-385 : ℝ) := by
            rw [div_inv_eq_mul]; ring
    have hfin : volume (Set.Icc (-R) R) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    calc (∫ u' in Set.Icc (-R) R, |kOf u₁ u' - kOf u₂ u'|)
        ≤ ∫ _ in Set.Icc (-R) R, (32 * coeffSum c * R ^ 3 * L ^ 52 * L ^ (-385 : ℝ)) :=
          setIntegral_mono_on hint_diff.integrableOn (integrableOn_const hfin)
            measurableSet_Icc hpt_mid
      _ = (2 * R) * (32 * coeffSum c * R ^ 3 * L ^ 52 * L ^ (-385 : ℝ)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
      _ = (64 * coeffSum c) * R ^ 4 * L ^ 52 * L ^ (-385 : ℝ) := by ring
      _ ≤ (4 * L) * R ^ 4 * L ^ 52 * L ^ (-385 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h64cs_le (by positivity)) (by positivity))
            (by positivity)
      _ = 4 * L ^ (-48 : ℝ) := by
          dsimp only [R]
          have hpow : (4 * L) * (L ^ 71) ^ 4 * L ^ 52 = 4 * L ^ (337 : ℕ) := by ring
          rw [hpow, mul_assoc, ← Real.rpow_natCast L 337, ← Real.rpow_add hL_pos]
          norm_num
      _ ≤ 4 * L ^ (-45 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) (by norm_num)
  linarith

/-- Dyadic sublevel cusp integral bound: for every `0 < ε ≤ 1`,
`∫ u in {u : ℝ | |realCubic c u 1| ≤ ε}, chamberKernelSlice ch c u ≤ C_cusp * ε ^ (1 / 3)`. -/
private lemma integral_chamberKernelSlice_cusp_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_cusp : ℝ, 0 < C_cusp ∧
      ∀ (ch : Bool) {ε : ℝ}, 0 < ε → ε ≤ 1 →
        (∫ u in {u : ℝ | |realCubic c u 1| ≤ ε}, chamberKernelSlice ch c u) ≤
          C_cusp * ε ^ (1 / 3 : ℝ) := by
  obtain ⟨C_slice, hCs_pos, hslice_le, _⟩ := exists_chamberKernelSlice_le c
  obtain ⟨C_sub_len, hCsub_pos, h3int⟩ := exists_cubic_sublevel_three_intervals hc
  set R_u : ℝ := 2 * coeffSum c
  have hK1 : 1 ≤ coeffSum c := one_le_coeffSum c
  have hRu_ge2 : 2 ≤ R_u := by dsimp only [R_u]; linarith
  set r : ℝ := (2 : ℝ) ^ (-1 / 3 : ℝ)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
  let C_cusp : ℝ :=
    6 * C_slice * R_u ^ (1 / 3 : ℝ) * C_sub_len * (1 - r)⁻¹ + 1
  refine ⟨C_cusp, by
    have : 0 < 1 - r := sub_pos.mpr hr_lt1
    positivity, fun ch {ε} hε_pos hε_le1 => ?_⟩
  let S_ε : Set ℝ := {u : ℝ | |realCubic c u 1| ≤ ε}
  have hcont_f : Continuous (fun u : ℝ => |realCubic c u 1|) := by
    have : (fun u : ℝ => realCubic c u 1) =
        fun u => u ^ 3 + (c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ) := by
      ext u; unfold realCubic; ring
    exact Continuous.abs (by rw [this]; fun_prop)
  have hmeas_Sε : MeasurableSet S_ε := isClosed_le hcont_f continuous_const |>.measurableSet
  -- Every `u ∈ S_ε` automatically satisfies `|u| ≤ 2 * coeffSum c` since `ε ≤ 1 < 4`
  have hSε_bounded : ∀ u ∈ S_ε, |u| ≤ R_u := by
    intro u hu
    by_contra hgt
    push Not at hgt
    have hu_gt2 : 2 < |u| := lt_of_le_of_lt hRu_ge2 hgt
    have hu1 : 1 ≤ |u| := by linarith
    have hu2 : |u| ≤ |u| ^ 2 := by
      calc |u| = |u| * 1 := (mul_one _).symm
        _ ≤ |u| * |u| := mul_le_mul_of_nonneg_left hu1 (abs_nonneg u)
        _ = |u| ^ 2 := (sq |u|).symm
    have h1_u2 : 1 ≤ |u| ^ 2 := hu1.trans hu2
    have hrem : |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ)| ≤ coeffSum c * |u| ^ 2 := by
      calc |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ)|
          ≤ |(c.a1 : ℝ) * u ^ 2| + |(c.a2 : ℝ) * u| + |(c.a3 : ℝ)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |(c.a1 : ℝ)| * |u| ^ 2 + |(c.a2 : ℝ)| * |u| + |(c.a3 : ℝ)| * 1 := by
            simp [abs_mul, abs_pow]
        _ ≤ |(c.a1 : ℝ)| * |u| ^ 2 + |(c.a2 : ℝ)| * |u| ^ 2 + |(c.a3 : ℝ)| * |u| ^ 2 :=
            add_le_add
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu2 (abs_nonneg _)))
              (mul_le_mul_of_nonneg_left h1_u2 (abs_nonneg _))
        _ = (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * |u| ^ 2 := by ring
        _ ≤ coeffSum c * |u| ^ 2 :=
            mul_le_mul_of_nonneg_right (by unfold coeffSum; linarith) (by positivity)
    have hrem_lt : |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ)| < (1 / 2 : ℝ) * |u| ^ 3 := by
      have hcs_lt : coeffSum c < (1 / 2 : ℝ) * |u| := by dsimp only [R_u] at hgt; linarith
      calc |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ)|
          ≤ coeffSum c * |u| ^ 2 := hrem
        _ < ((1 / 2 : ℝ) * |u|) * |u| ^ 2 :=
            mul_lt_mul_of_pos_right hcs_lt (by positivity)
        _ = (1 / 2 : ℝ) * |u| ^ 3 := by ring
    have hfu_eq : realCubic c u 1 =
        u ^ 3 + ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ)) := by
      unfold realCubic; ring
    have hu3_ge8 : (8 : ℝ) < |u| ^ 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ < |u| ^ 3 := pow_lt_pow_left₀ hu_gt2 zero_le_two (by norm_num)
    have htri : |u| ^ 3 ≤ |realCubic c u 1| +
        |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ)| := by
      have : u ^ 3 = realCubic c u 1 -
          ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ)) := by rw [hfu_eq]; ring
      calc |u| ^ 3 = |u ^ 3| := (abs_pow u 3).symm
        _ ≤ |realCubic c u 1| + |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ)| := by
            rw [this]; exact abs_sub _ _
    have hfu_le : |realCubic c u 1| ≤ ε := hu
    linarith
  -- Choose 3-interval cover `J_n` for each dyadic level `ε_n = (1 / 2)^n * ε`
  let ε_n (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n * ε
  have hεn_pos : ∀ n : ℕ, 0 < ε_n n := fun n => by dsimp only [ε_n]; positivity
  have hex_J : ∀ n : ℕ, ∃ J : Set ℝ, MeasurableSet J ∧
      volume J ≤ ENNReal.ofReal (3 * C_sub_len * ε_n n) ∧
      ∀ u : ℝ, |u| ≤ R_u → |realCubic c u 1| ≤ ε_n n → u ∈ J := by
    intro n
    obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, ha₁, hb₁, ha₂, hb₂, ha₃, hb₃, hcov⟩ := h3int (hεn_pos n)
    refine ⟨Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂ ∪ Set.Icc a₃ b₃,
      (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc, ?_, ?_⟩
    · calc volume (Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂ ∪ Set.Icc a₃ b₃)
          ≤ volume (Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂) + volume (Set.Icc a₃ b₃) :=
            measure_union_le _ _
        _ ≤ volume (Set.Icc a₁ b₁) + volume (Set.Icc a₂ b₂) + volume (Set.Icc a₃ b₃) :=
            add_le_add (measure_union_le _ _) le_rfl
        _ = ENNReal.ofReal (b₁ - a₁) + ENNReal.ofReal (b₂ - a₂) + ENNReal.ofReal (b₃ - a₃) := by
            rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
        _ ≤ ENNReal.ofReal (C_sub_len * ε_n n) + ENNReal.ofReal (C_sub_len * ε_n n) +
              ENNReal.ofReal (C_sub_len * ε_n n) :=
            add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hb₁) (ENNReal.ofReal_le_ofReal hb₂))
              (ENNReal.ofReal_le_ofReal hb₃)
        _ = ENNReal.ofReal (3 * C_sub_len * ε_n n) := by
            have hnn : 0 ≤ C_sub_len * ε_n n := mul_nonneg hCsub_pos.le (hεn_pos n).le
            rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add (add_nonneg hnn hnn) hnn]
            congr 1; ring
    · intro u hu hfu
      rcases hcov u hu hfu with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
  choose J_n hmeas_Jn hvol_Jn hcov_Jn using hex_J
  let M_n (n : ℕ) : ℝ := 2 * C_slice * R_u ^ (1 / 3 : ℝ) * (ε_n n) ^ (-2 / 3 : ℝ)
  have hMn_nn : ∀ n : ℕ, 0 ≤ M_n n := fun n => by dsimp only [M_n]; positivity
  have hae_nz : ∀ᵐ u : ℝ ∂volume, realCubic c u 1 ≠ 0 := by
    rw [ae_iff]; simpa [not_not] using volume_realCubic_eq_zero hc
  have hae_dom : ∀ᵐ u : ℝ ∂volume,
      S_ε.indicator (fun u => ENNReal.ofReal (chamberKernelSlice ch c u)) u ≤
        ∑' n : ℕ, (J_n n).indicator (fun _ => ENNReal.ofReal (M_n n)) u := by
    filter_upwards [hae_nz] with u hu_nz
    by_cases hu_mem : u ∈ S_ε
    · rw [Set.indicator_of_mem hu_mem]
      have hu_R : |u| ≤ R_u := hSε_bounded u hu_mem
      have hfu_pos : 0 < |realCubic c u 1| := abs_pos.mpr hu_nz
      have hfu_le : |realCubic c u 1| ≤ ε := hu_mem
      have hex_n : ∃ n : ℕ, ε_n (n + 1) < |realCubic c u 1| := by
        have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * ε) atTop (𝓝 0) := by
          simpa [zero_mul] using
            ((tendsto_pow_atTop_nhds_zero_of_lt_one
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp
              (tendsto_add_atTop_nat 1)).mul_const ε
        exact (htend.eventually_lt_const hfu_pos).exists
      classical
      set n₀ : ℕ := Nat.find hex_n
      have hn₀_lt : ε_n (n₀ + 1) < |realCubic c u 1| := Nat.find_spec hex_n
      have hn₀_ge : |realCubic c u 1| ≤ ε_n n₀ := by
        rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
        · rw [h0]; simpa [ε_n] using hfu_le
        · have hprev : ¬ (ε_n ((n₀ - 1) + 1) < |realCubic c u 1|) :=
            Nat.find_min hex_n (Nat.sub_lt hpos zero_lt_one)
          rw [Nat.sub_add_cancel hpos] at hprev
          exact le_of_not_gt hprev
      have hu_Jn₀ : u ∈ J_n n₀ := hcov_Jn n₀ u hu_R hn₀_ge
      have hsl_le : chamberKernelSlice ch c u ≤ M_n n₀ := by
        have hmax_u : (max |u| 1) ^ (1 / 3 : ℝ) ≤ R_u ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity)
            (max_le hu_R (by linarith)) (by norm_num)
        have hfu_pow : |realCubic c u 1| ^ (-2 / 3 : ℝ) ≤ 2 * (ε_n n₀) ^ (-2 / 3 : ℝ) := by
          have hstep : ε_n (n₀ + 1) = (1 / 2 : ℝ) * ε_n n₀ := by
            dsimp only [ε_n]; rw [pow_succ']; ring
          calc |realCubic c u 1| ^ (-2 / 3 : ℝ)
              ≤ (ε_n (n₀ + 1)) ^ (-2 / 3 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos (hεn_pos _) hn₀_lt.le (by norm_num)
            _ = (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) * (ε_n n₀) ^ (-2 / 3 : ℝ) := by
                rw [hstep, Real.mul_rpow (by norm_num) (hεn_pos n₀).le]
            _ ≤ 2 * (ε_n n₀) ^ (-2 / 3 : ℝ) := by
                have h2 : (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) ≤ 2 := by
                  have heq : (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
                    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg_one,
                      ← Real.rpow_mul zero_le_two]; norm_num
                  rw [heq]
                  exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans
                    (Real.rpow_one 2).le
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
        calc chamberKernelSlice ch c u
            ≤ C_slice * |realCubic c u 1| ^ (-2 / 3 : ℝ) * (max |u| 1) ^ (1 / 3 : ℝ) :=
              hslice_le ch hu_nz
          _ ≤ C_slice * (2 * (ε_n n₀) ^ (-2 / 3 : ℝ)) * R_u ^ (1 / 3 : ℝ) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hfu_pow hCs_pos.le)
                hmax_u (by positivity) (by positivity)
          _ = M_n n₀ := by dsimp only [M_n]; ring
      calc ENNReal.ofReal (chamberKernelSlice ch c u)
          ≤ ENNReal.ofReal (M_n n₀) := ENNReal.ofReal_le_ofReal hsl_le
        _ = (J_n n₀).indicator (fun _ => ENNReal.ofReal (M_n n₀)) u :=
            (Set.indicator_of_mem hu_Jn₀ (fun _ : ℝ => ENNReal.ofReal (M_n n₀))).symm
        _ ≤ ∑' n : ℕ, (J_n n).indicator (fun _ => ENNReal.ofReal (M_n n)) u :=
            ENNReal.le_tsum
              (f := fun n : ℕ => (J_n n).indicator (fun _ => ENNReal.ofReal (M_n n)) u) n₀
    · rw [Set.indicator_of_notMem hu_mem]; exact zero_le
  -- Evaluate the `ENNReal` `lintegral` geometric bound
  let K₀ : ℝ := 6 * C_slice * R_u ^ (1 / 3 : ℝ) * C_sub_len * ε ^ (1 / 3 : ℝ)
  have hK₀_nn : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hterm_eq : ∀ n : ℕ,
      M_n n * (3 * C_sub_len * ε_n n) = K₀ * r ^ n := by
    intro n
    have hεn_pow : (ε_n n) ^ (-2 / 3 : ℝ) * ε_n n = (ε_n n) ^ (1 / 3 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (ε_n n)]
      rw [← Real.rpow_add (hεn_pos n)]; norm_num
    have hεn_13 : (ε_n n) ^ (1 / 3 : ℝ) = r ^ n * ε ^ (1 / 3 : ℝ) := by
      dsimp only [ε_n, r]
      rw [Real.mul_rpow (by positivity) hε_pos.le]
      congr 1
      rw [← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num),
        one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 3 : ℝ)) n, ← Real.rpow_mul zero_le_two]
      ring_nf
    calc M_n n * (3 * C_sub_len * ε_n n)
        = 6 * C_slice * R_u ^ (1 / 3 : ℝ) * C_sub_len *
            ((ε_n n) ^ (-2 / 3 : ℝ) * ε_n n) := by dsimp only [M_n]; ring
      _ = 6 * C_slice * R_u ^ (1 / 3 : ℝ) * C_sub_len * (r ^ n * ε ^ (1 / 3 : ℝ)) := by
          rw [hεn_pow, hεn_13]
      _ = K₀ * r ^ n := by dsimp only [K₀]; ring
  have hsumm_geom : Summable (fun n : ℕ => K₀ * r ^ n) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left K₀
  have hlint_bd :
      (∫⁻ u in S_ε, ENNReal.ofReal (chamberKernelSlice ch c u)) ≤
        ENNReal.ofReal (K₀ * (1 - r)⁻¹) := by
    rw [← MeasureTheory.lintegral_indicator hmeas_Sε]
    calc (∫⁻ u, S_ε.indicator (fun u => ENNReal.ofReal (chamberKernelSlice ch c u)) u)
        ≤ ∫⁻ u, ∑' n : ℕ, (J_n n).indicator (fun _ => ENNReal.ofReal (M_n n)) u :=
          lintegral_mono_ae hae_dom
      _ = ∑' n : ℕ, ∫⁻ u, (J_n n).indicator (fun _ => ENNReal.ofReal (M_n n)) u :=
          MeasureTheory.lintegral_tsum
            (fun n => (measurable_const.indicator (hmeas_Jn n)).aemeasurable)
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (K₀ * r ^ n) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [MeasureTheory.lintegral_indicator_const (hmeas_Jn n)]
          calc ENNReal.ofReal (M_n n) * volume (J_n n)
              ≤ ENNReal.ofReal (M_n n) * ENNReal.ofReal (3 * C_sub_len * ε_n n) :=
                mul_le_mul_right (hvol_Jn n) _
            _ = ENNReal.ofReal (M_n n * (3 * C_sub_len * ε_n n)) :=
                (ENNReal.ofReal_mul (hMn_nn n)).symm
            _ = ENNReal.ofReal (K₀ * r ^ n) := by rw [hterm_eq n]
      _ = ENNReal.ofReal (∑' n : ℕ, K₀ * r ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hK₀_nn (pow_nonneg hr_pos.le n))
            hsumm_geom).symm
      _ = ENNReal.ofReal (K₀ * (1 - r)⁻¹) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
  have hint_sl := (integrable_chamberKernelSlice ch hc).integrableOn (s := S_ε)
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun u => chamberKernelSlice_nonneg ch c u)
    hint_sl.aestronglyMeasurable]
  calc (∫⁻ u in S_ε, ENNReal.ofReal (chamberKernelSlice ch c u)).toReal
      ≤ (ENNReal.ofReal (K₀ * (1 - r)⁻¹)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_bd
    _ = K₀ * (1 - r)⁻¹ :=
        ENNReal.toReal_ofReal (mul_nonneg hK₀_nn (inv_nonneg.mpr (sub_pos.mpr hr_lt1).le))
    _ ≤ C_cusp * ε ^ (1 / 3 : ℝ) := by
        dsimp only [K₀, C_cusp]
        have : 0 ≤ ε ^ (1 / 3 : ℝ) := by positivity
        linarith

/-- Lower `y`-coordinate `2 ^ k + j * boxSide B k` depending only on `(k, j)`. -/
private def yLoKJ (B : ℝ) (k j : ℕ) : ℕ :=
  2 ^ k + j * boxSide B k

/-- Center `y`-coordinate `(2 ^ k + j * boxSide B k) + boxSide B k / 2` depending only on `(k, j)`. -/
private def yCenterKJ (B : ℝ) (k j : ℕ) : ℝ :=
  (yLoKJ B k j : ℝ) + (boxSide B k : ℝ) / 2

private lemma two_pow_rGrid_ge_ls {B : ℝ} (hL : 100 ≤ Real.log B) :
    4 * (Real.log B) ^ 400 ≤ ((2 ^ rGrid B : ℕ) : ℝ) := by
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold rGrid
  set x : ℝ := 400 * Real.log L / Real.log 2
  have hpow_eq : ((2 ^ (Nat.ceil x + 2) : ℕ) : ℝ) = 4 * Real.exp ((Nat.ceil x : ℝ) * Real.log 2) := by
    rw [pow_add, Nat.cast_mul, show ((2 ^ 2 : ℕ) : ℝ) = 4 by norm_num, mul_comm,
      Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]
    ring_nf
  rw [hpow_eq]
  have h1 : 400 * Real.log L ≤ (Nat.ceil x : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp (Nat.le_ceil x)
  calc 4 * L ^ 400
      = 4 * Real.exp (400 * Real.log L) := by
        rw [show (400 : ℝ) * Real.log L = Real.log (L ^ 400) by rw [Real.log_pow]; push_cast; rfl,
          Real.exp_log (pow_pos hL_pos 400)]
    _ ≤ 4 * Real.exp ((Nat.ceil x : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)

set_option maxHeartbeats 800000 in
/-- **Horizontal Midpoint Riemann Sum Theorem (`abs_horiz_riemann_sub_tauInfty_le`)**:
Uniformly for every active vertical cell `k ∈ activeKBands B` and `j ∈ range (2 ^ rGrid B)`
(`B ≥ B0Base c`), the good-box horizontal Riemann sum of `(S_k / Y_{k, j}) * chamberKernelSlice`
approximates Peyre's real density `tauInfty c` within `O_c((log B)^(-4))`. -/
private lemma abs_horiz_riemann_sub_tauInfty_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_horiz : ℝ, 0 < C_horiz ∧
      ∀ (ch : Bool) {B : ℝ}, B0Base c ≤ B →
        ∀ {k j : ℕ}, k ∈ activeKBands B → j ∈ Finset.range (2 ^ rGrid B) →
          |(∑ i ∈ (Finset.Icc (-boxIMax B) (boxIMax B)).filter
                (fun i : ℤ => GridBox.mk k j i ∈ goodBoxes c B),
              ((boxSide B k : ℝ) / yCenterKJ B k j) *
                chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) - tauInfty c| ≤
            C_horiz * (Real.log B) ^ (-4 : ℝ) := by
  obtain ⟨C_slice, hCs_pos, _, hslice_tail⟩ := exists_chamberKernelSlice_le c
  obtain ⟨C_cusp, hCcusp_pos, hcusp_bd⟩ := integral_chamberKernelSlice_cusp_le hc
  let C_horiz : ℝ := 32 + 12 * C_slice + 2 * C_cusp + 1
  refine ⟨C_horiz, by positivity, fun ch {B} hB {k j} hk_mem hj_mem => ?_⟩
  obtain ⟨hL100, hcoeff, _⟩ := log_ge_of_B0Base hB
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hj_lt : j < 2 ^ rGrid B := Finset.mem_range.mp hj_mem
  have hk_r : rGrid B ≤ k :=
    (Nat.le_add_right _ 10).trans ((rGrid_le_kLo B).trans (Finset.mem_Icc.mp hk_mem).1)
  set S : ℝ := (boxSide B k : ℝ)
  set Y : ℝ := yCenterKJ B k j
  have hS_pos : 0 < S := by unfold S boxSide; positivity
  have hby := boxY_bounds_of_lt (q := ⟨k, j, 0⟩) hk_r hj_lt
  have hY_ge_2k : ((2 ^ k : ℕ) : ℝ) ≤ Y := by
    dsimp only [Y, yCenterKJ, yLoKJ]
    have h1 : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ k + j * boxSide B k : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_add_right _ _)
    linarith
  have hY_le_2k1 : Y ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
    dsimp only [Y, yCenterKJ, yLoKJ]
    have h1 : (boxYLo B ⟨k, j, 0⟩ : ℝ) + (boxSide B k : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hby.2
    unfold boxYLo at h1; dsimp only at h1; linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_ge_2k
  set δ : ℝ := S / Y
  have hδ_pos : 0 < δ := div_pos hS_pos hY_pos
  have hmul_rS : ((2 ^ rGrid B : ℕ) : ℝ) * S = ((2 ^ k : ℕ) : ℝ) := by
    dsimp only [S]; exact_mod_cast two_pow_rGrid_mul_boxSide hk_r
  have hδ_le : δ ≤ 1 / (4 * L ^ 400) := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hY_pos (by positivity), one_mul]
    calc S * (4 * L ^ 400) = (4 * L ^ 400) * S := mul_comm _ _
      _ ≤ ((2 ^ rGrid B : ℕ) : ℝ) * S :=
          mul_le_mul_of_nonneg_right (two_pow_rGrid_ge_ls hL100) hS_pos.le
      _ = ((2 ^ k : ℕ) : ℝ) := hmul_rS
      _ ≤ Y := hY_ge_2k
  have hδ_le1 : δ ≤ 1 := hδ_le.trans (div_le_one_of_le₀ (by
    have : (1 : ℝ) ≤ L ^ 400 := one_le_pow₀ hL1; linarith) (by positivity))
  have hδ_le_385 : δ ≤ L ^ (-385 : ℝ) := by
    calc δ ≤ 1 / (4 * L ^ 400) := hδ_le
      _ ≤ 1 / L ^ 385 := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h1 : L ^ 385 ≤ L ^ 400 := pow_le_pow_right₀ hL1 (by norm_num)
          have h2 : 0 ≤ L ^ 400 := by positivity
          linarith
      _ = L ^ (-385 : ℝ) := by
          rw [show (-385 : ℝ) = -((385 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
            Real.rpow_natCast, one_div]
  have hY_eq_q : ∀ i : ℤ, boxYCenter B ⟨k, j, i⟩ = Y := fun _ => rfl
  have hslope_eq : ∀ i : ℤ, boxSlope B ⟨k, j, i⟩ = ((i : ℝ) + 1 / 2) * δ := by
    intro i
    unfold boxSlope boxXCenter boxXLo
    rw [hY_eq_q i]
    dsimp only [δ, S]
    push_cast
    field_simp [hY_pos.ne']
  -- Cubic local Lipschitz helper on `[-2 * L^13, 2 * L^13]`
  have hcubic_lip : ∀ {v₁ v₂ : ℝ},
      |v₁| ≤ 2 * L ^ 13 → |v₂| ≤ 2 * L ^ 13 → |v₁ - v₂| ≤ L ^ (-385 : ℝ) →
      |realCubic c v₁ 1 - realCubic c v₂ 1| ≤ (1 / 2 : ℝ) * L ^ (-12 : ℝ) := by
    intro v₁ v₂ hv₁ hv₂ hdiff
    have hfac : realCubic c v₁ 1 - realCubic c v₂ 1 =
        (v₁ - v₂) * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2 + (c.a1 : ℝ) * (v₁ + v₂) + (c.a2 : ℝ)) := by
      unfold realCubic; ring
    have ha1 : |(c.a1 : ℝ)| ≤ L := by
      have : |(c.a1 : ℝ)| ≤ coeffSum c := by
        unfold coeffSum; linarith [abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
      have hclb := coeffBoundLb_pos c; linarith
    have ha2 : |(c.a2 : ℝ)| ≤ L := by
      have : |(c.a2 : ℝ)| ≤ coeffSum c := by
        unfold coeffSum; linarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a3 : ℝ)]
      have hclb := coeffBoundLb_pos c; linarith
    have hL26 : 1 ≤ L ^ 26 := one_le_pow₀ hL1
    have hL14_26 : L ^ 14 ≤ L ^ 26 := pow_le_pow_right₀ hL1 (by norm_num)
    have hL1_26 : L ≤ L ^ 26 :=
      (by rw [pow_one] : L ≤ L ^ 1).trans (pow_le_pow_right₀ hL1 (by norm_num))
    have hv1_2 : |v₁ ^ 2| ≤ 4 * L ^ 26 := by
      rw [abs_pow]
      calc |v₁| ^ 2 ≤ (2 * L ^ 13) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv₁ 2
        _ = 4 * L ^ 26 := by ring
    have hv2_2 : |v₂ ^ 2| ≤ 4 * L ^ 26 := by
      rw [abs_pow]
      calc |v₂| ^ 2 ≤ (2 * L ^ 13) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv₂ 2
        _ = 4 * L ^ 26 := by ring
    have hv12 : |v₁ * v₂| ≤ 4 * L ^ 26 := by
      rw [abs_mul]
      calc |v₁| * |v₂| ≤ (2 * L ^ 13) * (2 * L ^ 13) :=
            mul_le_mul hv₁ hv₂ (abs_nonneg _) (by positivity)
        _ = 4 * L ^ 26 := by ring
    have ha1_v : |(c.a1 : ℝ) * (v₁ + v₂)| ≤ 4 * L ^ 26 := by
      rw [abs_mul]
      calc |(c.a1 : ℝ)| * |v₁ + v₂|
          ≤ L * (2 * L ^ 13 + 2 * L ^ 13) :=
            mul_le_mul ha1 ((abs_add_le _ _).trans (add_le_add hv₁ hv₂)) (abs_nonneg _) hL_pos.le
        _ = 4 * L ^ 14 := by ring
        _ ≤ 4 * L ^ 26 := mul_le_mul_of_nonneg_left hL14_26 (by norm_num)
    have hpoly_le : |v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2 + (c.a1 : ℝ) * (v₁ + v₂) + (c.a2 : ℝ)| ≤ L ^ 27 := by
      have h17 : |v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2 + (c.a1 : ℝ) * (v₁ + v₂) + (c.a2 : ℝ)| ≤ 17 * L ^ 26 := by
        calc _ ≤ |v₁ ^ 2| + |v₁ * v₂| + |v₂ ^ 2| + |(c.a1 : ℝ) * (v₁ + v₂)| + |(c.a2 : ℝ)| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
              refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
              refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
              exact abs_add_le _ _
          _ ≤ 4 * L ^ 26 + 4 * L ^ 26 + 4 * L ^ 26 + 4 * L ^ 26 + L ^ 26 :=
              add_le_add (add_le_add (add_le_add (add_le_add hv1_2 hv12) hv2_2) ha1_v)
                (ha2.trans hL1_26)
          _ = 17 * L ^ 26 := by ring
      refine h17.trans ?_
      calc 17 * L ^ 26 ≤ L * L ^ 26 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = L ^ 27 := by ring
    rw [hfac, abs_mul]
    calc |v₁ - v₂| * |v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2 + (c.a1 : ℝ) * (v₁ + v₂) + (c.a2 : ℝ)|
        ≤ L ^ (-385 : ℝ) * L ^ (27 : ℕ) :=
          mul_le_mul hdiff hpoly_le (abs_nonneg _) (by positivity)
      _ = 1 * L ^ (-358 : ℝ) := by
          rw [one_mul, ← Real.rpow_natCast L 27, ← Real.rpow_add hL_pos]; norm_num
      _ ≤ (1 / 2 : ℝ) * L ^ (-12 : ℝ) := by
          have : 2 * L ^ (-358 : ℝ) ≤ L ^ (-12 : ℝ) := by
            calc 2 * L ^ (-358 : ℝ) ≤ L ^ (1 : ℝ) * L ^ (-358 : ℝ) := by
                  rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = L ^ (-357 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
              _ ≤ L ^ (-12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          linarith
  -- Disjoint half-open cells `I i = (i * δ, (i + 1) * δ]`
  let G_i : Finset ℤ := (Finset.Icc (-boxIMax B) (boxIMax B)).filter
    (fun i : ℤ => GridBox.mk k j i ∈ goodBoxes c B)
  let I_cell (i : ℤ) : Set ℝ := Set.Ioc ((i : ℝ) * δ) (((i : ℝ) + 1) * δ)
  let U_good : Set ℝ := ⋃ i ∈ G_i, I_cell i
  have hmeas_I : ∀ i : ℤ, MeasurableSet (I_cell i) := fun _ => measurableSet_Ioc
  have hmeas_U : MeasurableSet U_good := Finset.measurableSet_biUnion G_i (fun i _ => hmeas_I i)
  have hdisj_I : (G_i : Set ℤ).Pairwise (Function.onFun Disjoint I_cell) := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hi_le : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast (by omega : i₁ + 1 ≤ i₂)
      have hle_u : ((i₁ : ℝ) + 1) * δ ≤ (i₂ : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hi_le hδ_pos.le
      linarith [hu₁.2, hu₂.1]
    · exact hne rfl
    · have hi_le : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast (by omega : i₂ + 1 ≤ i₁)
      have hle_u : ((i₂ : ℝ) + 1) * δ ≤ (i₁ : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hi_le hδ_pos.le
      linarith [hu₂.2, hu₁.1]
  have hint_sl := integrable_chamberKernelSlice ch hc
  -- Split `tauInfty c` into `U_good` + `U_goodᶜ`
  have htau_split :
      tauInfty c =
        (∑ i ∈ G_i, ∫ u in I_cell i, chamberKernelSlice ch c u) +
          (∫ u in U_goodᶜ, chamberKernelSlice ch c u) := by
    rw [← integral_chamberKernelSlice_eq_tauInfty ch hc,
      ← MeasureTheory.integral_add_compl hmeas_U hint_sl,
      MeasureTheory.integral_biUnion_finset G_i (fun i _ => hmeas_I i) hdisj_I
        (fun i _ => hint_sl.integrableOn)]
  -- Piece 1: good cells variation
  have hPiece1 :
      |(∑ i ∈ G_i, δ * chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) -
        (∑ i ∈ G_i, ∫ u in I_cell i, chamberKernelSlice ch c u)| ≤ 32 * L ^ (-32 : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hi_pt : ∀ i ∈ G_i,
        |δ * chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩) -
          ∫ u in I_cell i, chamberKernelSlice ch c u| ≤ δ * (8 * L ^ (-45 : ℝ)) := by
      intro i hi
      have hgood : GridBox.mk k j i ∈ goodBoxes c B := (Finset.mem_filter.mp hi).2
      obtain ⟨_, hu0_le, hfu0_ge⟩ := Finset.mem_filter.mp hgood
      set u₀ := boxSlope B ⟨k, j, i⟩
      have hu0_eq : u₀ = ((i : ℝ) + 1 / 2) * δ := hslope_eq i
      have hlen_I : (((i : ℝ) + 1) * δ) - ((i : ℝ) * δ) = δ := by ring
      have hfin_I : volume (I_cell i) ≠ ⊤ := by
        dsimp only [I_cell]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      have hconst_int : δ * chamberKernelSlice ch c u₀ =
          ∫ _ in I_cell i, chamberKernelSlice ch c u₀ := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          show I_cell i = Set.Ioc ((i : ℝ) * δ) (((i : ℝ) + 1) * δ) from rfl,
          Real.volume_Ioc, hlen_I, ENNReal.toReal_ofReal hδ_pos.le]
      rw [hconst_int, ← integral_sub (integrableOn_const hfin_I) hint_sl.integrableOn,
        ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      simp_rw [Real.norm_eq_abs]
      have hu_pt : ∀ u ∈ I_cell i,
          |chamberKernelSlice ch c u₀ - chamberKernelSlice ch c u| ≤ 8 * L ^ (-45 : ℝ) := by
        intro u hu
        have hdiff_u : |u₀ - u| ≤ L ^ (-385 : ℝ) := by
          have h1 : |u₀ - u| ≤ δ := by
            rw [hu0_eq, abs_le]
            constructor <;> linarith [hu.1, hu.2]
          exact h1.trans hδ_le_385
        have hu0_2 : |u₀| ≤ 2 * L ^ 13 := hu0_le.trans (by
          have : (0 : ℝ) ≤ L ^ 13 := by positivity
          linarith)
        have hu_2 : |u| ≤ 2 * L ^ 13 := by
          have h1 : |u| ≤ |u₀| + |u₀ - u| := by
            calc |u| = |u₀ - (u₀ - u)| := by ring_nf
              _ ≤ |u₀| + |u₀ - u| := abs_sub _ _
          have h2a : |u₀ - u| ≤ δ := by
            rw [hu0_eq, abs_le]; constructor <;> linarith [hu.1, hu.2]
          have h2 : |u₀ - u| ≤ 1 := h2a.trans hδ_le1
          have h3 : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ hL1
          linarith
        have hfu0_half : (1 / 2 : ℝ) * L ^ (-12 : ℝ) ≤ |realCubic c u₀ 1| := by
          have h1 : (1 / 2 : ℝ) * L ^ (-12 : ℝ) ≤ L ^ (-12 : ℝ) := by
            have : (0 : ℝ) ≤ L ^ (-12 : ℝ) := by positivity
            linarith
          exact h1.trans hfu0_ge
        have hfu_half : (1 / 2 : ℝ) * L ^ (-12 : ℝ) ≤ |realCubic c u 1| := by
          have hlip := hcubic_lip hu0_2 hu_2 hdiff_u
          have htri : |realCubic c u₀ 1| ≤
              |realCubic c u 1| + |realCubic c u₀ 1 - realCubic c u 1| := by
            calc |realCubic c u₀ 1|
                = |realCubic c u 1 + (realCubic c u₀ 1 - realCubic c u 1)| := by ring_nf
              _ ≤ |realCubic c u 1| + |realCubic c u₀ 1 - realCubic c u 1| := abs_add_le _ _
          linarith
        exact abs_chamberKernelSlice_sub_of_bounds ch hL100 hcoeff hu0_2 hu_2 hfu0_half hfu_half hdiff_u
      calc (∫ u in I_cell i, |chamberKernelSlice ch c u₀ - chamberKernelSlice ch c u|)
          ≤ ∫ _ in I_cell i, (8 * L ^ (-45 : ℝ)) :=
            setIntegral_mono_on ((integrableOn_const hfin_I).sub hint_sl.integrableOn).abs
              (integrableOn_const hfin_I) (hmeas_I i) hu_pt
        _ = δ * (8 * L ^ (-45 : ℝ)) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
              show I_cell i = Set.Ioc ((i : ℝ) * δ) (((i : ℝ) + 1) * δ) from rfl,
              Real.volume_Ioc, hlen_I, ENNReal.toReal_ofReal hδ_pos.le]
    have hsum_δ : (∑ _i ∈ G_i, δ) ≤ 4 * L ^ 13 := by
      have hU_sub : U_good ⊆ Set.Icc (-2 * L ^ 13) (2 * L ^ 13) := by
        intro u hu
        obtain ⟨i, hi, hu_i⟩ := Set.mem_iUnion₂.mp hu
        obtain ⟨_, hu0_le, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hi).2
        rw [hslope_eq i] at hu0_le
        have hdiff : |(((i : ℝ) + 1 / 2) * δ) - u| ≤ 1 :=
          (by rw [abs_le]; constructor <;> linarith [hu_i.1, hu_i.2] :
            |(((i : ℝ) + 1 / 2) * δ) - u| ≤ δ).trans hδ_le1
        have h1 : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ hL1
        have habs : |u| ≤ 2 * L ^ 13 := by
          have : |u| ≤ |((i : ℝ) + 1 / 2) * δ| + |(((i : ℝ) + 1 / 2) * δ) - u| := by
            calc |u| = |((i : ℝ) + 1 / 2) * δ - ((((i : ℝ) + 1 / 2) * δ) - u)| := by ring_nf
              _ ≤ |((i : ℝ) + 1 / 2) * δ| + |(((i : ℝ) + 1 / 2) * δ) - u| := abs_sub _ _
          linarith
        obtain ⟨hlo, hhi⟩ := abs_le.mp habs
        exact ⟨by linarith, hhi⟩
      have hvol_eq : ENNReal.ofReal (∑ _i ∈ G_i, δ) = volume U_good := by
        dsimp only [U_good]
        rw [measure_biUnion_finset hdisj_I (fun i _ => hmeas_I i),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => hδ_pos.le)]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [I_cell]; rw [Real.volume_Ioc]; congr 1; ring
      have hvol_le : ENNReal.ofReal (∑ _i ∈ G_i, δ) ≤ ENNReal.ofReal (4 * L ^ 13) := by
        rw [hvol_eq]
        calc volume U_good ≤ volume (Set.Icc (-2 * L ^ 13) (2 * L ^ 13)) := measure_mono hU_sub
          _ = ENNReal.ofReal (4 * L ^ 13) := by rw [Real.volume_Icc]; congr 1; ring
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hi_pt)).trans ?_
    rw [← Finset.sum_mul]
    calc (∑ _i ∈ G_i, δ) * (8 * L ^ (-45 : ℝ))
        ≤ (4 * L ^ 13) * (8 * L ^ (-45 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_δ (by positivity)
      _ = 32 * (L ^ (13 : ℕ) * L ^ (-45 : ℝ)) := by ring
      _ = 32 * L ^ (-32 : ℝ) := by rw [← Real.rpow_natCast L 13, ← Real.rpow_add hL_pos]; norm_num
  -- Piece 2: complement `U_goodᶜ ⊆ T_tail ∪ S_ε` (`ε = 2 * L^(-12)`)
  set R₀ : ℝ := (1 / 2 : ℝ) * L ^ 13
  set ε : ℝ := 2 * L ^ (-12 : ℝ)
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]
    have : L ^ (-12 : ℝ) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    rw [Real.rpow_neg_one] at this
    have hinv : 1 / L ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hL100
    linarith [show L⁻¹ = 1 / L from (one_div L).symm]
  let T_tail : Set ℝ := Set.Iio (-R₀) ∪ Set.Ioi R₀
  let S_ε : Set ℝ := {u : ℝ | |realCubic c u 1| ≤ ε}
  have hcompl_sub : U_goodᶜ ⊆ T_tail ∪ S_ε := by
    intro u hu_not
    by_contra hneither
    have hnotT : u ∉ T_tail := fun h => hneither (Or.inl h)
    have hnotS : u ∉ S_ε := fun h => hneither (Or.inr h)
    have hu_R₀ : |u| ≤ R₀ :=
      abs_le.mpr ⟨le_of_not_gt fun h => hnotT (Or.inl h), le_of_not_gt fun h => hnotT (Or.inr h)⟩
    have hfu_gt : ε < |realCubic c u 1| := lt_of_not_ge hnotS
    -- Find unique cell `i := ⌈u / δ⌉ - 1` containing `u`
    set i : ℤ := Int.ceil (u / δ) - 1
    have hu_div_gt : (i : ℝ) < u / δ := by
      dsimp only [i]; push_cast
      linarith [Int.ceil_lt_add_one (u / δ)]
    have hu_div_le : u / δ ≤ (i : ℝ) + 1 := by
      dsimp only [i]; push_cast
      linarith [Int.le_ceil (u / δ)]
    have hu_I : u ∈ I_cell i :=
      ⟨(lt_div_iff₀ hδ_pos).mp hu_div_gt, (div_le_iff₀ hδ_pos).mp hu_div_le⟩
    set u_i : ℝ := ((i : ℝ) + 1 / 2) * δ
    have hdiff_ui : |u - u_i| ≤ δ := by
      dsimp only [u_i]; rw [abs_le]; constructor <;> linarith [hu_I.1, hu_I.2]
    have hui_le_L13 : |u_i| ≤ L ^ 13 := by
      have h1 : |u_i| ≤ |u| + |u - u_i| := by
        calc |u_i| = |u - (u - u_i)| := by ring_nf
          _ ≤ |u| + |u - u_i| := abs_sub _ _
      have h2 : |u - u_i| ≤ 1 := hdiff_ui.trans hδ_le1
      have h3 : (1 : ℝ) ≤ (1 / 2 : ℝ) * L ^ 13 := by
        have : (2 : ℝ) ≤ L ^ 13 :=
          (by linarith : (2 : ℝ) ≤ L ^ 1).trans (pow_le_pow_right₀ hL1 (by norm_num))
        linarith
      dsimp only [R₀] at hu_R₀; linarith
    have hi_Icc : i ∈ Finset.Icc (-boxIMax B) (boxIMax B) := by
      have hYS : Y / S ≤ 2 * ((2 ^ rGrid B : ℕ) : ℝ) := by
        rw [div_le_iff₀ hS_pos]
        calc Y ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := hY_le_2k1
          _ = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ]; push_cast; ring
          _ = 2 * (((2 ^ rGrid B : ℕ) : ℝ) * S) := by rw [hmul_rS]
          _ = 2 * ((2 ^ rGrid B : ℕ) : ℝ) * S := by ring
      have hi_half : |(i : ℝ) + 1 / 2| ≤ 2 * L ^ 13 * ((2 ^ rGrid B : ℕ) : ℝ) := by
        have heq : (i : ℝ) + 1 / 2 = u_i * (Y / S) := by
          dsimp only [u_i, δ]; field_simp [hS_pos.ne', hY_pos.ne']
        rw [heq, abs_mul, abs_of_pos (div_pos hY_pos hS_pos)]
        calc |u_i| * (Y / S) ≤ L ^ 13 * (2 * ((2 ^ rGrid B : ℕ) : ℝ)) :=
              mul_le_mul hui_le_L13 hYS (by positivity) (by positivity)
          _ = 2 * L ^ 13 * ((2 ^ rGrid B : ℕ) : ℝ) := by ring
      have hi_abs : |(i : ℝ)| ≤ (boxIMax B : ℝ) := by
        have h1 : |(i : ℝ)| ≤ |(i : ℝ) + 1 / 2| + 1 := by
          have hsub := abs_sub ((i : ℝ) + 1 / 2) (1 / 2 : ℝ)
          have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
          rw [add_sub_cancel_right, hhalf] at hsub
          linarith
        unfold boxIMax
        have hceil := Nat.le_ceil (4 * L ^ 13 * ((2 ^ rGrid B : ℕ) : ℝ))
        have hnn : 0 ≤ L ^ 13 * ((2 ^ rGrid B : ℕ) : ℝ) := by positivity
        dsimp only [L] at hi_half hceil hnn
        push_cast at hi_half hceil hnn ⊢
        linarith
      have hi_z : |i| ≤ boxIMax B := by exact_mod_cast hi_abs
      exact Finset.mem_Icc.mpr (abs_le.mp hi_z)
    have hfui_ge : L ^ (-12 : ℝ) ≤ |realCubic c u_i 1| := by
      have hu_2 : |u| ≤ 2 * L ^ 13 := hu_R₀.trans (by
        dsimp only [R₀]
        have : (0 : ℝ) ≤ L ^ 13 := by positivity
        linarith)
      have hui_2 : |u_i| ≤ 2 * L ^ 13 := hui_le_L13.trans (by
        have : (0 : ℝ) ≤ L ^ 13 := by positivity
        linarith)
      have hlip := hcubic_lip hu_2 hui_2 (hdiff_ui.trans hδ_le_385)
      have htri : |realCubic c u 1| ≤
          |realCubic c u_i 1| + |realCubic c u 1 - realCubic c u_i 1| := by
        calc |realCubic c u 1|
            = |realCubic c u_i 1 + (realCubic c u 1 - realCubic c u_i 1)| := by ring_nf
          _ ≤ |realCubic c u_i 1| + |realCubic c u 1 - realCubic c u_i 1| := abs_add_le _ _
      dsimp only [ε] at hfu_gt; linarith
    have hq_good : GridBox.mk k j i ∈ goodBoxes c B := by
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · exact mem_allBandBoxes.mpr ⟨hk_mem, hj_lt,
          (Finset.mem_Icc.mp hi_Icc).1, (Finset.mem_Icc.mp hi_Icc).2⟩
      · rwa [hslope_eq i]
      · rwa [hslope_eq i]
    exact hu_not (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi_Icc, hq_good⟩, hu_I⟩)
  have hTail_bd : (∫ u in T_tail, chamberKernelSlice ch c u) ≤ 12 * C_slice * L ^ (-8 : ℝ) := by
    have h2cs_lt : 2 * coeffSum c < R₀ := by
      have hclb := coeffBoundLb_pos c
      have h1 : 2 * coeffSum c ≤ L := by linarith
      have h2 : 2 * L < L ^ 13 := by
        calc 2 * L < L * L := mul_lt_mul_of_pos_right (by linarith) hL_pos
          _ = L ^ 2 * 1 := by ring
          _ ≤ L ^ 2 * L ^ 11 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by positivity)
          _ = L ^ 13 := by ring
      dsimp only [R₀]; linarith
    have hIoi_t : (∫ u in Set.Ioi R₀, chamberKernelSlice ch c u) ≤ 6 * C_slice * L ^ (-8 : ℝ) := by
      have hpt : ∀ u ∈ Set.Ioi R₀, chamberKernelSlice ch c u ≤ C_slice * u ^ (-5 / 3 : ℝ) := by
        intro u hu
        have hu_pos : 0 < u := hR₀_pos.trans hu
        have habs : 2 * coeffSum c < |u| := by rw [abs_of_pos hu_pos]; exact h2cs_lt.trans hu
        simpa [abs_of_pos hu_pos] using hslice_tail ch habs
      calc (∫ u in Set.Ioi R₀, chamberKernelSlice ch c u)
          ≤ ∫ u in Set.Ioi R₀, C_slice * u ^ (-5 / 3 : ℝ) :=
            setIntegral_mono_on hint_sl.integrableOn
              (Integrable.const_mul
                (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 3 : ℝ) < -1) hR₀_pos) C_slice)
              measurableSet_Ioi hpt
        _ = C_slice * ((3 / 2 : ℝ) * R₀ ^ (-2 / 3 : ℝ)) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-5 / 3 : ℝ) < -1) hR₀_pos]
            congr 1; ring_nf
        _ ≤ 6 * C_slice * L ^ (-8 : ℝ) := by
            dsimp only [R₀]
            rw [Real.mul_rpow (by norm_num) (by positivity),
              ← Real.rpow_natCast L 13, ← Real.rpow_mul hL_pos.le]
            have h1 : (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) ≤ 2 := by
              have heq : (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
                rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg_one,
                  ← Real.rpow_mul zero_le_two]; norm_num
              rw [heq]
              exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans
                (Real.rpow_one 2).le
            have h2 : L ^ ((13 : ℝ) * (-2 / 3 : ℝ)) ≤ L ^ (-8 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
            calc C_slice * ((3 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (-2 / 3 : ℝ) * L ^ ((13 : ℝ) * (-2 / 3 : ℝ))))
                ≤ C_slice * ((3 / 2 : ℝ) * (2 * L ^ (-8 : ℝ))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul h1 h2 (by positivity) (by norm_num)) (by norm_num))
                    hCs_pos.le
              _ ≤ 6 * C_slice * L ^ (-8 : ℝ) := by
                  have : 0 ≤ C_slice * L ^ (-8 : ℝ) := by positivity
                  linarith
    have hIio_t : (∫ u in Set.Iio (-R₀), chamberKernelSlice ch c u) ≤ 6 * C_slice * L ^ (-8 : ℝ) := by
      have hpt : ∀ u ∈ Set.Iio (-R₀), chamberKernelSlice ch c u ≤ C_slice * (-u) ^ (-5 / 3 : ℝ) := by
        intro u hu
        have hu_neg : u < 0 := lt_trans hu (neg_lt_zero.mpr hR₀_pos)
        have habs : 2 * coeffSum c < |u| := by
          rw [abs_of_neg hu_neg]; change u < -R₀ at hu; linarith
        simpa [abs_of_neg hu_neg] using hslice_tail ch habs
      have himg : (- ·) '' (Set.Ioi R₀) = Set.Iio (-R₀) := by
        ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
      have hint_neg : IntegrableOn (fun u : ℝ => C_slice * (-u) ^ (-5 / 3 : ℝ)) (Set.Iio (-R₀)) := by
        rw [← himg]
        refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
          (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
          (fun u : ℝ => C_slice * (-u) ^ (-5 / 3 : ℝ))).mpr ?_
        have hrp : IntegrableOn (fun x : ℝ => C_slice * x ^ (-5 / 3 : ℝ)) (Set.Ioi R₀) :=
          Integrable.const_mul
            (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 3 : ℝ) < -1) hR₀_pos) C_slice
        simpa using hrp
      calc (∫ u in Set.Iio (-R₀), chamberKernelSlice ch c u)
          ≤ ∫ u in Set.Iio (-R₀), C_slice * (-u) ^ (-5 / 3 : ℝ) :=
            setIntegral_mono_on hint_sl.integrableOn hint_neg measurableSet_Iio hpt
        _ = ∫ x in Set.Ioi R₀, C_slice * x ^ (-5 / 3 : ℝ) := by
            rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
              (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
            simp
        _ = C_slice * ((3 / 2 : ℝ) * R₀ ^ (-2 / 3 : ℝ)) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-5 / 3 : ℝ) < -1) hR₀_pos]
            congr 1; ring_nf
        _ ≤ 6 * C_slice * L ^ (-8 : ℝ) := by
            dsimp only [R₀]
            rw [Real.mul_rpow (by norm_num) (by positivity),
              ← Real.rpow_natCast L 13, ← Real.rpow_mul hL_pos.le]
            have h1 : (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) ≤ 2 := by
              have heq : (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
                rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg_one,
                  ← Real.rpow_mul zero_le_two]; norm_num
              rw [heq]
              exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans
                (Real.rpow_one 2).le
            have h2 : L ^ ((13 : ℝ) * (-2 / 3 : ℝ)) ≤ L ^ (-8 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
            calc C_slice * ((3 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (-2 / 3 : ℝ) * L ^ ((13 : ℝ) * (-2 / 3 : ℝ))))
                ≤ C_slice * ((3 / 2 : ℝ) * (2 * L ^ (-8 : ℝ))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul h1 h2 (by positivity) (by norm_num)) (by norm_num))
                    hCs_pos.le
              _ ≤ 6 * C_slice * L ^ (-8 : ℝ) := by
                  have : 0 ≤ C_slice * L ^ (-8 : ℝ) := by positivity
                  linarith
    have hdisj_t : Disjoint (Set.Iio (-R₀)) (Set.Ioi R₀) := by
      rw [Set.disjoint_left]; intro u h1 h2
      change u < -R₀ at h1; change R₀ < u at h2; linarith
    dsimp only [T_tail]
    rw [setIntegral_union hdisj_t measurableSet_Ioi hint_sl.integrableOn hint_sl.integrableOn]
    linarith
  have hCusp_bd : (∫ u in S_ε, chamberKernelSlice ch c u) ≤ 2 * C_cusp * L ^ (-4 : ℝ) := by
    calc (∫ u in S_ε, chamberKernelSlice ch c u)
        ≤ C_cusp * ε ^ (1 / 3 : ℝ) := hcusp_bd ch hε_pos hε_le1
      _ = C_cusp * ((2 : ℝ) ^ (1 / 3 : ℝ) * L ^ (-4 : ℝ)) := by
          dsimp only [ε]
          rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hL_pos.le]
          norm_num
      _ ≤ 2 * C_cusp * L ^ (-4 : ℝ) := by
          have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans (Real.rpow_one 2).le
          calc C_cusp * ((2 : ℝ) ^ (1 / 3 : ℝ) * L ^ (-4 : ℝ))
              ≤ C_cusp * (2 * L ^ (-4 : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity))
                  hCcusp_pos.le
            _ = 2 * C_cusp * L ^ (-4 : ℝ) := by ring
  have hPiece2 :
      |(∫ u in U_goodᶜ, chamberKernelSlice ch c u)| ≤
        (12 * C_slice + 2 * C_cusp) * L ^ (-4 : ℝ) := by
    have hnn_int : 0 ≤ ∫ u in U_goodᶜ, chamberKernelSlice ch c u :=
      MeasureTheory.setIntegral_nonneg hmeas_U.compl (fun u _ => chamberKernelSlice_nonneg ch c u)
    rw [abs_of_nonneg hnn_int]
    have hcont_f : Continuous (fun u : ℝ => |realCubic c u 1|) := by
      have : (fun u : ℝ => realCubic c u 1) =
          fun u => u ^ 3 + (c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ) := by
        ext u; unfold realCubic; ring
      exact Continuous.abs (by rw [this]; fun_prop)
    have hmeas_Sε : MeasurableSet S_ε := isClosed_le hcont_f continuous_const |>.measurableSet
    have hmeas_Tt : MeasurableSet T_tail := measurableSet_Iio.union measurableSet_Ioi
    have hunion_le :
        (∫ u in T_tail ∪ S_ε, chamberKernelSlice ch c u) ≤
          (∫ u in T_tail, chamberKernelSlice ch c u) +
            (∫ u in S_ε, chamberKernelSlice ch c u) := by
      have hdiff_eq : T_tail ∪ S_ε = T_tail ∪ (S_ε \ T_tail) := Set.union_sdiff_self.symm
      rw [hdiff_eq, setIntegral_union disjoint_sdiff_self_right (hmeas_Sε.diff hmeas_Tt)
        hint_sl.integrableOn hint_sl.integrableOn]
      have hsub_int :
          (∫ u in S_ε \ T_tail, chamberKernelSlice ch c u) ≤
            ∫ u in S_ε, chamberKernelSlice ch c u :=
        MeasureTheory.setIntegral_mono_set hint_sl.integrableOn
          (Filter.Eventually.of_forall fun u => chamberKernelSlice_nonneg ch c u)
          (Filter.Eventually.of_forall fun _ (h : _ ∈ S_ε \ T_tail) => h.1)
      linarith
    have hL8_4 : L ^ (-8 : ℝ) ≤ L ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc (∫ u in U_goodᶜ, chamberKernelSlice ch c u)
        ≤ ∫ u in T_tail ∪ S_ε, chamberKernelSlice ch c u :=
          MeasureTheory.setIntegral_mono_set hint_sl.integrableOn
            (Filter.Eventually.of_forall fun u => chamberKernelSlice_nonneg ch c u)
            (Eventually.of_forall hcompl_sub)
      _ ≤ (∫ u in T_tail, chamberKernelSlice ch c u) + (∫ u in S_ε, chamberKernelSlice ch c u) :=
          hunion_le
      _ ≤ 12 * C_slice * L ^ (-8 : ℝ) + 2 * C_cusp * L ^ (-4 : ℝ) :=
          add_le_add hTail_bd hCusp_bd
      _ ≤ 12 * C_slice * L ^ (-4 : ℝ) + 2 * C_cusp * L ^ (-4 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hL8_4 (by positivity)) le_rfl
      _ = (12 * C_slice + 2 * C_cusp) * L ^ (-4 : ℝ) := by ring
  -- Combine Piece 1 and Piece 2
  have hL32_4 : L ^ (-32 : ℝ) ≤ L ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  rw [htau_split]
  have hsplit_tot :
      (∑ i ∈ G_i, δ * chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) -
        ((∑ i ∈ G_i, ∫ u in I_cell i, chamberKernelSlice ch c u) +
          ∫ u in U_goodᶜ, chamberKernelSlice ch c u) =
      ((∑ i ∈ G_i, δ * chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) -
        (∑ i ∈ G_i, ∫ u in I_cell i, chamberKernelSlice ch c u)) -
        (∫ u in U_goodᶜ, chamberKernelSlice ch c u) := by ring
  change |(∑ i ∈ G_i, δ * chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) - _| ≤ _
  rw [hsplit_tot]
  calc |((∑ i ∈ G_i, δ * chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) -
          (∑ i ∈ G_i, ∫ u in I_cell i, chamberKernelSlice ch c u)) -
          (∫ u in U_goodᶜ, chamberKernelSlice ch c u)|
      ≤ |(∑ i ∈ G_i, δ * chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) -
          (∑ i ∈ G_i, ∫ u in I_cell i, chamberKernelSlice ch c u)| +
          |(∫ u in U_goodᶜ, chamberKernelSlice ch c u)| := abs_sub _ _
    _ ≤ 32 * L ^ (-32 : ℝ) + (12 * C_slice + 2 * C_cusp) * L ^ (-4 : ℝ) :=
        add_le_add hPiece1 hPiece2
    _ ≤ 32 * L ^ (-4 : ℝ) + (12 * C_slice + 2 * C_cusp) * L ^ (-4 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hL32_4 (by norm_num)) le_rfl
    _ ≤ C_horiz * L ^ (-4 : ℝ) := by
        dsimp only [C_horiz]
        have : 0 ≤ L ^ (-4 : ℝ) := by positivity
        linarith

/-- Decomposition of any sum over `goodBoxes c B` into `(k, j)` outer sums and the horizontal `i`-sum. -/
private lemma sum_goodBoxes_eq_triple (c : CubicCoeffs) (B : ℝ) (F : GridBox → ℝ) :
    (∑ q ∈ goodBoxes c B, F q) =
      ∑ k ∈ activeKBands B,
        ∑ j ∈ Finset.range (2 ^ rGrid B),
          ∑ i ∈ (Finset.Icc (-boxIMax B) (boxIMax B)).filter
              (fun i : ℤ => GridBox.mk k j i ∈ goodBoxes c B),
            F ⟨k, j, i⟩ := by
  have h1 : (∑ q ∈ goodBoxes c B, F q) =
      ∑ q ∈ allBandBoxes B, if q ∈ goodBoxes c B then F q else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
  rw [h1]
  unfold allBandBoxes
  let bandMap (k : ℕ) : Finset GridBox :=
    ((Finset.range (2 ^ rGrid B)) ×ˢ (Finset.Icc (-boxIMax B) (boxIMax B))).map
      ⟨fun ji : ℕ × ℤ => ⟨k, ji.1, ji.2⟩, fun a b h => by
        cases a; cases b; cases h; rfl⟩
  change (∑ q ∈ (activeKBands B).biUnion bandMap, if q ∈ goodBoxes c B then F q else 0) = _
  have hdisj : (activeKBands B : Set ℕ).PairwiseDisjoint bandMap := by
    intro k₁ _ k₂ _ hne
    change Disjoint (bandMap k₁) (bandMap k₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨ji₁, _, rfl⟩ := Finset.mem_map.mp hq₁
    obtain ⟨ji₂, _, heq⟩ := Finset.mem_map.mp hq₂
    exact hne (GridBox.mk.inj heq).1.symm
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_map, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_filter]
  rfl

private lemma card_activeKBands_le_ls {B : ℝ} (hB16 : 16 ≤ B) (hL100 : 100 ≤ Real.log B) :
    ((#(activeKBands B) : ℕ) : ℝ) ≤ 3 * Real.log B := by
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  have hB1 : 1 < B := by linarith
  have hB_pos : 0 < B := by linarith
  have hlog2 := half_le_log_two_ls
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsub : activeKBands B ⊆ Finset.range (kHi B + 1) := by
    intro k hk; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  have hcard : #(activeKBands B) ≤ kHi B + 1 :=
    (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  set X : ℝ := Real.sqrt B / L ^ 1200
  have hkHi_le : (kHi B : ℝ) ≤ 2 * L := by
    unfold kHi
    by_cases hX1 : X ≤ 1
    · have hfl0 : Nat.floor (Real.log X / Real.log 2) = 0 := by
        have hX_pos : 0 < X := div_pos (Real.sqrt_pos.mpr hB_pos) (pow_pos hL_pos 1200)
        exact Nat.floor_eq_zero.mpr
          (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hX_pos.le hX1) hlog2_pos.le)
            zero_lt_one)
      rw [hfl0]; simp; positivity
    · push Not at hX1
      have hX_le_sqB : X ≤ Real.sqrt B :=
        div_le_self (Real.sqrt_nonneg B) (one_le_pow₀ (by linarith))
      have hlogX : Real.log X ≤ L / 2 := by
        calc Real.log X ≤ Real.log (Real.sqrt B) := Real.log_le_log (zero_lt_one.trans hX1) hX_le_sqB
          _ = L / 2 := Real.log_sqrt hB_pos.le
      have hdiv : Real.log X / Real.log 2 ≤ L := by
        rw [div_le_iff₀ hlog2_pos]
        calc Real.log X ≤ L / 2 := hlogX
          _ = L * (1 / 2) := by ring
          _ ≤ L * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 hL_pos.le
      calc ((Nat.floor (Real.log X / Real.log 2) - 2 : ℕ) : ℝ)
          ≤ (Nat.floor (Real.log X / Real.log 2) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        _ ≤ Real.log X / Real.log 2 :=
            Nat.floor_le (div_nonneg (Real.log_nonneg hX1.le) hlog2_pos.le)
        _ ≤ L := hdiv
        _ ≤ 2 * L := by linarith
  calc ((#(activeKBands B) : ℕ) : ℝ) ≤ ((kHi B + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = (kHi B : ℝ) + 1 := by push_cast; rfl
    _ ≤ 3 * L := by linarith

private lemma sum_j_side_div_yCenter_le {B : ℝ} {k : ℕ} (hk : k ∈ activeKBands B) :
    (∑ j ∈ Finset.range (2 ^ rGrid B), (boxSide B k : ℝ) / yCenterKJ B k j) ≤ 1 := by
  have hk_r : rGrid B ≤ k :=
    (Nat.le_add_right _ 10).trans ((rGrid_le_kLo B).trans (Finset.mem_Icc.mp hk).1)
  have hmul : ((2 ^ rGrid B : ℕ) : ℝ) * (boxSide B k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast two_pow_rGrid_mul_boxSide hk_r
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  calc ∑ j ∈ Finset.range (2 ^ rGrid B), (boxSide B k : ℝ) / yCenterKJ B k j
      ≤ ∑ _j ∈ Finset.range (2 ^ rGrid B), (boxSide B k : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hY_ge : ((2 ^ k : ℕ) : ℝ) ≤ yCenterKJ B k j := by
          unfold yCenterKJ yLoKJ
          have h1 : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ k + j * boxSide B k : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.le_add_right _ _)
          have h2 : (0 : ℝ) ≤ (boxSide B k : ℝ) := Nat.cast_nonneg _
          linarith
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2k_pos hY_ge
    _ = ((2 ^ rGrid B : ℕ) : ℝ) * ((boxSide B k : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 1 := by
        rw [mul_div_assoc', hmul, div_self h2k_pos.ne']

/-- Corollary bounding `∑_{q ∈ goodBoxes c B} (S_k² / Y_q²) * chamberKernelSlice ≤ C_sq * log B`. -/
private lemma sum_goodBoxes_side_sq_slice_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_sq : ℝ, 0 < C_sq ∧
      ∀ (ch : Bool) {B : ℝ}, B0Base c ≤ B →
        (∑ q ∈ goodBoxes c B,
          ((boxSide B q.k : ℝ) ^ 2 / (boxYCenter B q) ^ 2) *
            chamberKernelSlice ch c (boxSlope B q)) ≤
          C_sq * Real.log B := by
  obtain ⟨C_horiz, hCh_pos, hhoriz⟩ := abs_horiz_riemann_sub_tauInfty_le hc
  have hτ_pos := tauInfty_pos hc
  refine ⟨3 * (tauInfty c + C_horiz), by positivity, fun ch {B} hB => ?_⟩
  obtain ⟨hL100, _, _⟩ := log_ge_of_B0Base hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB
  set L : ℝ := Real.log B
  have hL1 : 1 ≤ L := by linarith
  rw [sum_goodBoxes_eq_triple]
  have hk_bd : ∀ k ∈ activeKBands B,
      (∑ j ∈ Finset.range (2 ^ rGrid B),
        ∑ i ∈ (Finset.Icc (-boxIMax B) (boxIMax B)).filter
            (fun i : ℤ => GridBox.mk k j i ∈ goodBoxes c B),
          ((boxSide B k : ℝ) ^ 2 / (boxYCenter B ⟨k, j, i⟩) ^ 2) *
            chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) ≤
        tauInfty c + C_horiz := by
    intro k hk
    have hj_bd : ∀ j ∈ Finset.range (2 ^ rGrid B),
        (∑ i ∈ (Finset.Icc (-boxIMax B) (boxIMax B)).filter
            (fun i : ℤ => GridBox.mk k j i ∈ goodBoxes c B),
          ((boxSide B k : ℝ) ^ 2 / (boxYCenter B ⟨k, j, i⟩) ^ 2) *
            chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) ≤
          ((boxSide B k : ℝ) / yCenterKJ B k j) * (tauInfty c + C_horiz) := by
      intro j hj
      have hrew : ∀ i : ℤ,
          ((boxSide B k : ℝ) ^ 2 / (boxYCenter B ⟨k, j, i⟩) ^ 2) *
            chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩) =
          ((boxSide B k : ℝ) / yCenterKJ B k j) *
            (((boxSide B k : ℝ) / yCenterKJ B k j) *
              chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) := by
        intro i; change _ / (yCenterKJ B k j) ^ 2 * _ = _; ring
      simp_rw [hrew]
      rw [← Finset.mul_sum]
      have h1 := (abs_le.mp (hhoriz ch hB hk hj)).2
      have hL4 : L ^ (-4 : ℝ) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (-4 : ℝ) ≤ 0)).trans
          (Real.rpow_zero L).le
      have h2 : (∑ i ∈ (Finset.Icc (-boxIMax B) (boxIMax B)).filter
            (fun i : ℤ => GridBox.mk k j i ∈ goodBoxes c B),
          ((boxSide B k : ℝ) / yCenterKJ B k j) *
            chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) ≤ tauInfty c + C_horiz := by
        linarith [mul_le_mul_of_nonneg_left hL4 hCh_pos.le]
      have hY_pos : 0 < yCenterKJ B k j := by
        unfold yCenterKJ yLoKJ; positivity
      exact mul_le_mul_of_nonneg_left h2 (div_nonneg (Nat.cast_nonneg _) hY_pos.le)
    calc _ ≤ ∑ j ∈ Finset.range (2 ^ rGrid B),
            ((boxSide B k : ℝ) / yCenterKJ B k j) * (tauInfty c + C_horiz) :=
          Finset.sum_le_sum hj_bd
      _ = (∑ j ∈ Finset.range (2 ^ rGrid B), (boxSide B k : ℝ) / yCenterKJ B k j) *
            (tauInfty c + C_horiz) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (tauInfty c + C_horiz) :=
          mul_le_mul_of_nonneg_right (sum_j_side_div_yCenter_le hk) (by positivity)
      _ = tauInfty c + C_horiz := one_mul _
  calc _ ≤ ∑ _k ∈ activeKBands B, (tauInfty c + C_horiz) := Finset.sum_le_sum hk_bd
    _ = ((#(activeKBands B) : ℕ) : ℝ) * (tauInfty c + C_horiz) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * L) * (tauInfty c + C_horiz) :=
        mul_le_mul_of_nonneg_right (card_activeKBands_le_ls hB16 hL100) (by positivity)
    _ = (3 * (tauInfty c + C_horiz)) * L := by ring

/-- Clean piecewise-linear pentagon logarithmic profile `g(L, t)` (`t = log Y`). -/
private def gPentagon (L t : ℝ) : ℝ :=
  max 0 ((3 / 2 : ℝ) * t - max 0 (4 * t - L)) +
    max 0 (min ((3 / 2 : ℝ) * t) (L - t) - max 0 (3 * t - L))

private lemma gPentagon_bounds_and_lip {L : ℝ} (hL : 0 ≤ L) :
    (∀ t : ℝ, 0 ≤ gPentagon L t ∧ gPentagon L t ≤ 2 * L) ∧
    (∀ t₁ t₂ : ℝ, |gPentagon L t₁ - gPentagon L t₂| ≤ 16 * |t₁ - t₂|) ∧
    Continuous (fun t : ℝ => gPentagon L t) := by
  refine ⟨fun t => ⟨?_, ?_⟩, fun t₁ t₂ => ?_, ?_⟩
  · unfold gPentagon; positivity
  · unfold gPentagon
    have h1 : max 0 ((3 / 2 : ℝ) * t - max 0 (4 * t - L)) ≤ L := by
      refine max_le hL ?_
      rcases le_or_gt t 0 with ht0 | ht0
      · have : 0 ≤ max 0 (4 * t - L) := le_max_left _ _
        linarith
      · have : 4 * t - L ≤ max 0 (4 * t - L) := le_max_right _ _
        linarith
    have h2 : max 0 (min ((3 / 2 : ℝ) * t) (L - t) - max 0 (3 * t - L)) ≤ L := by
      refine max_le hL ?_
      rcases le_or_gt t 0 with ht0 | ht0
      · have hmin : min ((3 / 2 : ℝ) * t) (L - t) ≤ (3 / 2 : ℝ) * t := min_le_left _ _
        have hmax : 0 ≤ max 0 (3 * t - L) := le_max_left _ _
        linarith
      · have hmin : min ((3 / 2 : ℝ) * t) (L - t) ≤ L - t := min_le_right _ _
        have hmax : 0 ≤ max 0 (3 * t - L) := le_max_left _ _
        linarith
    linarith
  · unfold gPentagon
    have hm4 : |max 0 (4 * t₁ - L) - max 0 (4 * t₂ - L)| ≤ 4 * |t₁ - t₂| := by
      have h := abs_max_sub_max_le_ls 0 (4 * t₁ - L) 0 (4 * t₂ - L)
      rw [sub_self, abs_zero, zero_add, show (4 * t₁ - L) - (4 * t₂ - L) = 4 * (t₁ - t₂) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
      exact h
    have hm3 : |max 0 (3 * t₁ - L) - max 0 (3 * t₂ - L)| ≤ 3 * |t₁ - t₂| := by
      have h := abs_max_sub_max_le_ls 0 (3 * t₁ - L) 0 (3 * t₂ - L)
      rw [sub_self, abs_zero, zero_add, show (3 * t₁ - L) - (3 * t₂ - L) = 3 * (t₁ - t₂) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h
      exact h
    have hmin_d : |min ((3 / 2 : ℝ) * t₁) (L - t₁) - min ((3 / 2 : ℝ) * t₂) (L - t₂)| ≤
        (5 / 2 : ℝ) * |t₁ - t₂| := by
      have h := abs_min_sub_min_le_ls ((3 / 2 : ℝ) * t₁) (L - t₁) ((3 / 2 : ℝ) * t₂) (L - t₂)
      rw [show (3 / 2 : ℝ) * t₁ - (3 / 2 : ℝ) * t₂ = (3 / 2 : ℝ) * (t₁ - t₂) by ring,
        show (L - t₁) - (L - t₂) = -(t₁ - t₂) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_neg] at h
      linarith
    have hA : |max 0 ((3 / 2 : ℝ) * t₁ - max 0 (4 * t₁ - L)) -
        max 0 ((3 / 2 : ℝ) * t₂ - max 0 (4 * t₂ - L))| ≤ (11 / 2 : ℝ) * |t₁ - t₂| := by
      have h := abs_max_sub_max_le_ls 0 ((3 / 2 : ℝ) * t₁ - max 0 (4 * t₁ - L))
        0 ((3 / 2 : ℝ) * t₂ - max 0 (4 * t₂ - L))
      rw [sub_self, abs_zero, zero_add] at h
      have hsub : |((3 / 2 : ℝ) * t₁ - max 0 (4 * t₁ - L)) -
          ((3 / 2 : ℝ) * t₂ - max 0 (4 * t₂ - L))| ≤ (11 / 2 : ℝ) * |t₁ - t₂| := by
        rw [show ((3 / 2 : ℝ) * t₁ - max 0 (4 * t₁ - L)) -
            ((3 / 2 : ℝ) * t₂ - max 0 (4 * t₂ - L)) =
            (3 / 2 : ℝ) * (t₁ - t₂) - (max 0 (4 * t₁ - L) - max 0 (4 * t₂ - L)) by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        linarith
      exact h.trans hsub
    have hB : |max 0 (min ((3 / 2 : ℝ) * t₁) (L - t₁) - max 0 (3 * t₁ - L)) -
        max 0 (min ((3 / 2 : ℝ) * t₂) (L - t₂) - max 0 (3 * t₂ - L))| ≤
        (11 / 2 : ℝ) * |t₁ - t₂| := by
      have h := abs_max_sub_max_le_ls 0 (min ((3 / 2 : ℝ) * t₁) (L - t₁) - max 0 (3 * t₁ - L))
        0 (min ((3 / 2 : ℝ) * t₂) (L - t₂) - max 0 (3 * t₂ - L))
      rw [sub_self, abs_zero, zero_add] at h
      have hsub : |(min ((3 / 2 : ℝ) * t₁) (L - t₁) - max 0 (3 * t₁ - L)) -
          (min ((3 / 2 : ℝ) * t₂) (L - t₂) - max 0 (3 * t₂ - L))| ≤
          (11 / 2 : ℝ) * |t₁ - t₂| := by
        rw [show (min ((3 / 2 : ℝ) * t₁) (L - t₁) - max 0 (3 * t₁ - L)) -
            (min ((3 / 2 : ℝ) * t₂) (L - t₂) - max 0 (3 * t₂ - L)) =
            (min ((3 / 2 : ℝ) * t₁) (L - t₁) - min ((3 / 2 : ℝ) * t₂) (L - t₂)) -
              (max 0 (3 * t₁ - L) - max 0 (3 * t₂ - L)) by ring]
        exact (abs_sub _ _).trans (by linarith)
      exact h.trans hsub
    rw [show (max 0 ((3 / 2 : ℝ) * t₁ - max 0 (4 * t₁ - L)) +
          max 0 (min ((3 / 2 : ℝ) * t₁) (L - t₁) - max 0 (3 * t₁ - L))) -
        (max 0 ((3 / 2 : ℝ) * t₂ - max 0 (4 * t₂ - L)) +
          max 0 (min ((3 / 2 : ℝ) * t₂) (L - t₂) - max 0 (3 * t₂ - L))) =
        (max 0 ((3 / 2 : ℝ) * t₁ - max 0 (4 * t₁ - L)) -
          max 0 ((3 / 2 : ℝ) * t₂ - max 0 (4 * t₂ - L))) +
        (max 0 (min ((3 / 2 : ℝ) * t₁) (L - t₁) - max 0 (3 * t₁ - L)) -
          max 0 (min ((3 / 2 : ℝ) * t₂) (L - t₂) - max 0 (3 * t₂ - L))) by ring]
    exact (abs_add_le _ _).trans (by linarith [abs_nonneg (t₁ - t₂)])
  · unfold gPentagon; fun_prop

/-- Uniform `O(log log B)` comparison between `boxWLen B Y` and `gPentagon (log B) (log Y)`
for all `Y > 0` (`100 ≤ log B`). -/
private lemma abs_boxWLen_sub_gPentagon_le {B Y : ℝ}
    (hB_pos : 0 < B) (hL100 : 100 ≤ Real.log B) (hY_pos : 0 < Y) :
    |boxWLen B Y - gPentagon (Real.log B) (Real.log Y)| ≤
      3000 * Real.log (Real.log B) := by
  set L : ℝ := Real.log B
  set LL : ℝ := Real.log L
  set t : ℝ := Real.log Y
  have hL_pos : 0 < L := by linarith
  have hLL_ge1 : 1 ≤ LL := by
    have : Real.exp 1 ≤ 100 := by
      have h4 : Real.exp 1 ≤ 4 := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
          have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
        have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
          calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
            _ ≤ (Real.exp (-1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
            _ = Real.exp (-1 : ℝ) := by rw [sq, ← Real.exp_add]; norm_num
        rw [Real.exp_neg] at hsq
        have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 4) (Real.exp_pos 1)).mp hsq
        norm_num at this; exact this
      linarith
    have h1 := Real.log_le_log (Real.exp_pos 1) (this.trans hL100)
    rwa [Real.log_exp] at h1
  have hlog2_le_LL : Real.log 2 ≤ LL :=
    (Real.log_le_log zero_lt_two (by norm_num : (2 : ℝ) ≤ 100)).trans
      (Real.log_le_log (by norm_num) hL100)
  have hlpr_eq : ∀ {a b : ℝ}, 0 < a → 0 < b →
      logPosRatio a b = max 0 (Real.log b - Real.log a) := by
    intro a b ha hb
    unfold logPosRatio
    rcases le_or_gt a b with hle | hgt
    · rw [max_eq_right hle, max_eq_right (sub_nonneg.mpr (Real.log_le_log ha hle))]
    · rw [max_eq_left hgt.le, sub_self, max_eq_left (sub_nonpos.mpr (Real.log_le_log hb hgt.le))]
  have hlog_max : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.log (max a b) = max (Real.log a) (Real.log b) := by
    intro a b ha hb
    rcases le_or_gt a b with hle | hgt
    · rw [max_eq_right hle, max_eq_right (Real.log_le_log ha hle)]
    · rw [max_eq_left hgt.le, max_eq_left (Real.log_le_log hb hgt.le)]
  have hlog_min : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.log (min a b) = min (Real.log a) (Real.log b) := by
    intro a b ha hb
    rcases le_or_gt a b with hle | hgt
    · rw [min_eq_left hle, min_eq_left (Real.log_le_log ha hle)]
    · rw [min_eq_right hgt.le, min_eq_right (Real.log_le_log hb hgt.le)]
  -- Half A
  have hwALo_pos : 0 < wALo B Y := lt_of_lt_of_le (pow_pos hL_pos 240) (le_max_left _ _)
  have hwAHi_pos : 0 < wAHi B Y := by unfold wAHi; positivity
  have hlog_wALo : Real.log (wALo B Y) = max (240 * LL) (4 * t - L + 300 * LL) := by
    unfold wALo
    rw [hlog_max (pow_pos hL_pos 240) (by positivity),
      Real.log_pow, Real.log_div (by positivity) hB_pos.ne',
      Real.log_mul (pow_pos hY_pos 4).ne' (pow_pos hL_pos 300).ne',
      Real.log_pow, Real.log_pow]
    dsimp only [L, LL, t]; push_cast; ring_nf
  have hlog_wAHi : Real.log (wAHi B Y) = (3 / 2 : ℝ) * t - 750 * LL := by
    unfold wAHi
    rw [Real.log_div (by positivity) (pow_pos hL_pos 750).ne',
      Real.log_rpow hY_pos, Real.log_pow]
    dsimp only [L, LL, t]; push_cast; ring
  have hHalfA :
      |logPosRatio (wALo B Y) (wAHi B Y) - max 0 ((3 / 2 : ℝ) * t - max 0 (4 * t - L))| ≤
        1300 * LL := by
    rw [hlpr_eq hwALo_pos hwAHi_pos, hlog_wAHi, hlog_wALo]
    have h1 := abs_max_sub_max_le_ls 0 (((3 / 2 : ℝ) * t - 750 * LL) - max (240 * LL) (4 * t - L + 300 * LL))
      0 ((3 / 2 : ℝ) * t - max 0 (4 * t - L))
    rw [sub_self, abs_zero, zero_add] at h1
    have h2 := abs_max_sub_max_le_ls (240 * LL) (4 * t - L + 300 * LL) 0 (4 * t - L)
    have h240_abs : |240 * LL| = 240 * LL := abs_of_nonneg (by linarith)
    have h300_abs : |300 * LL| = 300 * LL := abs_of_nonneg (by linarith)
    have h750_abs : |750 * LL| = 750 * LL := abs_of_nonneg (by linarith)
    rw [sub_zero, show (4 * t - L + 300 * LL) - (4 * t - L) = 300 * LL by ring,
      h240_abs, h300_abs] at h2
    refine h1.trans ?_
    rw [show ((3 / 2 : ℝ) * t - 750 * LL - max (240 * LL) (4 * t - L + 300 * LL)) -
        ((3 / 2 : ℝ) * t - max 0 (4 * t - L)) =
        -(750 * LL) - (max (240 * LL) (4 * t - L + 300 * LL) - max 0 (4 * t - L)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, h750_abs]
    linarith
  -- Half B
  have hwBLo_pos : 0 < wBLo B Y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hwBHi_pos : 0 < wBHi B Y := by unfold wBHi; positivity
  have hlog_wBLo : Real.log (wBLo B Y) = max 0 (3 * t - L + 280 * LL - Real.log 2) := by
    unfold wBLo
    rw [hlog_max zero_lt_one (by positivity), Real.log_one,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (pow_pos hY_pos 3).ne' (pow_pos hL_pos 280).ne',
      Real.log_mul two_ne_zero hB_pos.ne', Real.log_pow, Real.log_pow]
    dsimp only [L, LL, t]; push_cast; ring_nf
  have hlog_wBHi : Real.log (wBHi B Y) = min ((3 / 2 : ℝ) * t - 750 * LL) (L - t - 312 * LL) := by
    unfold wBHi
    rw [hlog_min (by positivity) (by positivity),
      Real.log_div (by positivity) (pow_pos hL_pos 750).ne',
      Real.log_rpow hY_pos, Real.log_pow,
      Real.log_div hB_pos.ne' (by positivity),
      Real.log_mul hY_pos.ne' (pow_pos hL_pos 312).ne', Real.log_pow]
    dsimp only [L, LL, t]; push_cast; ring_nf
  have hHalfB :
      |logPosRatio (wBLo B Y) (wBHi B Y) -
          max 0 (min ((3 / 2 : ℝ) * t) (L - t) - max 0 (3 * t - L))| ≤
        1400 * LL := by
    rw [hlpr_eq hwBLo_pos hwBHi_pos, hlog_wBHi, hlog_wBLo]
    have h1 := abs_max_sub_max_le_ls 0
      (min ((3 / 2 : ℝ) * t - 750 * LL) (L - t - 312 * LL) - max 0 (3 * t - L + 280 * LL - Real.log 2))
      0 (min ((3 / 2 : ℝ) * t) (L - t) - max 0 (3 * t - L))
    rw [sub_self, abs_zero, zero_add] at h1
    have hmin_d := abs_min_sub_min_le_ls ((3 / 2 : ℝ) * t - 750 * LL) (L - t - 312 * LL)
      ((3 / 2 : ℝ) * t) (L - t)
    have h750_abs : |750 * LL| = 750 * LL := abs_of_nonneg (by linarith)
    have h312_abs : |312 * LL| = 312 * LL := abs_of_nonneg (by linarith)
    have h280_abs : |280 * LL - Real.log 2| = 280 * LL - Real.log 2 := abs_of_nonneg (by linarith)
    rw [show ((3 / 2 : ℝ) * t - 750 * LL) - (3 / 2 : ℝ) * t = -(750 * LL) by ring,
      show (L - t - 312 * LL) - (L - t) = -(312 * LL) by ring,
      abs_neg, abs_neg, h750_abs, h312_abs] at hmin_d
    have hmax_d := abs_max_sub_max_le_ls 0 (3 * t - L + 280 * LL - Real.log 2) 0 (3 * t - L)
    rw [sub_self, abs_zero, zero_add,
      show (3 * t - L + 280 * LL - Real.log 2) - (3 * t - L) = 280 * LL - Real.log 2 by ring,
      h280_abs] at hmax_d
    refine h1.trans ?_
    rw [show (min ((3 / 2 : ℝ) * t - 750 * LL) (L - t - 312 * LL) -
            max 0 (3 * t - L + 280 * LL - Real.log 2)) -
          (min ((3 / 2 : ℝ) * t) (L - t) - max 0 (3 * t - L)) =
        (min ((3 / 2 : ℝ) * t - 750 * LL) (L - t - 312 * LL) - min ((3 / 2 : ℝ) * t) (L - t)) -
          (max 0 (3 * t - L + 280 * LL - Real.log 2) - max 0 (3 * t - L)) by ring]
    exact (abs_sub _ _).trans (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
  unfold boxWLen gPentagon
  dsimp only [L, t]
  rw [show (logPosRatio (wALo B Y) (wAHi B Y) + logPosRatio (wBLo B Y) (wBHi B Y)) -
        (max 0 ((3 / 2 : ℝ) * t - max 0 (4 * t - L)) +
          max 0 (min ((3 / 2 : ℝ) * t) (L - t) - max 0 (3 * t - L))) =
      (logPosRatio (wALo B Y) (wAHi B Y) - max 0 ((3 / 2 : ℝ) * t - max 0 (4 * t - L))) +
        (logPosRatio (wBLo B Y) (wBHi B Y) -
          max 0 (min ((3 / 2 : ℝ) * t) (L - t) - max 0 (3 * t - L))) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Exact 3-piece evaluation of the pentagon logarithmic integral:
`∫ y in 1..√B, gPentagon (log B) (log y) / y = (5 / 24) * (log B)²` for `B ≥ 16`. -/
private lemma integral_gPentagon_eq_five_twentyfourths {B : ℝ} (hB16 : 16 ≤ B) :
    (∫ y in (1 : ℝ)..(Real.sqrt B),
      gPentagon (Real.log B) (Real.log y) / y) = (5 / 24 : ℝ) * (Real.log B) ^ 2 := by
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  have hL_nn : 0 ≤ L := Real.log_nonneg hB1
  set b₁ : ℝ := B ^ (1 / 4 : ℝ)
  set b₂ : ℝ := B ^ (1 / 3 : ℝ)
  set b₃ : ℝ := Real.sqrt B
  have hb₁_ge1 : 1 ≤ b₁ := Real.one_le_rpow hB1 (by norm_num)
  have hb₁_le_b₂ : b₁ ≤ b₂ := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hb₃_eq : b₃ = B ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow B
  have hb₂_le_b₃ : b₂ ≤ b₃ := by
    rw [hb₃_eq]; exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hlog_b₁ : Real.log b₁ = L / 4 := by
    dsimp only [b₁, L]; rw [Real.log_rpow hB_pos]; ring
  have hlog_b₂ : Real.log b₂ = L / 3 := by
    dsimp only [b₂, L]; rw [Real.log_rpow hB_pos]; ring
  have hlog_b₃ : Real.log b₃ = L / 2 := Real.log_sqrt hB_pos.le
  have hcont_g : ContinuousOn (fun y : ℝ => gPentagon L (Real.log y) / y) (Set.Icc 1 b₃) := by
    refine ContinuousOn.div ?_ continuousOn_id
      (fun y hy => ne_of_gt (lt_of_lt_of_le zero_lt_one hy.1))
    exact (gPentagon_bounds_and_lip hL_nn).2.2.comp_continuousOn
      (Real.continuousOn_log.mono (fun y hy => ne_of_gt (lt_of_lt_of_le zero_lt_one hy.1)))
  have hint_sub : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → b ≤ b₃ →
      IntervalIntegrable (fun y : ℝ => gPentagon L (Real.log y) / y) volume a b := by
    intro a b ha hab hb
    exact (hcont_g.mono (fun y hy => by
      rw [Set.uIcc_of_le hab] at hy
      exact ⟨ha.trans hy.1, hy.2.trans hb⟩)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl hb₁_ge1 (hb₁_le_b₂.trans hb₂_le_b₃))
        (hint_sub hb₁_ge1 (hb₁_le_b₂.trans hb₂_le_b₃) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub hb₁_ge1 hb₁_le_b₂ hb₂_le_b₃)
        (hint_sub (hb₁_ge1.trans hb₁_le_b₂) hb₂_le_b₃ le_rfl)]
  -- Interval 1: `[1, B^(1/4)]`, `gPentagon L (log y) = 3 * log y`
  have hInt1 : (∫ y in (1 : ℝ)..b₁, gPentagon L (Real.log y) / y) = (3 / 32 : ℝ) * L ^ 2 := by
    have hcongr : ∀ y ∈ Set.uIcc (1 : ℝ) b₁,
        gPentagon L (Real.log y) / y = 3 * Real.log y / y := by
      intro y hy
      rw [Set.uIcc_of_le hb₁_ge1] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
      set t := Real.log y
      have ht_lo : 0 ≤ t := Real.log_nonneg hy.1
      have ht_hi : t ≤ L / 4 := (Real.log_le_log hy_pos hy.2).trans hlog_b₁.le
      unfold gPentagon
      rw [max_eq_left (by linarith : 4 * t - L ≤ 0), sub_zero,
        max_eq_right (by linarith : 0 ≤ (3 / 2 : ℝ) * t),
        min_eq_left (by linarith : (3 / 2 : ℝ) * t ≤ L - t),
        max_eq_left (by linarith : 3 * t - L ≤ 0), sub_zero,
        max_eq_right (by linarith : 0 ≤ (3 / 2 : ℝ) * t)]
      dsimp only [t]; ring
    rw [intervalIntegral.integral_congr hcongr]
    let F₁ (y : ℝ) : ℝ := (3 / 2 : ℝ) * (Real.log y) ^ 2
    have hderiv₁ : ∀ y ∈ Set.uIcc (1 : ℝ) b₁, HasDerivAt F₁ (3 * Real.log y / y) y := by
      intro y hy
      rw [Set.uIcc_of_le hb₁_ge1] at hy
      have hy_ne : y ≠ 0 := by linarith [hy.1]
      have hd := (((Real.hasDerivAt_log hy_ne).pow 2).const_mul (3 / 2 : ℝ))
      convert hd using 1; push_cast; field_simp [hy_ne]
    have hint₁ : IntervalIntegrable (fun y : ℝ => 3 * Real.log y / y) volume (1 : ℝ) b₁ := by
      refine (ContinuousOn.div ?_ continuousOn_id (fun y hy => ?_)).intervalIntegrable
      · exact continuousOn_const.mul (Real.continuousOn_log.mono fun y hy => by
          rw [Set.uIcc_of_le hb₁_ge1] at hy
          exact ne_of_gt (lt_of_lt_of_le zero_lt_one hy.1))
      · rw [Set.uIcc_of_le hb₁_ge1] at hy
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one hy.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₁ hint₁]
    dsimp only [F₁]; rw [hlog_b₁, Real.log_one]; ring
  -- Interval 2: `[B^(1/4), B^(1/3)]`, `gPentagon L (log y) = L - log y`
  have hInt2 : (∫ y in b₁..b₂, gPentagon L (Real.log y) / y) = (5 / 18 - 7 / 32 : ℝ) * L ^ 2 := by
    have hcongr : ∀ y ∈ Set.uIcc b₁ b₂,
        gPentagon L (Real.log y) / y = (L - Real.log y) / y := by
      intro y hy
      rw [Set.uIcc_of_le hb₁_le_b₂] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hb₁_ge1.trans hy.1)
      set t := Real.log y
      have ht_lo : L / 4 ≤ t := hlog_b₁.symm.le.trans (Real.log_le_log (by linarith) hy.1)
      have ht_hi : t ≤ L / 3 := (Real.log_le_log hy_pos hy.2).trans hlog_b₂.le
      unfold gPentagon
      rw [max_eq_right (by linarith : 0 ≤ 4 * t - L),
        max_eq_right (by linarith : 0 ≤ (3 / 2 : ℝ) * t - (4 * t - L)),
        min_eq_left (by linarith : (3 / 2 : ℝ) * t ≤ L - t),
        max_eq_left (by linarith : 3 * t - L ≤ 0), sub_zero,
        max_eq_right (by linarith : 0 ≤ (3 / 2 : ℝ) * t)]
      dsimp only [t]; ring
    rw [intervalIntegral.integral_congr hcongr]
    let F₂ (y : ℝ) : ℝ := L * Real.log y - (1 / 2 : ℝ) * (Real.log y) ^ 2
    have hderiv₂ : ∀ y ∈ Set.uIcc b₁ b₂, HasDerivAt F₂ ((L - Real.log y) / y) y := by
      intro y hy
      rw [Set.uIcc_of_le hb₁_le_b₂] at hy
      have hy_ne : y ≠ 0 := by linarith [hb₁_ge1, hy.1]
      have hd := ((Real.hasDerivAt_log hy_ne).const_mul L).sub
        (((Real.hasDerivAt_log hy_ne).pow 2).const_mul (1 / 2 : ℝ))
      convert hd using 1; push_cast; field_simp [hy_ne]
    have hint₂ : IntervalIntegrable (fun y : ℝ => (L - Real.log y) / y) volume b₁ b₂ := by
      refine (ContinuousOn.div ?_ continuousOn_id (fun y hy => ?_)).intervalIntegrable
      · exact continuousOn_const.sub (Real.continuousOn_log.mono fun y hy => by
          rw [Set.uIcc_of_le hb₁_le_b₂] at hy
          exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hb₁_ge1.trans hy.1)))
      · rw [Set.uIcc_of_le hb₁_le_b₂] at hy
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hb₁_ge1.trans hy.1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₂ hint₂]
    dsimp only [F₂]; rw [hlog_b₂, hlog_b₁]; ring
  -- Interval 3: `[B^(1/3), √B]`, `gPentagon L (log y) = 2 * L - 4 * log y`
  have hInt3 : (∫ y in b₂..b₃, gPentagon L (Real.log y) / y) = (1 / 2 - 4 / 9 : ℝ) * L ^ 2 := by
    have hcongr : ∀ y ∈ Set.uIcc b₂ b₃,
        gPentagon L (Real.log y) / y = (2 * L - 4 * Real.log y) / y := by
      intro y hy
      rw [Set.uIcc_of_le hb₂_le_b₃] at hy
      have hb₂_ge1 : 1 ≤ b₂ := hb₁_ge1.trans hb₁_le_b₂
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hb₂_ge1.trans hy.1)
      set t := Real.log y
      have ht_lo : L / 3 ≤ t := hlog_b₂.symm.le.trans (Real.log_le_log (by linarith) hy.1)
      have ht_hi : t ≤ L / 2 := (Real.log_le_log hy_pos hy.2).trans hlog_b₃.le
      unfold gPentagon
      rcases le_or_gt t (2 * L / 5) with hmid | hmid
      · rw [max_eq_right (by linarith : 0 ≤ 4 * t - L),
          max_eq_right (by linarith : 0 ≤ (3 / 2 : ℝ) * t - (4 * t - L)),
          min_eq_left (by linarith : (3 / 2 : ℝ) * t ≤ L - t),
          max_eq_right (by linarith : 0 ≤ 3 * t - L),
          max_eq_right (by linarith : 0 ≤ (3 / 2 : ℝ) * t - (3 * t - L))]
        dsimp only [t]; ring
      · rw [max_eq_right (by linarith : 0 ≤ 4 * t - L),
          max_eq_left (by linarith : (3 / 2 : ℝ) * t - (4 * t - L) ≤ 0), zero_add,
          min_eq_right (by linarith : L - t ≤ (3 / 2 : ℝ) * t),
          max_eq_right (by linarith : 0 ≤ 3 * t - L),
          max_eq_right (by linarith : 0 ≤ (L - t) - (3 * t - L))]
        dsimp only [t]; ring
    rw [intervalIntegral.integral_congr hcongr]
    let F₃ (y : ℝ) : ℝ := 2 * L * Real.log y - 2 * (Real.log y) ^ 2
    have hderiv₃ : ∀ y ∈ Set.uIcc b₂ b₃, HasDerivAt F₃ ((2 * L - 4 * Real.log y) / y) y := by
      intro y hy
      rw [Set.uIcc_of_le hb₂_le_b₃] at hy
      have hy_ne : y ≠ 0 := by linarith [hb₁_ge1, hb₁_le_b₂, hy.1]
      have hd := ((Real.hasDerivAt_log hy_ne).const_mul (2 * L)).sub
        (((Real.hasDerivAt_log hy_ne).pow 2).const_mul 2)
      convert hd using 1; push_cast; field_simp [hy_ne]; ring
    have hint₃ : IntervalIntegrable (fun y : ℝ => (2 * L - 4 * Real.log y) / y) volume b₂ b₃ := by
      refine (ContinuousOn.div ?_ continuousOn_id (fun y hy => ?_)).intervalIntegrable
      · exact continuousOn_const.sub (continuousOn_const.mul
          (Real.continuousOn_log.mono fun y hy => by
            rw [Set.uIcc_of_le hb₂_le_b₃] at hy
            exact ne_of_gt (lt_of_lt_of_le zero_lt_one ((hb₁_ge1.trans hb₁_le_b₂).trans hy.1))))
      · rw [Set.uIcc_of_le hb₂_le_b₃] at hy
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one ((hb₁_ge1.trans hb₁_le_b₂).trans hy.1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₃ hint₃]
    dsimp only [F₃]; rw [hlog_b₃, hlog_b₂]; ring
  rw [hInt1, hInt2, hInt3]; ring

set_option maxHeartbeats 800000 in
/-- **Vertical Midpoint Riemann Sum Theorem (`abs_vert_riemann_sub_pentagon_le`)**:
Above `exists_B0_full c`, the 1D vertical sum `∑_{k, j} (S_k / Y_{k, j}) * boxWLen B Y_{k, j}`
approximates `(5 / 24) * (log B)²` within `O((log B) log (log B))`. -/
private lemma abs_vert_riemann_sub_pentagon_le (c : CubicCoeffs) :
    ∃ B₁ : ℝ, B0Base c ≤ B₁ ∧
      ∀ {B : ℝ}, B₁ ≤ B →
        |(∑ k ∈ activeKBands B,
            ∑ j ∈ Finset.range (2 ^ rGrid B),
              ((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j)) -
          (5 / 24 : ℝ) * (Real.log B) ^ 2| ≤
          15000 * Real.log B * Real.log (Real.log B) := by
  obtain ⟨B₁, hB1_base, hB1_gap⟩ := exists_B0_full c
  refine ⟨B₁, hB1_base, fun {B} hB => ?_⟩
  have hBB : B0Base c ≤ B := hB1_base.trans hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hBB
  have hB_pos : 0 < B := by linarith
  obtain ⟨hL100, _, hLL4⟩ := log_ge_of_B0Base hBB
  set L : ℝ := Real.log B
  set LL : ℝ := Real.log L
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLL1 : 1 ≤ LL := by linarith
  obtain ⟨hkLo_le_kHi, hkHi_lo, hkHi_hi⟩ := two_pow_kHi_succ_bounds (hB1_gap hB) hL100
  obtain ⟨hkLo_lo, hkLo_hi⟩ := two_pow_kLo_bounds hL100
  obtain ⟨hg_bd, hg_lip, hg_cont⟩ := gPentagon_bounds_and_lip hL_pos.le
  -- Step V1: swap `boxWLen B Y` for `gPentagon L (Real.log Y)`
  let V_box : ℝ := ∑ k ∈ activeKBands B,
    ∑ j ∈ Finset.range (2 ^ rGrid B),
      ((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j)
  let V_pent : ℝ := ∑ k ∈ activeKBands B,
    ∑ j ∈ Finset.range (2 ^ rGrid B),
      ((boxSide B k : ℝ) / yCenterKJ B k j) * gPentagon L (Real.log (yCenterKJ B k j))
  have hV1 : |V_box - V_pent| ≤ 9000 * L * LL := by
    dsimp only [V_box, V_pent]
    rw [← Finset.sum_sub_distrib]
    have hk_pt : ∀ k ∈ activeKBands B,
        |(∑ j ∈ Finset.range (2 ^ rGrid B),
            ((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j)) -
          (∑ j ∈ Finset.range (2 ^ rGrid B),
            ((boxSide B k : ℝ) / yCenterKJ B k j) * gPentagon L (Real.log (yCenterKJ B k j)))| ≤
          3000 * LL := by
      intro k hk
      rw [← Finset.sum_sub_distrib]
      have hj_pt : ∀ j ∈ Finset.range (2 ^ rGrid B),
          |((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j) -
            ((boxSide B k : ℝ) / yCenterKJ B k j) * gPentagon L (Real.log (yCenterKJ B k j))| ≤
            ((boxSide B k : ℝ) / yCenterKJ B k j) * (3000 * LL) := by
        intro j _
        have hY_pos : 0 < yCenterKJ B k j := by unfold yCenterKJ yLoKJ; positivity
        rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hY_pos.le)]
        exact mul_le_mul_of_nonneg_left
          (abs_boxWLen_sub_gPentagon_le hB_pos hL100 hY_pos)
          (div_nonneg (Nat.cast_nonneg _) hY_pos.le)
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ rGrid B),
              ((boxSide B k : ℝ) / yCenterKJ B k j) * (3000 * LL) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hj_pt)
        _ = (∑ j ∈ Finset.range (2 ^ rGrid B), (boxSide B k : ℝ) / yCenterKJ B k j) * (3000 * LL) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (3000 * LL) :=
            mul_le_mul_of_nonneg_right (sum_j_side_div_yCenter_le hk) (by positivity)
        _ = 3000 * LL := one_mul _
    calc _ ≤ ∑ _k ∈ activeKBands B, (3000 * LL) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hk_pt)
      _ = ((#(activeKBands B) : ℕ) : ℝ) * (3000 * LL) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * L) * (3000 * LL) :=
          mul_le_mul_of_nonneg_right (card_activeKBands_le_ls hB16 hL100) (by positivity)
      _ = 9000 * L * LL := by ring
  -- Step V2: compare `V_pent` with `∫ y in (2^(kLo B))..(2^(kHi B + 1)), gPentagon L (log y) / y`
  let f_int (y : ℝ) : ℝ := gPentagon L (Real.log y) / y
  have hint_f : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → IntervalIntegrable f_int volume a b := by
    intro a b ha hab
    refine (ContinuousOn.div ?_ continuousOn_id (fun y hy => ?_)).intervalIntegrable
    · exact hg_cont.comp_continuousOn (Real.continuousOn_log.mono fun y hy => by
        rw [Set.uIcc_of_le hab] at hy
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one (ha.trans hy.1)))
    · rw [Set.uIcc_of_le hab] at hy
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (ha.trans hy.1))
  have hV2 :
      |V_pent - ∫ y in ((2 ^ kLo B : ℕ) : ℝ)..((2 ^ (kHi B + 1) : ℕ) : ℝ), f_int y| ≤
        300 * L * LL := by
    -- Telescope `∫` over `k ∈ activeKBands B` and `j ∈ range (2 ^ rGrid B)`
    let a_kj (k j : ℕ) : ℝ := ((2 ^ k : ℕ) : ℝ) + (j : ℝ) * (boxSide B k : ℝ)
    have htele_k : ∀ k ∈ activeKBands B,
        (∑ j ∈ Finset.range (2 ^ rGrid B), ∫ y in a_kj k j..a_kj k (j + 1), f_int y) =
          ∫ y in ((2 ^ k : ℕ) : ℝ)..((2 ^ (k + 1) : ℕ) : ℝ), f_int y := by
      intro k hk
      have hk_r : rGrid B ≤ k :=
        (Nat.le_add_right _ 10).trans ((rGrid_le_kLo B).trans (Finset.mem_Icc.mp hk).1)
      have hmul : ((2 ^ rGrid B : ℕ) : ℝ) * (boxSide B k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast two_pow_rGrid_mul_boxSide hk_r
      have ha_0 : a_kj k 0 = ((2 ^ k : ℕ) : ℝ) := by dsimp only [a_kj]; simp
      have ha_end : a_kj k (2 ^ rGrid B) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
        dsimp only [a_kj]; rw [hmul, pow_succ]; push_cast; ring
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ => by
          have h1 : 1 ≤ a_kj k j := by
            dsimp only [a_kj]
            have : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.one_le_cast.mpr Nat.one_le_two_pow
            have hnn : (0 : ℝ) ≤ (j : ℝ) * (boxSide B k : ℝ) := by positivity
            linarith
          have h2 : a_kj k j ≤ a_kj k (j + 1) := by
            dsimp only [a_kj]; push_cast
            have : (0 : ℝ) ≤ (boxSide B k : ℝ) := Nat.cast_nonneg _
            linarith
          exact hint_f h1 h2),
        ha_0, ha_end]
    have htele_all :
        (∑ k ∈ activeKBands B, ∫ y in ((2 ^ k : ℕ) : ℝ)..((2 ^ (k + 1) : ℕ) : ℝ), f_int y) =
          ∫ y in ((2 ^ kLo B : ℕ) : ℝ)..((2 ^ (kHi B + 1) : ℕ) : ℝ), f_int y := by
      have hIco : activeKBands B = Finset.Ico (kLo B) (kHi B + 1) := by
        unfold activeKBands; ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIco, Finset.sum_Ico_eq_sum_range]
      let b_m (m : ℕ) : ℝ := ((2 ^ (kLo B + m) : ℕ) : ℝ)
      have hcongr_m :
          (∑ m ∈ Finset.range (kHi B + 1 - kLo B),
            ∫ y in ((2 ^ (kLo B + m) : ℕ) : ℝ)..((2 ^ (kLo B + m + 1) : ℕ) : ℝ), f_int y) =
          ∑ m ∈ Finset.range (kHi B + 1 - kLo B), ∫ y in b_m m..b_m (m + 1), f_int y :=
        Finset.sum_congr rfl fun m _ => by dsimp only [b_m]; rw [Nat.add_assoc]
      rw [hcongr_m, intervalIntegral.sum_integral_adjacent_intervals (fun m _ => by
          dsimp only [b_m]
          exact hint_f (Nat.one_le_cast.mpr Nat.one_le_two_pow)
            (Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))))]
      dsimp only [b_m]
      rw [Nat.add_zero, Nat.add_sub_of_le (Nat.le_succ_of_le hkLo_le_kHi)]
    rw [← htele_all, ← Finset.sum_congr rfl htele_k]
    dsimp only [V_pent]
    rw [← Finset.sum_sub_distrib]
    have hk_pt2 : ∀ k ∈ activeKBands B,
        |(∑ j ∈ Finset.range (2 ^ rGrid B),
            ((boxSide B k : ℝ) / yCenterKJ B k j) * gPentagon L (Real.log (yCenterKJ B k j))) -
          (∑ j ∈ Finset.range (2 ^ rGrid B), ∫ y in a_kj k j..a_kj k (j + 1), f_int y)| ≤
        100 := by
      intro k hk
      have hk_r : rGrid B ≤ k :=
        (Nat.le_add_right _ 10).trans ((rGrid_le_kLo B).trans (Finset.mem_Icc.mp hk).1)
      have hmul : ((2 ^ rGrid B : ℕ) : ℝ) * (boxSide B k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast two_pow_rGrid_mul_boxSide hk_r
      set S : ℝ := (boxSide B k : ℝ)
      have hS_pos : 0 < S := by unfold S boxSide; positivity
      rw [← Finset.sum_sub_distrib]
      have hj_pt2 : ∀ j ∈ Finset.range (2 ^ rGrid B),
          |(S / yCenterKJ B k j) * gPentagon L (Real.log (yCenterKJ B k j)) -
            ∫ y in a_kj k j..a_kj k (j + 1), f_int y| ≤ (S / yCenterKJ B k j) * 100 := by
        intro j _
        set Y := yCenterKJ B k j
        have hY_eq : Y = a_kj k j + S / 2 := by
          dsimp only [Y, yCenterKJ, yLoKJ, a_kj, S]; push_cast; ring
        have ha_hi : a_kj k (j + 1) = a_kj k j + S := by
          dsimp only [a_kj, S]; push_cast; ring
        have hY_ge_2k : ((2 ^ k : ℕ) : ℝ) ≤ Y := by
          rw [hY_eq]; dsimp only [a_kj]
          have : (0 : ℝ) ≤ (j : ℝ) * S + S / 2 := by positivity
          linarith
        have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_ge_2k
        have hS_le_Y : S ≤ Y / (4 * L ^ 400) := by
          rw [le_div_iff₀ (by positivity)]
          calc S * (4 * L ^ 400) = (4 * L ^ 400) * S := mul_comm _ _
            _ ≤ ((2 ^ rGrid B : ℕ) : ℝ) * S :=
                mul_le_mul_of_nonneg_right (two_pow_rGrid_ge_ls hL100) hS_pos.le
            _ = ((2 ^ k : ℕ) : ℝ) := hmul
            _ ≤ Y := hY_ge_2k
        have hS_le_Y4 : S ≤ Y / 4 :=
          hS_le_Y.trans (div_le_div_of_nonneg_left hY_pos.le (by norm_num)
            (by have : (1 : ℝ) ≤ L ^ 400 := one_le_pow₀ hL1; linarith))
        have hconst : (S / Y) * gPentagon L (Real.log Y) =
            ∫ _ in a_kj k j..a_kj k (j + 1), (gPentagon L (Real.log Y) / Y) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, ha_hi, add_sub_cancel_left]
          ring
        have ha_ge1 : 1 ≤ a_kj k j := by
          dsimp only [a_kj]
          have : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.one_le_cast.mpr Nat.one_le_two_pow
          have : (0 : ℝ) ≤ (j : ℝ) * S := by positivity
          linarith
        have ha_ord : a_kj k j ≤ a_kj k (j + 1) := by rw [ha_hi]; linarith
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_f ha_ge1 ha_ord)]
        have hpt_y : ∀ y ∈ Set.uIoc (a_kj k j) (a_kj k (j + 1)),
            ‖gPentagon L (Real.log Y) / Y - f_int y‖ ≤ 100 / Y := by
          intro y hy
          rw [Set.uIoc_of_le ha_ord] at hy
          rw [Real.norm_eq_abs]
          have hy_lo : Y / 2 ≤ y := by linarith [hy.1, hY_eq, hS_le_Y4]
          have hy_pos : 0 < y := lt_of_lt_of_le (half_pos hY_pos) hy_lo
          have hy_diff : |y - Y| ≤ S := by
            rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hY_eq, ha_hi]
          -- Elementary `log` Lipschitz on `[Y / 2, ∞)` via `Real.log_le_sub_one_of_pos`
          have hlog_diff : |Real.log Y - Real.log y| ≤ 2 * S / Y := by
            rw [abs_le]; constructor
            · have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hY_pos)
              rw [Real.log_div hy_pos.ne' hY_pos.ne'] at h1
              have h2 : y / Y - 1 = (y - Y) / Y := by field_simp [hY_pos.ne']
              have h3 : (y - Y) / Y ≤ S / Y :=
                div_le_div_of_nonneg_right ((le_abs_self _).trans hy_diff) hY_pos.le
              have h4 : S / Y ≤ 2 * S / Y :=
                div_le_div_of_nonneg_right (by linarith) hY_pos.le
              linarith
            · have h1 := Real.log_le_sub_one_of_pos (div_pos hY_pos hy_pos)
              rw [Real.log_div hY_pos.ne' hy_pos.ne'] at h1
              have h2 : Y / y - 1 = (Y - y) / y := by field_simp [hy_pos.ne']
              have h3 : (Y - y) / y ≤ S / (Y / 2) := by
                have ha : Y - y ≤ S := by linarith [neg_le_abs (y - Y), hy_diff]
                exact (div_le_div_of_nonneg_right ha hy_pos.le).trans
                  (div_le_div_of_nonneg_left hS_pos.le (half_pos hY_pos) hy_lo)
              have h4 : S / (Y / 2) = 2 * S / Y := by ring
              linarith
          have hg_d : |gPentagon L (Real.log Y) - gPentagon L (Real.log y)| ≤ 32 * S / Y := by
            calc |gPentagon L (Real.log Y) - gPentagon L (Real.log y)|
                ≤ 16 * |Real.log Y - Real.log y| := hg_lip _ _
              _ ≤ 16 * (2 * S / Y) := mul_le_mul_of_nonneg_left hlog_diff (by norm_num)
              _ = 32 * S / Y := by ring
          have hsplit_f : gPentagon L (Real.log Y) / Y - f_int y =
              (gPentagon L (Real.log Y) - gPentagon L (Real.log y)) / Y +
                gPentagon L (Real.log y) * ((y - Y) / (Y * y)) := by
            dsimp only [f_int]; field_simp [hY_pos.ne', hy_pos.ne']; ring
          have hterm1 : |(gPentagon L (Real.log Y) - gPentagon L (Real.log y)) / Y| ≤ 32 / Y := by
            rw [abs_div, abs_of_pos hY_pos]
            refine div_le_div_of_nonneg_right ?_ hY_pos.le
            have hSY1 : S / Y ≤ 1 := (div_le_one hY_pos).mpr (hS_le_Y4.trans (by linarith))
            calc |gPentagon L (Real.log Y) - gPentagon L (Real.log y)|
                ≤ 32 * (S / Y) := by linarith [show 32 * S / Y = 32 * (S / Y) by ring]
              _ ≤ 32 * 1 := mul_le_mul_of_nonneg_left hSY1 (by norm_num)
              _ = 32 := mul_one _
          have hterm2 : |gPentagon L (Real.log y) * ((y - Y) / (Y * y))| ≤ 4 / Y := by
            rw [abs_mul, abs_of_nonneg (hg_bd _).1, abs_div,
              abs_of_pos (mul_pos hY_pos hy_pos)]
            have h1 : |y - Y| / (Y * y) ≤ S / (Y * (Y / 2)) :=
              (div_le_div_of_nonneg_right hy_diff (mul_pos hY_pos hy_pos).le).trans
                (div_le_div_of_nonneg_left hS_pos.le
                  (mul_pos hY_pos (half_pos hY_pos))
                  (mul_le_mul_of_nonneg_left hy_lo hY_pos.le))
            have h2 : (2 * L) * (S / (Y * (Y / 2))) ≤ 4 / Y := by
              have hLS : L * S ≤ Y := by
                have hL_400 : L ≤ 4 * L ^ 400 := by
                  calc L ≤ L ^ 400 :=
                        (by rw [pow_one] : L ≤ L ^ 1).trans (pow_le_pow_right₀ hL1 (by norm_num))
                    _ ≤ 4 * L ^ 400 := by linarith [pow_pos hL_pos 400]
                calc L * S ≤ (4 * L ^ 400) * S := mul_le_mul_of_nonneg_right hL_400 hS_pos.le
                  _ ≤ Y := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hS_le_Y
              calc (2 * L) * (S / (Y * (Y / 2)))
                  = 4 * (L * S) / Y ^ 2 := by field_simp [hY_pos.ne']; ring
                _ ≤ 4 * Y / Y ^ 2 :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLS (by norm_num))
                      (sq_nonneg Y)
                _ = 4 / Y := by field_simp [hY_pos.ne']
            exact (mul_le_mul (hg_bd _).2 h1 (by positivity) (by positivity)).trans h2
          rw [hsplit_f]
          calc |(gPentagon L (Real.log Y) - gPentagon L (Real.log y)) / Y +
                gPentagon L (Real.log y) * ((y - Y) / (Y * y))|
              ≤ 32 / Y + 4 / Y := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
            _ ≤ 100 / Y := by
                rw [show (32 : ℝ) / Y + 4 / Y = 36 / Y by ring]
                exact div_le_div_of_nonneg_right (by norm_num) hY_pos.le
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt_y
        have hsub_a : |a_kj k (j + 1) - a_kj k j| = S := by
          rw [ha_hi, add_sub_cancel_left, abs_of_pos hS_pos]
        rw [Real.norm_eq_abs, hsub_a] at hnorm
        refine hnorm.trans (le_of_eq ?_); ring
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ rGrid B), (S / yCenterKJ B k j) * 100 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hj_pt2)
        _ = (∑ j ∈ Finset.range (2 ^ rGrid B), S / yCenterKJ B k j) * 100 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * 100 := mul_le_mul_of_nonneg_right (sum_j_side_div_yCenter_le hk) (by norm_num)
        _ = 100 := one_mul _
    calc _ ≤ ∑ _k ∈ activeKBands B, (100 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hk_pt2)
      _ = ((#(activeKBands B) : ℕ) : ℝ) * 100 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * L) * (100 * LL) :=
          mul_le_mul (card_activeKBands_le_ls hB16 hL100) (by linarith) (by norm_num) (by positivity)
      _ = 300 * L * LL := by ring
  -- Step V3: endpoint completion `[2^(kLo B), 2^(kHi B + 1)] → [1, √B]`
  have hlog_inv_int : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b →
      (∫ y in a..b, (2 * L) / y) = 2 * L * (Real.log b - Real.log a) := by
    intro a b ha hab
    let F_l (y : ℝ) : ℝ := 2 * L * Real.log y
    have hderiv_l : ∀ y ∈ Set.uIcc a b, HasDerivAt F_l ((2 * L) / y) y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      have hy_ne : y ≠ 0 := by linarith [ha, hy.1]
      have hd := (Real.hasDerivAt_log hy_ne).const_mul (2 * L)
      convert hd using 1; ring
    have hint_l : IntervalIntegrable (fun y : ℝ => (2 * L) / y) volume a b :=
      (continuousOn_const.div continuousOn_id (fun y hy => by
        rw [Set.uIcc_of_le hab] at hy
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one (ha.trans hy.1)))).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_l hint_l]
    dsimp only [F_l]; ring
  have hV3 :
      |(∫ y in ((2 ^ kLo B : ℕ) : ℝ)..((2 ^ (kHi B + 1) : ℕ) : ℝ), f_int y) -
        (∫ y in (1 : ℝ)..(Real.sqrt B), f_int y)| ≤ 5200 * L * LL := by
    set y₁ : ℝ := ((2 ^ kLo B : ℕ) : ℝ)
    set y₂ : ℝ := ((2 ^ (kHi B + 1) : ℕ) : ℝ)
    have hy₁_ge1 : 1 ≤ y₁ := Nat.one_le_cast.mpr Nat.one_le_two_pow
    have hy₁_le_y₂ : y₁ ≤ y₂ :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ_of_le hkLo_le_kHi))
    have hy₂_le_sqB : y₂ ≤ Real.sqrt B :=
      hkHi_hi.trans (div_le_self (Real.sqrt_nonneg B) (one_le_pow₀ hL1))
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_f le_rfl hy₁_ge1) (hint_f hy₁_ge1 (hy₁_le_y₂.trans hy₂_le_sqB)),
      ← intervalIntegral.integral_add_adjacent_intervals
          (hint_f hy₁_ge1 hy₁_le_y₂) (hint_f (hy₁_ge1.trans hy₁_le_y₂) hy₂_le_sqB),
      show (∫ y in y₁..y₂, f_int y) -
          ((∫ x in (1 : ℝ)..y₁, f_int x) +
            ((∫ x in y₁..y₂, f_int x) + ∫ x in y₂..Real.sqrt B, f_int x)) =
        -((∫ x in (1 : ℝ)..y₁, f_int x) + (∫ x in y₂..Real.sqrt B, f_int x)) by ring,
      abs_neg]
    have hnn_lo : 0 ≤ ∫ x in (1 : ℝ)..y₁, f_int x :=
      intervalIntegral.integral_nonneg hy₁_ge1 fun y hy =>
        div_nonneg (hg_bd _).1 (by linarith [hy.1])
    have hnn_hi : 0 ≤ ∫ x in y₂..Real.sqrt B, f_int x :=
      intervalIntegral.integral_nonneg hy₂_le_sqB fun y hy =>
        div_nonneg (hg_bd _).1 (by linarith [hy₁_ge1, hy₁_le_y₂, hy.1])
    rw [abs_of_nonneg (add_nonneg hnn_lo hnn_hi)]
    have hlo_bd : (∫ x in (1 : ℝ)..y₁, f_int x) ≤ 2600 * L * LL := by
      calc (∫ x in (1 : ℝ)..y₁, f_int x)
          ≤ ∫ x in (1 : ℝ)..y₁, (2 * L) / x :=
            intervalIntegral.integral_mono_on hy₁_ge1 (hint_f le_rfl hy₁_ge1)
              (continuousOn_const.div continuousOn_id (fun y hy => by
                rw [Set.uIcc_of_le hy₁_ge1] at hy
                exact ne_of_gt (lt_of_lt_of_le zero_lt_one hy.1))).intervalIntegrable
              (fun y hy => div_le_div_of_nonneg_right (hg_bd _).2 (by linarith [hy.1]))
        _ = 2 * L * (Real.log y₁ - Real.log 1) := hlog_inv_int le_rfl hy₁_ge1
        _ ≤ 2600 * L * LL := by
            rw [Real.log_one, sub_zero]
            have hlog_y₁ : Real.log y₁ ≤ 1300 * LL := by
              have h1 := Real.log_le_log (zero_lt_one.trans_le hy₁_ge1) hkLo_hi
              rw [Real.log_mul (by norm_num) (pow_pos hL_pos 1200).ne',
                Real.log_pow, Real.log_pow] at h1
              have h2 : Real.log 2 ≤ 1 :=
                (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
              dsimp only [L, LL] at h1 ⊢
              push_cast at h1
              linarith
            calc 2 * L * Real.log y₁ ≤ 2 * L * (1300 * LL) :=
                  mul_le_mul_of_nonneg_left hlog_y₁ (by positivity)
              _ = 2600 * L * LL := by ring
    have hhi_bd : (∫ x in y₂..Real.sqrt B, f_int x) ≤ 2600 * L * LL := by
      have hy₂_ge1 : 1 ≤ y₂ := hy₁_ge1.trans hy₁_le_y₂
      calc (∫ x in y₂..Real.sqrt B, f_int x)
          ≤ ∫ x in y₂..Real.sqrt B, (2 * L) / x :=
            intervalIntegral.integral_mono_on hy₂_le_sqB (hint_f hy₂_ge1 hy₂_le_sqB)
              (continuousOn_const.div continuousOn_id (fun y hy => by
                rw [Set.uIcc_of_le hy₂_le_sqB] at hy
                exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hy₂_ge1.trans hy.1)))).intervalIntegrable
              (fun y hy => div_le_div_of_nonneg_right (hg_bd _).2 (by linarith [hy₂_ge1, hy.1]))
        _ = 2 * L * (Real.log (Real.sqrt B) - Real.log y₂) := hlog_inv_int hy₂_ge1 hy₂_le_sqB
        _ ≤ 2600 * L * LL := by
            have hsqB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
            have h1 := Real.log_le_log (by positivity) hkHi_lo
            rw [Real.log_mul (by norm_num) (div_pos hsqB_pos (pow_pos hL_pos 1200)).ne',
              Real.log_div hsqB_pos.ne' (pow_pos hL_pos 1200).ne', Real.log_pow,
              show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1
            have hlog8 : Real.log 8 ≤ 100 * LL := by
              rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
              have h2 : Real.log 2 ≤ 1 :=
                (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
              push_cast; linarith
            have hgap : Real.log (Real.sqrt B) - Real.log y₂ ≤ 1300 * LL := by
              push_cast at h1; linarith
            calc 2 * L * (Real.log (Real.sqrt B) - Real.log y₂)
                ≤ 2 * L * (1300 * LL) := mul_le_mul_of_nonneg_left hgap (by positivity)
              _ = 2600 * L * LL := by ring
    linarith
  -- Combine Steps V1, V2, V3 + `integral_gPentagon_eq_five_twentyfourths`
  have hInt_exact : (∫ y in (1 : ℝ)..(Real.sqrt B), f_int y) = (5 / 24 : ℝ) * L ^ 2 :=
    integral_gPentagon_eq_five_twentyfourths hB16
  rw [← hInt_exact]
  change |V_box - ∫ y in (1 : ℝ)..(Real.sqrt B), f_int y| ≤ _
  have hsplit :
      V_box - (∫ y in (1 : ℝ)..(Real.sqrt B), f_int y) =
        (V_box - V_pent) +
          (V_pent - ∫ y in ((2 ^ kLo B : ℕ) : ℝ)..((2 ^ (kHi B + 1) : ℕ) : ℝ), f_int y) +
          ((∫ y in ((2 ^ kLo B : ℕ) : ℝ)..((2 ^ (kHi B + 1) : ℕ) : ℝ), f_int y) -
            (∫ y in (1 : ℝ)..(Real.sqrt B), f_int y)) := by ring
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have hsum := add_le_add (add_le_add hV1 hV2) hV3
  linarith [show (0 : ℝ) ≤ L * LL by positivity]

set_option maxHeartbeats 800000 in
/-- Asymptotic evaluation of `boxMainSum ch c B` to `(5 / 24) * tauInfty c * eulerProductAdic c * B * (log B)²`
within `O_c(B (log B) log (log B))`. -/
theorem abs_boxMainSum_sub_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ B₁ C_main : ℝ, B0Base c ≤ B₁ ∧ 0 < C_main ∧
      ∀ (ch : Bool) {B : ℝ}, B₁ ≤ B →
        |boxMainSum ch c B -
            (5 / 24 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2| ≤
          C_main * B * Real.log B * Real.log (Real.log B) := by
  obtain ⟨C_horiz, hCh_pos, hhoriz⟩ := abs_horiz_riemann_sub_tauInfty_le hc
  obtain ⟨B₁, hB1_base, hvert⟩ := abs_vert_riemann_sub_pentagon_le c
  obtain ⟨B₂, hB2_base, hB2_gap⟩ := exists_B0_full c
  have hκ_pos := eulerProductAdic_pos hc
  have hτ_pos := tauInfty_pos hc
  let C_main : ℝ := eulerProductAdic c * (12 * C_horiz + 15000 * tauInfty c) + 1
  refine ⟨max B₁ B₂, C_main, hB1_base.trans (le_max_left _ _), by positivity, fun ch {B} hB => ?_⟩
  have hB1 : B₁ ≤ B := (le_max_left _ _).trans hB
  have hB2 : B₂ ≤ B := (le_max_right _ _).trans hB
  have hBB : B0Base c ≤ B := hB1_base.trans hB1
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hBB
  have hB_pos : 0 < B := by linarith
  obtain ⟨hL100, _, hLL4⟩ := log_ge_of_B0Base hBB
  set L : ℝ := Real.log B
  set LL : ℝ := Real.log L
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLL1 : 1 ≤ LL := by linarith
  let V_box : ℝ := ∑ k ∈ activeKBands B,
    ∑ j ∈ Finset.range (2 ^ rGrid B),
      ((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j)
  -- Horizontal replacement error on `boxMainSum`: `≤ eulerProductAdic c * B * 12 * C_horiz * L^(-2)`
  have hboxW_ub : ∀ k ∈ activeKBands B, ∀ j ∈ Finset.range (2 ^ rGrid B),
      boxWLen B (yCenterKJ B k j) ≤ 4 * L := by
    intro k hk j hj
    have hj_lt : j < 2 ^ rGrid B := Finset.mem_range.mp hj
    have hk_r : rGrid B ≤ k :=
      (Nat.le_add_right _ 10).trans ((rGrid_le_kLo B).trans (Finset.mem_Icc.mp hk).1)
    have hby := boxY_bounds_of_lt (q := ⟨k, j, 0⟩) hk_r hj_lt
    set Y := yCenterKJ B k j
    have hY_ge1 : 1 ≤ Y := by
      have h1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.one_le_cast.mpr Nat.one_le_two_pow
      have h2 : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ k + j * boxSide B k : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_add_right _ _)
      have h3 : (0 : ℝ) ≤ (boxSide B k : ℝ) / 2 := by positivity
      unfold Y yCenterKJ yLoKJ; linarith
    have hY_le_sqB : Y ≤ Real.sqrt B := by
      have hY_le_2k1 : Y ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
        unfold Y yCenterKJ yLoKJ
        have h1 : (boxYLo B ⟨k, j, 0⟩ : ℝ) + (boxSide B k : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast hby.2
        unfold boxYLo at h1; dsimp only at h1; linarith
      have hk_hi : k ≤ kHi B := (Finset.mem_Icc.mp hk).2
      have hpow_le : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ ((2 ^ (kHi B + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hk_hi))
      obtain ⟨_, _, h2kHi⟩ := two_pow_kHi_succ_bounds (hB2_gap hB2) hL100
      exact (hY_le_2k1.trans hpow_le).trans
        (h2kHi.trans (div_le_self (Real.sqrt_nonneg B) (one_le_pow₀ hL1)))
    have hWhi_le_B : Y ^ (3 / 2 : ℝ) / L ^ 750 ≤ B := by
      have hY32 : Y ^ (3 / 2 : ℝ) ≤ Y ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
        rwa [Real.rpow_ofNat] at h
      calc Y ^ (3 / 2 : ℝ) / L ^ 750 ≤ Y ^ (3 / 2 : ℝ) :=
            div_le_self (by positivity) (one_le_pow₀ hL1)
        _ ≤ Y ^ 2 := hY32
        _ ≤ (Real.sqrt B) ^ 2 := pow_le_pow_left₀ (by linarith) hY_le_sqB 2
        _ = B := Real.sq_sqrt hB_pos.le
    have hlpr_le : ∀ {a b : ℝ}, 1 ≤ a → b ≤ B → logPosRatio a b ≤ 2 * L := by
      intro a b ha hb
      unfold logPosRatio
      rcases le_or_gt a b with hle | hgt
      · rw [max_eq_right hle]
        have h1 : Real.log b ≤ L := Real.log_le_log (lt_of_lt_of_le zero_lt_one (ha.trans hle)) hb
        have h2 : 0 ≤ Real.log a := Real.log_nonneg ha
        linarith
      · rw [max_eq_left hgt.le, sub_self]; positivity
    unfold boxWLen
    have hA1 : 1 ≤ wALo B Y := (one_le_pow₀ hL1).trans (le_max_left _ _)
    have hB1' : 1 ≤ wBLo B Y := le_max_left 1 _
    exact (add_le_add (hlpr_le hA1 hWhi_le_B)
      (hlpr_le hB1' ((min_le_left _ _).trans hWhi_le_B))).trans (by linarith)
  have hHoriz_step :
      |boxMainSum ch c B - eulerProductAdic c * B * (tauInfty c * V_box)| ≤
        eulerProductAdic c * (12 * C_horiz) * B * L * LL := by
    unfold boxMainSum
    rw [sum_goodBoxes_eq_triple, ← mul_sub, abs_mul,
      abs_of_pos (mul_pos hκ_pos hB_pos)]
    dsimp only [V_box]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hk_pt : ∀ k ∈ activeKBands B,
        |(∑ j ∈ Finset.range (2 ^ rGrid B),
            ∑ i ∈ (Finset.Icc (-boxIMax B) (boxIMax B)).filter
                (fun i : ℤ => GridBox.mk k j i ∈ goodBoxes c B),
              ((boxSide B k : ℝ) ^ 2 / (boxYCenter B ⟨k, j, i⟩) ^ 2) *
                chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩) *
                boxWLen B (boxYCenter B ⟨k, j, i⟩)) -
          tauInfty c *
            ∑ j ∈ Finset.range (2 ^ rGrid B),
              ((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j)| ≤
        4 * C_horiz * L ^ (-3 : ℝ) := by
      intro k hk
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hj_pt : ∀ j ∈ Finset.range (2 ^ rGrid B),
          |(∑ i ∈ (Finset.Icc (-boxIMax B) (boxIMax B)).filter
                (fun i : ℤ => GridBox.mk k j i ∈ goodBoxes c B),
              ((boxSide B k : ℝ) ^ 2 / (boxYCenter B ⟨k, j, i⟩) ^ 2) *
                chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩) *
                boxWLen B (boxYCenter B ⟨k, j, i⟩)) -
            tauInfty c * (((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j))| ≤
          ((boxSide B k : ℝ) / yCenterKJ B k j) * (4 * C_horiz * L ^ (-3 : ℝ)) := by
        intro j hj
        have hrew : ∀ i : ℤ,
            ((boxSide B k : ℝ) ^ 2 / (boxYCenter B ⟨k, j, i⟩) ^ 2) *
              chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩) *
              boxWLen B (boxYCenter B ⟨k, j, i⟩) =
            (((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j)) *
              (((boxSide B k : ℝ) / yCenterKJ B k j) *
                chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) := by
          intro i
          change _ / (yCenterKJ B k j) ^ 2 * _ * boxWLen B (yCenterKJ B k j) = _
          ring
        simp_rw [hrew]
        rw [← Finset.mul_sum]
        rw [show tauInfty c * (((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j)) =
              (((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j)) * tauInfty c by ring,
          ← mul_sub, abs_mul]
        have hY_pos : 0 < yCenterKJ B k j := by unfold yCenterKJ yLoKJ; positivity
        have hfac_nn : 0 ≤ ((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j) :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) hY_pos.le) (boxWLen_nonneg hL1)
        rw [abs_of_nonneg hfac_nn]
        calc (((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j)) *
              |(∑ i ∈ (Finset.Icc (-boxIMax B) (boxIMax B)).filter
                    (fun i : ℤ => GridBox.mk k j i ∈ goodBoxes c B),
                  ((boxSide B k : ℝ) / yCenterKJ B k j) *
                    chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩)) - tauInfty c|
            ≤ (((boxSide B k : ℝ) / yCenterKJ B k j) * (4 * L)) * (C_horiz * L ^ (-4 : ℝ)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (hboxW_ub k hk j hj)
                  (div_nonneg (Nat.cast_nonneg _) hY_pos.le))
                (hhoriz ch hBB hk hj) (abs_nonneg _) (by positivity)
          _ = ((boxSide B k : ℝ) / yCenterKJ B k j) *
                (4 * C_horiz * (L ^ (1 : ℝ) * L ^ (-4 : ℝ))) := by rw [Real.rpow_one]; ring
          _ = ((boxSide B k : ℝ) / yCenterKJ B k j) * (4 * C_horiz * L ^ (-3 : ℝ)) := by
              rw [← Real.rpow_add hL_pos]; norm_num
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ rGrid B),
              ((boxSide B k : ℝ) / yCenterKJ B k j) * (4 * C_horiz * L ^ (-3 : ℝ)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hj_pt)
        _ = (∑ j ∈ Finset.range (2 ^ rGrid B), (boxSide B k : ℝ) / yCenterKJ B k j) *
              (4 * C_horiz * L ^ (-3 : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (4 * C_horiz * L ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_j_side_div_yCenter_le hk) (by positivity)
        _ = 4 * C_horiz * L ^ (-3 : ℝ) := one_mul _
    have hsum_k :
        |∑ k ∈ activeKBands B,
          ((∑ j ∈ Finset.range (2 ^ rGrid B),
              ∑ i ∈ (Finset.Icc (-boxIMax B) (boxIMax B)).filter
                  (fun i : ℤ => GridBox.mk k j i ∈ goodBoxes c B),
                ((boxSide B k : ℝ) ^ 2 / (boxYCenter B ⟨k, j, i⟩) ^ 2) *
                  chamberKernelSlice ch c (boxSlope B ⟨k, j, i⟩) *
                  boxWLen B (boxYCenter B ⟨k, j, i⟩)) -
            tauInfty c *
              ∑ j ∈ Finset.range (2 ^ rGrid B),
                ((boxSide B k : ℝ) / yCenterKJ B k j) * boxWLen B (yCenterKJ B k j))| ≤
        12 * C_horiz * (L * LL) := by
      have hLm2_le : L ^ (-2 : ℝ) ≤ L * LL := by
        calc L ^ (-2 : ℝ) ≤ L ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          _ = 1 * 1 := by rw [Real.rpow_zero]; ring
          _ ≤ L * LL := mul_le_mul hL1 hLL1 zero_le_one hL_pos.le
      calc _ ≤ ∑ _k ∈ activeKBands B, (4 * C_horiz * L ^ (-3 : ℝ)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hk_pt)
        _ = ((#(activeKBands B) : ℕ) : ℝ) * (4 * C_horiz * L ^ (-3 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * L) * (4 * C_horiz * L ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (card_activeKBands_le_ls hB16 hL100) (by positivity)
        _ = 12 * C_horiz * (L ^ (1 : ℝ) * L ^ (-3 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 12 * C_horiz * L ^ (-2 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
        _ ≤ 12 * C_horiz * (L * LL) := mul_le_mul_of_nonneg_left hLm2_le (by positivity)
    calc eulerProductAdic c * B * _
        ≤ eulerProductAdic c * B * (12 * C_horiz * (L * LL)) :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = eulerProductAdic c * (12 * C_horiz) * B * L * LL := by ring
  have hVert_step :
      |eulerProductAdic c * B * (tauInfty c * V_box) -
          (5 / 24 : ℝ) * tauInfty c * eulerProductAdic c * B * L ^ 2| ≤
        eulerProductAdic c * (15000 * tauInfty c) * B * L * LL := by
    rw [show eulerProductAdic c * B * (tauInfty c * V_box) -
          (5 / 24 : ℝ) * tauInfty c * eulerProductAdic c * B * L ^ 2 =
        (eulerProductAdic c * tauInfty c * B) * (V_box - (5 / 24 : ℝ) * L ^ 2) by ring,
      abs_mul, abs_of_pos (by positivity)]
    calc (eulerProductAdic c * tauInfty c * B) * |V_box - (5 / 24 : ℝ) * L ^ 2|
        ≤ (eulerProductAdic c * tauInfty c * B) * (15000 * L * LL) :=
          mul_le_mul_of_nonneg_left (hvert hB1) (by positivity)
      _ = eulerProductAdic c * (15000 * tauInfty c) * B * L * LL := by ring
  have hsplit :
      boxMainSum ch c B - (5 / 24 : ℝ) * tauInfty c * eulerProductAdic c * B * L ^ 2 =
        (boxMainSum ch c B - eulerProductAdic c * B * (tauInfty c * V_box)) +
          (eulerProductAdic c * B * (tauInfty c * V_box) -
            (5 / 24 : ℝ) * tauInfty c * eulerProductAdic c * B * L ^ 2) := by ring
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add hHoriz_step hVert_step)).trans ?_
  have : eulerProductAdic c * (12 * C_horiz) * B * L * LL +
      eulerProductAdic c * (15000 * tauInfty c) * B * L * LL =
      (eulerProductAdic c * (12 * C_horiz + 15000 * tauInfty c)) * (B * L * LL) := by ring
  rw [this]
  have hBLL_nn : 0 ≤ B * L * LL := by positivity
  dsimp only [C_main]; linarith

/-! ### Section 3: Chamber (`5 / 48`) and Full-Surface (`5 / 24 = alphaPeyre`) Asymptotics -/

private lemma primChamber_subset_of_le (ch : Bool) (c : CubicCoeffs) {B₁ B₂ : ℝ}
    (hle : B₁ ≤ B₂) : primChamber ch c B₁ ⊆ primChamber ch c B₂ := by
  intro p hp
  rw [mem_primChamber] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

private lemma log_sixteen_bounds :
    2 ≤ Real.log 16 ∧ (1 / 2 : ℝ) ≤ Real.log (Real.log 16) := by
  have hlog2 := half_le_log_two_ls
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hL16 : 2 ≤ Real.log 16 := by linarith
  exact ⟨hL16, hlog2.trans (Real.log_le_log zero_lt_two hL16)⟩

set_option maxHeartbeats 800000 in
/-- **Primitive Chamber Asymptotic (`5 / 12` constant before `4`-to-`1` canonical sign quotient)**:
For every `ch : Bool`, `c : CubicCoeffs` with `NoRatRoot c`, and all `B ≥ 16`,
`|#(primChamber ch c B) - (5 / 12) * τ_∞(S_c) * (∏_p τ_p(S_c)) * B * (log B)²| ≤ C * B * (log B) * log (log B)`. -/
theorem primChamber_asymptotic_error (ch : Bool) {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B →
      |((#(primChamber ch c B) : ℕ) : ℝ) -
          (5 / 12 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2| ≤
        C * B * Real.log B * Real.log (Real.log B) := by
  obtain ⟨B₀_red, C_red, hB0_red_base, hCred_pos, hred⟩ :=
    abs_card_primChamber_sub_two_boxCenterSieve_le hc
  obtain ⟨C_s1, hCs1_pos, hs1⟩ := abs_boxCenterSieveSum_sub_boxMainSum_le hc
  obtain ⟨C_sq, hCsq_pos, hsq⟩ := sum_goodBoxes_side_sq_slice_le hc
  obtain ⟨B₁, C_main, hB1_base, hCmain_pos, hmain⟩ := abs_boxMainSum_sub_le hc
  set B_th : ℝ := max B₀_red B₁
  have hBth_base : B0Base c ≤ B_th := hB0_red_base.trans (le_max_left _ _)
  have hBth_16 : 16 ≤ B_th := (sixteen_le_B0Base c).trans hBth_base
  let C_hi : ℝ := C_red + 2 * C_s1 * (1 + C_sq) + 2 * C_main
  have hChi_pos : 0 < C_hi := by dsimp only [C_hi]; positivity
  -- Bound above `B_th`
  have h_above : ∀ {B : ℝ}, B_th ≤ B →
      |((#(primChamber ch c B) : ℕ) : ℝ) -
          (5 / 12 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2| ≤
        C_hi * B * Real.log B * Real.log (Real.log B) := by
    intro B hB
    have hBB : B0Base c ≤ B := hBth_base.trans hB
    have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (hBth_16.trans hB)
    obtain ⟨hL100, _, hLL4⟩ := log_ge_of_B0Base hBB
    set L : ℝ := Real.log B
    set LL : ℝ := Real.log L
    have hL_pos : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hLL1 : 1 ≤ LL := by linarith
    have hb_red := hred ch ((le_max_left _ _).trans hB)
    have hb_s1 : 2 * |boxCenterSieveSum ch c B - boxMainSum ch c B| ≤
        2 * C_s1 * (1 + C_sq) * B * L * LL := by
      have h1 := hs1 ch hBB
      have h2 := hsq ch hBB
      have hLm18 : L ^ (-18 : ℝ) ≤ L :=
        (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (-18 : ℝ) ≤ 0)).trans
          ((Real.rpow_zero L).le.trans hL1)
      calc 2 * |boxCenterSieveSum ch c B - boxMainSum ch c B|
          ≤ 2 * (C_s1 * B * (L ^ (-18 : ℝ) + C_sq * L)) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)))
              zero_le_two
        _ ≤ 2 * (C_s1 * B * (L + C_sq * L)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hLm18 le_rfl) (by positivity))
              zero_le_two
        _ = 2 * C_s1 * (1 + C_sq) * B * L * 1 := by ring
        _ ≤ 2 * C_s1 * (1 + C_sq) * B * L * LL :=
            mul_le_mul_of_nonneg_left hLL1 (by positivity)
    have hb_main :
        2 * |boxMainSum ch c B -
              (5 / 24 : ℝ) * tauInfty c * eulerProductAdic c * B * L ^ 2| ≤
          2 * C_main * B * L * LL := by
      calc 2 * |boxMainSum ch c B -
                (5 / 24 : ℝ) * tauInfty c * eulerProductAdic c * B * L ^ 2|
          ≤ 2 * (C_main * B * L * LL) :=
            mul_le_mul_of_nonneg_left (hmain ch ((le_max_right _ _).trans hB)) zero_le_two
        _ = 2 * C_main * B * L * LL := by ring
    have hsplit :
        ((#(primChamber ch c B) : ℕ) : ℝ) -
          (5 / 12 : ℝ) * tauInfty c * eulerProductAdic c * B * L ^ 2 =
        (((#(primChamber ch c B) : ℕ) : ℝ) - 2 * boxCenterSieveSum ch c B) +
          2 * (boxCenterSieveSum ch c B - boxMainSum ch c B) +
          2 * (boxMainSum ch c B -
            (5 / 24 : ℝ) * tauInfty c * eulerProductAdic c * B * L ^ 2) := by ring
    rw [hsplit]
    have h2abs : ∀ x : ℝ, |2 * x| = 2 * |x| := fun x => by
      rw [abs_mul, abs_of_pos zero_lt_two]
    have htri :
        |(((#(primChamber ch c B) : ℕ) : ℝ) - 2 * boxCenterSieveSum ch c B) +
            2 * (boxCenterSieveSum ch c B - boxMainSum ch c B) +
            2 * (boxMainSum ch c B -
              (5 / 24 : ℝ) * tauInfty c * eulerProductAdic c * B * L ^ 2)| ≤
          |((#(primChamber ch c B) : ℕ) : ℝ) - 2 * boxCenterSieveSum ch c B| +
            2 * |boxCenterSieveSum ch c B - boxMainSum ch c B| +
            2 * |boxMainSum ch c B -
              (5 / 24 : ℝ) * tauInfty c * eulerProductAdic c * B * L ^ 2| := by
      refine (abs_add_le _ _).trans ?_
      rw [h2abs]
      refine add_le_add ?_ le_rfl
      refine (abs_add_le _ _).trans ?_
      rw [h2abs]
    refine (htri.trans (add_le_add (add_le_add hb_red hb_s1) hb_main)).trans (le_of_eq ?_)
    dsimp only [C_hi]; ring
  -- Extend from `B ≥ B_th` down to all `16 ≤ B` using `primChamber_subset_of_le`
  obtain ⟨hL16_2, hLL16_half⟩ := log_sixteen_bounds
  have h16_denom_pos : 0 < (16 : ℝ) * Real.log 16 * Real.log (Real.log 16) := by
    have : 0 < Real.log 16 := by linarith
    have : 0 < Real.log (Real.log 16) := by linarith
    positivity
  let M_low : ℝ :=
    ((#(primChamber ch c B_th) : ℕ) : ℝ) +
      (5 / 12 : ℝ) * tauInfty c * eulerProductAdic c * B_th * (Real.log B_th) ^ 2 + 1
  have hMlow_pos : 0 < M_low := by
    dsimp only [M_low]
    have h1 := tauInfty_pos hc
    have h2 := eulerProductAdic_pos hc
    have h3 : 0 < B_th := by linarith
    positivity
  let C_tot : ℝ := C_hi + M_low / ((16 : ℝ) * Real.log 16 * Real.log (Real.log 16))
  refine ⟨C_tot, by dsimp only [C_tot]; positivity, fun B hB16 => ?_⟩
  have hL_ge : Real.log 16 ≤ Real.log B := Real.log_le_log (by norm_num) hB16
  have hLL_ge : Real.log (Real.log 16) ≤ Real.log (Real.log B) :=
    Real.log_le_log (by linarith) hL_ge
  have hBLL_pos : 0 < B * Real.log B * Real.log (Real.log B) := by
    have : 0 < B := by linarith
    have : 0 < Real.log B := by linarith
    have : 0 < Real.log (Real.log B) := by linarith
    positivity
  have hBLL_ge16 : (16 : ℝ) * Real.log 16 * Real.log (Real.log 16) ≤
      B * Real.log B * Real.log (Real.log B) :=
    mul_le_mul (mul_le_mul hB16 hL_ge (by linarith) (by linarith))
      hLL_ge (by linarith) (mul_nonneg (by linarith) (by linarith))
  rcases le_or_gt B_th B with hhi | hlo
  · refine (h_above hhi).trans ?_
    have : 0 ≤ (M_low / ((16 : ℝ) * Real.log 16 * Real.log (Real.log 16))) *
        (B * Real.log B * Real.log (Real.log B)) := by positivity
    dsimp only [C_tot]; linarith
  · have hcard_le : ((#(primChamber ch c B) : ℕ) : ℝ) ≤ ((#(primChamber ch c B_th) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (primChamber_subset_of_le ch c hlo.le))
    have hmain_le :
        (5 / 12 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2 ≤
          (5 / 12 : ℝ) * tauInfty c * eulerProductAdic c * B_th * (Real.log B_th) ^ 2 := by
      have h1 := tauInfty_pos hc
      have h2 := eulerProductAdic_pos hc
      have hL_th : Real.log B ≤ Real.log B_th := Real.log_le_log (by linarith) hlo.le
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hlo.le (by positivity))
        (pow_le_pow_left₀ (by linarith) hL_th 2)
        (sq_nonneg _) (by positivity)
    have habs_le :
        |((#(primChamber ch c B) : ℕ) : ℝ) -
            (5 / 12 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2| ≤ M_low := by
      refine (abs_sub _ _).trans ?_
      have h1 := tauInfty_pos hc
      have h2 := eulerProductAdic_pos hc
      have hB_pos : 0 < B := by linarith
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      dsimp only [M_low]; linarith
    calc _ ≤ M_low := habs_le
      _ = (M_low / ((16 : ℝ) * Real.log 16 * Real.log (Real.log 16))) *
            ((16 : ℝ) * Real.log 16 * Real.log (Real.log 16)) :=
          (div_mul_cancel₀ M_low h16_denom_pos.ne').symm
      _ ≤ (M_low / ((16 : ℝ) * Real.log 16 * Real.log (Real.log 16))) *
            (B * Real.log B * Real.log (Real.log B)) :=
          mul_le_mul_of_nonneg_left hBLL_ge16 (by positivity)
      _ ≤ C_tot * B * Real.log B * Real.log (Real.log B) := by
          have : 0 ≤ C_hi * (B * Real.log B * Real.log (Real.log B)) := by positivity
          dsimp only [C_tot]; linarith

/-- **Internal Torsor Chamber 1 (`height2 z ≤ height2 z'`) Quantitative Asymptotic**:
Contributes `(5 / 48) * τ_∞(S_c) * (∏_p τ_p(S_c)) * B * (log B)²` (after the `4`-to-`1` canonical
sign quotient on `primChamber false c B`, where `z` is the primitive projection of `[x₀ : x₁]` and
`height2 z' = H(y)`) with `O_c(B (log B) log (log B))` error. -/
private theorem chamberOne_asymptotic_error {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B →
      |((#(chamberOne c B) : ℕ) : ℝ) -
          (5 / 48 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2| ≤
        C * B * Real.log B * Real.log (Real.log B) := by
  obtain ⟨C, hC_pos, hprim⟩ := primChamber_asymptotic_error false hc
  refine ⟨C / 4, by positivity, fun B hB => ?_⟩
  have h4 := congrArg (Nat.cast : ℕ → ℝ) (card_primChamber_eq c B).1
  rw [Nat.cast_mul, Nat.cast_ofNat] at h4
  have hrew :
      ((#(chamberOne c B) : ℕ) : ℝ) -
        (5 / 48 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2 =
      (1 / 4 : ℝ) * (((#(primChamber false c B) : ℕ) : ℝ) -
        (5 / 12 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2) := by
    rw [h4]; ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc (1 / 4 : ℝ) * |((#(primChamber false c B) : ℕ) : ℝ) -
          (5 / 12 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2|
      ≤ (1 / 4 : ℝ) * (C * B * Real.log B * Real.log (Real.log B)) :=
        mul_le_mul_of_nonneg_left (hprim B hB) (by norm_num)
    _ = (C / 4) * B * Real.log B * Real.log (Real.log B) := by ring

/-- **Internal Torsor Chamber 2 (`height2 z' < height2 z`) Quantitative Asymptotic**:
Contributes the symmetric `(5 / 48) * τ_∞(S_c) * (∏_p τ_p(S_c)) * B * (log B)²` share (after the
`4`-to-`1` canonical sign quotient on `primChamber true c B`) with `O_c(B (log B) log (log B))`
error. -/
private theorem chamberTwo_asymptotic_error {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B →
      |((#(chamberTwo c B) : ℕ) : ℝ) -
          (5 / 48 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2| ≤
        C * B * Real.log B * Real.log (Real.log B) := by
  obtain ⟨C, hC_pos, hprim⟩ := primChamber_asymptotic_error true hc
  refine ⟨C / 4, by positivity, fun B hB => ?_⟩
  have h4 := congrArg (Nat.cast : ℕ → ℝ) (card_primChamber_eq c B).2
  rw [Nat.cast_mul, Nat.cast_ofNat] at h4
  have hrew :
      ((#(chamberTwo c B) : ℕ) : ℝ) -
        (5 / 48 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2 =
      (1 / 4 : ℝ) * (((#(primChamber true c B) : ℕ) : ℝ) -
        (5 / 12 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2) := by
    rw [h4]; ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc (1 / 4 : ℝ) * |((#(primChamber true c B) : ℕ) : ℝ) -
          (5 / 12 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2|
      ≤ (1 / 4 : ℝ) * (C * B * Real.log B * Real.log (Real.log B)) :=
        mul_le_mul_of_nonneg_left (hprim B hB) (by norm_num)
    _ = (C / 4) * B * Real.log B * Real.log (Real.log B) := by ring

/-- **Full-Surface Quantitative Manin–Peyre Asymptotic (`5 / 48 + 5 / 48 = 5 / 24 = alphaPeyre`)**:
For every binary cubic coefficient triple `c` with `NoRatRoot c`, there exists `C > 0` such that
for all `B ≥ 16`,
`|#(openPoints c B) - peyreConstant c · B · (log B)²| ≤ C · B · (log B) · log (log B)`. -/
theorem manin_peyre_error_all {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B →
      |((#(openPoints c B) : ℕ) : ℝ) - peyreConstant c * B * (Real.log B) ^ 2| ≤
        C * B * Real.log B * Real.log (Real.log B) := by
  obtain ⟨C₁, hC₁_pos, hch1⟩ := chamberOne_asymptotic_error hc
  obtain ⟨C₂, hC₂_pos, hch2⟩ := chamberTwo_asymptotic_error hc
  refine ⟨C₁ + C₂, by positivity, fun B hB => ?_⟩
  have hopen := congrArg (Nat.cast : ℕ → ℝ) (card_openPoints_eq_add_chambers hc B)
  rw [Nat.cast_add] at hopen
  have hsplit :
      ((#(openPoints c B) : ℕ) : ℝ) - peyreConstant c * B * (Real.log B) ^ 2 =
        (((#(chamberOne c B) : ℕ) : ℝ) -
          (5 / 48 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2) +
        (((#(chamberTwo c B) : ℕ) : ℝ) -
          (5 / 48 : ℝ) * tauInfty c * eulerProductAdic c * B * (Real.log B) ^ 2) := by
    rw [hopen]; unfold peyreConstant alphaPeyre; ring
  rw [hsplit]
  calc _ ≤ C₁ * B * Real.log B * Real.log (Real.log B) +
            C₂ * B * Real.log B * Real.log (Real.log B) :=
        (abs_add_le _ _).trans (add_le_add (hch1 B hB) (hch2 B hB))
    _ = (C₁ + C₂) * B * Real.log B * Real.log (Real.log B) := by ring

end QuinticDelPezzoOneThreeManin
