module

public import TruthMines.CompositionVandermonde.LocalCLT

/-!
# Fixed-alphabet Local-CLT rate bound and full `(q - 1) / (2 h)` separation from entropy

By induction on `q` via 1D binomial projections (`LocalCLT.lean`), we establish the exact
Local-CLT asymptotic for `log (inverseChance q k)` and the matching asymptotic lower bound for
D'yachkov, Polyanskii, Vorobyev and Shchukin's multinomial Shannon-entropy benchmark
`Composition.benchmark q h`. Evaluating our even and odd Vandermonde bounds at
`m(s) = (⌊√s⌋ + 1)(⌊s^(1/4)⌋ + 1) ≍ s^(3/4)` yields a unified all-order upper bound
`compVandermondeRate q h` (for all `q ≥ 2` and `h ≥ 3`, both even and odd) that eliminates
the entire `+(q - 1) / (2 h)` second-order term of `Composition.benchmark q h`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CompositionVandermonde

open Finset Function Real Filter
open scoped Classical Topology

open TruthMines.Composition

/-! ### Part A: Inductive `q`-ary Local-CLT for `inverseChance q k` -/

/-- Local-CLT leading scale `(4 π k / q)^((q - 1)/2) / √q` written without fractional powers. -/
def cltScale (q k : ℕ) : ℝ :=
  (√(4 * π * (k : ℝ) / (q : ℝ))) ^ (q - 1) / √(q : ℝ)

private theorem sumRange_eq (n : ℕ) (f : ℕ → ℕ) :
    sumRange n f = ∑ t ∈ range n, f t := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, ih, sum_range_succ]

private theorem tiesCardDP_one (k : ℕ) : tiesCardDP 1 k = 1 := by
  rw [tiesCardDP, sumRange_eq]
  rw [sum_eq_single k]
  · simp [tiesCardDP]
  · intro t ht htk
    rw [mem_range_succ_iff] at ht
    obtain ⟨m, hm⟩ : ∃ m, k - t = m + 1 := ⟨k - t - 1, by omega⟩
    rw [hm]
    simp [tiesCardDP]
  · simp

private theorem inverseChance_base_one (k : ℕ) : inverseChance 1 k = 1 := by
  unfold inverseChance
  rw [ties_card_eq_dp, tiesCardDP_one]
  simp

private theorem one_le_inverseChance {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    1 ≤ inverseChance q k := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rw [inverseChance_base_one]
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [inverseChance_zero]
    · exact (one_lt_inverseChance hq2 hk1).le

private theorem inverseChance_pos_of_one_le {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    0 < inverseChance q k :=
  zero_lt_one.trans_le (one_le_inverseChance hq k)

private theorem inv_inverseChance_succ {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    (inverseChance (q + 1) k)⁻¹ =
      ∑ t ∈ range (k + 1),
        binomProb (1 / ((q : ℝ) + 1)) k t ^ 2 * (inverseChance q (k - t))⁻¹ := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  unfold inverseChance
  simp_rw [ties_card_eq_dp]
  rw [inv_div, tiesCardDP]
  -- Note: `sumRange` was public in `SmallAlphabets.lean`, let's prove `sumRange_eq` inline if private
  have hsr (n : ℕ) (f : ℕ → ℕ) : sumRange n f = ∑ t ∈ range n, f t := by
    induction n with
    | zero => simp [sumRange]
    | succ n ih => rw [sumRange, ih, sum_range_succ]
  rw [hsr, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro t ht
  have htle : t ≤ k := mem_range_succ_iff.mp ht
  unfold binomProb
  rw [inv_div]
  have h1p : 1 - 1 / ((q : ℝ) + 1) = (q : ℝ) / ((q : ℝ) + 1) := by
    field_simp [hq1_pos.ne']; ring
  rw [h1p, Nat.cast_add, Nat.cast_one]
  have hpow_split : (((q : ℝ) + 1)) ^ (2 * k) =
      (((q : ℝ) + 1) ^ t) ^ 2 * (((q : ℝ) + 1) ^ (k - t)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add,
      show t * 2 + (k - t) * 2 = 2 * k by omega]
  have hq_pow : ((q : ℝ) ^ (k - t)) ^ 2 = (q : ℝ) ^ (2 * (k - t)) := by
    rw [← pow_mul, Nat.mul_comm]
  have hq_kt_ne : (q : ℝ) ^ (k - t) ≠ 0 := pow_ne_zero _ hq_pos.ne'
  have hq1_t_ne : (((q : ℝ) + 1) ^ t) ≠ 0 := pow_ne_zero _ hq1_pos.ne'
  have hq1_kt_ne : (((q : ℝ) + 1) ^ (k - t)) ≠ 0 := pow_ne_zero _ hq1_pos.ne'
  rw [hpow_split, ← hq_pow]
  simp_rw [div_pow, one_pow]
  push_cast
  field_simp [hq_kt_ne, hq1_t_ne, hq1_kt_ne]

private theorem cltScale_succ_factor {q k t : ℕ} (hq : 1 ≤ q) (ht : t < k) :
    cltScale (q + 1) k =
      √(4 * π * (1 / ((q : ℝ) + 1)) * (1 - 1 / ((q : ℝ) + 1)) * (k : ℝ)) *
        (√(((1 - 1 / ((q : ℝ) + 1)) * (k : ℝ)) / ((k - t : ℕ) : ℝ))) ^ (q - 1) *
        cltScale q (k - t) := by
  let p : ℝ := 1 / ((q : ℝ) + 1)
  change cltScale (q + 1) k =
    √(4 * π * p * (1 - p) * (k : ℝ)) *
      (√(((1 - p) * (k : ℝ)) / ((k - t : ℕ) : ℝ))) ^ (q - 1) *
      cltScale q (k - t)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hkt_pos : (0 : ℝ) < ((k - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - t)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1p : 1 - p = (q : ℝ) / ((q : ℝ) + 1) := by dsimp [p]; field_simp [hq1_pos.ne']; ring
  have h1p_pos : 0 < 1 - p := by rw [h1p]; positivity
  unfold cltScale
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hfirst :
      √(4 * π * p * (1 - p) * (k : ℝ)) / √(q : ℝ) =
        √(4 * π * (k : ℝ) / ((q : ℝ) + 1)) / √((q : ℝ) + 1) := by
    have hp1p : 4 * π * p * (1 - p) * (k : ℝ) =
        (q : ℝ) * (4 * π * (k : ℝ) / ((q : ℝ) + 1)) / ((q : ℝ) + 1) := by
      rw [h1p]; dsimp [p]; field_simp [hq1_pos.ne']
    rw [hp1p, sqrt_div (by positivity), sqrt_mul hq_pos.le]
    field_simp [(sqrt_pos.mpr hq_pos).ne', (sqrt_pos.mpr hq1_pos).ne']
  have hpow_merge :
      (√(((1 - p) * (k : ℝ)) / ((k - t : ℕ) : ℝ))) ^ (q - 1) *
          (√(4 * π * ((k - t : ℕ) : ℝ) / (q : ℝ))) ^ (q - 1) =
        (√(4 * π * (k : ℝ) / ((q : ℝ) + 1))) ^ (q - 1) := by
    rw [← mul_pow]
    congr 1
    rw [← sqrt_mul (div_nonneg (mul_nonneg h1p_pos.le hk_pos.le) hkt_pos.le)]
    congr 1
    rw [h1p]
    field_simp [hq_pos.ne', hq1_pos.ne', hkt_pos.ne']
  have hq_pow : (√(4 * π * (k : ℝ) / ((q : ℝ) + 1))) ^ q =
      √(4 * π * (k : ℝ) / ((q : ℝ) + 1)) *
        (√(4 * π * (k : ℝ) / ((q : ℝ) + 1))) ^ (q - 1) := by
    have hq_eq : q = q - 1 + 1 := (Nat.sub_add_cancel hq).symm
    nth_rw 2 [hq_eq]
    rw [pow_succ']
  rw [hq_pow]
  calc
    √(4 * π * (k : ℝ) / ((q : ℝ) + 1)) *
        √(4 * π * (k : ℝ) / ((q : ℝ) + 1)) ^ (q - 1) / √((q : ℝ) + 1)
      = (√(4 * π * (k : ℝ) / ((q : ℝ) + 1)) / √((q : ℝ) + 1)) *
          √(4 * π * (k : ℝ) / ((q : ℝ) + 1)) ^ (q - 1) := by ring
    _ = (√(4 * π * p * (1 - p) * (k : ℝ)) / √(q : ℝ)) *
          ((√(((1 - p) * (k : ℝ)) / ((k - t : ℕ) : ℝ))) ^ (q - 1) *
            (√(4 * π * ((k - t : ℕ) : ℝ) / (q : ℝ))) ^ (q - 1)) := by
        rw [← hfirst, ← hpow_merge]
    _ = _ := by ring

theorem cltScale_div_inverseChance_tendsto {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun k : ℕ ↦ cltScale q k / inverseChance q k) atTop (𝓝 1) := by
  induction q, hq using Nat.le_induction with
  | base =>
    refine tendsto_const_nhds.congr (fun k ↦ ?_)
    simp [cltScale, inverseChance_base_one]
  | succ q hq ih =>
    let p : ℝ := 1 / ((q : ℝ) + 1)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hp0 : 0 < p := by dsimp [p]; positivity
    have hp1 : p < 1 := by
      dsimp [p]; rw [div_lt_one hq1_pos]; linarith
    have h1p : 0 < 1 - p := by linarith
    let W (k : ℕ) := (range (k + 1)).filter
      (fun (t : ℕ) ↦ |(t : ℝ) - p * k| ≤ (windowRadius k : ℝ))
    let T (k : ℕ) := (range (k + 1)).filter
      (fun (t : ℕ) ↦ (windowRadius k : ℝ) < |(t : ℝ) - p * k|)
    have htail_zero : Tendsto (fun k : ℕ ↦
        cltScale (q + 1) k *
          ∑ t ∈ T k, binomProb p k t ^ 2 * (inverseChance q (k - t))⁻¹) atTop (𝓝 0) := by
      have hdom : Tendsto (fun k : ℕ ↦
          (2 * (4 * π + 1) ^ q) *
            ((k : ℝ) ^ q * exp (-((windowRadius k : ℝ) ^ 2 / (4 * (k : ℝ)))))) atTop (𝓝 0) := by
        simpa using (pow_mul_exp_windowRadius_tendsto_zero q).const_mul (2 * (4 * π + 1) ^ q)
      refine squeeze_zero' (Eventually.of_forall (fun k ↦ ?_)) ?_ hdom
      · apply mul_nonneg (by unfold cltScale; positivity)
        exact sum_nonneg (fun t _ ↦
          mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (inverseChance_pos_of_one_le hq _).le))
      · filter_upwards [windowRadius_div_tendsto_zero.eventually (gt_mem_nhds two_pos),
          eventually_ge_atTop 1] with k hdiv hk1
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
        have hR2k : (windowRadius k : ℝ) ≤ 2 * (k : ℝ) := by
          rw [div_lt_iff₀ hk_pos] at hdiv; linarith
        have hclt_le : cltScale (q + 1) k ≤ (4 * π + 1) ^ q * (k : ℝ) ^ q := by
          unfold cltScale
          rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          have h1 : (1 : ℝ) ≤ √((q : ℝ) + 1) := by
            have hq1_ge : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith
            calc
              (1 : ℝ) = √1 := sqrt_one.symm
              _ ≤ √((q : ℝ) + 1) := sqrt_le_sqrt hq1_ge
          have h2 : √(4 * π * (k : ℝ) / ((q : ℝ) + 1)) ≤ (4 * π + 1) * (k : ℝ) := by
            let x := 4 * π * (k : ℝ) / ((q : ℝ) + 1)
            have hx0 : 0 ≤ x := by dsimp [x]; positivity
            have hsqx : √x ≤ x + 1 := by
              nlinarith [sq_sqrt hx0, sq_nonneg (√x - 1)]
            have hxk : x ≤ 4 * π * (k : ℝ) := div_le_self (by positivity) (by linarith)
            have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
            dsimp [x] at hsqx hxk
            linarith
          calc
            (√(4 * π * (k : ℝ) / ((q : ℝ) + 1))) ^ q / √((q : ℝ) + 1)
              ≤ (√(4 * π * (k : ℝ) / ((q : ℝ) + 1))) ^ q / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one h1
            _ = (√(4 * π * (k : ℝ) / ((q : ℝ) + 1))) ^ q := div_one _
            _ ≤ ((4 * π + 1) * (k : ℝ)) ^ q := pow_le_pow_left₀ (sqrt_nonneg _) h2 q
            _ = (4 * π + 1) ^ q * (k : ℝ) ^ q := mul_pow _ _ _
        have hsum_le :
            (∑ t ∈ T k, binomProb p k t ^ 2 * (inverseChance q (k - t))⁻¹) ≤
              2 * exp (-((windowRadius k : ℝ) ^ 2 / (4 * (k : ℝ)))) := by
          refine (sum_le_sum (g := binomProb p k) (fun t ht ↦ ?_)).trans
            (binomProb_tail_le hp0.le hp1.le hk1 (Nat.cast_nonneg _) hR2k)
          have hinv1 : (inverseChance q (k - t))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (one_le_inverseChance hq _)
          have hbp0 := binomProb_nonneg hp0.le hp1.le k t
          have hbp1 := binomProb_le_one hp0.le hp1.le (mem_filter.mp ht).1
          calc
            binomProb p k t ^ 2 * (inverseChance q (k - t))⁻¹
              ≤ binomProb p k t ^ 2 * 1 := mul_le_mul_of_nonneg_left hinv1 (sq_nonneg _)
            _ = binomProb p k t * binomProb p k t := by ring
            _ ≤ binomProb p k t * 1 := mul_le_mul_of_nonneg_left hbp1 hbp0
            _ = binomProb p k t := mul_one _
        calc
          cltScale (q + 1) k * (∑ t ∈ T k, binomProb p k t ^ 2 * (inverseChance q (k - t))⁻¹)
            ≤ ((4 * π + 1) ^ q * (k : ℝ) ^ q) *
                (2 * exp (-((windowRadius k : ℝ) ^ 2 / (4 * (k : ℝ))))) :=
              mul_le_mul hclt_le hsum_le
                (sum_nonneg (fun t _ ↦ mul_nonneg (sq_nonneg _)
                  (inv_nonneg.mpr (inverseChance_pos_of_one_le hq _).le)))
                (by positivity)
          _ = (2 * (4 * π + 1) ^ q) *
                ((k : ℝ) ^ q * exp (-((windowRadius k : ℝ) ^ 2 / (4 * (k : ℝ))))) := by ring
    have hwin_one : Tendsto (fun k : ℕ ↦
        cltScale (q + 1) k *
          ∑ t ∈ W k, binomProb p k t ^ 2 * (inverseChance q (k - t))⁻¹) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := min (1 / 2) (ε / 4)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hpow_cont : ContinuousAt (fun x : ℝ ↦ (√x) ^ (q - 1)) 1 := by
        have hc : Continuous (fun x : ℝ ↦ (√x) ^ (q - 1)) :=
          Real.continuous_sqrt.pow (q - 1)
        exact hc.continuousAt
      have hpow_lim : Tendsto (fun x : ℝ ↦ (√x) ^ (q - 1)) (𝓝 1) (𝓝 1) := by
        simpa using hpow_cont.tendsto
      obtain ⟨η_x, hη_x_pos, hη_x⟩ := Metric.tendsto_nhds_nhds.mp hpow_lim (δ / 3)
        (by positivity)
      obtain ⟨R0, hR0⟩ := Metric.tendsto_atTop.mp ih (δ / 3) (by positivity)
      obtain ⟨K_sq, hK_sq⟩ := Metric.tendsto_atTop.mp
        (sum_binomProb_sq_window_tendsto hp0 hp1) (ε / 2) (by positivity)
      have hev_div : ∀ᶠ k : ℕ in atTop,
          (windowRadius k : ℝ) / (k : ℝ) < min ((1 - p) / 2) ((1 - p) * min η_x 1 / 2) :=
        windowRadius_div_tendsto_zero.eventually
          (gt_mem_nhds (lt_min (by positivity) (by positivity)))
      obtain ⟨K_div, hK_div⟩ := eventually_atTop.mp hev_div
      obtain ⟨K_r0, hK_r0⟩ := exists_nat_gt (2 * (R0 : ℝ) / (1 - p))
      refine ⟨max (max K_sq K_div) (max K_r0 1), fun k hk ↦ ?_⟩
      have hk_sq : K_sq ≤ k := (le_max_left _ _).trans (le_of_max_le_left hk)
      have hk_div : K_div ≤ k := (le_max_right _ _).trans (le_of_max_le_left hk)
      have hk_r0 : K_r0 ≤ k := (le_max_left _ _).trans (le_of_max_le_right hk)
      have hk1 : 1 ≤ k := (le_max_right _ _).trans (le_of_max_le_right hk)
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hdiv_k := hK_div k hk_div
      have hdiv1 : (windowRadius k : ℝ) < (1 - p) * (k : ℝ) / 2 := by
        have h := hdiv_k.trans_le (min_le_left _ _)
        rw [div_lt_iff₀ hk_pos] at h
        linarith
      have hdiv2 : (windowRadius k : ℝ) < (1 - p) * (k : ℝ) * min η_x 1 / 2 := by
        have h := hdiv_k.trans_le (min_le_right _ _)
        rw [div_lt_iff₀ hk_pos] at h
        linarith
      let Sq_k : ℝ := √(4 * π * p * (1 - p) * (k : ℝ)) * ∑ t ∈ W k, binomProb p k t ^ 2
      have hSq_dist : |Sq_k - 1| < ε / 2 := by
        simpa [Sq_k, Real.dist_eq] using hK_sq k hk_sq
      have hSq_nonneg : 0 ≤ Sq_k :=
        mul_nonneg (sqrt_nonneg _) (sum_nonneg (fun _ _ ↦ sq_nonneg _))
      have hpt_ratio (t : ℕ) (ht : t ∈ W k) :
          t < k ∧
            |(√(((1 - p) * (k : ℝ)) / ((k - t : ℕ) : ℝ))) ^ (q - 1) *
                (cltScale q (k - t) / inverseChance q (k - t)) - 1| ≤ δ := by
        simp only [W, mem_filter, mem_range_succ_iff] at ht
        have hup_t : (t : ℝ) ≤ p * (k : ℝ) + (windowRadius k : ℝ) := by
          linarith [(abs_le.mp ht.2).2]
        have hkt_ge : (1 - p) * (k : ℝ) / 2 < ((k - t : ℕ) : ℝ) := by
          rw [Nat.cast_sub ht.1]
          linarith
        have htk : t < k := by
          have : (0 : ℝ) < ((k - t : ℕ) : ℝ) := (by positivity : 0 < (1 - p) * (k : ℝ) / 2).trans hkt_ge
          have hpos_nat : 0 < k - t := by exact_mod_cast this
          omega
        refine ⟨htk, ?_⟩
        have hkt_R0 : R0 ≤ k - t := by
          have hkK : (K_r0 : ℝ) ≤ k := by exact_mod_cast hk_r0
          have hgt : 2 * (R0 : ℝ) / (1 - p) < k := hK_r0.trans_le hkK
          rw [div_lt_iff₀ h1p] at hgt
          have hR0_lt : (R0 : ℝ) < ((k - t : ℕ) : ℝ) := by linarith
          exact_mod_cast hR0_lt.le
        have hih_t : |cltScale q (k - t) / inverseChance q (k - t) - 1| < δ / 3 := by
          simpa [Real.dist_eq] using hR0 (k - t) hkt_R0
        have hx_dist : |((1 - p) * (k : ℝ)) / ((k - t : ℕ) : ℝ) - 1| < η_x := by
          have hkt_pos : (0 : ℝ) < ((k - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - t)
          have hrew : ((1 - p) * (k : ℝ)) / ((k - t : ℕ) : ℝ) - 1 =
              ((t : ℝ) - p * (k : ℝ)) / ((k - t : ℕ) : ℝ) := by
            field_simp [hkt_pos.ne']
            rw [Nat.cast_sub ht.1]
            ring
          rw [hrew, abs_div, abs_of_pos hkt_pos, div_lt_iff₀ hkt_pos]
          have hmin_le : min η_x 1 ≤ η_x := min_le_left _ _
          have h1 : (windowRadius k : ℝ) < ((1 - p) * (k : ℝ) / 2) * η_x := by
            calc
              (windowRadius k : ℝ) < (1 - p) * (k : ℝ) * min η_x 1 / 2 := hdiv2
              _ = ((1 - p) * (k : ℝ) / 2) * min η_x 1 := by ring
              _ ≤ ((1 - p) * (k : ℝ) / 2) * η_x :=
                  mul_le_mul_of_nonneg_left hmin_le (by positivity)
          calc
            |(t : ℝ) - p * (k : ℝ)| ≤ (windowRadius k : ℝ) := ht.2
            _ < ((1 - p) * (k : ℝ) / 2) * η_x := h1
            _ < η_x * ((k - t : ℕ) : ℝ) := by
                rw [mul_comm]
                exact mul_lt_mul_of_pos_left hkt_ge hη_x_pos
        have hpow_t : |(√(((1 - p) * (k : ℝ)) / ((k - t : ℕ) : ℝ))) ^ (q - 1) - 1| < δ / 3 := by
          simpa [Real.dist_eq] using hη_x hx_dist
        let A := (√(((1 - p) * (k : ℝ)) / ((k - t : ℕ) : ℝ))) ^ (q - 1)
        let B := cltScale q (k - t) / inverseChance q (k - t)
        have hB_le : |B| ≤ 2 := by
          have : B ≤ 1 + δ / 3 := by linarith [(abs_lt.mp hih_t).2]
          have : 0 ≤ B := div_nonneg (by unfold cltScale; positivity)
            (inverseChance_pos_of_one_le hq _).le
          have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
          rw [abs_of_nonneg ‹0 ≤ B›]
          linarith
        have hprod_id : A * B - 1 = (A - 1) * B + (B - 1) := by ring
        rw [show (√(((1 - p) * (k : ℝ)) / ((k - t : ℕ) : ℝ))) ^ (q - 1) *
            (cltScale q (k - t) / inverseChance q (k - t)) - 1 = A * B - 1 from rfl, hprod_id]
        calc
          |(A - 1) * B + (B - 1)| ≤ |(A - 1) * B| + |B - 1| := abs_add_le _ _
          _ = |A - 1| * |B| + |B - 1| := by rw [abs_mul]
          _ ≤ (δ / 3) * 2 + δ / 3 :=
              add_le_add (mul_le_mul hpow_t.le hB_le (abs_nonneg _) (by positivity)) hih_t.le
          _ = δ := by ring
      have hsum_diff :
          |cltScale (q + 1) k *
              (∑ t ∈ W k, binomProb p k t ^ 2 * (inverseChance q (k - t))⁻¹) - Sq_k| ≤
            δ * Sq_k := by
        have hrew :
            cltScale (q + 1) k *
                (∑ t ∈ W k, binomProb p k t ^ 2 * (inverseChance q (k - t))⁻¹) - Sq_k =
              √(4 * π * p * (1 - p) * (k : ℝ)) *
                ∑ t ∈ W k, binomProb p k t ^ 2 *
                  ((√(((1 - p) * (k : ℝ)) / ((k - t : ℕ) : ℝ))) ^ (q - 1) *
                    (cltScale q (k - t) / inverseChance q (k - t)) - 1) := by
          dsimp [Sq_k]
          rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
          apply sum_congr rfl
          intro t ht
          have hfac := cltScale_succ_factor hq (hpt_ratio t ht).1
          dsimp only [p]
          rw [hfac, div_eq_mul_inv]
          ring
        rw [hrew, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        have hsum_abs :
            |∑ t ∈ W k, binomProb p k t ^ 2 *
                ((√(((1 - p) * (k : ℝ)) / ((k - t : ℕ) : ℝ))) ^ (q - 1) *
                  (cltScale q (k - t) / inverseChance q (k - t)) - 1)| ≤
              δ * ∑ t ∈ W k, binomProb p k t ^ 2 := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          rw [mul_sum]
          apply sum_le_sum
          intro t ht
          rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm δ]
          exact mul_le_mul_of_nonneg_left (hpt_ratio t ht).2 (sq_nonneg _)
        calc
          √(4 * π * p * (1 - p) * (k : ℝ)) * |∑ t ∈ W k, _|
            ≤ √(4 * π * p * (1 - p) * (k : ℝ)) * (δ * ∑ t ∈ W k, binomProb p k t ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_abs (sqrt_nonneg _)
          _ = δ * Sq_k := by dsimp [Sq_k]; ring
      rw [Real.dist_eq]
      -- Note: either `ε ≤ 1` so `Sq_k < 1 + ε / 2 ≤ 3 / 2 < 2`, OR notice `δ ≤ 1 / 2` and `δ ≤ ε / 4`?
      -- Wait: if `ε` is huge (e.g. `ε = 100`), `Sq_k < 1 + ε / 2` could be `51`, and `(1 / 2) * 51` isn't `< 50`!
      -- Let's check: `(1 / 2) * (1 + ε / 2) + ε / 2 = 1 / 2 + 3 * ε / 4`, which for `ε = 100` is `75.5 < 100`!
      -- Check when `δ * (1 + ε / 2) + ε / 2 < ε`:
      -- If `ε ≤ 2`: `Sq_k < 1 + 1 = 2`, and `δ ≤ ε / 4`, so `δ * Sq_k ≤ (ε / 4) * 2 = ε / 2`, total `< ε / 2 + ε / 2 = ε`!
      -- If `2 < ε`: `δ ≤ 1 / 2`, so `δ * Sq_k < (1 / 2) * (1 + ε / 2) = 1 / 2 + ε / 4 < ε / 4 + ε / 4 = ε / 2`, total `< ε`!
      -- IT WORKS FOR ALL `ε > 0`!!
      have hδ_Sq : δ * Sq_k < ε / 2 := by
        have hSq_lt : Sq_k < 1 + ε / 2 := by linarith [(abs_lt.mp hSq_dist).2]
        by_cases hε2 : ε ≤ 2
        · have hδ_le : δ ≤ ε / 4 := min_le_right _ _
          have hSq2 : Sq_k < 2 := by linarith
          calc
            δ * Sq_k ≤ (ε / 4) * Sq_k := mul_le_mul_of_nonneg_right hδ_le hSq_nonneg
            _ < (ε / 4) * 2 := mul_lt_mul_of_pos_left hSq2 (by positivity)
            _ = ε / 2 := by ring
        · push Not at hε2
          have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
          calc
            δ * Sq_k ≤ (1 / 2) * Sq_k := mul_le_mul_of_nonneg_right hδ_le hSq_nonneg
            _ < (1 / 2) * (1 + ε / 2) := mul_lt_mul_of_pos_left hSq_lt (by norm_num)
            _ < ε / 2 := by linarith
      have htri := abs_add_le
        (cltScale (q + 1) k *
          (∑ t ∈ W k, binomProb p k t ^ 2 * (inverseChance q (k - t))⁻¹) - Sq_k)
        (Sq_k - 1)
      have hadd_eq :
          (cltScale (q + 1) k *
              (∑ t ∈ W k, binomProb p k t ^ 2 * (inverseChance q (k - t))⁻¹) - Sq_k) +
            (Sq_k - 1) =
          cltScale (q + 1) k *
            (∑ t ∈ W k, binomProb p k t ^ 2 * (inverseChance q (k - t))⁻¹) - 1 := by ring
      rw [hadd_eq] at htri
      linarith
    have htot := hwin_one.add htail_zero
    rw [add_zero] at htot
    refine htot.congr (fun k ↦ ?_)
    rw [← mul_add, div_eq_mul_inv, inv_inverseChance_succ hq k]
    congr 1
    have hsp := sum_filter_add_sum_filter_not (range (k + 1))
      (fun (t : ℕ) ↦ |(t : ℝ) - p * k| ≤ (windowRadius k : ℝ))
      (fun t ↦ binomProb p k t ^ 2 * (inverseChance q (k - t))⁻¹)
    have hnot : (range (k + 1)).filter
        (fun (t : ℕ) ↦ ¬ |(t : ℝ) - p * k| ≤ (windowRadius k : ℝ)) = T k := by
      ext t; simp only [T, mem_filter, not_le]
    rw [hnot] at hsp
    exact hsp

/-- Two-sided Local-CLT asymptotic for `log (inverseChance q k)` at fixed alphabet size `q ≥ 2`. -/
theorem log_inverseChance_asymptotic {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun k : ℕ ↦
      log (inverseChance q k) -
        ((((q : ℝ) - 1) / 2) * log (4 * π * (k : ℝ) / (q : ℝ)) - log (q : ℝ) / 2))
      atTop (𝓝 0) := by
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hlog := (cltScale_div_inverseChance_tendsto hq1).log one_ne_zero
  rw [log_one] at hlog
  have hneg := hlog.neg
  rw [neg_zero] at hneg
  refine hneg.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  change -log (cltScale q k / inverseChance q k) = _
  have hclt_pos : 0 < cltScale q k := by unfold cltScale; positivity
  have hI_pos : 0 < inverseChance q k := inverseChance_pos hq k
  rw [log_div hclt_pos.ne' hI_pos.ne']
  have hlog_clt : log (cltScale q k) =
      (((q : ℝ) - 1) / 2) * log (4 * π * (k : ℝ) / (q : ℝ)) - log (q : ℝ) / 2 := by
    unfold cltScale
    rw [log_div (by positivity) (sqrt_pos.mpr hq_pos).ne', log_pow,
      log_sqrt (by positivity), log_sqrt hq_pos.le, Nat.cast_sub hq1, Nat.cast_one]
    ring
  rw [hlog_clt]
  ring

/-! ### Part B: Multinomial Shannon-entropy lower bound and `(q - 1) / (2 h)` rate separation -/

private def totalEntropy (q h : ℕ) : ℝ :=
  ∑ u ∈ histograms q h, negMulLog (likelihood h u)

private theorem likelihood_nonneg (q h : ℕ) (u : Fin q → ℕ) :
    0 ≤ likelihood h u := by
  unfold likelihood
  positivity

private theorem likelihood_sum_one {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    ∑ u ∈ histograms q h, likelihood h u = 1 := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  unfold likelihood
  rw [← sum_div, total_size, div_self (pow_pos hq_pos h).ne']

private theorem likelihood_le_one {q : ℕ} (hq : 1 ≤ q) {h : ℕ} {u : Fin q → ℕ}
    (hu : u ∈ histograms q h) : likelihood h u ≤ 1 := by
  rw [← likelihood_sum_one hq h]
  exact single_le_sum (fun v _ ↦ likelihood_nonneg q h v) hu

private theorem totalEntropy_nonneg {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    0 ≤ totalEntropy q h := by
  apply sum_nonneg
  intro u hu
  have h0 := likelihood_nonneg q h u
  have h1 := likelihood_le_one hq hu
  rcases h0.eq_or_lt with heq | hpos
  · rw [← heq]; simp [negMulLog]
  · unfold negMulLog
    have hl : log (likelihood h u) ≤ 0 := log_nonpos hpos.le h1
    nlinarith

private theorem totalEntropy_one (h : ℕ) : totalEntropy 1 h = 0 := by
  unfold totalEntropy
  apply sum_eq_zero
  intro u hu
  have hle1 : likelihood h u ≤ 1 := likelihood_le_one (le_refl 1) hu
  have hge1 : 1 ≤ likelihood h u := by
    unfold likelihood
    simp only [Nat.cast_one, one_pow, div_one]
    exact_mod_cast fiber_pos (mem_histograms.mp hu)
  have heq : likelihood h u = 1 := le_antisymm hle1 hge1
  rw [heq]
  simp [negMulLog]

private theorem negMulLog_mul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog (a * b) = b * negMulLog a + a * negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [negMulLog]
  rcases hb.eq_or_lt with rfl | hb'
  · simp [negMulLog]
  unfold negMulLog
  rw [log_mul ha'.ne' hb'.ne']
  ring

private theorem totalEntropy_succ {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    totalEntropy (q + 1) h =
      (∑ t ∈ range (h + 1), negMulLog (binomProb (1 / ((q : ℝ) + 1)) h t)) +
        ∑ t ∈ range (h + 1),
          binomProb (1 / ((q : ℝ) + 1)) h t * totalEntropy q (h - t) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  let p : ℝ := 1 / ((q : ℝ) + 1)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]; rw [div_le_one hq1_pos]; linarith
  unfold totalEntropy
  let S := (range (h + 1)).sigma (fun t ↦ histograms q (h - t))
  have hbij :
      (∑ x ∈ S, negMulLog (binomProb p h x.1 * likelihood (h - x.1) x.2)) =
        ∑ u ∈ histograms (q + 1) h, negMulLog (likelihood h u) := by
    refine sum_bij (fun x _ ↦ Fin.cons x.1 x.2) ?_ ?_ ?_ ?_
    · intro ⟨t, v⟩ hx
      simp only [S, mem_sigma, mem_range_succ_iff, mem_histograms] at hx ⊢
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hx.2]
      omega
    · intro ⟨t₁, v₁⟩ _ ⟨t₂, v₂⟩ _ heq
      have ht : t₁ = t₂ := by simpa using congrFun heq 0
      subst ht
      congr 1
      funext j
      simpa using congrFun heq j.succ
    · intro u hu
      rw [mem_histograms] at hu
      have hsplit : u 0 + ∑ j : Fin q, Fin.tail u j = h := by
        simpa [Fin.tail, Fin.sum_univ_succ] using hu
      refine ⟨⟨u 0, Fin.tail u⟩, ?_, Fin.cons_self_tail u⟩
      simp only [S, mem_sigma, mem_range_succ_iff, mem_histograms]
      exact ⟨by omega, by omega⟩
    · intro ⟨t, v⟩ hx
      simp only [S, mem_sigma, mem_range_succ_iff, mem_histograms] at hx
      dsimp
      have htot : ∑ j : Fin (q + 1), Fin.cons t v j = h := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hx.2]
        omega
      have hf1 := fiber_size (Fin.cons t v) htot
      have hf2 := fiber_size v hx.2
      have hprod : (∏ j : Fin (q + 1), (Fin.cons (α := fun _ ↦ ℕ) t v j).factorial) =
          t.factorial * ∏ j : Fin q, (v j).factorial := by
        rw [Fin.prod_univ_succ]; simp
      have hchoose := (Nat.choose_mul_factorial_mul_factorial hx.1).symm
      have hmul_eq :
          (fiber h (Fin.cons t v)).card * (t.factorial * ∏ j : Fin q, (v j).factorial) =
            (h.choose t * (fiber (h - t) v).card) *
              (t.factorial * ∏ j : Fin q, (v j).factorial) := by
        calc
          (fiber h (Fin.cons t v)).card * (t.factorial * ∏ j : Fin q, (v j).factorial)
            = h.factorial := by rwa [← hprod]
          _ = h.choose t * t.factorial * (h - t).factorial := hchoose
          _ = h.choose t * t.factorial *
                ((fiber (h - t) v).card * ∏ j : Fin q, (v j).factorial) := by rw [← hf2]
          _ = _ := by ring
      have hpos : 0 < t.factorial * ∏ j : Fin q, (v j).factorial :=
        Nat.mul_pos (Nat.factorial_pos t) (prod_pos (fun _ _ ↦ Nat.factorial_pos _))
      have hcard : (fiber h (Fin.cons t v)).card = h.choose t * (fiber (h - t) v).card :=
        Nat.mul_right_cancel hpos hmul_eq
      congr 1
      unfold binomProb likelihood
      rw [hcard, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have h1p : 1 - p = (q : ℝ) / ((q : ℝ) + 1) := by
        dsimp [p]; field_simp [hq1_pos.ne']; ring
      have hpow_split : ((q : ℝ) + 1) ^ h = ((q : ℝ) + 1) ^ t * ((q : ℝ) + 1) ^ (h - t) := by
        rw [← pow_add, Nat.add_sub_cancel' hx.1]
      rw [h1p]
      dsimp only [p]
      rw [hpow_split, div_pow, div_pow, one_pow]
      field_simp [pow_ne_zero _ hq_pos.ne', pow_ne_zero _ hq1_pos.ne']
  rw [← hbij, sum_sigma]
  have hinner (t : ℕ) (_ : t ∈ range (h + 1)) :
      (∑ v ∈ histograms q (h - t),
          negMulLog (binomProb p h t * likelihood (h - t) v)) =
        negMulLog (binomProb p h t) +
          binomProb p h t * ∑ v ∈ histograms q (h - t), negMulLog (likelihood (h - t) v) := by
    have hrew (v : Fin q → ℕ) (_ : v ∈ histograms q (h - t)) :
        negMulLog (binomProb p h t * likelihood (h - t) v) =
          likelihood (h - t) v * negMulLog (binomProb p h t) +
            binomProb p h t * negMulLog (likelihood (h - t) v) :=
      negMulLog_mul_add (binomProb_nonneg hp0 hp1 h t) (likelihood_nonneg q (h - t) v)
    rw [sum_congr rfl hrew, sum_add_distrib, ← sum_mul, ← mul_sum,
      likelihood_sum_one hq (h - t), one_mul]
  rw [sum_congr rfl hinner, sum_add_distrib]

private theorem totalEntropy_asymptotic_lower {q : ℕ} (hq : 1 ≤ q) :
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ h : ℕ in atTop,
      (((q : ℝ) - 1) / 2) * log (2 * π * (h : ℝ) / (q : ℝ)) -
          log (q : ℝ) / 2 + ((q : ℝ) - 1) / 2 - ε ≤
        totalEntropy q h := by
  induction q, hq using Nat.le_induction with
  | base =>
    intro ε hε
    filter_upwards [] with h
    rw [totalEntropy_one]
    norm_num
    linarith
  | succ q hq ih =>
    intro ε hε
    let p : ℝ := 1 / ((q : ℝ) + 1)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hp0 : 0 < p := by dsimp [p]; positivity
    have hp1 : p < 1 := by dsimp [p]; rw [div_lt_one hq1_pos]; linarith
    have h1p : 1 - p = (q : ℝ) / ((q : ℝ) + 1) := by dsimp [p]; field_simp [hq1_pos.ne']; ring
    have h1p_pos : 0 < 1 - p := by linarith
    have hbin_ev := binom_entropy_asymptotic_lower hp0 hp1 (ε := ε / 3) (by positivity)
    rcases eq_or_lt_of_le hq with rfl | hq2
    · filter_upwards [hbin_ev, eventually_ge_atTop 1] with h hbin hh1
      have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh1
      rw [totalEntropy_succ (le_refl 1) h]
      simp only [totalEntropy_one, mul_zero, sum_const_zero, add_zero]
      have hlog_eq : log (2 * π * p * (1 - p) * (h : ℝ)) =
          log (2 * π * (h : ℝ) / ((1 : ℝ) + 1)) - log ((1 : ℝ) + 1) := by
        have harg : 2 * π * p * (1 - p) * (h : ℝ) =
            (2 * π * (h : ℝ) / ((1 : ℝ) + 1)) / ((1 : ℝ) + 1) := by
          dsimp [p]; ring
        rw [harg, log_div (by positivity) (by norm_num)]
      dsimp [p] at hbin hlog_eq ⊢
      norm_num at hbin hlog_eq ⊢
      linarith
    · have hq1_sub_pos : 0 < ((q : ℝ) - 1) / 2 := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        linarith
      obtain ⟨R0, hR0⟩ := eventually_atTop.mp (ih (ε := ε / 6) (by positivity))
      let δ_log : ℝ := (ε / 6) / (((q : ℝ) - 1) / 2)
      have hδ_log_pos : 0 < δ_log := div_pos (by positivity) hq1_sub_pos
      have hlog1_cont : ContinuousAt log 1 := continuousAt_log one_ne_zero
      obtain ⟨η_x, hη_x_pos, hη_x⟩ := Metric.tendsto_nhds_nhds.mp hlog1_cont.tendsto
        δ_log hδ_log_pos
      have hev_div : ∀ᶠ h : ℕ in atTop,
          (windowRadius h : ℝ) / (h : ℝ) < min ((1 - p) / 2) ((1 - p) * η_x / 2) :=
        windowRadius_div_tendsto_zero.eventually
          (gt_mem_nhds (lt_min (by positivity) (by positivity)))
      have hev_exp : ∀ᶠ h : ℕ in atTop,
          |(h : ℝ) ^ 1 * exp (-((windowRadius h : ℝ) ^ 2 / (4 * (h : ℝ)))) - 0| <
            (ε / 3) / (4 * ((q : ℝ) * 2 * π + (q : ℝ))) :=
        (Metric.tendsto_nhds.mp (pow_mul_exp_windowRadius_tendsto_zero 1)) _
          (by positivity)
      obtain ⟨H_r0, hH_r0⟩ := exists_nat_gt
        (max (2 * (R0 : ℝ) / (1 - p)) (((q : ℝ) + 1) * (q : ℝ) / (2 * π)))
      filter_upwards [hbin_ev, hev_div, hev_exp, eventually_ge_atTop (max H_r0 1)]
        with h hbin hdiv hexp hh_ge
      have hh1 : 1 ≤ h := le_of_max_le_right hh_ge
      have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh1
      have hhH : (H_r0 : ℝ) ≤ h := by exact_mod_cast (le_of_max_le_left hh_ge)
      have h2R0 : 2 * (R0 : ℝ) / (1 - p) < h :=
        ((le_max_left _ _).trans_lt hH_r0).trans_le hhH
      rw [div_lt_iff₀ h1p_pos] at h2R0
      have hlog_pos_base : (q : ℝ) < 2 * π * (h : ℝ) / ((q : ℝ) + 1) := by
        have hgt : ((q : ℝ) + 1) * (q : ℝ) / (2 * π) < h :=
          ((le_max_right _ _).trans_lt hH_r0).trans_le hhH
        rw [div_lt_iff₀ (by positivity)] at hgt
        rw [lt_div_iff₀ hq1_pos]
        linarith
      rw [totalEntropy_succ hq h]
      let W := (range (h + 1)).filter (fun (t : ℕ) ↦ |(t : ℝ) - p * h| ≤ (windowRadius h : ℝ))
      let T := (range (h + 1)).filter (fun (t : ℕ) ↦ (windowRadius h : ℝ) < |(t : ℝ) - p * h|)
      let L : ℝ := (((q : ℝ) - 1) / 2) * log (2 * π * (h : ℝ) / ((q : ℝ) + 1)) -
        log (q : ℝ) / 2 + ((q : ℝ) - 1) / 2
      have hbin_log_eq : log (2 * π * p * (1 - p) * (h : ℝ)) / 2 =
          (1 / 2) * log (2 * π * (h : ℝ) / ((q : ℝ) + 1)) +
            log (q : ℝ) / 2 - log ((q : ℝ) + 1) / 2 := by
        have harg : 2 * π * p * (1 - p) * (h : ℝ) =
            (2 * π * (h : ℝ) / ((q : ℝ) + 1)) * (q : ℝ) / ((q : ℝ) + 1) := by
          rw [h1p]; dsimp [p]; field_simp [hq1_pos.ne']
        rw [harg, log_div (by positivity) hq1_pos.ne', log_mul (by positivity) hq_pos.ne']
        ring
      have hsecond_ge : L - 2 * (ε / 3) ≤
          ∑ t ∈ range (h + 1), binomProb p h t * totalEntropy q (h - t) := by
        rcases le_or_gt (L - ε / 3) 0 with hL_nonpos | hL_pos
        · have h0 : 0 ≤ ∑ t ∈ range (h + 1), binomProb p h t * totalEntropy q (h - t) :=
            sum_nonneg (fun t _ ↦
              mul_nonneg (binomProb_nonneg hp0.le hp1.le h t) (totalEntropy_nonneg hq _))
          linarith
        · have hdiv1 : (windowRadius h : ℝ) < (1 - p) * (h : ℝ) / 2 := by
            have hd := hdiv.trans_le (min_le_left _ _)
            rw [div_lt_iff₀ hh_pos] at hd; linarith
          have hdiv2 : (windowRadius h : ℝ) < (1 - p) * (h : ℝ) * η_x / 2 := by
            have hd := hdiv.trans_le (min_le_right _ _)
            rw [div_lt_iff₀ hh_pos] at hd; linarith
          have hpt_L (t : ℕ) (ht : t ∈ W) : L - ε / 3 ≤ totalEntropy q (h - t) := by
            simp only [W, mem_filter, mem_range_succ_iff] at ht
            have hup_t : (t : ℝ) ≤ p * (h : ℝ) + (windowRadius h : ℝ) := by
              linarith [(abs_le.mp ht.2).2]
            have hht_ge : (1 - p) * (h : ℝ) / 2 < ((h - t : ℕ) : ℝ) := by
              rw [Nat.cast_sub ht.1]; linarith
            have hht_pos : (0 : ℝ) < ((h - t : ℕ) : ℝ) :=
              (by positivity : 0 < (1 - p) * (h : ℝ) / 2).trans hht_ge
            have hht_R0 : R0 ≤ h - t := by
              have hlt : (R0 : ℝ) < ((h - t : ℕ) : ℝ) := by linarith
              exact_mod_cast hlt.le
            have hih_t := hR0 (h - t) hht_R0
            have hx_dist : |((h - t : ℕ) : ℝ) / ((1 - p) * (h : ℝ)) - 1| < η_x := by
              have hrew : ((h - t : ℕ) : ℝ) / ((1 - p) * (h : ℝ)) - 1 =
                  -(t - p * (h : ℝ)) / ((1 - p) * (h : ℝ)) := by
                rw [Nat.cast_sub ht.1]
                field_simp [h1p_pos.ne', hh_pos.ne']
                ring
              rw [hrew, abs_div, abs_neg, abs_of_pos (mul_pos h1p_pos hh_pos),
                div_lt_iff₀ (mul_pos h1p_pos hh_pos)]
              have : (1 - p) * (h : ℝ) * η_x / 2 < η_x * ((1 - p) * (h : ℝ)) := by
                have : 0 < η_x * ((1 - p) * (h : ℝ)) := by positivity
                linarith
              linarith [ht.2]
            have hlog_dist : |log (((h - t : ℕ) : ℝ) / ((1 - p) * (h : ℝ))) - 0| < δ_log := by
              simpa [Real.dist_eq, log_one] using hη_x hx_dist
            have hlog_ge : -δ_log ≤ log (((h - t : ℕ) : ℝ) / ((1 - p) * (h : ℝ))) := by
              linarith [(abs_lt.mp (by simpa using hlog_dist)).1]
            have hlog_split : log (2 * π * ((h - t : ℕ) : ℝ) / (q : ℝ)) =
                log (2 * π * (h : ℝ) / ((q : ℝ) + 1)) +
                  log (((h - t : ℕ) : ℝ) / ((1 - p) * (h : ℝ))) := by
              have harg : 2 * π * ((h - t : ℕ) : ℝ) / (q : ℝ) =
                  (2 * π * (h : ℝ) / ((q : ℝ) + 1)) *
                    (((h - t : ℕ) : ℝ) / ((1 - p) * (h : ℝ))) := by
                rw [h1p]
                field_simp [hq_pos.ne', hq1_pos.ne', hh_pos.ne']
              rw [harg, log_mul (by positivity) (by positivity)]
            have hloss_log : -(ε / 6) ≤
                (((q : ℝ) - 1) / 2) * log (((h - t : ℕ) : ℝ) / ((1 - p) * (h : ℝ))) := by
              have hm := mul_le_mul_of_nonneg_left hlog_ge hq1_sub_pos.le
              have hd_eq : (((q : ℝ) - 1) / 2) * (-δ_log) = -(ε / 6) := by
                dsimp [δ_log]
                rw [mul_neg, mul_div_cancel₀ _ hq1_sub_pos.ne']
              linarith
            dsimp [L]
            rw [hlog_split, mul_add] at hih_t
            linarith
          have hsub_W :
              (∑ t ∈ W, binomProb p h t * (L - ε / 3)) ≤
                ∑ t ∈ range (h + 1), binomProb p h t * totalEntropy q (h - t) := by
            refine (sum_le_sum (fun t ht ↦
              mul_le_mul_of_nonneg_left (hpt_L t ht) (binomProb_nonneg hp0.le hp1.le h t))).trans
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun t _ _ ↦ mul_nonneg (binomProb_nonneg hp0.le hp1.le h t)
                  (totalEntropy_nonneg hq _)))
          rw [← sum_mul] at hsub_W
          have hR2h : (windowRadius h : ℝ) ≤ 2 * (h : ℝ) := by
            have : 1 - p ≤ 1 := by linarith
            nlinarith
          have hT_le : (∑ t ∈ T, binomProb p h t) ≤
              2 * exp (-((windowRadius h : ℝ) ^ 2 / (4 * (h : ℝ)))) :=
            binomProb_tail_le hp0.le hp1.le hh1 (Nat.cast_nonneg _) hR2h
          have hW_ge : 1 - 2 * exp (-((windowRadius h : ℝ) ^ 2 / (4 * (h : ℝ)))) ≤
              ∑ t ∈ W, binomProb p h t := by
            have hsp := sum_filter_add_sum_filter_not (range (h + 1))
              (fun (t : ℕ) ↦ |(t : ℝ) - p * h| ≤ (windowRadius h : ℝ)) (binomProb p h)
            have hnot : (range (h + 1)).filter
                (fun (t : ℕ) ↦ ¬ |(t : ℝ) - p * h| ≤ (windowRadius h : ℝ)) = T := by
              ext t; simp only [T, mem_filter, not_le]
            rw [hnot, binomProb_sum] at hsp
            linarith
          have hL_upper : L - ε / 3 ≤ ((q : ℝ) * 2 * π + (q : ℝ)) * (h : ℝ) := by
            dsimp [L]
            have hlog_le : log (2 * π * (h : ℝ) / ((q : ℝ) + 1)) ≤ 2 * π * (h : ℝ) :=
              (log_le_self (by positivity)).trans
                (div_le_self (by positivity) (by linarith))
            have hlogq0 : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast hq)
            have hh1R : (1 : ℝ) ≤ h := by exact_mod_cast hh1
            have h1 : (((q : ℝ) - 1) / 2) * log (2 * π * (h : ℝ) / ((q : ℝ) + 1)) ≤
                (q : ℝ) * (2 * π * (h : ℝ)) := by
              calc
                (((q : ℝ) - 1) / 2) * log (2 * π * (h : ℝ) / ((q : ℝ) + 1))
                  ≤ (q : ℝ) * log (2 * π * (h : ℝ) / ((q : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_right (by linarith)
                      (log_nonneg ((by exact_mod_cast hq : (1 : ℝ) ≤ q).trans hlog_pos_base.le))
                _ ≤ (q : ℝ) * (2 * π * (h : ℝ)) :=
                    mul_le_mul_of_nonneg_left hlog_le hq_pos.le
            have h2 : ((q : ℝ) - 1) / 2 ≤ (q : ℝ) * (h : ℝ) := by nlinarith
            linarith
          rw [sub_zero, abs_of_nonneg (by positivity)] at hexp
          have htail_L : 2 * exp (-((windowRadius h : ℝ) ^ 2 / (4 * (h : ℝ)))) *
              (L - ε / 3) < ε / 3 := by
            calc
              2 * exp (-((windowRadius h : ℝ) ^ 2 / (4 * (h : ℝ)))) * (L - ε / 3)
                ≤ 2 * exp (-((windowRadius h : ℝ) ^ 2 / (4 * (h : ℝ)))) *
                    (((q : ℝ) * 2 * π + (q : ℝ)) * (h : ℝ)) :=
                  mul_le_mul_of_nonneg_left hL_upper (by positivity)
              _ = (2 * ((q : ℝ) * 2 * π + (q : ℝ))) *
                    ((h : ℝ) ^ 1 * exp (-((windowRadius h : ℝ) ^ 2 / (4 * (h : ℝ))))) := by ring
              _ < (2 * ((q : ℝ) * 2 * π + (q : ℝ))) *
                    ((ε / 3) / (4 * ((q : ℝ) * 2 * π + (q : ℝ)))) :=
                  mul_lt_mul_of_pos_left hexp (by positivity)
              _ = ε / 6 := by
                  have hne : (q : ℝ) * 2 * π + (q : ℝ) ≠ 0 := by positivity
                  field_simp [hne]; ring
              _ < ε / 3 := by linarith
          have hmul_W := mul_le_mul_of_nonneg_right hW_ge hL_pos.le
          linarith
      dsimp only [p] at hbin hsecond_ge hbin_log_eq
      dsimp [L] at hsecond_ge
      rw [Nat.cast_add, Nat.cast_one]
      linarith

/-- Fixed-`q`, large-`h` asymptotic lower bound for D'yachkov et al.'s multinomial
Shannon-entropy benchmark `Composition.benchmark q h`. -/
theorem benchmark_asymptotic_lower {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ h : ℕ, H₀ ≤ h →
      (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ) +
        ((q : ℝ) - 1) - ε) / (2 * (h : ℝ)) ≤ benchmark q h := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨H0, hH0⟩ := eventually_atTop.mp
    (totalEntropy_asymptotic_lower hq1 (ε := ε / 2) (by positivity))
  refine ⟨max H0 1, fun h hh ↦ ?_⟩
  have hh1 : 1 ≤ h := le_of_max_le_right hh
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh1
  have htot := hH0 h (le_of_max_le_left hh)
  unfold totalEntropy at htot
  unfold benchmark
  rw [div_le_div_iff₀ (by positivity) hh_pos]
  nlinarith

/-- Explicit suffix band `m(s) = (⌊√s⌋ + 1) · (⌊s^(1/4)⌋ + 1) ≍ s^(3/4)`. -/
def vandermondeBand (s : ℕ) : ℕ :=
  (Nat.sqrt s + 1) * (Nat.sqrt (Nat.sqrt s) + 1)

theorem one_le_vandermondeBand (s : ℕ) : 1 ≤ vandermondeBand s := by
  unfold vandermondeBand
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

/-- Unified all-order (even and odd `h`) multi-band Vandermonde upper rate in nats. -/
def compVandermondeRate (q h : ℕ) : ℝ :=
  if h % 2 = 0 then
    compEvenBound q (h / 2) (vandermondeBand (h / 2))
  else
    compOddBound q ((h + 1) / 2) (vandermondeBand ((h + 1) / 2))

/-- All-order rate upper bound for `h`-separable `q`-ary B–MAC codes (`q ≥ 2`, `h ≥ 3`). -/
theorem compositional_vandermonde_rate {q h : ℕ} {r : ℝ}
    (hq : 2 ≤ q) (hh : 3 ≤ h) (hr : compVandermondeRate q h < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
      Separates h f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r) := by
  unfold compVandermondeRate at hr
  split_ifs at hr with hpar
  · have hs2 : 2 ≤ h / 2 := by omega
    have heq : 2 * (h / 2) = h := by omega
    obtain ⟨N, hN⟩ := even_compositional_vandermonde_rate hq hs2
      (one_le_vandermondeBand (h / 2)) hr
    exact ⟨N, fun n hn A _ f hf ↦ hN n hn A f (by rwa [heq])⟩
  · have hs2 : 2 ≤ (h + 1) / 2 := by omega
    have heq : 2 * ((h + 1) / 2) - 1 = h := by omega
    obtain ⟨N, hN⟩ := odd_compositional_vandermonde_rate hq hs2
      (one_le_vandermondeBand ((h + 1) / 2)) hr
    exact ⟨N, fun n hn A _ f hf ↦ hN n hn A f (by rwa [heq])⟩

private theorem vandermondeBand_tendsto : Tendsto vandermondeBand atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * b, fun s hs ↦ ?_⟩
  have h1 : b ≤ Nat.sqrt s := by
    rw [← Nat.sqrt_eq b]
    exact Nat.sqrt_le_sqrt hs
  unfold vandermondeBand
  have h2 : 1 ≤ Nat.sqrt (Nat.sqrt s) + 1 := Nat.succ_pos _
  nlinarith

private theorem vandermondeBand_div_tendsto_zero :
    Tendsto (fun s : ℕ ↦ (vandermondeBand s : ℝ) / (s : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S0, hS0⟩ := exists_nat_gt (256 / ε ^ 4)
  refine ⟨max S0 1, fun s hs ↦ ?_⟩
  have hs1 : 1 ≤ s := le_of_max_le_right hs
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hsq1 : 1 ≤ Nat.sqrt s := by rw [← Nat.sqrt_eq 1]; exact Nat.sqrt_le_sqrt hs1
  have hsq2 : 1 ≤ Nat.sqrt (Nat.sqrt s) := by rw [← Nat.sqrt_eq 1]; exact Nat.sqrt_le_sqrt hsq1
  have h1 : (Nat.sqrt s + 1) ^ 2 ≤ 4 * s := by
    have ha : Nat.sqrt s + 1 ≤ 2 * Nat.sqrt s := by omega
    calc
      (Nat.sqrt s + 1) ^ 2 ≤ (2 * Nat.sqrt s) ^ 2 := Nat.pow_le_pow_left ha 2
      _ = 4 * (Nat.sqrt s * Nat.sqrt s) := by ring
      _ ≤ 4 * s := Nat.mul_le_mul_left 4 (Nat.sqrt_le s)
  have h2 : (Nat.sqrt (Nat.sqrt s) + 1) ^ 4 ≤ 16 * s := by
    have hb : Nat.sqrt (Nat.sqrt s) + 1 ≤ 2 * Nat.sqrt (Nat.sqrt s) := by omega
    have hb2 : (Nat.sqrt (Nat.sqrt s) + 1) ^ 2 ≤ 4 * Nat.sqrt s := by
      calc
        (Nat.sqrt (Nat.sqrt s) + 1) ^ 2 ≤ (2 * Nat.sqrt (Nat.sqrt s)) ^ 2 :=
          Nat.pow_le_pow_left hb 2
        _ = 4 * (Nat.sqrt (Nat.sqrt s) * Nat.sqrt (Nat.sqrt s)) := by ring
        _ ≤ 4 * Nat.sqrt s := Nat.mul_le_mul_left 4 (Nat.sqrt_le _)
    calc
      (Nat.sqrt (Nat.sqrt s) + 1) ^ 4 = ((Nat.sqrt (Nat.sqrt s) + 1) ^ 2) ^ 2 := by ring
      _ ≤ (4 * Nat.sqrt s) ^ 2 := Nat.pow_le_pow_left hb2 2
      _ = 16 * (Nat.sqrt s * Nat.sqrt s) := by ring
      _ ≤ 16 * s := Nat.mul_le_mul_left 16 (Nat.sqrt_le s)
  have hm4 : (vandermondeBand s) ^ 4 ≤ 256 * s ^ 3 := by
    unfold vandermondeBand
    calc
      ((Nat.sqrt s + 1) * (Nat.sqrt (Nat.sqrt s) + 1)) ^ 4
        = ((Nat.sqrt s + 1) ^ 2) ^ 2 * (Nat.sqrt (Nat.sqrt s) + 1) ^ 4 := by ring
      _ ≤ (4 * s) ^ 2 * (16 * s) := Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) h2
      _ = 256 * s ^ 3 := by ring
  have hm4R : (vandermondeBand s : ℝ) ^ 4 ≤ 256 * (s : ℝ) ^ 3 := by exact_mod_cast hm4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hpow4 : ((vandermondeBand s : ℝ) / (s : ℝ)) ^ 4 < ε ^ 4 := by
    rw [div_pow]
    calc
      (vandermondeBand s : ℝ) ^ 4 / (s : ℝ) ^ 4
        ≤ (256 * (s : ℝ) ^ 3) / (s : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right hm4R (by positivity)
      _ = 256 / (s : ℝ) := by field_simp [hs_pos.ne']
      _ < ε ^ 4 := by
          rw [div_lt_iff₀ hs_pos]
          have hsS0 : (S0 : ℝ) ≤ s := by exact_mod_cast (le_of_max_le_left hs)
          rw [div_lt_iff₀ (pow_pos hε 4)] at hS0
          nlinarith [pow_pos hε 4]
  by_contra! hge
  exact hpow4.not_ge (pow_le_pow_left₀ hε.le hge 4)

private theorem vandermondeBand_sq_div_tendsto_top :
    Tendsto (fun s : ℕ ↦ (vandermondeBand s : ℝ) ^ 2 / ((s + vandermondeBand s : ℕ) : ℝ))
      atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨S_div, hS_div⟩ := eventually_atTop.mp
    (vandermondeBand_div_tendsto_zero.eventually (gt_mem_nhds one_pos))
  let B_nat : ℕ := ⌊max (2 * B) 1⌋₊ + 1
  refine ⟨max (max S_div 1) (B_nat ^ 4), fun s hs ↦ ?_⟩
  have hs_div : S_div ≤ s := (le_max_left _ _).trans (le_of_max_le_left hs)
  have hs1 : 1 ≤ s := (le_max_right _ _).trans (le_of_max_le_left hs)
  have hs_B : B_nat ^ 4 ≤ s := le_of_max_le_right hs
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hms_lt : (vandermondeBand s : ℝ) < (s : ℝ) := by
    have hd := hS_div s hs_div
    rwa [div_lt_one hs_pos] at hd
  have hu_ge : B_nat ≤ Nat.sqrt (Nat.sqrt s) := by
    have h1 : B_nat ^ 2 ≤ Nat.sqrt s := by
      rw [← Nat.sqrt_eq (B_nat ^ 2)]
      exact Nat.sqrt_le_sqrt (by linarith [show B_nat ^ 2 * B_nat ^ 2 = B_nat ^ 4 by ring])
    rw [← Nat.sqrt_eq B_nat]
    exact Nat.sqrt_le_sqrt (by linarith [show B_nat * B_nat = B_nat ^ 2 by ring])
  have hm2_ge : (s : ℝ) * (B_nat : ℝ) ^ 2 ≤ (vandermondeBand s : ℝ) ^ 2 := by
    have h1 : s ≤ (Nat.sqrt s + 1) ^ 2 := by
      rw [sq]
      exact (Nat.lt_succ_sqrt s).le
    have h2 : B_nat ^ 2 ≤ (Nat.sqrt (Nat.sqrt s) + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hnat : s * B_nat ^ 2 ≤ (vandermondeBand s) ^ 2 := by
      unfold vandermondeBand
      calc
        s * B_nat ^ 2 ≤ (Nat.sqrt s + 1) ^ 2 * (Nat.sqrt (Nat.sqrt s) + 1) ^ 2 :=
          Nat.mul_le_mul h1 h2
        _ = ((Nat.sqrt s + 1) * (Nat.sqrt (Nat.sqrt s) + 1)) ^ 2 := by ring
    exact_mod_cast hnat
  have hB_le : 2 * B ≤ (B_nat : ℝ) ^ 2 := by
    have hfl : max (2 * B) 1 < (B_nat : ℝ) := by
      dsimp [B_nat]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ B_nat := (le_max_right _ _).trans hfl.le
    have h2 : 2 * B ≤ B_nat := (le_max_left _ _).trans hfl.le
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  push_cast
  rcases le_or_gt 0 B with hB0 | hBneg
  · nlinarith
  · exact (mul_neg_of_neg_of_pos hBneg (by positivity)).le.trans (sq_nonneg _)


private theorem compEvenBound_excess_le {q s m : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s) (hm : 1 ≤ m)
    (hle : log (inverseChance q (s + m)) ≤ 2 * log (inverseChance q m)) :
    0 ≤ 2 * (2 * (s : ℝ)) * compEvenBound q s m - 2 * log (inverseChance q s) ∧
      2 * (2 * (s : ℝ)) * compEvenBound q s m - 2 * log (inverseChance q s) ≤
        4 * (log (inverseChance q (s + m)) - log (inverseChance q s)) := by
  let P : ℝ := log (inverseChance q s)
  let Sb : ℝ := log (inverseChance q m)
  let Ism : ℝ := log (inverseChance q (s + m))
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hP_pos : 0 < P := log_pos (one_lt_inverseChance hq (by omega))
  have hSb_pos : 0 < Sb := log_pos (one_lt_inverseChance hq hm)
  have hP_lt_Ism : P < Ism :=
    log_lt_log (inverseChance_pos hq s) (inverseChance_strictMono hq (by omega))
  have hIsm_lt_add : Ism < P + Sb := by
    have hlt := log_lt_log (inverseChance_pos hq (s + m))
      (inverseChance_add_lt_mul hq (by omega) hm)
    rwa [log_mul (inverseChance_pos hq s).ne' (inverseChance_pos hq m).ne'] at hlt
  have hDen_gt : Sb < P + 2 * Sb - Ism := by linarith
  have hDen_pos : 0 < P + 2 * Sb - Ism := hSb_pos.trans hDen_gt
  have hmax : compEvenBound q s m = P * Sb / ((s : ℝ) * (P + 2 * Sb - Ism)) := by
    unfold compEvenBound
    apply max_eq_left
    change (Ism - Sb) / (s : ℝ) ≤ P * Sb / ((s : ℝ) * (P + 2 * Sb - Ism))
    rw [div_le_div_iff₀ hs_pos (mul_pos hs_pos hDen_pos)]
    have hfac : P * Sb * (s : ℝ) - (Ism - Sb) * ((s : ℝ) * (P + 2 * Sb - Ism)) =
        (s : ℝ) * (P + Sb - Ism) * (2 * Sb - Ism) := by ring
    have hnn : 0 ≤ (s : ℝ) * (P + Sb - Ism) * (2 * Sb - Ism) :=
      mul_nonneg (mul_nonneg hs_pos.le (by linarith)) (by linarith)
    linarith
  rw [hmax]
  change 0 ≤ 2 * (2 * (s : ℝ)) * (P * Sb / ((s : ℝ) * (P + 2 * Sb - Ism))) - 2 * P ∧
    2 * (2 * (s : ℝ)) * (P * Sb / ((s : ℝ) * (P + 2 * Sb - Ism))) - 2 * P ≤ 4 * (Ism - P)
  have hid : 2 * (2 * (s : ℝ)) * (P * Sb / ((s : ℝ) * (P + 2 * Sb - Ism))) - 2 * P =
      2 * P * (Ism - P) / (P + 2 * Sb - Ism) := by
    field_simp [hs_pos.ne', hDen_pos.ne']
    ring
  rw [hid]
  refine ⟨div_nonneg (mul_nonneg (by positivity) (by linarith)) hDen_pos.le, ?_⟩
  rw [div_le_iff₀ hDen_pos]
  have hP_le : P ≤ 2 * Sb := hP_lt_Ism.le.trans hle
  nlinarith

private theorem compOddBound_excess_le {q s m : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s) (hm : 1 ≤ m)
    (hle : log (inverseChance q (s + m)) ≤ 2 * log (inverseChance q m)) :
    0 ≤ 2 * (2 * (s : ℝ) - 1) * compOddBound q s m - 2 * log (inverseChance q s) ∧
      2 * (2 * (s : ℝ) - 1) * compOddBound q s m - 2 * log (inverseChance q s) ≤
        4 * (log (inverseChance q (s + m)) - log (inverseChance q s)) := by
  let P : ℝ := log (inverseChance q s)
  let Sb : ℝ := log (inverseChance q m)
  let Ism : ℝ := log (inverseChance q (s + m))
  let Den : ℝ := ((s : ℝ) - 1) * P + (2 * (s : ℝ) - 1) * Sb - ((s : ℝ) - 1) * Ism
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by linarith
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hP_pos : 0 < P := log_pos (one_lt_inverseChance hq (by omega))
  have hSb_pos : 0 < Sb := log_pos (one_lt_inverseChance hq hm)
  have hP_lt_Ism : P < Ism :=
    log_lt_log (inverseChance_pos hq s) (inverseChance_strictMono hq (by omega))
  have hIsm_lt_add : Ism < P + Sb := by
    have hlt := log_lt_log (inverseChance_pos hq (s + m))
      (inverseChance_add_lt_mul hq (by omega) hm)
    rwa [log_mul (inverseChance_pos hq s).ne' (inverseChance_pos hq m).ne'] at hlt
  have hDen_gt : (s : ℝ) * Sb < Den := by
    have : Den - (s : ℝ) * Sb = ((s : ℝ) - 1) * (P + Sb - Ism) := by dsimp [Den]; ring
    nlinarith
  have hDen_pos : 0 < Den := (mul_pos hs_pos hSb_pos).trans hDen_gt
  have hmax : compOddBound q s m = P * Sb / Den := by
    unfold compOddBound
    apply max_eq_left
    change (Ism - Sb) / (s : ℝ) ≤ P * Sb / Den
    rw [div_le_div_iff₀ hs_pos hDen_pos]
    have hfac : P * Sb * (s : ℝ) - (Ism - Sb) * Den =
        (P + Sb - Ism) * ((2 * (s : ℝ) - 1) * Sb - ((s : ℝ) - 1) * Ism) := by
      dsimp [Den]; ring
    have h2 : 0 ≤ (2 * (s : ℝ) - 1) * Sb - ((s : ℝ) - 1) * Ism := by nlinarith
    have hnn : 0 ≤ (P + Sb - Ism) * ((2 * (s : ℝ) - 1) * Sb - ((s : ℝ) - 1) * Ism) :=
      mul_nonneg (by linarith) h2
    linarith
  rw [hmax]
  change 0 ≤ 2 * (2 * (s : ℝ) - 1) * (P * Sb / Den) - 2 * P ∧
    2 * (2 * (s : ℝ) - 1) * (P * Sb / Den) - 2 * P ≤ 4 * (Ism - P)
  have hid : 2 * (2 * (s : ℝ) - 1) * (P * Sb / Den) - 2 * P =
      2 * ((s : ℝ) - 1) * P * (Ism - P) / Den := by
    apply (eq_div_iff hDen_pos.ne').mpr
    have h1 : (P * Sb / Den) * Den = P * Sb := div_mul_cancel₀ _ hDen_pos.ne'
    calc
      (2 * (2 * (s : ℝ) - 1) * (P * Sb / Den) - 2 * P) * Den
        = 2 * (2 * (s : ℝ) - 1) * ((P * Sb / Den) * Den) - 2 * P * Den := by ring
      _ = 2 * (2 * (s : ℝ) - 1) * (P * Sb) - 2 * P * Den := by rw [h1]
      _ = 2 * ((s : ℝ) - 1) * P * (Ism - P) := by dsimp [Den]; ring
  rw [hid]
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg (by positivity) hP_pos.le) (by linarith)) hDen_pos.le,
    ?_⟩
  rw [div_le_iff₀ hDen_pos]
  have hP_le : P ≤ 2 * Sb := hP_lt_Ism.le.trans hle
  have h1 : 2 * ((s : ℝ) - 1) * P ≤ 4 * ((s : ℝ) * Sb) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Ism - P by linarith)
  have h3 := mul_le_mul_of_nonneg_left hDen_gt.le (show 0 ≤ 4 * (Ism - P) by linarith)
  linarith

private theorem vandermonde_delta_tendsto {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun s : ℕ ↦
      log (inverseChance q (s + vandermondeBand s)) - log (inverseChance q s))
      atTop (𝓝 0) := by
  let L (k : ℕ) : ℝ :=
    (((q : ℝ) - 1) / 2) * log (4 * π * (k : ℝ) / (q : ℝ)) - log (q : ℝ) / 2
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsm_top : Tendsto (fun s : ℕ ↦ s + vandermondeBand s) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun s hs ↦ hs.trans (Nat.le_add_right _ _)⟩
  have h1 : Tendsto (fun s : ℕ ↦
      log (inverseChance q (s + vandermondeBand s)) - L (s + vandermondeBand s))
      atTop (𝓝 0) :=
    (log_inverseChance_asymptotic hq).comp hsm_top
  have h2 : Tendsto (fun s : ℕ ↦ log (inverseChance q s) - L s) atTop (𝓝 0) :=
    log_inverseChance_asymptotic hq
  have h3 : Tendsto (fun s : ℕ ↦
      (((q : ℝ) - 1) / 2) * log (1 + (vandermondeBand s : ℝ) / (s : ℝ))) atTop (𝓝 0) := by
    have ha : Tendsto (fun s : ℕ ↦ 1 + (vandermondeBand s : ℝ) / (s : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add vandermondeBand_div_tendsto_zero
    have hl : Tendsto (fun s : ℕ ↦ log (1 + (vandermondeBand s : ℝ) / (s : ℝ))) atTop (𝓝 0) := by
      simpa using ha.log one_ne_zero
    simpa using hl.const_mul (((q : ℝ) - 1) / 2)
  have hcomb : Tendsto (fun s : ℕ ↦
      ((log (inverseChance q (s + vandermondeBand s)) - L (s + vandermondeBand s)) -
        (log (inverseChance q s) - L s)) +
      (((q : ℝ) - 1) / 2) * log (1 + (vandermondeBand s : ℝ) / (s : ℝ))) atTop (𝓝 0) := by
    simpa using (h1.sub h2).add h3
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs1
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hdiv_nn : 0 ≤ (vandermondeBand s : ℝ) / (s : ℝ) := by positivity
  have hmul_arg : 4 * π * ((s + vandermondeBand s : ℕ) : ℝ) / (q : ℝ) =
      (4 * π * (s : ℝ) / (q : ℝ)) * (1 + (vandermondeBand s : ℝ) / (s : ℝ)) := by
    push_cast
    field_simp [hs_pos.ne', hq_pos.ne']
  dsimp [L]
  rw [hmul_arg, log_mul (by positivity) (by positivity)]
  ring

private theorem eventually_vandermonde_double_ge {q : ℕ} (hq : 2 ≤ q) :
    ∀ᶠ s in atTop,
      log (inverseChance q (s + vandermondeBand s)) ≤
        2 * log (inverseChance q (vandermondeBand s)) := by
  let L (k : ℕ) : ℝ :=
    (((q : ℝ) - 1) / 2) * log (4 * π * (k : ℝ) / (q : ℝ)) - log (q : ℝ) / 2
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hsm_top : Tendsto (fun s : ℕ ↦ s + vandermondeBand s) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun s hs ↦ hs.trans (Nat.le_add_right _ _)⟩
  have hm_err := ((log_inverseChance_asymptotic hq).comp vandermondeBand_tendsto).eventually
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))
  have hsm_err := ((log_inverseChance_asymptotic hq).comp hsm_top).eventually
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
  let B : ℝ := ((q : ℝ) / (4 * π)) * exp ((2 + log (q : ℝ)) / ((q : ℝ) - 1))
  have hsq_ge := vandermondeBand_sq_div_tendsto_top.eventually (eventually_ge_atTop B)
  filter_upwards [eventually_ge_atTop 1, hm_err, hsm_err, hsq_ge] with s hs1 hme hsme hsq
  change dist (log (inverseChance q (vandermondeBand s)) - L (vandermondeBand s)) 0 < 1 / 4 at hme
  change dist (log (inverseChance q (s + vandermondeBand s)) - L (s + vandermondeBand s)) 0 < 1 / 2
    at hsme
  rw [Real.dist_eq, sub_zero] at hme hsme
  have hm1 : 1 ≤ vandermondeBand s := one_le_vandermondeBand s
  have hm_pos : (0 : ℝ) < vandermondeBand s := by exact_mod_cast hm1
  have hsm_pos : (0 : ℝ) < ((s + vandermondeBand s : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < s + vandermondeBand s by omega)
  have hexp_le : exp ((2 + log (q : ℝ)) / ((q : ℝ) - 1)) ≤
      (4 * π / (q : ℝ)) * ((vandermondeBand s : ℝ) ^ 2 / ((s + vandermondeBand s : ℕ) : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * π / (q : ℝ) by positivity)
    have hB : (4 * π / (q : ℝ)) * B = exp ((2 + log (q : ℝ)) / ((q : ℝ) - 1)) := by
      dsimp [B]
      field_simp [hq_pos.ne', pi_pos.ne']
    linarith
  have hlog_ge : (2 + log (q : ℝ)) / ((q : ℝ) - 1) ≤
      2 * log (4 * π * (vandermondeBand s : ℝ) / (q : ℝ)) -
        log (4 * π * ((s + vandermondeBand s : ℕ) : ℝ) / (q : ℝ)) := by
    have hl := log_le_log (exp_pos _) hexp_le
    rw [log_exp] at hl
    have harg : (4 * π / (q : ℝ)) *
        ((vandermondeBand s : ℝ) ^ 2 / ((s + vandermondeBand s : ℕ) : ℝ)) =
        (4 * π * (vandermondeBand s : ℝ) / (q : ℝ)) ^ 2 /
          (4 * π * ((s + vandermondeBand s : ℕ) : ℝ) / (q : ℝ)) := by
      field_simp [hq_pos.ne', pi_pos.ne', hsm_pos.ne']
    rw [harg, log_div (by positivity) (by positivity), log_pow] at hl
    simpa using hl
  have hL_gap : 1 ≤ 2 * L (vandermondeBand s) - L (s + vandermondeBand s) := by
    have hm := mul_le_mul_of_nonneg_left hlog_ge (show 0 ≤ ((q : ℝ) - 1) / 2 by positivity)
    have hlhs : (((q : ℝ) - 1) / 2) * ((2 + log (q : ℝ)) / ((q : ℝ) - 1)) =
        1 + log (q : ℝ) / 2 := by
      field_simp [hq1_pos.ne']
    dsimp [L]
    linarith
  linarith [(abs_lt.mp hme).1, (abs_lt.mp hsme).2]

/-- Fixed-`q`, all-order (`h → ∞`, both even and odd) Local-CLT asymptotic for
`compVandermondeRate q h`, eliminating the entire `+(q - 1) / (2 h)` additive constant
of D'yachkov, Polyanskii, Vorobyev and Shchukin's multinomial entropy benchmark
`Composition.benchmark q h`. -/
theorem compVandermondeRate_asymptotic {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun h : ℕ ↦
      2 * (h : ℝ) * compVandermondeRate q h -
        (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ)))
      atTop (𝓝 0) := by
  let L (k : ℕ) : ℝ :=
    (((q : ℝ) - 1) / 2) * log (4 * π * (k : ℝ) / (q : ℝ)) - log (q : ℝ) / 2
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S₁, hS₁⟩ := (Metric.tendsto_atTop.mp (vandermonde_delta_tendsto hq))
    (ε / 12) (by positivity)
  obtain ⟨S₂, hS₂⟩ := (Metric.tendsto_atTop.mp (log_inverseChance_asymptotic hq))
    (ε / 6) (by positivity)
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.mp (eventually_vandermonde_double_ge hq)
  obtain ⟨H_odd, hH_odd⟩ := exists_nat_gt (3 * ((q : ℝ) - 1) / ε)
  let S₀ : ℕ := max (max S₁ S₂) (max S₃ 2)
  refine ⟨max (max (2 * S₀) H_odd) 4, fun h hh ↦ ?_⟩
  have hh_2S : 2 * S₀ ≤ h := (le_max_left _ _).trans (le_of_max_le_left hh)
  have hh_odd : H_odd ≤ h := (le_max_right _ _).trans (le_of_max_le_left hh)
  have hh4 : 4 ≤ h := le_of_max_le_right hh
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  rw [Real.dist_eq, sub_zero]
  unfold compVandermondeRate
  split_ifs with hpar
  · let s : ℕ := h / 2
    have h2s : 2 * s = h := by omega
    have hsS : S₀ ≤ s := by omega
    have hs1 : S₁ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hsS
    have hs2_idx : S₂ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hsS
    have hs3 : S₃ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hsS
    have hs_ge2 : 2 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hsS
    have hexcess := compEvenBound_excess_le hq hs_ge2 (one_le_vandermondeBand s) (hS₃ s hs3)
    have hdel := hS₁ s hs1
    have hclt := hS₂ s hs2_idx
    rw [Real.dist_eq, sub_zero] at hdel hclt
    change |log (inverseChance q s) - L s| < ε / 6 at hclt
    have hhR : (h : ℝ) = 2 * (s : ℝ) := by exact_mod_cast h2s.symm
    have h4pi : 2 * π * (h : ℝ) / (q : ℝ) = 4 * π * (s : ℝ) / (q : ℝ) := by rw [hhR]; ring
    change |2 * (h : ℝ) * compEvenBound q s (vandermondeBand s) -
      (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ))| < ε
    have hsplit : 2 * (h : ℝ) * compEvenBound q s (vandermondeBand s) -
        (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ)) =
        (2 * (2 * (s : ℝ)) * compEvenBound q s (vandermondeBand s) -
          2 * log (inverseChance q s)) +
        2 * (log (inverseChance q s) - L s) := by
      dsimp [L]
      rw [h4pi, hhR]
      ring
    rw [hsplit]
    rw [abs_lt] at hdel hclt ⊢
    constructor <;> linarith [hexcess.1, hexcess.2]
  · let s : ℕ := (h + 1) / 2
    have h2s : 2 * s - 1 = h := by omega
    have hsS : S₀ ≤ s := by omega
    have hs1 : S₁ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hsS
    have hs2_idx : S₂ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hsS
    have hs3 : S₃ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hsS
    have hs_ge2 : 2 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hsS
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hexcess := compOddBound_excess_le hq hs_ge2 (one_le_vandermondeBand s) (hS₃ s hs3)
    have hdel := hS₁ s hs1
    have hclt := hS₂ s hs2_idx
    rw [Real.dist_eq, sub_zero] at hdel hclt
    change |log (inverseChance q s) - L s| < ε / 6 at hclt
    have hhR : (h : ℝ) = 2 * (s : ℝ) - 1 := by
      have : (h : ℝ) + 1 = 2 * (s : ℝ) := by exact_mod_cast (show h + 1 = 2 * s by omega)
      linarith
    have hshift_eq : 2 * L s - (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ)) =
        ((q : ℝ) - 1) * log ((2 * (s : ℝ)) / (h : ℝ)) := by
      have harg : 4 * π * (s : ℝ) / (q : ℝ) =
          (2 * π * (h : ℝ) / (q : ℝ)) * ((2 * (s : ℝ)) / (h : ℝ)) := by
        field_simp [hq_pos.ne', hh_pos.ne']
        ring
      dsimp [L]
      rw [harg, log_mul (by positivity) (by positivity)]
      ring
    have hshift_nonneg : 0 ≤ ((q : ℝ) - 1) * log ((2 * (s : ℝ)) / (h : ℝ)) :=
      mul_nonneg hq1_pos.le (log_nonneg ((one_le_div hh_pos).mpr (by linarith)))
    have hshift_lt : ((q : ℝ) - 1) * log ((2 * (s : ℝ)) / (h : ℝ)) < ε / 3 := by
      have hlog_le : log ((2 * (s : ℝ)) / (h : ℝ)) ≤ 1 / (h : ℝ) := by
        have hl := log_le_sub_one_of_pos (div_pos (mul_pos two_pos hs_pos) hh_pos)
        have hsub : (2 * (s : ℝ)) / (h : ℝ) - 1 = 1 / (h : ℝ) := by
          rw [div_sub_one hh_pos.ne']
          congr 1
          linarith
        rwa [hsub] at hl
      calc
        ((q : ℝ) - 1) * log ((2 * (s : ℝ)) / (h : ℝ))
          ≤ ((q : ℝ) - 1) * (1 / (h : ℝ)) := mul_le_mul_of_nonneg_left hlog_le hq1_pos.le
        _ = ((q : ℝ) - 1) / (h : ℝ) := mul_one_div _ _
        _ < ε / 3 := by
            rw [div_lt_div_iff₀ hh_pos (by norm_num : (0 : ℝ) < 3)]
            have hh_gt : 3 * ((q : ℝ) - 1) / ε < (h : ℝ) :=
              hH_odd.trans_le (by exact_mod_cast hh_odd)
            rw [div_lt_iff₀ hε] at hh_gt
            linarith
    change |2 * (h : ℝ) * compOddBound q s (vandermondeBand s) -
      (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ))| < ε
    have hsplit : 2 * (h : ℝ) * compOddBound q s (vandermondeBand s) -
        (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ)) =
        (2 * (2 * (s : ℝ) - 1) * compOddBound q s (vandermondeBand s) -
          2 * log (inverseChance q s)) +
        2 * (log (inverseChance q s) - L s) +
        (2 * L s - (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ))) := by
      rw [hhR]
      ring
    rw [hsplit, hshift_eq]
    rw [abs_lt] at hdel hclt ⊢
    constructor <;> linarith [hexcess.1, hexcess.2]

/-- At every fixed alphabet size `q ≥ 2`, `compVandermondeRate q h` improves on D'yachkov,
Polyanskii, Vorobyev and Shchukin's multinomial Shannon-entropy benchmark `Composition.benchmark q h`
by the full second-order gain `((q - 1) - ε) / (2 h)` for all sufficiently large `h`
(both even and odd). -/
theorem compVandermondeRate_beats_benchmark {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ h : ℕ, H₀ ≤ h →
      compVandermondeRate q h + (((q : ℝ) - 1) - ε) / (2 * (h : ℝ)) ≤ benchmark q h := by
  obtain ⟨H₁, hH₁⟩ := (Metric.tendsto_atTop.mp (compVandermondeRate_asymptotic hq))
    (ε / 2) (by positivity)
  obtain ⟨H₂, hH₂⟩ := benchmark_asymptotic_lower hq (ε := ε / 2) (by positivity)
  refine ⟨max (max H₁ H₂) 1, fun h hh ↦ ?_⟩
  have hh1 : H₁ ≤ h := (le_max_left _ _).trans (le_of_max_le_left hh)
  have hh2 : H₂ ≤ h := (le_max_right _ _).trans (le_of_max_le_left hh)
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (le_of_max_le_right hh)
  have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  have hup := hH₁ h hh1
  rw [Real.dist_eq, sub_zero, abs_lt] at hup
  have hbench := hH₂ h hh2
  have hmul : (compVandermondeRate q h + (((q : ℝ) - 1) - ε) / (2 * (h : ℝ))) * (2 * (h : ℝ)) ≤
      (((q : ℝ) - 1) * log (2 * π * (h : ℝ) / (q : ℝ)) - log (q : ℝ) +
        ((q : ℝ) - 1) - ε / 2) := by
    have hdiv : (((q : ℝ) - 1) - ε) / (2 * (h : ℝ)) * (2 * (h : ℝ)) = ((q : ℝ) - 1) - ε :=
      div_mul_cancel₀ _ h2h_pos.ne'
    nlinarith [hup.2]
  exact ((le_div_iff₀ h2h_pos).mpr hmul).trans hbench

/-- Fixed-`q`, all-order answer to D'yachkov, Polyanskii, Vorobyev and Shchukin's entropy-bound
question: for every fixed alphabet size `q ≥ 2` and `ε > 0`, for all sufficiently large orders `h`
(even or odd), there exists a strict asymptotic upper rate `r` separated below
`Composition.benchmark q h` by at least `((q - 1) - ε) / (2 h)` nats per test. -/
theorem separates_rate_below_benchmark {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ h : ℕ, H₀ ≤ h →
      ∃ r : ℝ, r + (((q : ℝ) - 1) - ε) / (2 * (h : ℝ)) ≤ benchmark q h ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
          Separates h f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r) := by
  obtain ⟨H₀, hH₀⟩ := compVandermondeRate_beats_benchmark hq (ε := ε / 2) (by positivity)
  refine ⟨max H₀ 3, fun h hh ↦ ?_⟩
  have hh0 : H₀ ≤ h := le_of_max_le_left hh
  have hh3 : 3 ≤ h := le_of_max_le_right hh
  have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by
    have : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    positivity
  let r : ℝ := compVandermondeRate q h + (ε / 2) / (2 * (h : ℝ))
  have hr_gt : compVandermondeRate q h < r := by
    dsimp [r]
    linarith [show (0 : ℝ) < (ε / 2) / (2 * (h : ℝ)) by positivity]
  refine ⟨r, ?_, compositional_vandermonde_rate hq hh3 hr_gt⟩
  have hbeat := hH₀ h hh0
  have heq : r + (((q : ℝ) - 1) - ε) / (2 * (h : ℝ)) =
      compVandermondeRate q h + (((q : ℝ) - 1) - ε / 2) / (2 * (h : ℝ)) := by
    dsimp [r]
    field_simp [h2h_pos.ne']
    ring
  rw [heq]
  exact hbeat

end TruthMines.CompositionVandermonde

end
