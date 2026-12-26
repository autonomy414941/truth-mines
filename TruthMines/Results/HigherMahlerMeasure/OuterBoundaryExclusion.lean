module

public import TruthMines.Results.HigherMahlerMeasure.OuterPolynomialRigidity
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

/-!
# Compactness and Boundary Exclusion for Stationary Outer Polynomials

This module proves existence of a global minimizer of `outerPowerSumEnergy d` on the compact
product-modulus fiber `{lam : Fin d → ℂ | (∀ j, ‖lam j‖ ≤ 1) ∧ ∏ j, ‖lam j‖ = ρ}` (`0 < ρ < 1`)
and proves via algebraic Abel summation that no global minimizer can have a coordinate on the unit
circle `‖lam j‖ = 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HigherMahlerMeasure

open Finset Filter

/-- The compact fiber of `d`-tuples in the closed unit disk with modulus product `ρ`. -/
def outerDomain (d : ℕ) (ρ : ℝ) : Set (Fin d → ℂ) :=
  {lam | (∀ j : Fin d, ‖lam j‖ ≤ 1) ∧ (∏ j : Fin d, ‖lam j‖) = ρ}

lemma norm_powerSum_le_of_le_one {d : ℕ} {lam : Fin d → ℂ} (hle : ∀ j : Fin d, ‖lam j‖ ≤ 1)
    (n : ℕ) : ‖powerSum d lam n‖ ≤ (d : ℝ) := by
  dsimp [powerSum]
  calc
    ‖∑ j : Fin d, (lam j) ^ n‖ ≤ ∑ j : Fin d, ‖(lam j) ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hle j)
    _ = (d : ℝ) := by simp

lemma summable_outerPowerSumEnergy_term (d : ℕ) (lam : Fin d → ℂ)
    (hle : ∀ j : Fin d, ‖lam j‖ ≤ 1) :
    Summable (fun n : ℕ ↦ ‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded (summable_inv_nat_succ_sq.mul_left ((d : ℝ) ^ 2)) fun n ↦ ?_
  have hps := norm_powerSum_le_of_le_one hle (n + 1)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    ‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)
      ≤ (d : ℝ) ^ 2 / ((n + 1 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hps 2) (by positivity)
    _ = (d : ℝ) ^ 2 * ((1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by ring

lemma isCompact_outerDomain (d : ℕ) (ρ : ℝ) : IsCompact (outerDomain d ρ) := by
  have hsub : outerDomain d ρ ⊆ Metric.closedBall (0 : Fin d → ℂ) 1 := by
    intro lam hlam
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact hlam.1
  have hclosed1 : IsClosed {lam : Fin d → ℂ | ∀ j : Fin d, ‖lam j‖ ≤ 1} := by
    have heq : {lam : Fin d → ℂ | ∀ j : Fin d, ‖lam j‖ ≤ 1} =
        ⋂ j : Fin d, {lam : Fin d → ℂ | ‖lam j‖ ≤ 1} := by
      ext lam; simp
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const
  have hclosed2 : IsClosed {lam : Fin d → ℂ | (∏ j : Fin d, ‖lam j‖) = ρ} :=
    isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_closedBall (0 : Fin d → ℂ) 1).of_isClosed_subset (hclosed1.inter hclosed2) hsub

lemma continuousOn_outerPowerSumEnergy (d : ℕ) :
    ContinuousOn (outerPowerSumEnergy d) {lam : Fin d → ℂ | ∀ j : Fin d, ‖lam j‖ ≤ 1} := by
  unfold outerPowerSumEnergy
  refine continuousOn_tsum
    (u := fun n : ℕ ↦ (d : ℝ) ^ 2 * ((1 : ℝ) / ((n + 1 : ℝ) ^ 2)))
    (fun n ↦ ?_) (summable_inv_nat_succ_sq.mul_left ((d : ℝ) ^ 2)) (fun n lam hlam ↦ ?_)
  · dsimp [powerSum]
    fun_prop
  · have hps := norm_powerSum_le_of_le_one hlam (n + 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      ‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)
        ≤ (d : ℝ) ^ 2 / ((n + 1 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hps 2) (by positivity)
      _ = (d : ℝ) ^ 2 * ((1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by ring

lemma exists_min_outerPowerSumEnergy {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ lam0 ∈ outerDomain d ρ,
      ∀ lam ∈ outerDomain d ρ, outerPowerSumEnergy d lam0 ≤ outerPowerSumEnergy d lam := by
  let j0 : Fin d := ⟨0, by omega⟩
  let lam_wit : Fin d → ℂ := fun j ↦ if j = j0 then (ρ : ℂ) else 1
  have hwit : lam_wit ∈ outerDomain d ρ := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · dsimp [lam_wit]
      split_ifs
      · simp [Real.norm_eq_abs, abs_of_nonneg hρ0, hρ1]
      · simp
    · rw [Finset.prod_eq_single j0]
      · simp [lam_wit, Real.norm_eq_abs, abs_of_nonneg hρ0]
      · intro j _ hj; simp [lam_wit, hj]
      · intro hnot; exact absurd (Finset.mem_univ j0) hnot
  have hne : (outerDomain d ρ).Nonempty := ⟨lam_wit, hwit⟩
  have hcont : ContinuousOn (outerPowerSumEnergy d) (outerDomain d ρ) :=
    (continuousOn_outerPowerSumEnergy d).mono fun _ h ↦ h.1
  obtain ⟨lam0, hmem, hmin⟩ := (isCompact_outerDomain d ρ).exists_isMinOn hne hcont
  exact ⟨lam0, hmem, fun lam hlam ↦ hmin hlam⟩

/-! ## Algebraic Abel summation and radial decay estimates -/

lemma norm_sum_decreasing_geom_le {z : ℂ} (hz1 : ‖z‖ ≤ 1) (hz_ne : z ≠ 1)
    {b : ℕ → ℝ} (hb_nonneg : ∀ k, 0 ≤ b k) (hb_antitone : ∀ k, b (k + 1) ≤ b k) (M : ℕ) :
    ‖∑ k ∈ Finset.range M, (b k : ℂ) * z ^ (k + 1)‖ ≤ 2 * b 0 / ‖1 - z‖ := by
  rcases M with _ | M
  · simp
    exact div_nonneg (by linarith [hb_nonneg 0]) (norm_nonneg _)
  let B : ℕ → ℂ := fun k ↦ ∑ i ∈ Finset.range k, z ^ (i + 1)
  have hB_mul : ∀ k : ℕ, (1 - z) * B k = z - z ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [B]
    | succ k ih =>
        have hBs : B (k + 1) = B k + z ^ (k + 1) := Finset.sum_range_succ _ k
        rw [hBs, mul_add, ih]
        ring
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne.symm)
  have hB_norm : ∀ k : ℕ, ‖B k‖ ≤ 2 / ‖1 - z‖ := by
    intro k
    rw [le_div_iff₀' h1z_pos, ← norm_mul, hB_mul k]
    calc
      ‖z - z ^ (k + 1)‖ ≤ ‖z‖ + ‖z ^ (k + 1)‖ := norm_sub_le _ _
      _ = ‖z‖ + ‖z‖ ^ (k + 1) := by rw [norm_pow]
      _ ≤ 1 + 1 := add_le_add hz1 (pow_le_one₀ (norm_nonneg _) hz1)
      _ = 2 := by norm_num
  have hAbel : ∀ K : ℕ,
      (∑ k ∈ Finset.range (K + 1), (b k : ℂ) * z ^ (k + 1)) =
        (∑ k ∈ Finset.range K, ((b k - b (k + 1) : ℝ) : ℂ) * B (k + 1)) +
          (b K : ℂ) * B (K + 1) := by
    intro K
    induction K with
    | zero => simp [B]
    | succ K ih =>
        rw [Finset.sum_range_succ _ (K + 1), ih, Finset.sum_range_succ _ K]
        have hBdiff : z ^ (K + 2) = B (K + 2) - B (K + 1) := by
          dsimp [B]; rw [Finset.sum_range_succ _ (K + 1)]; ring
        rw [hBdiff]; push_cast; ring
  rw [hAbel M]
  calc
    ‖(∑ k ∈ Finset.range M, ((b k - b (k + 1) : ℝ) : ℂ) * B (k + 1)) + (b M : ℂ) * B (M + 1)‖
      ≤ ‖∑ k ∈ Finset.range M, ((b k - b (k + 1) : ℝ) : ℂ) * B (k + 1)‖ +
          ‖(b M : ℂ) * B (M + 1)‖ := norm_add_le _ _
    _ ≤ (∑ k ∈ Finset.range M, ‖((b k - b (k + 1) : ℝ) : ℂ) * B (k + 1)‖) +
          ‖(b M : ℂ) * B (M + 1)‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ (∑ k ∈ Finset.range M, (b k - b (k + 1)) * (2 / ‖1 - z‖)) +
          b M * (2 / ‖1 - z‖) := by
        gcongr with k _
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hb_antitone k))]
          exact mul_le_mul_of_nonneg_left (hB_norm (k + 1)) (sub_nonneg.mpr (hb_antitone k))
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nonneg M)]
          exact mul_le_mul_of_nonneg_left (hB_norm (M + 1)) (hb_nonneg M)
    _ = ((∑ k ∈ Finset.range M, (b k - b (k + 1))) + b M) * (2 / ‖1 - z‖) := by
        rw [← Finset.sum_mul, add_mul]
    _ = 2 * b 0 / ‖1 - z‖ := by
        have htel : (∑ k ∈ Finset.range M, (b k - b (k + 1))) = b 0 - b M := by
          induction M with
          | zero => simp
          | succ K ihK => rw [Finset.sum_range_succ, ihK]; ring
        rw [htel]; ring

lemma radialWeight_antitone {t : ℝ} (ht : 0 < t) :
    ∀ k : ℕ,
      (1 - Real.exp (-((k + 2 : ℝ) * t))) / ((k + 2 : ℝ) ^ 2) ≤
        (1 - Real.exp (-((k + 1 : ℝ) * t))) / ((k + 1 : ℝ) ^ 2) := by
  intro k
  set m : ℕ := k + 1
  set q : ℝ := Real.exp (-t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hm_pos : 0 < m := by omega
  have hpow1 : Real.exp (-((k + 1 : ℝ) * t)) = q ^ m := by
    dsimp [q, m]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hpow2 : Real.exp (-((k + 2 : ℝ) * t)) = q ^ (m + 1) := by
    dsimp [q, m]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcast1 : (k + 1 : ℝ) = (m : ℝ) := by dsimp [m]; push_cast; ring
  have hcast2 : (k + 2 : ℝ) = (m + 1 : ℝ) := by dsimp [m]; push_cast; ring
  rw [hpow1, hpow2, hcast1, hcast2, div_le_div_iff₀ (by positivity) (by positivity)]
  have hgeom_id : ∀ N : ℕ, 1 - q ^ N = (1 - q) * ∑ i ∈ Finset.range N, q ^ i := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ← ih]; ring
  rw [hgeom_id (m + 1), hgeom_id m]
  have h1q : 0 < 1 - q := by linarith
  have hsum_ge : (m : ℝ) * q ^ m ≤ ∑ i ∈ Finset.range m, q ^ i := by
    calc
      (m : ℝ) * q ^ m = ∑ _i ∈ Finset.range m, q ^ m := by simp
      _ ≤ ∑ i ∈ Finset.range m, q ^ i := Finset.sum_le_sum fun i hi ↦
          pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_of_lt (Finset.mem_range.mp hi))
  have hcore : (∑ i ∈ Finset.range (m + 1), q ^ i) * (m : ℝ) ^ 2 ≤
      (∑ i ∈ Finset.range m, q ^ i) * (m + 1 : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hqm : 0 ≤ q ^ m := pow_nonneg hq0.le m
    nlinarith
  nlinarith

lemma norm_tsum_radialWeight_geom_le {t : ℝ} (ht : 0 < t) {z : ℂ} (hz1 : ‖z‖ ≤ 1) (hz_ne : z ≠ 1) :
    ‖∑' k : ℕ, (((1 - Real.exp (-((k + 1 : ℝ) * t))) / ((k + 1 : ℝ) ^ 2) : ℝ) : ℂ) *
        z ^ (k + 1)‖ ≤ 2 * t / ‖1 - z‖ := by
  let b : ℕ → ℝ := fun k ↦ (1 - Real.exp (-((k + 1 : ℝ) * t))) / ((k + 1 : ℝ) ^ 2)
  have hb0 : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by
    dsimp [b]
    refine div_nonneg ?_ (by positivity)
    have : Real.exp (-((k + 1 : ℝ) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(by positivity : (0 : ℝ) < (k + 1 : ℝ))])
    linarith
  have hb_anti : ∀ k : ℕ, b (k + 1) ≤ b k := fun k ↦ by
    dsimp [b]
    have h2 : ((k + 1 : ℕ) + 1 : ℝ) = (k + 2 : ℝ) := by push_cast; ring
    rw [h2]
    exact radialWeight_antitone ht k
  have hsum : Summable (fun k : ℕ ↦ (b k : ℂ) * z ^ (k + 1)) := by
    refine Summable.of_norm_bounded summable_inv_nat_succ_sq fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb0 k), norm_pow]
    calc
      b k * ‖z‖ ^ (k + 1) ≤ b k * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz1) (hb0 k)
      _ = b k := mul_one _
      _ ≤ (1 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
          dsimp [b]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          linarith [Real.exp_pos (-((k + 1 : ℝ) * t))]
  have htend : Tendsto (fun M : ℕ ↦ ‖∑ k ∈ Finset.range M, (b k : ℂ) * z ^ (k + 1)‖)
      atTop (nhds ‖∑' k : ℕ, (b k : ℂ) * z ^ (k + 1)‖) :=
    hsum.hasSum.tendsto_sum_nat.norm
  have hle_b0 : ‖∑' k : ℕ, (b k : ℂ) * z ^ (k + 1)‖ ≤ 2 * b 0 / ‖1 - z‖ :=
    le_of_tendsto' htend (norm_sum_decreasing_geom_le hz1 hz_ne hb0 hb_anti)
  refine hle_b0.trans ?_
  have hb0_le : b 0 ≤ t := by
    dsimp [b]
    have h1 := Real.add_one_le_exp (-t)
    norm_num; linarith
  exact div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)

lemma tsum_sq_one_sub_exp_div_sq_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∑' k : ℕ, (1 - Real.exp (-((k + 1 : ℝ) * t))) ^ 2 / ((k + 1 : ℝ) ^ 2)) ≤ 3 * t := by
  let f : ℕ → ℝ := fun k ↦ (1 - Real.exp (-((k + 1 : ℝ) * t))) ^ 2 / ((k + 1 : ℝ) ^ 2)
  have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := fun k ↦ div_nonneg (sq_nonneg _) (by positivity)
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded summable_inv_nat_succ_sq fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg k)]
    dsimp [f]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h0 : 0 < Real.exp (-((k + 1 : ℝ) * t)) := Real.exp_pos _
    have h1 : Real.exp (-((k + 1 : ℝ) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(by positivity : (0 : ℝ) < (k + 1 : ℝ))])
    nlinarith
  let K : ℕ := Nat.ceil (1 / t)
  have hK_ge : 1 / t ≤ (K : ℝ) := Nat.le_ceil (1 / t)
  have hK_lt : (K : ℝ) < 1 / t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK_pos : 1 ≤ K := by
    have h1t : (1 : ℝ) ≤ 1 / t := (one_le_div ht0).mpr ht1
    exact_mod_cast h1t.trans hK_ge
  rw [← hf_sum.sum_add_tsum_nat_add K]
  have hhead : (∑ k ∈ Finset.range K, f k) ≤ 2 * t := by
    calc
      (∑ k ∈ Finset.range K, f k) ≤ ∑ _k ∈ Finset.range K, t ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        dsimp [f]
        have hu0 : 0 ≤ (k + 1 : ℝ) * t := by positivity
        have hlin : 1 - Real.exp (-((k + 1 : ℝ) * t)) ≤ (k + 1 : ℝ) * t := by
          linarith [Real.add_one_le_exp (-((k + 1 : ℝ) * t))]
        have hnonneg : 0 ≤ 1 - Real.exp (-((k + 1 : ℝ) * t)) := by
          have : Real.exp (-((k + 1 : ℝ) * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        have hsq := pow_le_pow_left₀ hnonneg hlin 2
        have hne : (k + 1 : ℝ) ^ 2 ≠ 0 := by positivity
        calc
          (1 - Real.exp (-((k + 1 : ℝ) * t))) ^ 2 / ((k + 1 : ℝ) ^ 2)
            ≤ ((k + 1 : ℝ) * t) ^ 2 / ((k + 1 : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = t ^ 2 := by field_simp [hne]
      _ = (K : ℝ) * t ^ 2 := by simp
      _ ≤ (1 / t + 1) * t ^ 2 := by nlinarith
      _ = t + t ^ 2 := by field_simp [ht0.ne']
      _ ≤ 2 * t := by nlinarith
  have htail : (∑' j : ℕ, f (j + K)) ≤ t := by
    refine Real.tsum_le_of_sum_range_le (fun j ↦ hf_nonneg (j + K)) fun M ↦ ?_
    calc
      (∑ j ∈ Finset.range M, f (j + K))
        ≤ ∑ j ∈ Finset.range M, (1 / ((j + K : ℝ)) - 1 / ((j + 1 + K : ℝ))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp [f]
          have hcast : ((j + K : ℕ) + 1 : ℝ) = (j + 1 + K : ℝ) := by push_cast; ring
          rw [hcast]
          have h0 : 0 < Real.exp (-((j + 1 + K : ℝ) * t)) := Real.exp_pos _
          have h1 : Real.exp (-((j + 1 + K : ℝ) * t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have : (0 : ℝ) < (j + 1 + K : ℝ) := by
                have : 0 < j + 1 + K := by omega
                exact_mod_cast this
              nlinarith)
          have hnum : (1 - Real.exp (-((j + 1 + K : ℝ) * t))) ^ 2 ≤ 1 := by nlinarith
          have ha : (0 : ℝ) < (j + K : ℝ) := by
            have : 0 < j + K := by omega
            exact_mod_cast this
          have hb : (0 : ℝ) < (j + 1 + K : ℝ) := by linarith
          calc
            (1 - Real.exp (-((j + 1 + K : ℝ) * t))) ^ 2 / ((j + 1 + K : ℝ) ^ 2)
              ≤ 1 / ((j + 1 + K : ℝ) ^ 2) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ 1 / ((j + K : ℝ) * (j + 1 + K : ℝ)) := by
                refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
                nlinarith
            _ = 1 / (j + K : ℝ) - 1 / (j + 1 + K : ℝ) := by
                field_simp [ha.ne', hb.ne']; ring
      _ = 1 / (K : ℝ) - 1 / (M + K : ℝ) := by
          induction M with
          | zero => simp
          | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      _ ≤ 1 / (K : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (M + K : ℝ) := by
            have : (0 : ℝ) < (M + K : ℝ) := by
              have : 0 < M + K := by omega
              exact_mod_cast this
            positivity
          linarith
      _ ≤ t := by
          have hKt : 1 ≤ (K : ℝ) * t := (div_le_iff₀ ht0).mp hK_ge
          have hK0 : (0 : ℝ) < (K : ℝ) := by
            have : 0 < K := by omega
            exact_mod_cast this
          exact (div_le_iff₀ hK0).mpr (by linarith)
  linarith

lemma one_sub_exp_neg_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < 1 + u := by linarith
  have hinv : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos h1
  have hfrac : u / 2 ≤ 1 - 1 / (1 + u) := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    have : 1 - u / 2 = (2 - u) / 2 := by ring
    rw [this, div_le_div_iff₀ hpos two_pos]
    nlinarith
  linarith

lemma complex_norm_add_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (starRingEnd ℂ u * v).re + ‖v‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  have h1 : (starRingEnd ℂ u * v).re = u.re * v.re + u.im * v.im := by
    simp [Complex.mul_re]
  have h2 : (u * starRingEnd ℂ v).re = u.re * v.re + u.im * v.im := by
    simp [Complex.mul_re]
  linarith

lemma term_diff_boundaryPerturb_le {d : ℕ} {S : ℂ} (hS : ‖S‖ ≤ (d : ℝ))
    {ω z2 : ℂ} (hω : ‖ω‖ = 1) {t r1 : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hr1_0 : 0 < r1) (hr1_1 : r1 < 1) (hr_exp : Real.exp t * ‖z2‖ ≤ r1) (k : ℕ) :
    let a := 1 - Real.exp (-((k + 1 : ℝ) * t))
    let c := Real.exp ((k + 1 : ℝ) * t) - 1
    let δ : ℂ := -((a : ℂ) * ω ^ (k + 1)) + (c : ℂ) * z2 ^ (k + 1)
    ‖S + δ‖ ^ 2 / ((k + 1 : ℝ) ^ 2) - ‖S‖ ^ 2 / ((k + 1 : ℝ) ^ 2) ≤
      -2 * (a / ((k + 1 : ℝ) ^ 2)) * (starRingEnd ℂ (ω ^ (k + 1)) * S).re +
        2 * (a ^ 2 / ((k + 1 : ℝ) ^ 2)) +
        (2 * (d : ℝ) + 2) * t * r1 ^ (k + 1) := by
  intro a c δ
  rw [complex_norm_add_sq]
  have ha0 : 0 ≤ a := by
    dsimp [a]
    have : Real.exp (-((k + 1 : ℝ) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(by positivity : (0 : ℝ) < (k + 1 : ℝ))])
    linarith
  have hc0 : 0 ≤ c := by
    dsimp [c]
    have : 1 ≤ Real.exp ((k + 1 : ℝ) * t) := Real.one_le_exp (by positivity)
    linarith
  have hc_bound : c * ‖z2‖ ^ (k + 1) ≤ (k + 1 : ℝ) * t * r1 ^ (k + 1) := by
    have h1 : 1 - (k + 1 : ℝ) * t ≤ Real.exp (-((k + 1 : ℝ) * t)) := by
      linarith [Real.add_one_le_exp (-((k + 1 : ℝ) * t))]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((k + 1 : ℝ) * t)).le
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have hc_le : c ≤ (k + 1 : ℝ) * t * Real.exp ((k + 1 : ℝ) * t) := by dsimp [c]; linarith
    have hr_pow : Real.exp ((k + 1 : ℝ) * t) * ‖z2‖ ^ (k + 1) ≤ r1 ^ (k + 1) := by
      calc
        Real.exp ((k + 1 : ℝ) * t) * ‖z2‖ ^ (k + 1) = (Real.exp t * ‖z2‖) ^ (k + 1) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        _ ≤ r1 ^ (k + 1) := pow_le_pow_left₀ (by positivity) hr_exp (k + 1)
    calc
      c * ‖z2‖ ^ (k + 1) ≤ ((k + 1 : ℝ) * t * Real.exp ((k + 1 : ℝ) * t)) * ‖z2‖ ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hc_le (pow_nonneg (norm_nonneg _) _)
      _ = (k + 1 : ℝ) * t * (Real.exp ((k + 1 : ℝ) * t) * ‖z2‖ ^ (k + 1)) := by ring
      _ ≤ (k + 1 : ℝ) * t * r1 ^ (k + 1) := mul_le_mul_of_nonneg_left hr_pow (by positivity)
  have hδ_sq : ‖δ‖ ^ 2 ≤ 2 * a ^ 2 + 2 * (c * ‖z2‖ ^ (k + 1)) ^ 2 := by
    have htri : ‖δ‖ ≤ a + c * ‖z2‖ ^ (k + 1) := by
      dsimp [δ]
      calc
        ‖-((a : ℂ) * ω ^ (k + 1)) + (c : ℂ) * z2 ^ (k + 1)‖
          ≤ ‖-((a : ℂ) * ω ^ (k + 1))‖ + ‖(c : ℂ) * z2 ^ (k + 1)‖ := norm_add_le _ _
        _ = a + c * ‖z2‖ ^ (k + 1) := by
          rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha0, abs_of_nonneg hc0,
            norm_pow, norm_pow, hω, one_pow, mul_one]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (a - c * ‖z2‖ ^ (k + 1))]
  have hre_le : (starRingEnd ℂ S * δ).re ≤
      -a * (starRingEnd ℂ (ω ^ (k + 1)) * S).re + (d : ℝ) * (c * ‖z2‖ ^ (k + 1)) := by
    dsimp [δ]
    rw [mul_add, Complex.add_re]
    have hpart1 : (starRingEnd ℂ S * (-((a : ℂ) * ω ^ (k + 1)))).re =
        -a * (starRingEnd ℂ (ω ^ (k + 1)) * S).re := by
      have hconj : (starRingEnd ℂ S * ω ^ (k + 1)).re = (starRingEnd ℂ (ω ^ (k + 1)) * S).re := by
        have := Complex.conj_re (starRingEnd ℂ S * ω ^ (k + 1))
        simpa [mul_comm] using this.symm
      have hmul_eq : starRingEnd ℂ S * (-((a : ℂ) * ω ^ (k + 1))) =
          (-(a : ℂ)) * (starRingEnd ℂ S * ω ^ (k + 1)) := by ring
      rw [hmul_eq]
      simp [Complex.mul_re, hconj]
    have hpart2 : (starRingEnd ℂ S * ((c : ℂ) * z2 ^ (k + 1))).re ≤
        (d : ℝ) * (c * ‖z2‖ ^ (k + 1)) := by
      calc
        (starRingEnd ℂ S * ((c : ℂ) * z2 ^ (k + 1))).re
          ≤ ‖starRingEnd ℂ S * ((c : ℂ) * z2 ^ (k + 1))‖ := Complex.re_le_norm _
        _ = ‖S‖ * (c * ‖z2‖ ^ (k + 1)) := by
          rw [norm_mul, RingHomIsometric.norm_map, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hc0, norm_pow]
        _ ≤ (d : ℝ) * (c * ‖z2‖ ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hS (mul_nonneg hc0 (pow_nonneg (norm_nonneg _) _))
    linarith
  have hne : (k + 1 : ℝ) ≠ 0 := by positivity
  have h1k : (1 : ℝ) ≤ (k + 1 : ℝ) := by
    have : 1 ≤ k + 1 := by omega
    exact_mod_cast this
  have hcr_div : (c * ‖z2‖ ^ (k + 1)) / ((k + 1 : ℝ) ^ 2) ≤ t * r1 ^ (k + 1) := by
    calc
      (c * ‖z2‖ ^ (k + 1)) / ((k + 1 : ℝ) ^ 2)
        ≤ ((k + 1 : ℝ) * t * r1 ^ (k + 1)) / ((k + 1 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hc_bound (by positivity)
      _ = t * r1 ^ (k + 1) / (k + 1 : ℝ) := by field_simp [hne]
      _ ≤ t * r1 ^ (k + 1) := div_le_self (by positivity) h1k
  have hcr_sq_div : (c * ‖z2‖ ^ (k + 1)) ^ 2 / ((k + 1 : ℝ) ^ 2) ≤ t * r1 ^ (k + 1) := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hc0 (pow_nonneg (norm_nonneg _) _)) hc_bound 2
    have hne2 : (k + 1 : ℝ) ^ 2 ≠ 0 := by positivity
    calc
      (c * ‖z2‖ ^ (k + 1)) ^ 2 / ((k + 1 : ℝ) ^ 2)
        ≤ ((k + 1 : ℝ) * t * r1 ^ (k + 1)) ^ 2 / ((k + 1 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = t ^ 2 * (r1 ^ (k + 1)) ^ 2 := by field_simp [hne2]
      _ ≤ t * r1 ^ (k + 1) := by
          have hr1p : r1 ^ (k + 1) ≤ 1 := pow_le_one₀ hr1_0.le hr1_1.le
          have hr1p0 : 0 ≤ r1 ^ (k + 1) := pow_nonneg hr1_0.le _
          have htsq : t ^ 2 ≤ t := by nlinarith
          have hrpsq : (r1 ^ (k + 1)) ^ 2 ≤ r1 ^ (k + 1) := by nlinarith
          exact mul_le_mul htsq hrpsq (sq_nonneg _) ht0.le
  have hnum_le : 2 * (starRingEnd ℂ S * δ).re + ‖δ‖ ^ 2 ≤
      -2 * a * (starRingEnd ℂ (ω ^ (k + 1)) * S).re +
        2 * (d : ℝ) * (c * ‖z2‖ ^ (k + 1)) + 2 * a ^ 2 + 2 * (c * ‖z2‖ ^ (k + 1)) ^ 2 := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum_le (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ) ^ 2)
  calc
    (‖S‖ ^ 2 + 2 * (starRingEnd ℂ S * δ).re + ‖δ‖ ^ 2) / ((k + 1 : ℝ) ^ 2) -
        ‖S‖ ^ 2 / ((k + 1 : ℝ) ^ 2)
      = (2 * (starRingEnd ℂ S * δ).re + ‖δ‖ ^ 2) / ((k + 1 : ℝ) ^ 2) := by ring
    _ ≤ (-2 * a * (starRingEnd ℂ (ω ^ (k + 1)) * S).re +
          2 * (d : ℝ) * (c * ‖z2‖ ^ (k + 1)) + 2 * a ^ 2 + 2 * (c * ‖z2‖ ^ (k + 1)) ^ 2) /
          ((k + 1 : ℝ) ^ 2) := hdiv
    _ = -2 * (a / ((k + 1 : ℝ) ^ 2)) * (starRingEnd ℂ (ω ^ (k + 1)) * S).re +
          2 * (a ^ 2 / ((k + 1 : ℝ) ^ 2)) +
          2 * (d : ℝ) * ((c * ‖z2‖ ^ (k + 1)) / ((k + 1 : ℝ) ^ 2)) +
          2 * ((c * ‖z2‖ ^ (k + 1)) ^ 2 / ((k + 1 : ℝ) ^ 2)) := by ring
    _ ≤ -2 * (a / ((k + 1 : ℝ) ^ 2)) * (starRingEnd ℂ (ω ^ (k + 1)) * S).re +
          2 * (a ^ 2 / ((k + 1 : ℝ) ^ 2)) +
          (2 * (d : ℝ) + 2) * t * r1 ^ (k + 1) := by
          have hd0 : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
          nlinarith

lemma cross_tsum_boundaryPerturb_le {d : ℕ} {lam0 : Fin d → ℂ}
    (hle1 : ∀ j : Fin d, ‖lam0 j‖ ≤ 1) {j1 : Fin d} (hω : ‖lam0 j1‖ = 1)
    {t : ℝ} (ht_pos : 0 < t) {N : ℕ} (ht_le_N : t ≤ 1 / (N + 1 : ℝ)) :
    let ω := lam0 j1
    let S_neq := Finset.univ.filter fun j : Fin d ↦ lam0 j ≠ ω
    let C_abel := ∑ j ∈ S_neq, (4 : ℝ) / ‖1 - starRingEnd ℂ ω * lam0 j‖
    (∑' k : ℕ, -2 * ((1 - Real.exp (-((k + 1 : ℝ) * t))) / ((k + 1 : ℝ) ^ 2)) *
        (starRingEnd ℂ (ω ^ (k + 1)) * powerSum d lam0 (k + 1)).re) ≤
      -(t * ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ)) + C_abel * t := by
  intro ω S_neq C_abel
  let S_eq := Finset.univ.filter fun j : Fin d ↦ lam0 j = ω
  let a : ℕ → ℝ := fun k ↦ 1 - Real.exp (-((k + 1 : ℝ) * t))
  have ha0 : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    dsimp [a]
    have : Real.exp (-((k + 1 : ℝ) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(by positivity : (0 : ℝ) < (k + 1 : ℝ))])
    linarith
  have ha1 : ∀ k : ℕ, a k ≤ 1 := fun k ↦ by
    dsimp [a]; linarith [Real.exp_pos (-((k + 1 : ℝ) * t))]
  have hm1_pos : (1 : ℝ) ≤ (S_eq.card : ℝ) := by
    have hj1 : j1 ∈ S_eq := by simp [S_eq, ω]
    exact_mod_cast (Finset.card_pos.mpr ⟨j1, hj1⟩)
  have hneq_one : ∀ j ∈ S_neq, starRingEnd ℂ ω * lam0 j ≠ 1 := by
    intro j hj h1
    have hj_ne : lam0 j ≠ ω := (Finset.mem_filter.mp hj).2
    have hmul := congr_arg (fun z : ℂ ↦ ω * z) h1
    simp only [mul_one, ← mul_assoc] at hmul
    have hω2 : ω * starRingEnd ℂ ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; norm_num
    rw [hω2, one_mul] at hmul
    exact hj_ne hmul
  have hsplit : ∀ k : ℕ,
      (starRingEnd ℂ (ω ^ (k + 1)) * powerSum d lam0 (k + 1)).re =
        (S_eq.card : ℝ) + ∑ j ∈ S_neq, ((starRingEnd ℂ ω * lam0 j) ^ (k + 1)).re := by
    intro k
    dsimp [powerSum]
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ lam0 j = ω)]
    change (∑ x ∈ S_eq, starRingEnd ℂ (ω ^ (k + 1)) * (lam0 x) ^ (k + 1) +
        ∑ x ∈ S_neq, starRingEnd ℂ (ω ^ (k + 1)) * (lam0 x) ^ (k + 1)).re = _
    rw [Complex.add_re, Complex.re_sum, Complex.re_sum]
    congr 1
    · calc
        ∑ x ∈ S_eq, (starRingEnd ℂ (ω ^ (k + 1)) * (lam0 x) ^ (k + 1)).re
          = ∑ _x ∈ S_eq, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [(Finset.mem_filter.mp hx).2, map_pow, ← mul_pow,
              mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]
            norm_num
        _ = (S_eq.card : ℝ) := by simp
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_pow, ← mul_pow]
  have hbase_sum : Summable (fun k : ℕ ↦ a k / ((k + 1 : ℝ) ^ 2)) := by
    refine Summable.of_norm_bounded summable_inv_nat_succ_sq fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (ha0 k) (by positivity))]
    exact div_le_div_of_nonneg_right (ha1 k) (by positivity)
  have hsum_eq_part : Summable (fun k : ℕ ↦ -2 * (S_eq.card : ℝ) * (a k / ((k + 1 : ℝ) ^ 2))) :=
    hbase_sum.mul_left _
  have hsum_neq_j : ∀ j ∈ S_neq, Summable (fun k : ℕ ↦
      -2 * (a k / ((k + 1 : ℝ) ^ 2)) * ((starRingEnd ℂ ω * lam0 j) ^ (k + 1)).re) := by
    intro j _
    refine Summable.of_norm_bounded (summable_inv_nat_succ_sq.mul_left 2) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (div_nonneg (ha0 k) (by positivity))]
    have hre_le : |((starRingEnd ℂ ω * lam0 j) ^ (k + 1)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (by
        rw [norm_pow, norm_mul, RingHomIsometric.norm_map, hω, one_mul]
        exact pow_le_one₀ (norm_nonneg _) (hle1 j))
    have ha_div : a k / ((k + 1 : ℝ) ^ 2) ≤ 1 / ((k + 1 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (ha1 k) (by positivity)
    calc
      2 * (a k / ((k + 1 : ℝ) ^ 2)) * |((starRingEnd ℂ ω * lam0 j) ^ (k + 1)).re|
        ≤ 2 * (1 / ((k + 1 : ℝ) ^ 2)) * 1 := by
          gcongr
      _ = 2 * (1 / ((k + 1 : ℝ) ^ 2)) := mul_one _
  have hrw : (fun k : ℕ ↦ -2 * (a k / ((k + 1 : ℝ) ^ 2)) *
        (starRingEnd ℂ (ω ^ (k + 1)) * powerSum d lam0 (k + 1)).re) =
      fun k : ℕ ↦ -2 * (S_eq.card : ℝ) * (a k / ((k + 1 : ℝ) ^ 2)) +
        ∑ j ∈ S_neq, (-2 * (a k / ((k + 1 : ℝ) ^ 2)) *
          ((starRingEnd ℂ ω * lam0 j) ^ (k + 1)).re) := by
    ext k; rw [hsplit k, mul_add, Finset.mul_sum]; ring
  change (∑' k : ℕ, -2 * (a k / ((k + 1 : ℝ) ^ 2)) *
      (starRingEnd ℂ (ω ^ (k + 1)) * powerSum d lam0 (k + 1)).re) ≤ _
  rw [hrw, hsum_eq_part.tsum_add (summable_sum hsum_neq_j), Summable.tsum_finsetSum hsum_neq_j]
  have heq_le : (∑' k : ℕ, -2 * (S_eq.card : ℝ) * (a k / ((k + 1 : ℝ) ^ 2))) ≤
      -(t * ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ)) := by
    rw [tsum_mul_left]
    have hpartN : (t / 2) * (∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ)) ≤
        ∑' k : ℕ, a k / ((k + 1 : ℝ) ^ 2) := by
      refine le_trans ?_ (hbase_sum.sum_le_tsum (Finset.range N) fun k _ ↦
        div_nonneg (ha0 k) (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkN : (k + 1 : ℝ) ≤ (N + 1 : ℝ) := by
        have : k + 1 ≤ N + 1 := by
          have := Finset.mem_range.mp hk
          omega
        exact_mod_cast this
      have hkt1 : (k + 1 : ℝ) * t ≤ 1 := by
        have h1 : (k + 1 : ℝ) * t ≤ (N + 1 : ℝ) * (1 / (N + 1 : ℝ)) :=
          mul_le_mul hkN ht_le_N ht_pos.le (by positivity)
        have hne : (N + 1 : ℝ) ≠ 0 := by positivity
        rwa [mul_one_div_cancel hne] at h1
      have hhalf := one_sub_exp_neg_ge_half (by positivity : 0 ≤ (k + 1 : ℝ) * t) hkt1
      have hne : (k + 1 : ℝ) ≠ 0 := by positivity
      calc
        (t / 2) * ((1 : ℝ) / (k + 1 : ℝ))
          = (((k + 1 : ℝ) * t) / 2) / ((k + 1 : ℝ) ^ 2) := by field_simp [hne]
        _ ≤ a k / ((k + 1 : ℝ) ^ 2) := div_le_div_of_nonneg_right hhalf (by positivity)
    have hts0 : 0 ≤ ∑' k : ℕ, a k / ((k + 1 : ℝ) ^ 2) :=
      tsum_nonneg fun k ↦ div_nonneg (ha0 k) (by positivity)
    nlinarith
  have hneq_le : (∑ j ∈ S_neq, ∑' k : ℕ, -2 * (a k / ((k + 1 : ℝ) ^ 2)) *
        ((starRingEnd ℂ ω * lam0 j) ^ (k + 1)).re) ≤ C_abel * t := by
    dsimp [C_abel]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    set z := starRingEnd ℂ ω * lam0 j
    have hz1 : ‖z‖ ≤ 1 := by
      dsimp [z]; rw [norm_mul, RingHomIsometric.norm_map, hω, one_mul]; exact hle1 j
    have hz_ne : z ≠ 1 := hneq_one j hj
    have hsum_c : Summable (fun k : ℕ ↦ ((a k / ((k + 1 : ℝ) ^ 2) : ℝ) : ℂ) * z ^ (k + 1)) := by
      refine Summable.of_norm_bounded summable_inv_nat_succ_sq fun k ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (ha0 k) (by positivity)), norm_pow]
      calc
        (a k / ((k + 1 : ℝ) ^ 2)) * ‖z‖ ^ (k + 1)
          ≤ (a k / ((k + 1 : ℝ) ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz1)
              (div_nonneg (ha0 k) (by positivity))
        _ ≤ 1 / ((k + 1 : ℝ) ^ 2) := by
          rw [mul_one]; exact div_le_div_of_nonneg_right (ha1 k) (by positivity)
    have hre_tsum : (∑' k : ℕ, -2 * (a k / ((k + 1 : ℝ) ^ 2)) * (z ^ (k + 1)).re) =
        -2 * (∑' k : ℕ, ((a k / ((k + 1 : ℝ) ^ 2) : ℝ) : ℂ) * z ^ (k + 1)).re := by
      have : (fun k : ℕ ↦ -2 * (a k / ((k + 1 : ℝ) ^ 2)) * (z ^ (k + 1)).re) =
          fun k : ℕ ↦ -2 * (((a k / ((k + 1 : ℝ) ^ 2) : ℝ) : ℂ) * z ^ (k + 1)).re := by
        ext k; rw [Complex.re_ofReal_mul]; ring
      rw [this, tsum_mul_left, ← Complex.re_tsum hsum_c]
    rw [hre_tsum]
    have hab := norm_tsum_radialWeight_geom_le ht_pos hz1 hz_ne
    have hneg_le : -(∑' k : ℕ, ((a k / ((k + 1 : ℝ) ^ 2) : ℝ) : ℂ) * z ^ (k + 1)).re ≤
        2 * t / ‖1 - z‖ :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hab)
    calc
      -2 * (∑' k : ℕ, ((a k / ((k + 1 : ℝ) ^ 2) : ℝ) : ℂ) * z ^ (k + 1)).re
        = 2 * (-(∑' k : ℕ, ((a k / ((k + 1 : ℝ) ^ 2) : ℝ) : ℂ) * z ^ (k + 1)).re) := by ring
      _ ≤ 2 * (2 * t / ‖1 - z‖) := by linarith
      _ = 4 / ‖1 - z‖ * t := by ring
  linarith

/-- Two-coordinate product-preserving radial perturbation moving `j1` inward by `exp (-t)` and
`j2` outward by `exp t`. -/
private noncomputable def boundaryPerturb {d : ℕ} (lam0 : Fin d → ℂ)
    (j1 j2 : Fin d) (t : ℝ) : Fin d → ℂ :=
  fun j ↦
    if j = j1 then ((Real.exp (-t) : ℝ) : ℂ) * lam0 j1
    else if j = j2 then ((Real.exp t : ℝ) : ℂ) * lam0 j2
    else lam0 j

private lemma boundaryPerturb_mem_outerDomain {d : ℕ} {ρ : ℝ}
    {lam0 : Fin d → ℂ} (hmem : lam0 ∈ outerDomain d ρ)
    {j1 j2 : Fin d} (hj2_ne : j2 ≠ j1) (hω : ‖lam0 j1‖ = 1)
    {t : ℝ} (ht_pos : 0 < t) (hr_le1 : Real.exp t * ‖lam0 j2‖ ≤ 1) :
    boundaryPerturb lam0 j1 j2 t ∈ outerDomain d ρ := by
  let lam_t := boundaryPerturb lam0 j1 j2 t
  refine ⟨fun j ↦ ?_, ?_⟩
  · dsimp [lam_t, boundaryPerturb]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hω, mul_one]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hr_le1
    · exact hmem.1 j
  · rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ ‖lam_t x‖) (Finset.mem_univ j1)]
    have hj2_er : j2 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨hj2_ne, Finset.mem_univ j2⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase j1) (fun x ↦ ‖lam_t x‖) hj2_er]
    have h1_val : ‖lam_t j1‖ = Real.exp (-t) * ‖lam0 j1‖ := by
      have : lam_t j1 = ((Real.exp (-t) : ℝ) : ℂ) * lam0 j1 := by simp [lam_t, boundaryPerturb]
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2_val : ‖lam_t j2‖ = Real.exp t * ‖lam0 j2‖ := by
      have : lam_t j2 = ((Real.exp t : ℝ) : ℂ) * lam0 j2 := by simp [lam_t, boundaryPerturb, hj2_ne]
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hrest : ∏ x ∈ (Finset.univ.erase j1).erase j2, ‖lam_t x‖ =
        ∏ x ∈ (Finset.univ.erase j1).erase j2, ‖lam0 x‖ := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx2 : x ≠ j2 := (Finset.mem_erase.mp hx).1
      have hx1 : x ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [lam_t, boundaryPerturb, hx1, hx2]
    rw [h1_val, h2_val, hrest]
    have horig : ‖lam0 j1‖ * (‖lam0 j2‖ * ∏ x ∈ (Finset.univ.erase j1).erase j2, ‖lam0 x‖) = ρ := by
      rw [Finset.mul_prod_erase (Finset.univ.erase j1) (fun x ↦ ‖lam0 x‖) hj2_er,
        Finset.mul_prod_erase Finset.univ (fun x ↦ ‖lam0 x‖) (Finset.mem_univ j1)]
      exact hmem.2
    calc
      Real.exp (-t) * ‖lam0 j1‖ *
          (Real.exp t * ‖lam0 j2‖ * ∏ x ∈ (Finset.univ.erase j1).erase j2, ‖lam0 x‖)
        = (Real.exp (-t) * Real.exp t) *
            (‖lam0 j1‖ * (‖lam0 j2‖ * ∏ x ∈ (Finset.univ.erase j1).erase j2, ‖lam0 x‖)) := by ring
      _ = 1 * ρ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, horig]
      _ = ρ := one_mul ρ

private lemma powerSum_boundaryPerturb {d : ℕ} (lam0 : Fin d → ℂ)
    {j1 j2 : Fin d} (hj2_ne : j2 ≠ j1) (t : ℝ) (k : ℕ) :
    powerSum d (boundaryPerturb lam0 j1 j2 t) (k + 1) =
      powerSum d lam0 (k + 1) +
        (-(((1 - Real.exp (-((k + 1 : ℝ) * t)) : ℝ) : ℂ) * (lam0 j1) ^ (k + 1)) +
          (((Real.exp ((k + 1 : ℝ) * t) - 1 : ℝ) : ℂ) * (lam0 j2) ^ (k + 1))) := by
  let lam_t := boundaryPerturb lam0 j1 j2 t
  dsimp [powerSum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1)]
  have hj2_er : j2 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨hj2_ne, Finset.mem_univ j2⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase j1) _ hj2_er]
  conv_rhs =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1)]
    rw [← Finset.add_sum_erase (Finset.univ.erase j1) _ hj2_er]
  have hrest : ∑ x ∈ (Finset.univ.erase j1).erase j2, (lam_t x) ^ (k + 1) =
      ∑ x ∈ (Finset.univ.erase j1).erase j2, (lam0 x) ^ (k + 1) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx2 : x ≠ j2 := (Finset.mem_erase.mp hx).1
    have hx1 : x ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [lam_t, boundaryPerturb, hx1, hx2]
  have h1p : (lam_t j1) ^ (k + 1) =
      ((Real.exp (-((k + 1 : ℝ) * t)) : ℝ) : ℂ) * (lam0 j1) ^ (k + 1) := by
    have : lam_t j1 = ((Real.exp (-t) : ℝ) : ℂ) * lam0 j1 := by simp [lam_t, boundaryPerturb]
    rw [this, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  have h2p : (lam_t j2) ^ (k + 1) =
      ((Real.exp ((k + 1 : ℝ) * t) : ℝ) : ℂ) * (lam0 j2) ^ (k + 1) := by
    have : lam_t j2 = ((Real.exp t : ℝ) : ℂ) * lam0 j2 := by simp [lam_t, boundaryPerturb, hj2_ne]
    rw [this, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [hrest, h1p, h2p, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private lemma outerPowerSumEnergy_boundaryPerturb_sub_le {d : ℕ}
    {lam0 : Fin d → ℂ} (hle1 : ∀ j : Fin d, ‖lam0 j‖ ≤ 1)
    {j1 j2 : Fin d} (hj2_ne : j2 ≠ j1) (hω : ‖lam0 j1‖ = 1)
    {t r1 : ℝ} (ht_pos : 0 < t) (ht_le1 : t ≤ 1)
    {N : ℕ} (ht_le_N : t ≤ 1 / (N + 1 : ℝ))
    (hr1_pos : 0 < r1) (hr1_lt1 : r1 < 1)
    (hr_exp : Real.exp t * ‖lam0 j2‖ ≤ r1)
    (hle1_t : ∀ j : Fin d, ‖boundaryPerturb lam0 j1 j2 t j‖ ≤ 1) :
    let ω := lam0 j1
    let S_neq := Finset.univ.filter fun j : Fin d ↦ lam0 j ≠ ω
    let C_abel := ∑ j ∈ S_neq, (4 : ℝ) / ‖1 - starRingEnd ℂ ω * lam0 j‖
    outerPowerSumEnergy d (boundaryPerturb lam0 j1 j2 t) - outerPowerSumEnergy d lam0 ≤
      t * ((C_abel + 6 + (2 * (d : ℝ) + 4) * (1 / (1 - r1) ^ 2)) -
        ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ)) := by
  intro ω S_neq C_abel
  let lam_t := boundaryPerturb lam0 j1 j2 t
  let a : ℕ → ℝ := fun k ↦ 1 - Real.exp (-((k + 1 : ℝ) * t))
  let c : ℕ → ℝ := fun k ↦ Real.exp ((k + 1 : ℝ) * t) - 1
  have hps_t : ∀ k : ℕ, powerSum d lam_t (k + 1) =
      powerSum d lam0 (k + 1) + (-((a k : ℂ) * ω ^ (k + 1)) + (c k : ℂ) * (lam0 j2) ^ (k + 1)) :=
    powerSum_boundaryPerturb lam0 hj2_ne t
  have hsum_t := summable_outerPowerSumEnergy_term d lam_t hle1_t
  have hsum_0 := summable_outerPowerSumEnergy_term d lam0 hle1
  have ha0 : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    dsimp [a]
    have : Real.exp (-((k + 1 : ℝ) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(by positivity : (0 : ℝ) < (k + 1 : ℝ))])
    linarith
  have ha1 : ∀ k : ℕ, a k ≤ 1 := fun k ↦ by dsimp [a]; linarith [Real.exp_pos (-((k + 1 : ℝ) * t))]
  have hsum_cross : Summable (fun k : ℕ ↦
      -2 * (a k / ((k + 1 : ℝ) ^ 2)) *
        (starRingEnd ℂ (ω ^ (k + 1)) * powerSum d lam0 (k + 1)).re) := by
    refine Summable.of_norm_bounded (summable_inv_nat_succ_sq.mul_left (2 * (d : ℝ))) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (div_nonneg (ha0 k) (by positivity))]
    have ha_div : a k / ((k + 1 : ℝ) ^ 2) ≤ 1 / ((k + 1 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (ha1 k) (by positivity)
    have hre1 : |(starRingEnd ℂ (ω ^ (k + 1)) * powerSum d lam0 (k + 1)).re| ≤ (d : ℝ) :=
      (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul, RingHomIsometric.norm_map, norm_pow, hω, one_pow, one_mul]
        exact norm_powerSum_le_of_le_one hle1 (k + 1))
    calc
      2 * (a k / ((k + 1 : ℝ) ^ 2)) * |(starRingEnd ℂ (ω ^ (k + 1)) * powerSum d lam0 (k + 1)).re|
        ≤ 2 * (1 / ((k + 1 : ℝ) ^ 2)) * (d : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha_div zero_le_two) hre1
            (abs_nonneg _) (mul_nonneg zero_le_two (div_nonneg zero_le_one (sq_nonneg _)))
      _ = 2 * (d : ℝ) * (1 / ((k + 1 : ℝ) ^ 2)) := by ring
  have hsum_asq0 : Summable (fun k : ℕ ↦ a k ^ 2 / ((k + 1 : ℝ) ^ 2)) := by
    refine Summable.of_norm_bounded summable_inv_nat_succ_sq fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [ha0 k, ha1 k]
  have hsum_asq : Summable (fun k : ℕ ↦ 2 * (a k ^ 2 / ((k + 1 : ℝ) ^ 2))) :=
    hsum_asq0.mul_left 2
  have hsum_r1p : Summable (fun k : ℕ ↦ (2 * (d : ℝ) + 2) * t * r1 ^ (k + 1)) := by
    have : (fun k : ℕ ↦ (2 * (d : ℝ) + 2) * t * r1 ^ (k + 1)) =
        fun k : ℕ ↦ ((2 * (d : ℝ) + 2) * t * r1) * r1 ^ k := by
      ext k; rw [pow_succ']; ring
    rw [this]
    exact (summable_geometric_of_lt_one hr1_pos.le hr1_lt1).mul_left _
  have hterm : ∀ k : ℕ,
      ‖powerSum d lam_t (k + 1)‖ ^ 2 / ((k + 1 : ℝ) ^ 2) -
        ‖powerSum d lam0 (k + 1)‖ ^ 2 / ((k + 1 : ℝ) ^ 2) ≤
      -2 * (a k / ((k + 1 : ℝ) ^ 2)) * (starRingEnd ℂ (ω ^ (k + 1)) * powerSum d lam0 (k + 1)).re +
        2 * (a k ^ 2 / ((k + 1 : ℝ) ^ 2)) +
        (2 * (d : ℝ) + 2) * t * r1 ^ (k + 1) := by
    intro k
    rw [hps_t k]
    exact term_diff_boundaryPerturb_le (norm_powerSum_le_of_le_one hle1 (k + 1))
      hω ht_pos ht_le1 hr1_pos hr1_lt1 hr_exp k
  have htsum_diff := (hsum_t.sub hsum_0).tsum_le_tsum hterm
    ((hsum_cross.add hsum_asq).add hsum_r1p)
  rw [hsum_t.tsum_sub hsum_0, (hsum_cross.add hsum_asq).tsum_add hsum_r1p,
    hsum_cross.tsum_add hsum_asq] at htsum_diff
  change outerPowerSumEnergy d lam_t - outerPowerSumEnergy d lam0 ≤ _ at htsum_diff
  have hpiece_cross : (∑' k : ℕ, -2 * (a k / ((k + 1 : ℝ) ^ 2)) *
      (starRingEnd ℂ (ω ^ (k + 1)) * powerSum d lam0 (k + 1)).re) ≤
      -(t * ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ)) + C_abel * t :=
    cross_tsum_boundaryPerturb_le hle1 hω ht_pos ht_le_N
  have hpiece_asq : (∑' k : ℕ, 2 * (a k ^ 2 / ((k + 1 : ℝ) ^ 2))) ≤ 6 * t := by
    rw [tsum_mul_left]; linarith [tsum_sq_one_sub_exp_div_sq_le ht_pos ht_le1]
  have hpiece_r1 : (∑' k : ℕ, (2 * (d : ℝ) + 2) * t * r1 ^ (k + 1)) ≤
      (2 * (d : ℝ) + 4) * (1 / (1 - r1) ^ 2) * t := by
    have hrw : (∑' k : ℕ, (2 * (d : ℝ) + 2) * t * r1 ^ (k + 1)) =
        ((2 * (d : ℝ) + 2) * (r1 / (1 - r1))) * t := by
      have : (fun k : ℕ ↦ (2 * (d : ℝ) + 2) * t * r1 ^ (k + 1)) =
          fun k : ℕ ↦ ((2 * (d : ℝ) + 2) * t * r1) * r1 ^ k := by
        ext k; rw [pow_succ']; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one hr1_pos.le hr1_lt1]; ring
    rw [hrw]
    refine mul_le_mul_of_nonneg_right ?_ ht_pos.le
    have h1r : 0 < 1 - r1 := by linarith
    have hdiv_r : r1 / (1 - r1) ≤ 1 / (1 - r1) ^ 2 := by
      rw [div_le_div_iff₀ h1r (by positivity)]; nlinarith [hr1_pos, hr1_lt1]
    have hmul_le : (2 * (d : ℝ) + 2) * (r1 / (1 - r1)) ≤
        (2 * (d : ℝ) + 2) * (1 / (1 - r1) ^ 2) :=
      mul_le_mul_of_nonneg_left hdiv_r (by positivity)
    have hpos_sq : 0 ≤ 1 / (1 - r1) ^ 2 := by positivity
    linarith
  linarith [htsum_diff, hpiece_cross, hpiece_asq, hpiece_r1]

/-- **Boundary exclusion**: if `0 < ρ < 1`, no global minimizer of `outerPowerSumEnergy d` on
`outerDomain d ρ` can have a coordinate on the unit circle `‖lam0 j‖ = 1`. -/
theorem norm_lt_one_of_isMinOn_outerDomain {d : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {lam0 : Fin d → ℂ} (hmem : lam0 ∈ outerDomain d ρ)
    (hmin : ∀ lam ∈ outerDomain d ρ, outerPowerSumEnergy d lam0 ≤ outerPowerSumEnergy d lam) :
    ∀ j : Fin d, ‖lam0 j‖ < 1 := by
  intro j1
  rcases lt_or_eq_of_le (hmem.1 j1) with hlt | heq
  · exact hlt
  exfalso
  have hex_lt1 : ∃ j2 : Fin d, ‖lam0 j2‖ < 1 := by
    by_contra hall
    have hall_eq : ∀ j : Fin d, ‖lam0 j‖ = 1 := fun j ↦
      le_antisymm (hmem.1 j) (le_of_not_gt fun h ↦ hall ⟨j, h⟩)
    have hprod1 : (∏ j : Fin d, ‖lam0 j‖) = 1 := by simp [hall_eq]
    linarith [hmem.2]
  obtain ⟨j2, hj2_lt1⟩ := hex_lt1
  have hj2_ne : j2 ≠ j1 := fun h ↦ by subst h; linarith
  have hnorm_pos : ∀ j : Fin d, 0 < ‖lam0 j‖ := fun j ↦ by
    by_contra hle0
    have h0 : ‖lam0 j‖ = 0 := le_antisymm (le_of_not_gt hle0) (norm_nonneg _)
    have hp0 : (∏ i : Fin d, ‖lam0 i‖) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    linarith [hmem.2]
  set r2 : ℝ := ‖lam0 j2‖
  have hr2_pos : 0 < r2 := hnorm_pos j2
  have hr2_lt1 : r2 < 1 := hj2_lt1
  set t0 : ℝ := min 1 ((-Real.log r2) / 2)
  have ht0_pos : 0 < t0 := lt_min zero_lt_one (by linarith [Real.log_neg hr2_pos hr2_lt1])
  set r1 : ℝ := Real.exp ((-Real.log r2) / 2) * r2
  have hr1_eq : r1 = Real.sqrt r2 := by
    dsimp [r1]
    have hr2_exp : r2 = Real.exp (Real.log r2) := (Real.exp_log hr2_pos).symm
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr2_pos]
    calc
      Real.exp (-Real.log r2 / 2) * r2
        = Real.exp (-Real.log r2 / 2) * Real.exp (Real.log r2) := by rw [← hr2_exp]
      _ = Real.exp (-Real.log r2 / 2 + Real.log r2) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log r2 * (1 / 2)) := by congr 1; ring
  have hr1_pos : 0 < r1 := by rw [hr1_eq]; exact Real.sqrt_pos.mpr hr2_pos
  have hr1_lt1 : r1 < 1 := by
    rw [hr1_eq]
    calc
      Real.sqrt r2 < Real.sqrt 1 := Real.sqrt_lt_sqrt hr2_pos.le hr2_lt1
      _ = 1 := Real.sqrt_one
  let S_neq : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ lam0 j ≠ lam0 j1
  let C_abel : ℝ := ∑ j ∈ S_neq, (4 : ℝ) / ‖1 - starRingEnd ℂ (lam0 j1) * lam0 j‖
  let C_tot : ℝ := C_abel + 6 + (2 * (d : ℝ) + 4) * (1 / (1 - r1) ^ 2)
  obtain ⟨N, hN_gt⟩ :=
    (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (C_tot + 1)).exists
  set t : ℝ := min t0 (1 / (N + 1 : ℝ))
  have ht_pos : 0 < t := lt_min ht0_pos (by positivity)
  have ht_le_t0 : t ≤ t0 := min_le_left _ _
  have ht_le1 : t ≤ 1 := ht_le_t0.trans (min_le_left _ _)
  have ht_le_log : t ≤ (-Real.log r2) / 2 := ht_le_t0.trans (min_le_right _ _)
  have ht_le_N : t ≤ 1 / (N + 1 : ℝ) := min_le_right _ _
  have hr_exp : Real.exp t * r2 ≤ r1 :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht_le_log) hr2_pos.le
  have hlam_t_mem : boundaryPerturb lam0 j1 j2 t ∈ outerDomain d ρ :=
    boundaryPerturb_mem_outerDomain hmem hj2_ne heq ht_pos (hr_exp.trans hr1_lt1.le)
  have hcomb : outerPowerSumEnergy d (boundaryPerturb lam0 j1 j2 t) -
      outerPowerSumEnergy d lam0 ≤
      t * (C_tot - ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ)) :=
    outerPowerSumEnergy_boundaryPerturb_sub_le hmem.1 hj2_ne heq ht_pos ht_le1 ht_le_N
      hr1_pos hr1_lt1 hr_exp hlam_t_mem.1
  have hneg : t * (C_tot - ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg ht_pos (by linarith)
  exact absurd (hmin _ hlam_t_mem) (not_le_of_gt (by linarith))

end TruthMines.Results.HigherMahlerMeasure
