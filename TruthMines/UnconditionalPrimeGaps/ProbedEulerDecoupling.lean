import TruthMines.UnconditionalPrimeGaps.ProbedEulerAsymptotics

/-!
# Multi-Site Probe Frequency Calculus and `O_n(1 / w₀)` Cross-Site Prime Decoupling

Establishes the multi-site vertical Bromwich probe operator `multiSiteFreqApply`, exact divisor-sum
extension to `smoothSqFreeSet W N`, and first-order prime-factor linearization proving uniform
`O_n(1 / w₀)` cross-site prime decoupling across all `Re ≥ 1` frequencies.
-/

set_option autoImplicit false

open scoped BigOperators Interval
open Complex MeasureTheory Set Filter Topology TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

lemma sum_Icc_eq_sum_range {α : Type*} [AddCommMonoid α] (a b : ℕ) (hab : a ≤ b)
    (g : ℕ → α) :
    (∑ k ∈ Finset.Icc a b, g k) = ∑ i ∈ Finset.range (b - a + 1), g (a + i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_range_succ (fun i => g (a + i)) (d + 1), Nat.add_assoc]

lemma norm_finset_prod_complex {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∏ x ∈ S, f x‖ = ∏ x ∈ S, ‖f x‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, norm_mul, ih]

lemma prod_le_prod_finset {ι : Type*} (S : Finset ι) {f g : ι → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) (hfg : ∀ x ∈ S, f x ≤ g x) :
    (∏ x ∈ S, f x) ≤ ∏ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hfga
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
      (le_trans hfa hfga)

/-- Finite universe of primes `p ≤ N` coprime to the wheel modulus `W`. -/

lemma prod_inj_on_prime_powerset {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  have hsub₁ : T₁ ⊆ S := Finset.mem_powerset.mp hT₁
  have hsub₂ : T₂ ⊆ S := Finset.mem_powerset.mp hT₂
  have heq' : (∏ p ∈ T₁, p) = ∏ p ∈ T₂, p := heq
  ext q
  constructor
  · intro hq₁
    have hqp : Nat.Prime q := hS q (hsub₁ hq₁)
    have hdvd : q ∣ ∏ p ∈ T₂, p := by
      rw [← heq']
      exact Finset.dvd_prod_of_mem (fun x => x) hq₁
    rcases (hqp.prime.dvd_finsetProd_iff (fun x => x)).mp hdvd with ⟨p, hp₂, hqp_dvd⟩
    have hpp : Nat.Prime p := hS p (hsub₂ hp₂)
    have hqp_eq : q = p := ((Nat.dvd_prime hpp).mp hqp_dvd).resolve_left hqp.ne_one
    rwa [hqp_eq]
  · intro hq₂
    have hqp : Nat.Prime q := hS q (hsub₂ hq₂)
    have hdvd : q ∣ ∏ p ∈ T₁, p := by
      rw [heq']
      exact Finset.dvd_prod_of_mem (fun x => x) hq₂
    rcases (hqp.prime.dvd_finsetProd_iff (fun x => x)).mp hdvd with ⟨p, hp₁, hqp_dvd⟩
    have hpp : Nat.Prime p := hS p (hsub₁ hp₁)
    have hqp_eq : q = p := ((Nat.dvd_prime hpp).mp hqp_dvd).resolve_left hqp.ne_one
    rwa [hqp_eq]

lemma prime_subset_prod_props {W : ℕ} :
    ∀ {T : Finset ℕ}, (∀ p ∈ T, Nat.Prime p ∧ ¬ (p ∣ W)) →
      1 ≤ (∏ p ∈ T, p) ∧
      Squarefree (∏ p ∈ T, p) ∧
      Nat.Coprime (∏ p ∈ T, p) W ∧
      (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp [Squarefree]
  | @insert p s hp_not_mem ih =>
    intro hTs
    have hp : Nat.Prime p ∧ ¬ (p ∣ W) := hTs p (Finset.mem_insert_self p s)
    rcases ih (fun q hq => hTs q (Finset.mem_insert_of_mem hq)) with
      ⟨hpos_s, hsf_s, hcop_s, htot_s⟩
    have hcop_ps : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp.1.coprime_iff_not_dvd]
      intro hdvd
      rcases (hp.1.prime.dvd_finsetProd_iff (fun x => x)).mp hdvd with ⟨q, hqs, hpq⟩
      have hqp : Nat.Prime q := (hTs q (Finset.mem_insert_of_mem hqs)).1
      have heq : p = q := ((Nat.dvd_prime hqp).mp hpq).resolve_left hp.1.ne_one
      exact hp_not_mem (heq ▸ hqs)
    rw [Finset.prod_insert hp_not_mem, Finset.prod_insert hp_not_mem]
    refine ⟨Nat.mul_pos hp.1.pos hpos_s, ?_, ?_, ?_⟩
    · exact (Nat.squarefree_mul hcop_ps).mpr ⟨hp.1.squarefree, hsf_s⟩
    · exact Nat.Coprime.mul_left (hp.1.coprime_iff_not_dvd.mpr hp.2) hcop_s
    · rw [Nat.totient_mul hcop_ps, Nat.totient_prime hp.1, htot_s]


/-! ## Section 4: Multi-Site Probe Frequency Calculus, Cross-Site Decoupling, and Euler–Bromwich Asymptotics -/

lemma integrable_inv_one_add_sq :
    Integrable (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) ∧
      (∫ t : ℝ, (1 : ℝ) / (1 + t ^ 2)) = Real.pi := by
  have h := integrable_inv_sq_add_sq (zero_lt_one : (0 : ℝ) < 1)
  have heq : (fun t : ℝ => (1 : ℝ) / ((1 : ℝ) ^ 2 + t ^ 2)) =
      (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) := by
    ext t; norm_num
  rw [heq] at h
  exact ⟨h.1, h.2.trans (div_one _)⟩

lemma integrable_of_continuous_le_inv_one_add_sq {f : ℝ → ℂ}
    (hf_cont : Continuous f) {C : ℝ}
    (hf_bd : ∀ t : ℝ, ‖f t‖ ≤ C / (1 + t ^ 2)) :
    Integrable f := by
  have hdom : Integrable (fun t : ℝ => (max 0 C) * ((1 : ℝ) / (1 + t ^ 2))) :=
    integrable_inv_one_add_sq.1.const_mul (max 0 C)
  refine hdom.mono' hf_cont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hpos : 0 < 1 + t ^ 2 := by positivity
  calc ‖f t‖ ≤ C / (1 + t ^ 2) := hf_bd t
    _ ≤ (max 0 C) / (1 + t ^ 2) :=
        div_le_div_of_nonneg_right (le_max_right 0 C) hpos.le
    _ = (max 0 C) * (1 / (1 + t ^ 2)) := by ring

lemma norm_integral_sub_le_box_tail_1D {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g)
    {T δ M_tail : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hM : 0 ≤ M_tail)
    (h_box : ∀ t : ℝ, |t| ≤ T → ‖f t - g t‖ ≤ δ)
    (h_tail : ∀ t : ℝ, ‖f t - g t‖ ≤ M_tail / (1 + t ^ 2) ^ 2) :
    ‖(∫ t : ℝ, f t) - (∫ t : ℝ, g t)‖ ≤
      Real.pi * (δ * (1 + T ^ 2) + M_tail / (1 + T ^ 2)) := by
  rw [← integral_sub hf hg]
  set K : ℝ := δ * (1 + T ^ 2) + M_tail / (1 + T ^ 2)
  have hpt : ∀ t : ℝ, ‖f t - g t‖ ≤ K * (1 / (1 + t ^ 2)) := by
    intro t
    have ht_pos : 0 < 1 + t ^ 2 := by positivity
    have hT_pos : 0 < 1 + T ^ 2 := by positivity
    by_cases ht : |t| ≤ T
    · have hsq : t ^ 2 ≤ T ^ 2 := by
        rw [← sq_abs t, ← sq_abs T]
        exact pow_le_pow_left₀ (abs_nonneg t) (by rwa [abs_of_nonneg hT]) 2
      have h1 : 1 ≤ (1 + T ^ 2) * (1 / (1 + t ^ 2)) := by
        rw [mul_one_div, le_div_iff₀ ht_pos]; linarith
      have h2 : δ ≤ δ * ((1 + T ^ 2) * (1 / (1 + t ^ 2))) := by
        simpa using mul_le_mul_of_nonneg_left h1 hδ
      have h3 : 0 ≤ (M_tail / (1 + T ^ 2)) * (1 / (1 + t ^ 2)) := by positivity
      calc ‖f t - g t‖ ≤ δ := h_box t ht
        _ ≤ δ * ((1 + T ^ 2) * (1 / (1 + t ^ 2))) +
              (M_tail / (1 + T ^ 2)) * (1 / (1 + t ^ 2)) := by linarith
        _ = K * (1 / (1 + t ^ 2)) := by dsimp [K]; ring
    · push Not at ht
      have hsq : T ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs T, ← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg T) (by rw [abs_of_nonneg hT]; exact ht.le) 2
      have h1 : 1 / (1 + t ^ 2) ^ 2 ≤ (1 / (1 + T ^ 2)) * (1 / (1 + t ^ 2)) := by
        have hle := one_div_le_one_div_of_le hT_pos (by linarith : 1 + T ^ 2 ≤ 1 + t ^ 2)
        have hm := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1 / (1 + t ^ 2))
        have hid : (1 / (1 + t ^ 2)) * (1 / (1 + t ^ 2)) = 1 / (1 + t ^ 2) ^ 2 := by field_simp
        linarith
      have h2 : M_tail / (1 + t ^ 2) ^ 2 ≤ (M_tail / (1 + T ^ 2)) * (1 / (1 + t ^ 2)) := by
        have := mul_le_mul_of_nonneg_left h1 hM
        linarith [show M_tail * (1 / (1 + t ^ 2) ^ 2) = M_tail / (1 + t ^ 2) ^ 2 by ring,
          show M_tail * (1 / (1 + T ^ 2) * (1 / (1 + t ^ 2))) =
            (M_tail / (1 + T ^ 2)) * (1 / (1 + t ^ 2)) by ring]
      have h3 : 0 ≤ (δ * (1 + T ^ 2)) * (1 / (1 + t ^ 2)) := by positivity
      calc ‖f t - g t‖ ≤ M_tail / (1 + t ^ 2) ^ 2 := h_tail t
        _ ≤ (δ * (1 + T ^ 2)) * (1 / (1 + t ^ 2)) +
              (M_tail / (1 + T ^ 2)) * (1 / (1 + t ^ 2)) := by linarith
        _ = K * (1 / (1 + t ^ 2)) := by dsimp [K]; ring
  calc ‖∫ t : ℝ, (f t - g t)‖
      ≤ ∫ t : ℝ, ‖f t - g t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, K * (1 / (1 + t ^ 2)) :=
        integral_mono (hf.sub hg).norm (integrable_inv_one_add_sq.1.const_mul K) hpt
    _ = K * Real.pi := by rw [integral_const_mul, integrable_inv_one_add_sq.2]
    _ = Real.pi * K := mul_comm _ _

lemma norm_integral_sub_le_box_tail_2D {f g : ℝ → ℝ → ℂ}
    (hf_in : ∀ t₁ : ℝ, Integrable (f t₁))
    (hg_in : ∀ t₁ : ℝ, Integrable (g t₁))
    (hf_out : Integrable (fun t₁ : ℝ => ∫ t₂ : ℝ, f t₁ t₂))
    (hg_out : Integrable (fun t₁ : ℝ => ∫ t₂ : ℝ, g t₁ t₂))
    {T δ M_tail : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hM : 0 ≤ M_tail)
    (h_box : ∀ t₁ t₂ : ℝ, |t₁| ≤ T → |t₂| ≤ T → ‖f t₁ t₂ - g t₁ t₂‖ ≤ δ)
    (h_tail : ∀ t₁ t₂ : ℝ,
      ‖f t₁ t₂ - g t₁ t₂‖ ≤ M_tail / ((1 + t₁ ^ 2) ^ 2 * (1 + t₂ ^ 2) ^ 2)) :
    ‖(∫ t₁ : ℝ, ∫ t₂ : ℝ, f t₁ t₂) - (∫ t₁ : ℝ, ∫ t₂ : ℝ, g t₁ t₂)‖ ≤
      Real.pi ^ 2 * (δ * (1 + T ^ 2) ^ 2 + M_tail / (1 + T ^ 2)) := by
  rw [← integral_sub hf_out hg_out]
  set K : ℝ := δ * (1 + T ^ 2) ^ 2 + M_tail / (1 + T ^ 2)
  have hpt2 : ∀ t₁ t₂ : ℝ,
      ‖f t₁ t₂ - g t₁ t₂‖ ≤ K * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2)) := by
    intro t₁ t₂
    have h1_pos : 0 < 1 + t₁ ^ 2 := by positivity
    have h2_pos : 0 < 1 + t₂ ^ 2 := by positivity
    have hT_pos : 0 < 1 + T ^ 2 := by positivity
    by_cases hbox12 : |t₁| ≤ T ∧ |t₂| ≤ T
    · have hsq1 : t₁ ^ 2 ≤ T ^ 2 := by
        rw [← sq_abs t₁, ← sq_abs T]
        exact pow_le_pow_left₀ (abs_nonneg t₁) (by rw [abs_of_nonneg hT]; exact hbox12.1) 2
      have hsq2 : t₂ ^ 2 ≤ T ^ 2 := by
        rw [← sq_abs t₂, ← sq_abs T]
        exact pow_le_pow_left₀ (abs_nonneg t₂) (by rw [abs_of_nonneg hT]; exact hbox12.2) 2
      have hb1 : 1 ≤ (1 + T ^ 2) * (1 / (1 + t₁ ^ 2)) := by
        rw [mul_one_div, le_div_iff₀ h1_pos]; linarith
      have hb2 : 1 ≤ (1 + T ^ 2) * (1 / (1 + t₂ ^ 2)) := by
        rw [mul_one_div, le_div_iff₀ h2_pos]; linarith
      have hb12 : 1 ≤ (1 + T ^ 2) ^ 2 * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2)) := by
        have hm := mul_le_mul hb1 hb2 zero_le_one (by positivity)
        linarith [show ((1 + T ^ 2) * (1 / (1 + t₁ ^ 2))) *
            ((1 + T ^ 2) * (1 / (1 + t₂ ^ 2))) =
          (1 + T ^ 2) ^ 2 * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2)) by ring]
      have hmain := mul_le_mul_of_nonneg_left hb12 hδ
      have hrem : 0 ≤ (M_tail / (1 + T ^ 2)) * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2)) := by
        positivity
      calc ‖f t₁ t₂ - g t₁ t₂‖ ≤ δ := h_box t₁ t₂ hbox12.1 hbox12.2
        _ ≤ δ * ((1 + T ^ 2) ^ 2 * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2))) +
              (M_tail / (1 + T ^ 2)) * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2)) := by linarith
        _ = K * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2)) := by dsimp [K]; ring
    · have hprod_ge : 1 + T ^ 2 ≤ (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := by
        by_cases ht1 : |t₁| ≤ T
        · have ht2 : T < |t₂| := by
            by_contra hle; push Not at hle; exact hbox12 ⟨ht1, hle⟩
          have hsq2 : T ^ 2 ≤ t₂ ^ 2 := by
            rw [← sq_abs T, ← sq_abs t₂]
            exact pow_le_pow_left₀ (abs_nonneg T) (by rw [abs_of_nonneg hT]; exact ht2.le) 2
          nlinarith [sq_nonneg t₁]
        · push Not at ht1
          have hsq1 : T ^ 2 ≤ t₁ ^ 2 := by
            rw [← sq_abs T, ← sq_abs t₁]
            exact pow_le_pow_left₀ (abs_nonneg T) (by rw [abs_of_nonneg hT]; exact ht1.le) 2
          nlinarith [sq_nonneg t₂]
      have hinv : 1 / ((1 + t₁ ^ 2) ^ 2 * (1 + t₂ ^ 2) ^ 2) ≤
          (1 / (1 + T ^ 2)) * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2)) := by
        have hrew : (1 + t₁ ^ 2) ^ 2 * (1 + t₂ ^ 2) ^ 2 =
            ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by ring
        rw [hrew]
        have hle1 := one_div_le_one_div_of_le hT_pos hprod_ge
        have hm := mul_le_mul_of_nonneg_right hle1
          (by positivity : 0 ≤ 1 / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)))
        have h_id1 : (1 / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2))) *
            (1 / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2))) =
          1 / (((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2))) := by
          field_simp
        have h_id2 : (1 / (1 + T ^ 2)) * (1 / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2))) =
          (1 / (1 + T ^ 2)) * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2)) := by
          field_simp
        linarith [hm, h_id1, h_id2]
      have hm := mul_le_mul_of_nonneg_left hinv hM
      have hrem : 0 ≤ (δ * (1 + T ^ 2) ^ 2) * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2)) := by
        positivity
      calc ‖f t₁ t₂ - g t₁ t₂‖
          ≤ M_tail / ((1 + t₁ ^ 2) ^ 2 * (1 + t₂ ^ 2) ^ 2) := h_tail t₁ t₂
        _ = M_tail * (1 / ((1 + t₁ ^ 2) ^ 2 * (1 + t₂ ^ 2) ^ 2)) := by ring
        _ ≤ (δ * (1 + T ^ 2) ^ 2) * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2)) +
              M_tail * ((1 / (1 + T ^ 2)) * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2))) := by
            linarith
        _ = K * (1 / (1 + t₁ ^ 2)) * (1 / (1 + t₂ ^ 2)) := by dsimp [K]; ring
  have hin_le : ∀ t₁ : ℝ,
      ‖(∫ t₂ : ℝ, f t₁ t₂) - (∫ t₂ : ℝ, g t₁ t₂)‖ ≤
        (K * Real.pi) * (1 / (1 + t₁ ^ 2)) := by
    intro t₁
    rw [← integral_sub (hf_in t₁) (hg_in t₁)]
    calc ‖∫ t₂ : ℝ, (f t₁ t₂ - g t₁ t₂)‖
        ≤ ∫ t₂ : ℝ, ‖f t₁ t₂ - g t₁ t₂‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t₂ : ℝ, (K * (1 / (1 + t₁ ^ 2))) * (1 / (1 + t₂ ^ 2)) :=
          integral_mono ((hf_in t₁).sub (hg_in t₁)).norm
            (integrable_inv_one_add_sq.1.const_mul _) (hpt2 t₁)
      _ = (K * (1 / (1 + t₁ ^ 2))) * Real.pi := by
          rw [integral_const_mul, integrable_inv_one_add_sq.2]
      _ = (K * Real.pi) * (1 / (1 + t₁ ^ 2)) := by ring
  calc ‖∫ t₁ : ℝ, ((∫ t₂ : ℝ, f t₁ t₂) - (∫ t₂ : ℝ, g t₁ t₂))‖
      ≤ ∫ t₁ : ℝ, ‖(∫ t₂ : ℝ, f t₁ t₂) - (∫ t₂ : ℝ, g t₁ t₂)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t₁ : ℝ, (K * Real.pi) * (1 / (1 + t₁ ^ 2)) :=
        integral_mono (hf_out.sub hg_out).norm
          (integrable_inv_one_add_sq.1.const_mul _) hin_le
    _ = (K * Real.pi) * Real.pi := by
        rw [integral_const_mul, integrable_inv_one_add_sq.2]
    _ = Real.pi ^ 2 * K := by ring

/-- Point `1 + ξ * I` on the vertical Bromwich line `Re = 1`. -/
noncomputable def vertLine (ξ : ℝ) : ℂ := (1 : ℂ) + (ξ : ℂ) * I

@[simp] lemma vertLine_zero : vertLine 0 = 1 := by simp [vertLine]

@[simp] lemma vertLine_re (ξ : ℝ) : (vertLine ξ).re = 1 := by simp [vertLine]

@[fun_prop]
lemma continuous_vertLine : Continuous vertLine := by
  unfold vertLine; fun_prop

lemma continuous_laplaceWeight_vertical (P : SmoothTruncProbe) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun ξ : ℝ => P.laplaceWeight ((σ : ℂ) + (ξ : ℂ) * I)) := by
  unfold SmoothTruncProbe.laplaceWeight
  refine Continuous.mul (by fun_prop) ?_
  refine continuous_finsetSum _ (fun j _ => Continuous.div continuous_const (by fun_prop) ?_)
  intro ξ
  exact pow_ne_zero (j + 1) (norm_vertical_ne_zero hσ ξ)

lemma integrable_norm_laplaceWeight (P : SmoothTruncProbe) {σ : ℝ} (hσ1 : 1 ≤ σ) :
    Integrable (fun ξ : ℝ => ‖P.laplaceWeight ((σ : ℂ) + (ξ : ℂ) * I)‖) := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  refine (P.integrable_norm_bandLaplace hσ1).mono'
    (continuous_laplaceWeight_vertical P hσ_pos).norm.aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  unfold SmoothTruncProbe.bandLaplace
  rw [norm_mul]
  have hs1 : 1 ≤ ‖(σ : ℂ) + (ξ : ℂ) * I‖ :=
    le_trans hσ1 (norm_vertical_ge_sigma hσ_pos.le ξ)
  nlinarith [norm_nonneg (P.laplaceWeight ((σ : ℂ) + (ξ : ℂ) * I))]

/-- 1-site frequency-space Bromwich operator dual to `SiteInsertion` along `Re(u) = Re(v) = 1`. -/
noncomputable def siteFreqApply : SiteInsertion → (ℂ → ℂ → ℂ) → ℂ
  | .none, F => F 1 1
  | .one P, F =>
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ξ : ℝ, P.laplaceWeight (vertLine ξ) * F (vertLine ξ) 1
  | .two P1 P2, F =>
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ,
          (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
            F (vertLine ξ₁) (vertLine ξ₂)

/-- Nonnegative `L¹` Bromwich weight of a single `SiteInsertion`. -/
noncomputable def siteFreqL1Weight : SiteInsertion → ℝ
  | .none => 1
  | .one P =>
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ, ‖P.laplaceWeight (vertLine ξ)‖
  | .two P1 P2 =>
      ((1 / (2 * Real.pi)) * ∫ ξ₁ : ℝ, ‖P1.laplaceWeight (vertLine ξ₁)‖) *
      ((1 / (2 * Real.pi)) * ∫ ξ₂ : ℝ, ‖P2.laplaceWeight (vertLine ξ₂)‖)

lemma siteFreqL1Weight_nonneg (ins : SiteInsertion) : 0 ≤ siteFreqL1Weight ins := by
  cases ins with
  | none => norm_num [siteFreqL1Weight]
  | one P =>
    dsimp [siteFreqL1Weight]
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _))
  | two P1 P2 =>
    dsimp [siteFreqL1Weight]
    exact mul_nonneg
      (mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _)))
      (mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _)))

/-- Iterated `n`-site frequency-space Bromwich operator for `cfg : Fin n → SiteInsertion`. -/
noncomputable def multiSiteFreqApply :
    (n : ℕ) → (Fin n → SiteInsertion) → ((Fin n → ℂ) → (Fin n → ℂ) → ℂ) → ℂ
  | 0, _, Φ => Φ Fin.elim0 Fin.elim0
  | n + 1, cfg, Φ =>
      siteFreqApply (cfg 0) (fun u₀ v₀ =>
        multiSiteFreqApply n (Fin.tail cfg) (fun u' v' =>
          Φ (Fin.cons (α := fun _ => ℂ) u₀ u') (Fin.cons (α := fun _ => ℂ) v₀ v')))

lemma siteFreqApply_mul_const (ins : SiteInsertion) (F : ℂ → ℂ → ℂ) (c : ℂ) :
    siteFreqApply ins (fun u v => F u v * c) = siteFreqApply ins F * c := by
  cases ins with
  | none => rfl
  | one P =>
    dsimp [siteFreqApply]
    have hrw : (fun ξ : ℝ => P.laplaceWeight (vertLine ξ) * (F (vertLine ξ) 1 * c)) =
      (fun ξ : ℝ => (P.laplaceWeight (vertLine ξ) * F (vertLine ξ) 1) * c) := by
      ext ξ; ring
    rw [hrw, integral_mul_const]
    ring
  | two P1 P2 =>
    dsimp [siteFreqApply]
    have hrw : (fun ξ₁ : ℝ => ∫ ξ₂ : ℝ,
        (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
        (F (vertLine ξ₁) (vertLine ξ₂) * c)) =
      (fun ξ₁ : ℝ => (∫ ξ₂ : ℝ,
        (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
        F (vertLine ξ₁) (vertLine ξ₂)) * c) := by
      ext ξ₁
      have hrw2 : (fun ξ₂ : ℝ =>
          (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
          (F (vertLine ξ₁) (vertLine ξ₂) * c)) =
        (fun ξ₂ : ℝ =>
          ((P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
          F (vertLine ξ₁) (vertLine ξ₂)) * c) := by
        ext ξ₂; ring
      rw [hrw2, integral_mul_const]
    rw [hrw, integral_mul_const]
    ring

lemma siteFreqApply_const_mul (ins : SiteInsertion) (c : ℂ) (F : ℂ → ℂ → ℂ) :
    siteFreqApply ins (fun u v => c * F u v) = c * siteFreqApply ins F := by
  have hrw : (fun u v : ℂ => c * F u v) = (fun u v : ℂ => F u v * c) := by
    ext u v; ring
  rw [hrw, siteFreqApply_mul_const, mul_comm]

lemma multiSiteFreqApply_const_mul :
    ∀ (n : ℕ) (cfg : Fin n → SiteInsertion) (c : ℂ) (Φ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ),
      multiSiteFreqApply n cfg (fun u v => c * Φ u v) = c * multiSiteFreqApply n cfg Φ
  | 0, _, _, _ => rfl
  | n + 1, cfg, c, Φ => by
      dsimp [multiSiteFreqApply]
      simp_rw [multiSiteFreqApply_const_mul n (Fin.tail cfg) c _]
      exact siteFreqApply_const_mul (cfg 0) c _

theorem multiSiteFreqApply_prod :
    ∀ (n : ℕ) (cfg : Fin n → SiteInsertion) (g : Fin n → ℂ → ℂ → ℂ),
      multiSiteFreqApply n cfg (fun u v => ∏ i : Fin n, g i (u i) (v i)) =
        ∏ i : Fin n, siteFreqApply (cfg i) (g i)
  | 0, _, _ => by simp [multiSiteFreqApply]
  | n + 1, cfg, g => by
      dsimp [multiSiteFreqApply]
      have hpull :
          (fun u₀ v₀ : ℂ =>
            multiSiteFreqApply n (Fin.tail cfg) (fun u' v' : Fin n → ℂ =>
              ∏ i : Fin (n + 1), g i (Fin.cons (α := fun _ => ℂ) u₀ u' i) (Fin.cons (α := fun _ => ℂ) v₀ v' i))) =
          (fun u₀ v₀ : ℂ =>
            g 0 u₀ v₀ *
              multiSiteFreqApply n (Fin.tail cfg) (fun u' v' : Fin n → ℂ =>
                ∏ j : Fin n, g j.succ (u' j) (v' j))) := by
        ext u₀ v₀
        have hsplit : (fun u' v' : Fin n → ℂ =>
            ∏ i : Fin (n + 1), g i (Fin.cons (α := fun _ => ℂ) u₀ u' i) (Fin.cons (α := fun _ => ℂ) v₀ v' i)) =
          (fun u' v' : Fin n → ℂ =>
            g 0 u₀ v₀ * ∏ j : Fin n, g j.succ (u' j) (v' j)) := by
          ext u' v'
          rw [Fin.prod_univ_succ]
          simp
        rw [hsplit, multiSiteFreqApply_const_mul]
      rw [hpull, siteFreqApply_mul_const,
        multiSiteFreqApply_prod n (Fin.tail cfg) (fun j => g j.succ),
        Fin.prod_univ_succ]
      rfl

lemma continuous_and_norm_probe1D_param
    {α : Type} [TopologicalSpace α] [FirstCountableTopology α]
    (P : SmoothTruncProbe) {M : ℝ} (_hM : 0 ≤ M)
    {G : α → ℝ → ℂ}
    (hG_cont : Continuous (fun p : α × ℝ => G p.1 p.2))
    (hG_bd : ∀ (a : α) (ξ : ℝ), ‖G a ξ‖ ≤ M) :
    Continuous (fun a : α =>
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ ξ : ℝ, P.laplaceWeight (vertLine ξ) * G a ξ) ∧
      (∀ a : α, Integrable (fun ξ : ℝ => P.laplaceWeight (vertLine ξ) * G a ξ)) ∧
      (∀ a : α,
        ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ ξ : ℝ, P.laplaceWeight (vertLine ξ) * G a ξ‖ ≤
          M * ((1 / (2 * Real.pi)) * ∫ ξ : ℝ, ‖P.laplaceWeight (vertLine ξ)‖)) := by
  have hw_int : Integrable (fun ξ : ℝ => M * ‖P.laplaceWeight (vertLine ξ)‖) :=
    (integrable_norm_laplaceWeight P le_rfl).const_mul M
  have hker_bd : ∀ (a : α) (ξ : ℝ),
      ‖P.laplaceWeight (vertLine ξ) * G a ξ‖ ≤ M * ‖P.laplaceWeight (vertLine ξ)‖ := by
    intro a ξ
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hG_bd a ξ) (norm_nonneg _)
  have ha_cont : ∀ a : α, Continuous (fun ξ : ℝ => P.laplaceWeight (vertLine ξ) * G a ξ) :=
    fun a => (continuous_laplaceWeight_vertical P zero_lt_one).mul
      (hG_cont.comp (continuous_const.prodMk continuous_id))
  have hξ_cont : ∀ ξ : ℝ, Continuous (fun a : α => P.laplaceWeight (vertLine ξ) * G a ξ) :=
    fun ξ => continuous_const.mul (hG_cont.comp (continuous_id.prodMk continuous_const))
  have ha_int : ∀ a : α, Integrable (fun ξ : ℝ => P.laplaceWeight (vertLine ξ) * G a ξ) :=
    fun a => hw_int.mono' (ha_cont a).aestronglyMeasurable (Eventually.of_forall (hker_bd a))
  have hint_cont : Continuous (fun a : α =>
      ∫ ξ : ℝ, P.laplaceWeight (vertLine ξ) * G a ξ) :=
    MeasureTheory.continuous_of_dominated
      (fun a => (ha_cont a).aestronglyMeasurable)
      (fun a => Eventually.of_forall (hker_bd a)) hw_int
      (Eventually.of_forall hξ_cont)
  refine ⟨continuous_const.mul hint_cont, ha_int, fun a => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle := (norm_integral_le_integral_norm _).trans
    (integral_mono (ha_int a).norm hw_int (hker_bd a))
  rw [integral_const_mul] at hle
  have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
  linarith [show (1 / (2 * Real.pi)) * (M * ∫ ξ : ℝ, ‖P.laplaceWeight (vertLine ξ)‖) =
    M * ((1 / (2 * Real.pi)) * ∫ ξ : ℝ, ‖P.laplaceWeight (vertLine ξ)‖) by ring]

lemma continuous_and_norm_siteFreqApply_line
    {α : Type} [TopologicalSpace α] [FirstCountableTopology α]
    (ins : SiteInsertion) {M : ℝ} (hM : 0 ≤ M)
    {F : α → ℂ → ℂ → ℂ}
    (hF_cont : Continuous (fun q : α × ℝ × ℝ =>
      F q.1 (vertLine q.2.1) (vertLine q.2.2)))
    (hF_bd : ∀ (a : α) (ξ₁ ξ₂ : ℝ), ‖F a (vertLine ξ₁) (vertLine ξ₂)‖ ≤ M) :
    Continuous (fun a : α => siteFreqApply ins (F a)) ∧
      (∀ a : α, ‖siteFreqApply ins (F a)‖ ≤ M * siteFreqL1Weight ins) := by
  cases ins with
  | none =>
    have heq : ∀ a : α, siteFreqApply .none (F a) = F a (vertLine 0) (vertLine 0) :=
      fun a => by simp [siteFreqApply]
    simp_rw [heq]
    refine ⟨hF_cont.comp (continuous_id.prodMk
      ((continuous_const : Continuous fun _ : α => (0 : ℝ)).prodMk
        (continuous_const : Continuous fun _ : α => (0 : ℝ)))),
      fun a => ?_⟩
    simpa [siteFreqL1Weight] using hF_bd a 0 0
  | one P =>
    have heq : ∀ a : α, siteFreqApply (.one P) (F a) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ ξ : ℝ, P.laplaceWeight (vertLine ξ) * F a (vertLine ξ) (vertLine 0) :=
      fun a => by simp [siteFreqApply]
    simp_rw [heq]
    have hG_cont : Continuous (fun p : α × ℝ => F p.1 (vertLine p.2) (vertLine 0)) :=
      hF_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk
        (continuous_const : Continuous fun _ : α × ℝ => (0 : ℝ))))
    rcases continuous_and_norm_probe1D_param P hM hG_cont (fun a ξ => hF_bd a ξ 0) with
      ⟨hc, _, hb⟩
    exact ⟨hc, fun a => by simpa [siteFreqL1Weight] using hb a⟩
  | two P1 P2 =>
    have hG2_cont : Continuous (fun p : (α × ℝ) × ℝ =>
        F p.1.1 (vertLine p.1.2) (vertLine p.2)) :=
      hF_cont.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    rcases continuous_and_norm_probe1D_param (α := α × ℝ) P2 hM hG2_cont
      (fun aξ₁ ξ₂ => hF_bd aξ₁.1 aξ₁.2 ξ₂) with ⟨hc2, _, hb2⟩
    let W₂ : ℝ := (1 / (2 * Real.pi)) * ∫ ξ₂ : ℝ, ‖P2.laplaceWeight (vertLine ξ₂)‖
    have hW₂_nn : 0 ≤ W₂ :=
      mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _))
    rcases continuous_and_norm_probe1D_param (α := α) P1 (mul_nonneg hM hW₂_nn) hc2
      (fun a ξ₁ => hb2 (a, ξ₁)) with ⟨hc1, _, hb1⟩
    have heq : (fun a : α => siteFreqApply (.two P1 P2) (F a)) =
        (fun a : α => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ ξ₁ : ℝ, P1.laplaceWeight (vertLine ξ₁) *
            (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ ξ₂ : ℝ, P2.laplaceWeight (vertLine ξ₂) *
                F a (vertLine ξ₁) (vertLine ξ₂))) := by
      ext a
      dsimp [siteFreqApply]
      have hpull : (fun ξ₁ : ℝ =>
          P1.laplaceWeight (vertLine ξ₁) *
            (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ ξ₂ : ℝ, P2.laplaceWeight (vertLine ξ₂) *
                F a (vertLine ξ₁) (vertLine ξ₂))) =
        (fun ξ₁ : ℝ =>
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ ξ₂ : ℝ, (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
              F a (vertLine ξ₁) (vertLine ξ₂)) := by
        ext ξ₁
        have hin : (fun ξ₂ : ℝ => (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
            F a (vertLine ξ₁) (vertLine ξ₂)) =
          (fun ξ₂ : ℝ => P1.laplaceWeight (vertLine ξ₁) *
            (P2.laplaceWeight (vertLine ξ₂) * F a (vertLine ξ₁) (vertLine ξ₂))) := by
          ext ξ₂; ring
        rw [hin, integral_const_mul]
        ring
      rw [hpull, integral_const_mul]
      ring
    have heq' : ∀ a : α, siteFreqApply (.two P1 P2) (F a) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ ξ₁ : ℝ, P1.laplaceWeight (vertLine ξ₁) *
            (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ ξ₂ : ℝ, P2.laplaceWeight (vertLine ξ₂) *
                F a (vertLine ξ₁) (vertLine ξ₂)) := congr_fun heq
    simp_rw [heq']
    refine ⟨hc1, fun a => ?_⟩
    refine (hb1 a).trans_eq ?_
    dsimp [siteFreqL1Weight, W₂]
    ring

lemma continuous_and_norm_multiSiteFreqApply_param (n : ℕ) :
    ∀ {α : Type} [TopologicalSpace α] [FirstCountableTopology α]
      (cfg : Fin n → SiteInsertion) {M : ℝ} (_hM : 0 ≤ M)
      {Ψ : α → (Fin n → ℂ) → (Fin n → ℂ) → ℂ},
      Continuous (fun q : α × (Fin n → ℂ) × (Fin n → ℂ) => Ψ q.1 q.2.1 q.2.2) →
      (∀ a u v, (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) → ‖Ψ a u v‖ ≤ M) →
      Continuous (fun a : α => multiSiteFreqApply n cfg (Ψ a)) ∧
        (∀ a : α, ‖multiSiteFreqApply n cfg (Ψ a)‖ ≤
          M * ∏ i : Fin n, siteFreqL1Weight (cfg i)) := by
  induction n with
  | zero =>
    intro α _ _ cfg M _ Ψ hΨ_cont hΨ_bd
    dsimp [multiSiteFreqApply]
    refine ⟨hΨ_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)),
      fun a => ?_⟩
    simpa using hΨ_bd a Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  | succ n ih =>
    intro α _ _ cfg M hM Ψ hΨ_cont hΨ_bd
    let Ψ' : (α × ℝ × ℝ) → (Fin n → ℂ) → (Fin n → ℂ) → ℂ :=
      fun q u' v' => Ψ q.1 (Fin.cons (α := fun _ => ℂ) (vertLine q.2.1) u') (Fin.cons (α := fun _ => ℂ) (vertLine q.2.2) v')
    have hcons_cont1 : Continuous (fun r : ((α × ℝ × ℝ) × (Fin n → ℂ) × (Fin n → ℂ)) =>
        Fin.cons (α := fun _ => ℂ) (vertLine r.1.2.1) r.2.1) := by
      refine continuous_pi (fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        exact continuous_vertLine.comp
          (continuous_fst.comp (continuous_snd.comp continuous_fst))
      · simp only [Fin.cons_succ]
        exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    have hcons_cont2 : Continuous (fun r : ((α × ℝ × ℝ) × (Fin n → ℂ) × (Fin n → ℂ)) =>
        Fin.cons (α := fun _ => ℂ) (vertLine r.1.2.2) r.2.2) := by
      refine continuous_pi (fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        exact continuous_vertLine.comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst))
      · simp only [Fin.cons_succ]
        exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
    have hΨ'_cont : Continuous (fun r : (α × ℝ × ℝ) × (Fin n → ℂ) × (Fin n → ℂ) =>
        Ψ' r.1 r.2.1 r.2.2) :=
      hΨ_cont.comp ((continuous_fst.comp continuous_fst).prodMk
        (hcons_cont1.prodMk hcons_cont2))
    have hΨ'_bd : ∀ (q : α × ℝ × ℝ) (u' v' : Fin n → ℂ),
        (∀ j : Fin n, (u' j).re = 1 ∧ (v' j).re = 1) → ‖Ψ' q u' v'‖ ≤ M := by
      intro q u' v' huv'
      refine hΨ_bd q.1 _ _ (fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using huv' j
    rcases ih (α := α × ℝ × ℝ) (Fin.tail cfg) hM hΨ'_cont hΨ'_bd with ⟨hc_tail, hb_tail⟩
    let M_tail : ℝ := M * ∏ j : Fin n, siteFreqL1Weight (Fin.tail cfg j)
    have hM_tail_nn : 0 ≤ M_tail :=
      mul_nonneg hM (Finset.prod_nonneg (fun j _ => siteFreqL1Weight_nonneg _))
    let F₀ : α → ℂ → ℂ → ℂ := fun a u₀ v₀ =>
      multiSiteFreqApply n (Fin.tail cfg) (fun u' v' =>
        Ψ a (Fin.cons (α := fun _ => ℂ) u₀ u') (Fin.cons (α := fun _ => ℂ) v₀ v'))
    have hF₀_cont : Continuous (fun q : α × ℝ × ℝ =>
        F₀ q.1 (vertLine q.2.1) (vertLine q.2.2)) := hc_tail
    have hF₀_bd : ∀ (a : α) (ξ₁ ξ₂ : ℝ), ‖F₀ a (vertLine ξ₁) (vertLine ξ₂)‖ ≤ M_tail :=
      fun a ξ₁ ξ₂ => hb_tail (a, ξ₁, ξ₂)
    rcases continuous_and_norm_siteFreqApply_line (cfg 0) hM_tail_nn hF₀_cont hF₀_bd with
      ⟨hc0, hb0⟩
    refine ⟨hc0, fun a => ?_⟩
    refine (hb0 a).trans_eq ?_
    dsimp [M_tail, Fin.tail]
    rw [Fin.prod_univ_succ]
    ring

theorem norm_multiSiteFreqApply_le {n : ℕ} (cfg : Fin n → SiteInsertion)
    {M : ℝ} (hM : 0 ≤ M) {Φ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ}
    (hΦ_cont : Continuous (fun q : (Fin n → ℂ) × (Fin n → ℂ) => Φ q.1 q.2))
    (hΦ_bd : ∀ u v : Fin n → ℂ,
      (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) → ‖Φ u v‖ ≤ M) :
    ‖multiSiteFreqApply n cfg Φ‖ ≤
      M * ∏ i : Fin n, siteFreqL1Weight (cfg i) := by
  have h := continuous_and_norm_multiSiteFreqApply_param n (α := Unit) cfg hM
    (Ψ := fun _ u v => Φ u v)
    (hΦ_cont.comp continuous_snd)
    (fun _ u v huv => hΦ_bd u v huv)
  exact h.2 ()

/-- Continuity and uniform norm bound for `(Fin n → ℂ)² → ℂ` on `{Re = 1}^n × {Re = 1}^n`. -/
def IsFreqBounded (n : ℕ) (Φ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ) : Prop :=
  Continuous (fun q : (Fin n → ℂ) × (Fin n → ℂ) => Φ q.1 q.2) ∧
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ u v : Fin n → ℂ, (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) → ‖Φ u v‖ ≤ M

lemma IsFreqBounded.zero (n : ℕ) : IsFreqBounded n (fun _ _ => 0) :=
  ⟨continuous_const, 0, le_rfl, fun _ _ _ => by simp⟩

lemma IsFreqBounded.const_mul {n : ℕ} (c : ℂ) {Φ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ}
    (hΦ : IsFreqBounded n Φ) :
    IsFreqBounded n (fun u v => c * Φ u v) := by
  rcases hΦ with ⟨hc, M, hM, hbd⟩
  refine ⟨continuous_const.mul hc, ‖c‖ * M, mul_nonneg (norm_nonneg c) hM, fun u v huv => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbd u v huv) (norm_nonneg c)

lemma IsFreqBounded.add {n : ℕ} {Φ Ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ}
    (hΦ : IsFreqBounded n Φ) (hΨ : IsFreqBounded n Ψ) :
    IsFreqBounded n (fun u v => Φ u v + Ψ u v) := by
  rcases hΦ with ⟨hc1, M1, hM1, hbd1⟩
  rcases hΨ with ⟨hc2, M2, hM2, hbd2⟩
  refine ⟨hc1.add hc2, M1 + M2, add_nonneg hM1 hM2, fun u v huv => ?_⟩
  exact (norm_add_le _ _).trans (add_le_add (hbd1 u v huv) (hbd2 u v huv))

lemma IsFreqBounded.sub {n : ℕ} {Φ Ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ}
    (hΦ : IsFreqBounded n Φ) (hΨ : IsFreqBounded n Ψ) :
    IsFreqBounded n (fun u v => Φ u v - Ψ u v) := by
  rcases hΦ with ⟨hc1, M1, hM1, hbd1⟩
  rcases hΨ with ⟨hc2, M2, hM2, hbd2⟩
  refine ⟨hc1.sub hc2, M1 + M2, add_nonneg hM1 hM2, fun u v huv => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hbd1 u v huv) (hbd2 u v huv))

lemma multiSiteFreqApply_zero_fn :
    ∀ (n : ℕ) (cfg : Fin n → SiteInsertion),
      multiSiteFreqApply n cfg (fun _ _ => 0) = 0
  | 0, _ => rfl
  | n + 1, cfg => by
      dsimp [multiSiteFreqApply]
      simp_rw [multiSiteFreqApply_zero_fn n (Fin.tail cfg)]
      cases cfg 0 <;> simp [siteFreqApply]

lemma siteFreqApply_add_line
    (ins : SiteInsertion) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {F₁ F₂ : ℂ → ℂ → ℂ}
    (hF₁_cont : Continuous (fun p : ℝ × ℝ => F₁ (vertLine p.1) (vertLine p.2)))
    (hF₂_cont : Continuous (fun p : ℝ × ℝ => F₂ (vertLine p.1) (vertLine p.2)))
    (hF₁_bd : ∀ ξ₁ ξ₂ : ℝ, ‖F₁ (vertLine ξ₁) (vertLine ξ₂)‖ ≤ M₁)
    (hF₂_bd : ∀ ξ₁ ξ₂ : ℝ, ‖F₂ (vertLine ξ₁) (vertLine ξ₂)‖ ≤ M₂) :
    siteFreqApply ins (fun u v => F₁ u v + F₂ u v) =
      siteFreqApply ins F₁ + siteFreqApply ins F₂ := by
  cases ins with
  | none => rfl
  | one P =>
    dsimp [siteFreqApply]
    have h1_cont : Continuous (fun p : Unit × ℝ => F₁ (vertLine p.2) 1) := by
      have hc0 : Continuous (fun p : Unit × ℝ => F₁ (vertLine p.2) (vertLine 0)) :=
        hF₁_cont.comp (continuous_snd.prodMk
          (continuous_const : Continuous fun _ : Unit × ℝ => (0 : ℝ)))
      simpa using hc0
    have h2_cont : Continuous (fun p : Unit × ℝ => F₂ (vertLine p.2) 1) := by
      have hc0 : Continuous (fun p : Unit × ℝ => F₂ (vertLine p.2) (vertLine 0)) :=
        hF₂_cont.comp (continuous_snd.prodMk
          (continuous_const : Continuous fun _ : Unit × ℝ => (0 : ℝ)))
      simpa using hc0
    have h1_int := (continuous_and_norm_probe1D_param (α := Unit) P hM₁ h1_cont
      (fun _ ξ => by simpa using hF₁_bd ξ 0)).2.1 ()
    have h2_int := (continuous_and_norm_probe1D_param (α := Unit) P hM₂ h2_cont
      (fun _ ξ => by simpa using hF₂_bd ξ 0)).2.1 ()
    have hrw : (fun ξ : ℝ => P.laplaceWeight (vertLine ξ) *
        (F₁ (vertLine ξ) 1 + F₂ (vertLine ξ) 1)) =
      (fun ξ : ℝ => P.laplaceWeight (vertLine ξ) * F₁ (vertLine ξ) 1 +
        P.laplaceWeight (vertLine ξ) * F₂ (vertLine ξ) 1) := by
      ext ξ; ring
    rw [hrw, integral_add h1_int h2_int, mul_add]
  | two P1 P2 =>
    dsimp [siteFreqApply]
    have hG1_cont : Continuous (fun p : ℝ × ℝ => F₁ (vertLine p.1) (vertLine p.2)) := hF₁_cont
    have hG2_cont : Continuous (fun p : ℝ × ℝ => F₂ (vertLine p.1) (vertLine p.2)) := hF₂_cont
    rcases continuous_and_norm_probe1D_param (α := ℝ) P2 hM₁ hG1_cont hF₁_bd with
      ⟨hc1_in, hint1_in, hbd1_in⟩
    rcases continuous_and_norm_probe1D_param (α := ℝ) P2 hM₂ hG2_cont hF₂_bd with
      ⟨hc2_in, hint2_in, hbd2_in⟩
    have hin_split : ∀ ξ₁ : ℝ,
        (∫ ξ₂ : ℝ, (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
          (F₁ (vertLine ξ₁) (vertLine ξ₂) + F₂ (vertLine ξ₁) (vertLine ξ₂))) =
        (∫ ξ₂ : ℝ, (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
          F₁ (vertLine ξ₁) (vertLine ξ₂)) +
        (∫ ξ₂ : ℝ, (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
          F₂ (vertLine ξ₁) (vertLine ξ₂)) := by
      intro ξ₁
      have hi1 : Integrable (fun ξ₂ : ℝ =>
          (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
            F₁ (vertLine ξ₁) (vertLine ξ₂)) := by
        have := (hint1_in ξ₁).const_mul (P1.laplaceWeight (vertLine ξ₁))
        refine this.congr (Eventually.of_forall fun ξ₂ => ?_)
        dsimp; ring
      have hi2 : Integrable (fun ξ₂ : ℝ =>
          (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
            F₂ (vertLine ξ₁) (vertLine ξ₂)) := by
        have := (hint2_in ξ₁).const_mul (P1.laplaceWeight (vertLine ξ₁))
        refine this.congr (Eventually.of_forall fun ξ₂ => ?_)
        dsimp; ring
      have hrw : (fun ξ₂ : ℝ =>
          (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
            (F₁ (vertLine ξ₁) (vertLine ξ₂) + F₂ (vertLine ξ₁) (vertLine ξ₂))) =
        (fun ξ₂ : ℝ =>
          (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
            F₁ (vertLine ξ₁) (vertLine ξ₂) +
          (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
            F₂ (vertLine ξ₁) (vertLine ξ₂)) := by
        ext ξ₂; ring
      rw [hrw, integral_add hi1 hi2]
    simp_rw [hin_split]
    let c2pi : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
    have hc2pi_ne : c2pi ≠ 0 := by
      dsimp [c2pi]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    let W₂ : ℝ := (1 / (2 * Real.pi)) * ∫ ξ₂ : ℝ, ‖P2.laplaceWeight (vertLine ξ₂)‖
    have hW₂_nn : 0 ≤ W₂ :=
      mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _))
    have hout1_int : Integrable (fun ξ₁ : ℝ =>
        ∫ ξ₂ : ℝ, (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
          F₁ (vertLine ξ₁) (vertLine ξ₂)) := by
      have h1 := (continuous_and_norm_probe1D_param (α := Unit) P1 (mul_nonneg hM₁ hW₂_nn)
        (hc1_in.comp continuous_snd) (fun _ ξ₁ => hbd1_in ξ₁)).2.1 ()
      have h2 := h1.const_mul (1 / c2pi)
      refine h2.congr (Eventually.of_forall fun ξ₁ => ?_)
      dsimp only
      have hpull : (∫ ξ₂ : ℝ, (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
          F₁ (vertLine ξ₁) (vertLine ξ₂)) =
        P1.laplaceWeight (vertLine ξ₁) *
          (∫ ξ₂ : ℝ, P2.laplaceWeight (vertLine ξ₂) * F₁ (vertLine ξ₁) (vertLine ξ₂)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ξ₂ => by ring)
      rw [hpull]
      dsimp [c2pi]
      field_simp [hc2pi_ne]
    have hout2_int : Integrable (fun ξ₁ : ℝ =>
        ∫ ξ₂ : ℝ, (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
          F₂ (vertLine ξ₁) (vertLine ξ₂)) := by
      have h1 := (continuous_and_norm_probe1D_param (α := Unit) P1 (mul_nonneg hM₂ hW₂_nn)
        (hc2_in.comp continuous_snd) (fun _ ξ₁ => hbd2_in ξ₁)).2.1 ()
      have h2 := h1.const_mul (1 / c2pi)
      refine h2.congr (Eventually.of_forall fun ξ₁ => ?_)
      dsimp only
      have hpull : (∫ ξ₂ : ℝ, (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
          F₂ (vertLine ξ₁) (vertLine ξ₂)) =
        P1.laplaceWeight (vertLine ξ₁) *
          (∫ ξ₂ : ℝ, P2.laplaceWeight (vertLine ξ₂) * F₂ (vertLine ξ₁) (vertLine ξ₂)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ξ₂ => by ring)
      rw [hpull]
      dsimp [c2pi]
      field_simp [hc2pi_ne]
    rw [integral_add hout1_int hout2_int, mul_add]

lemma multiSiteFreqApply_add_param (n : ℕ) :
    ∀ {α : Type} [TopologicalSpace α] [FirstCountableTopology α]
      (cfg : Fin n → SiteInsertion) {M₁ M₂ : ℝ} (_hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
      {Ψ₁ Ψ₂ : α → (Fin n → ℂ) → (Fin n → ℂ) → ℂ},
      Continuous (fun q : α × (Fin n → ℂ) × (Fin n → ℂ) => Ψ₁ q.1 q.2.1 q.2.2) →
      Continuous (fun q : α × (Fin n → ℂ) × (Fin n → ℂ) => Ψ₂ q.1 q.2.1 q.2.2) →
      (∀ a u v, (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) → ‖Ψ₁ a u v‖ ≤ M₁) →
      (∀ a u v, (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) → ‖Ψ₂ a u v‖ ≤ M₂) →
      ∀ a : α,
        multiSiteFreqApply n cfg (fun u v => Ψ₁ a u v + Ψ₂ a u v) =
          multiSiteFreqApply n cfg (Ψ₁ a) + multiSiteFreqApply n cfg (Ψ₂ a) := by
  induction n with
  | zero =>
    intro α _ _ cfg _ _ _ _ _ _ _ _ _ _ a
    rfl
  | succ n ih =>
    intro α _ _ cfg M₁ M₂ hM₁ hM₂ Ψ₁ Ψ₂ h1_cont h2_cont h1_bd h2_bd a
    let Ψ₁' : (α × ℝ × ℝ) → (Fin n → ℂ) → (Fin n → ℂ) → ℂ :=
      fun q u' v' => Ψ₁ q.1 (Fin.cons (α := fun _ => ℂ) (vertLine q.2.1) u') (Fin.cons (α := fun _ => ℂ) (vertLine q.2.2) v')
    let Ψ₂' : (α × ℝ × ℝ) → (Fin n → ℂ) → (Fin n → ℂ) → ℂ :=
      fun q u' v' => Ψ₂ q.1 (Fin.cons (α := fun _ => ℂ) (vertLine q.2.1) u') (Fin.cons (α := fun _ => ℂ) (vertLine q.2.2) v')
    have hcons1 : Continuous (fun r : ((α × ℝ × ℝ) × (Fin n → ℂ) × (Fin n → ℂ)) =>
        Fin.cons (α := fun _ => ℂ) (vertLine r.1.2.1) r.2.1) := by
      refine continuous_pi (fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        exact continuous_vertLine.comp
          (continuous_fst.comp (continuous_snd.comp continuous_fst))
      · simp only [Fin.cons_succ]
        exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    have hcons2 : Continuous (fun r : ((α × ℝ × ℝ) × (Fin n → ℂ) × (Fin n → ℂ)) =>
        Fin.cons (α := fun _ => ℂ) (vertLine r.1.2.2) r.2.2) := by
      refine continuous_pi (fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        exact continuous_vertLine.comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst))
      · simp only [Fin.cons_succ]
        exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
    have h1'_cont : Continuous (fun r : (α × ℝ × ℝ) × (Fin n → ℂ) × (Fin n → ℂ) =>
        Ψ₁' r.1 r.2.1 r.2.2) :=
      h1_cont.comp ((continuous_fst.comp continuous_fst).prodMk (hcons1.prodMk hcons2))
    have h2'_cont : Continuous (fun r : (α × ℝ × ℝ) × (Fin n → ℂ) × (Fin n → ℂ) =>
        Ψ₂' r.1 r.2.1 r.2.2) :=
      h2_cont.comp ((continuous_fst.comp continuous_fst).prodMk (hcons1.prodMk hcons2))
    have h1'_bd : ∀ (q : α × ℝ × ℝ) (u' v' : Fin n → ℂ),
        (∀ j : Fin n, (u' j).re = 1 ∧ (v' j).re = 1) → ‖Ψ₁' q u' v'‖ ≤ M₁ := by
      intro q u' v' huv'
      refine h1_bd q.1 _ _ (fun i => ?_)
      refine Fin.cases (by simp) (fun j => by simpa using huv' j) i
    have h2'_bd : ∀ (q : α × ℝ × ℝ) (u' v' : Fin n → ℂ),
        (∀ j : Fin n, (u' j).re = 1 ∧ (v' j).re = 1) → ‖Ψ₂' q u' v'‖ ≤ M₂ := by
      intro q u' v' huv'
      refine h2_bd q.1 _ _ (fun i => ?_)
      refine Fin.cases (by simp) (fun j => by simpa using huv' j) i
    rcases continuous_and_norm_multiSiteFreqApply_param n (α := α × ℝ × ℝ)
      (Fin.tail cfg) hM₁ h1'_cont h1'_bd with ⟨hc1_t, hb1_t⟩
    rcases continuous_and_norm_multiSiteFreqApply_param n (α := α × ℝ × ℝ)
      (Fin.tail cfg) hM₂ h2'_cont h2'_bd with ⟨hc2_t, hb2_t⟩
    have hih := fun ξ₁ ξ₂ : ℝ => ih (α := α × ℝ × ℝ) (Fin.tail cfg) hM₁ hM₂
      h1'_cont h2'_cont h1'_bd h2'_bd (a, ξ₁, ξ₂)
    dsimp [multiSiteFreqApply]
    let F_sum : ℂ → ℂ → ℂ := fun u₀ v₀ =>
      multiSiteFreqApply n (Fin.tail cfg) (fun u' v' =>
        Ψ₁ a (Fin.cons (α := fun _ => ℂ) u₀ u') (Fin.cons (α := fun _ => ℂ) v₀ v') + Ψ₂ a (Fin.cons (α := fun _ => ℂ) u₀ u') (Fin.cons (α := fun _ => ℂ) v₀ v'))
    let F₁ : ℂ → ℂ → ℂ := fun u₀ v₀ =>
      multiSiteFreqApply n (Fin.tail cfg) (fun u' v' =>
        Ψ₁ a (Fin.cons (α := fun _ => ℂ) u₀ u') (Fin.cons (α := fun _ => ℂ) v₀ v'))
    let F₂ : ℂ → ℂ → ℂ := fun u₀ v₀ =>
      multiSiteFreqApply n (Fin.tail cfg) (fun u' v' =>
        Ψ₂ a (Fin.cons (α := fun _ => ℂ) u₀ u') (Fin.cons (α := fun _ => ℂ) v₀ v'))
    have hline_eq : siteFreqApply (cfg 0) F_sum =
        siteFreqApply (cfg 0) (fun u₀ v₀ => F₁ u₀ v₀ + F₂ u₀ v₀) := by
      cases hcfg0 : cfg 0 with
      | none =>
        dsimp [siteFreqApply]
        simpa [F_sum, F₁, F₂, Ψ₁', Ψ₂', vertLine_zero] using hih 0 0
      | one P =>
        dsimp [siteFreqApply]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        congr 1
        simpa [F_sum, F₁, F₂, Ψ₁', Ψ₂', vertLine_zero] using hih ξ 0
      | two P1 P2 =>
        dsimp [siteFreqApply]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun ξ₁ => ?_)
        refine integral_congr_ae (Eventually.of_forall fun ξ₂ => ?_)
        dsimp only
        congr 1
        exact hih ξ₁ ξ₂
    rw [show siteFreqApply (cfg 0) (fun u₀ v₀ =>
          multiSiteFreqApply n (Fin.tail cfg) (fun u' v' =>
            Ψ₁ a (Fin.cons (α := fun _ => ℂ) u₀ u') (Fin.cons (α := fun _ => ℂ) v₀ v') + Ψ₂ a (Fin.cons (α := fun _ => ℂ) u₀ u') (Fin.cons (α := fun _ => ℂ) v₀ v'))) =
        siteFreqApply (cfg 0) F_sum from rfl, hline_eq]
    have hWt_nn : 0 ≤ ∏ j : Fin n, siteFreqL1Weight (Fin.tail cfg j) :=
      Finset.prod_nonneg (fun _ _ => siteFreqL1Weight_nonneg _)
    exact siteFreqApply_add_line (cfg 0)
      (mul_nonneg hM₁ hWt_nn) (mul_nonneg hM₂ hWt_nn)
      (hc1_t.comp (continuous_const.prodMk continuous_id))
      (hc2_t.comp (continuous_const.prodMk continuous_id))
      (fun ξ₁ ξ₂ => hb1_t (a, ξ₁, ξ₂))
      (fun ξ₁ ξ₂ => hb2_t (a, ξ₁, ξ₂))

theorem multiSiteFreqApply_add {n : ℕ} (cfg : Fin n → SiteInsertion)
    {Φ Ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ}
    (hΦ : IsFreqBounded n Φ) (hΨ : IsFreqBounded n Ψ) :
    multiSiteFreqApply n cfg (fun u v => Φ u v + Ψ u v) =
      multiSiteFreqApply n cfg Φ + multiSiteFreqApply n cfg Ψ := by
  rcases hΦ with ⟨hc1, M1, hM1, hbd1⟩
  rcases hΨ with ⟨hc2, M2, hM2, hbd2⟩
  exact multiSiteFreqApply_add_param n (α := Unit) cfg hM1 hM2
    (hc1.comp continuous_snd) (hc2.comp continuous_snd)
    (fun _ => hbd1) (fun _ => hbd2) ()

theorem multiSiteFreqApply_sub {n : ℕ} (cfg : Fin n → SiteInsertion)
    {Φ Ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ}
    (hΦ : IsFreqBounded n Φ) (hΨ : IsFreqBounded n Ψ) :
    multiSiteFreqApply n cfg (fun u v => Φ u v - Ψ u v) =
      multiSiteFreqApply n cfg Φ - multiSiteFreqApply n cfg Ψ := by
  have hrw : (fun u v : Fin n → ℂ => Φ u v - Ψ u v) =
      (fun u v : Fin n → ℂ => Φ u v + (-1 : ℂ) * Ψ u v) := by
    ext u v; ring
  rw [hrw, multiSiteFreqApply_add cfg hΦ (hΨ.const_mul (-1)),
    multiSiteFreqApply_const_mul]
  ring

lemma IsFreqBounded.finset_sum {ι : Type*} {n : ℕ} (S : Finset ι)
    (Φ : ι → (Fin n → ℂ) → (Fin n → ℂ) → ℂ)
    (hΦ : ∀ a ∈ S, IsFreqBounded n (Φ a)) :
    IsFreqBounded n (fun u v => ∑ a ∈ S, Φ a u v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsFreqBounded.zero n
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hΦ b (Finset.mem_insert_self b s)).add
      (ih (fun a ha => hΦ a (Finset.mem_insert_of_mem ha)))

theorem multiSiteFreqApply_finset_sum {ι : Type*} {n : ℕ} (cfg : Fin n → SiteInsertion)
    (S : Finset ι) (Φ : ι → (Fin n → ℂ) → (Fin n → ℂ) → ℂ)
    (hΦ : ∀ a ∈ S, IsFreqBounded n (Φ a)) :
    multiSiteFreqApply n cfg (fun u v => ∑ a ∈ S, Φ a u v) =
      ∑ a ∈ S, multiSiteFreqApply n cfg (Φ a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [multiSiteFreqApply_zero_fn]
  | @insert b s hb ih =>
    have hs_all : ∀ a ∈ s, IsFreqBounded n (Φ a) :=
      fun a ha => hΦ a (Finset.mem_insert_of_mem ha)
    simp_rw [Finset.sum_insert hb]
    rw [multiSiteFreqApply_add cfg (hΦ b (Finset.mem_insert_self b s))
      (IsFreqBounded.finset_sum s Φ hs_all), ih hs_all]

/-- Physical 1-probe Möbius divisor sum over `a ∈ smoothSqFreeSet W N` dividing `M`. -/
noncomputable def probeDivisorSum (W N : ℕ) (logR : ℝ) (P : SmoothTruncProbe) (M : ℕ) : ℝ :=
  ∑ a ∈ (smoothSqFreeSet W N).filter (fun a => a ∣ M),
    ((ArithmeticFunction.moebius a : ℤ) : ℝ) * P.eval (Real.log (a : ℝ) / logR)

lemma probeDivisorSum_eq_sqFreeCoprimeIcc (W : ℕ) {K N : ℕ} (hKN : K ≤ N)
    {logR : ℝ} (hlogR : 0 < logR) (P : SmoothTruncProbe)
    (hK_cut : Real.exp (P.cutoff * logR) ≤ (K : ℝ)) (M : ℕ) :
    probeDivisorSum W N logR P M =
      ∑ a ∈ (sqFreeCoprimeIcc W K).filter (fun a => a ∣ M),
        ((ArithmeticFunction.moebius a : ℤ) : ℝ) * P.eval (Real.log (a : ℝ) / logR) := by
  unfold probeDivisorSum
  symm
  refine Finset.sum_subset ?_ ?_
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_sq, ha_dvd⟩
    exact Finset.mem_filter.mpr ⟨sqFreeCoprimeIcc_subset_smoothSqFreeSet hKN ha_sq, ha_dvd⟩
  · intro a ha_big ha_not_small
    rcases Finset.mem_filter.mp ha_big with ⟨ha_sm, ha_dvd⟩
    rcases mem_smoothSqFreeSet_props ha_sm with ⟨ha1, ha_sf, ha_cop⟩
    have ha_gt : K < a := by
      by_contra hle
      push Not at hle
      have hmem_sq : a ∈ sqFreeCoprimeIcc W K := by
        unfold sqFreeCoprimeIcc
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, hle⟩, ha_sf, ha_cop⟩
      exact ha_not_small (Finset.mem_filter.mpr ⟨hmem_sq, ha_dvd⟩)
    have hK_lt_a : (K : ℝ) < (a : ℝ) := by exact_mod_cast ha_gt
    have hexp_lt : Real.exp (P.cutoff * logR) < (a : ℝ) := lt_of_le_of_lt hK_cut hK_lt_a
    have hlog_ge : P.cutoff * logR ≤ Real.log (a : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hexp_lt.le
      rwa [Real.log_exp] at this
    have hdiv_ge : P.cutoff ≤ Real.log (a : ℝ) / logR :=
      (le_div_iff₀ hlogR).mpr hlog_ge
    rw [P.eval_eq_zero_of_ge hdiv_ge, mul_zero]

lemma moebius_prod_prime_finset :
    ∀ {T : Finset ℕ}, (∀ p ∈ T, Nat.Prime p) →
      ((ArithmeticFunction.moebius (∏ p ∈ T, p) : ℤ) : ℂ) = ∏ _p ∈ T, (-1 : ℂ) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert p s hp_not_mem ih =>
    intro hTs
    have hp : Nat.Prime p := hTs p (Finset.mem_insert_self p s)
    have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hTs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      rcases (hp.prime.dvd_finsetProd_iff (fun x => x)).mp hdvd with ⟨q, hqs, hpq⟩
      have heq : p = q := ((Nat.dvd_prime (hs_pr q hqs)).mp hpq).resolve_left hp.ne_one
      exact hp_not_mem (heq ▸ hqs)
    rw [Finset.prod_insert hp_not_mem, Finset.prod_insert hp_not_mem]
    have hmult := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [hmult, Int.cast_mul, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg,
      Int.cast_one, ih hs_pr]

lemma filter_dvd_smoothSqFreeSet_eq (W N M : ℕ) :
    (smoothSqFreeSet W N).filter (fun a => a ∣ M) =
      ((primeUniverse W N).filter (fun p => p ∣ M)).powerset.image (fun T => ∏ p ∈ T, p) := by
  classical
  ext a
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset, smoothSqFreeSet]
  constructor
  · rintro ⟨⟨T, hT_sub, rfl⟩, hdvd⟩
    refine ⟨T, fun p hpT => Finset.mem_filter.mpr ⟨hT_sub hpT, ?_⟩, rfl⟩
    exact dvd_trans (Finset.dvd_prod_of_mem (fun x => x) hpT) hdvd
  · rintro ⟨T, hT_sub, rfl⟩
    have hT_univ : T ⊆ primeUniverse W N :=
      fun p hp => (Finset.mem_filter.mp (hT_sub hp)).1
    refine ⟨⟨T, hT_univ, rfl⟩, ?_⟩
    have hdvd_all : ∀ p ∈ T, Nat.Prime p ∧ p ∣ M := fun p hp =>
      ⟨(mem_primeUniverse.mp (hT_univ hp)).2.1, (Finset.mem_filter.mp (hT_sub hp)).2⟩
    clear hT_sub hT_univ
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p s hp_not_mem ih =>
      have hp := hdvd_all p (Finset.mem_insert_self p s)
      have hs_all : ∀ q ∈ s, Nat.Prime q ∧ q ∣ M :=
        fun q hq => hdvd_all q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        rw [hp.1.coprime_iff_not_dvd]
        intro hdvd
        rcases (hp.1.prime.dvd_finsetProd_iff (fun x => x)).mp hdvd with ⟨q, hqs, hpq⟩
        have heq : p = q := ((Nat.dvd_prime (hs_all q hqs).1).mp hpq).resolve_left hp.1.ne_one
        exact hp_not_mem (heq ▸ hqs)
      rw [Finset.prod_insert hp_not_mem]
      exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ih hs_all)

lemma sum_moebius_cpow_dvd_eq_prod (W N M : ℕ) {logR : ℝ} (hlogR : 0 < logR) (w : ℂ) :
    (∑ a ∈ (smoothSqFreeSet W N).filter (fun a => a ∣ M),
      ((ArithmeticFunction.moebius a : ℤ) : ℂ) * ((a : ℂ) ^ (-w / (logR : ℂ)))) =
    ∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M),
      (1 - ((p : ℂ) ^ (-w / (logR : ℂ)))) := by
  classical
  let S_p : Finset ℕ := (primeUniverse W N).filter (fun p => p ∣ M)
  have hSp_pr : ∀ p ∈ S_p, Nat.Prime p :=
    fun p hp => (mem_primeUniverse.mp (Finset.mem_filter.mp hp).1).2.1
  rw [filter_dvd_smoothSqFreeSet_eq,
    Finset.sum_image (prod_inj_on_prime_powerset hSp_pr)]
  have hprod : (∏ p ∈ S_p, (1 + (-((p : ℂ) ^ (-w / (logR : ℂ)))))) =
      ∑ T ∈ S_p.powerset, ∏ p ∈ T, (-((p : ℂ) ^ (-w / (logR : ℂ)))) :=
    Finset.prod_one_add S_p
  have hsub_eq : (∏ p ∈ S_p, (1 - ((p : ℂ) ^ (-w / (logR : ℂ))))) =
      ∏ p ∈ S_p, (1 + (-((p : ℂ) ^ (-w / (logR : ℂ))))) := by
    refine Finset.prod_congr rfl (fun p _ => by ring)
  rw [hsub_eq, hprod]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hT_sub : T ⊆ S_p := Finset.mem_powerset.mp hT
  have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp => hSp_pr p (hT_sub hp)
  have hpos_prod : 1 ≤ ∏ p ∈ T, p := by
    have hT_prW : ∀ p ∈ T, Nat.Prime p ∧ ¬ (p ∣ W) := fun p hp =>
      (mem_primeUniverse.mp (Finset.mem_filter.mp (hT_sub hp)).1).2
    exact (prime_subset_prod_props hT_prW).1
  rw [moebius_prod_prime_finset hT_pr]
  have hcpow : (((∏ p ∈ T, p : ℕ) : ℂ) ^ (-w / (logR : ℂ))) =
      ∏ p ∈ T, ((p : ℂ) ^ (-w / (logR : ℂ))) := by
    rw [← exp_neg_log_div_mul_eq_cpow hpos_prod hlogR w]
    have hEach : ∀ p ∈ T, (p : ℂ) ^ (-w / (logR : ℂ)) =
        Complex.exp (-(((Real.log (p : ℝ) / logR : ℝ) : ℂ)) * w) :=
      fun p hp => (exp_neg_log_div_mul_eq_cpow (hT_pr p hp).pos hlogR w).symm
    rw [Finset.prod_congr rfl hEach, ← Complex.exp_sum]
    congr 1
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hT_pr p hp).ne_zero),
      Finset.sum_div]
    push_cast
    rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [hcpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ => by ring)

theorem ofReal_probeDivisorSum_eq_bromwich (W N : ℕ) {logR : ℝ} (hlogR : 0 < logR)
    (P : SmoothTruncProbe) (M : ℕ) :
    ((probeDivisorSum W N logR P M : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ξ : ℝ, P.laplaceWeight (vertLine ξ) *
          ∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M),
            (1 - ((p : ℂ) ^ (-vertLine ξ / (logR : ℂ)))) := by
  classical
  unfold probeDivisorSum
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, Complex.ofReal_intCast]
  let S_div : Finset ℕ := (smoothSqFreeSet W N).filter (fun a => a ∣ M)
  have ha_int : ∀ a ∈ S_div, Integrable (fun ξ : ℝ =>
      P.laplaceWeight (vertLine ξ) *
        (((ArithmeticFunction.moebius a : ℤ) : ℂ) *
          ((a : ℂ) ^ (-vertLine ξ / (logR : ℂ))))) := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_smoothSqFreeSet_props (Finset.mem_filter.mp ha).1).1
    have hcont : Continuous (fun p : Unit × ℝ =>
        ((ArithmeticFunction.moebius a : ℤ) : ℂ) *
          ((a : ℂ) ^ (-vertLine p.2 / (logR : ℂ)))) := by
      have hrw : (fun p : Unit × ℝ => ((a : ℂ) ^ (-vertLine p.2 / (logR : ℂ)))) =
          (fun p : Unit × ℝ =>
            Complex.exp (-(((Real.log (a : ℝ) / logR : ℝ) : ℂ)) * vertLine p.2)) := by
        ext p
        exact (exp_neg_log_div_mul_eq_cpow ha1 hlogR (vertLine p.2)).symm
      refine continuous_const.mul ?_
      rw [hrw]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (continuous_vertLine.comp continuous_snd))
    have hbd : ∀ (_ : Unit) (ξ : ℝ),
        ‖((ArithmeticFunction.moebius a : ℤ) : ℂ) *
          ((a : ℂ) ^ (-vertLine ξ / (logR : ℂ)))‖ ≤ 1 := by
      intro _ ξ
      rw [norm_mul]
      have hμ : ‖((ArithmeticFunction.moebius a : ℤ) : ℂ)‖ ≤ 1 := by
        by_cases hsf : Squarefree a
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
          push_cast; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
          simp
      have hcp : ‖(a : ℂ) ^ (-vertLine ξ / (logR : ℂ))‖ ≤ 1 :=
        norm_cpow_neg_div_logR_le_one ha1 hlogR (by simp)
      nlinarith [norm_nonneg (((ArithmeticFunction.moebius a : ℤ) : ℂ)),
        norm_nonneg ((a : ℂ) ^ (-vertLine ξ / (logR : ℂ)))]
    exact (continuous_and_norm_probe1D_param (α := Unit) P zero_le_one hcont hbd).2.1 ()
  have hterm : ∀ a ∈ S_div,
      (((ArithmeticFunction.moebius a : ℤ) : ℂ) *
        ((P.eval (Real.log (a : ℝ) / logR) : ℝ) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ξ : ℝ, P.laplaceWeight (vertLine ξ) *
          (((ArithmeticFunction.moebius a : ℤ) : ℂ) *
            ((a : ℂ) ^ (-vertLine ξ / (logR : ℂ)))) := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_smoothSqFreeSet_props (Finset.mem_filter.mp ha).1).1
    rw [← P.bromwich_eval zero_lt_one (Real.log (a : ℝ) / logR)]
    have hker_eq : (fun t : ℝ =>
        P.laplaceWeight (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
          Complex.exp (-(↑(Real.log (a : ℝ) / logR)) * (((1 : ℝ) : ℂ) + (t : ℂ) * I))) =
      (fun t : ℝ =>
        P.laplaceWeight (vertLine t) * ((a : ℂ) ^ (-vertLine t / (logR : ℂ)))) := by
      ext t
      have hv : (((1 : ℝ) : ℂ) + (t : ℂ) * I) = vertLine t := by simp [vertLine]
      rw [hv, exp_neg_log_div_mul_eq_cpow ha1 hlogR (vertLine t)]
    rw [hker_eq]
    have hmul_in : (((ArithmeticFunction.moebius a : ℤ) : ℂ) *
        ∫ t : ℝ, P.laplaceWeight (vertLine t) * ((a : ℂ) ^ (-vertLine t / (logR : ℂ)))) =
      ∫ t : ℝ, P.laplaceWeight (vertLine t) *
        (((ArithmeticFunction.moebius a : ℤ) : ℂ) * ((a : ℂ) ^ (-vertLine t / (logR : ℂ)))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => by ring)
    calc (((ArithmeticFunction.moebius a : ℤ) : ℂ) *
            (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ t : ℝ, P.laplaceWeight (vertLine t) * ((a : ℂ) ^ (-vertLine t / (logR : ℂ)))))
        = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (((ArithmeticFunction.moebius a : ℤ) : ℂ) *
              ∫ t : ℝ, P.laplaceWeight (vertLine t) * ((a : ℂ) ^ (-vertLine t / (logR : ℂ)))) := by
          ring
      _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t : ℝ, P.laplaceWeight (vertLine t) *
              (((ArithmeticFunction.moebius a : ℤ) : ℂ) *
                ((a : ℂ) ^ (-vertLine t / (logR : ℂ)))) := by
          rw [hmul_in]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← integral_finsetSum S_div ha_int]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [← Finset.mul_sum, sum_moebius_cpow_dvd_eq_prod W N M hlogR (vertLine ξ)]

/-- Physical discrete probe multiplier at a single site `ins : SiteInsertion` and integer `M`. -/
noncomputable def siteProbeVal (W N : ℕ) (logR : ℝ) (M : ℕ) : SiteInsertion → ℝ
  | .none => 1
  | .one P => probeDivisorSum W N logR P M
  | .two P1 P2 => probeDivisorSum W N logR P1 M * probeDivisorSum W N logR P2 M

theorem ofReal_siteProbeVal_eq_siteFreqApply (W N : ℕ) {logR : ℝ} (hlogR : 0 < logR)
    (M : ℕ) (ins : SiteInsertion) :
    ((siteProbeVal W N logR M ins : ℝ) : ℂ) =
      siteFreqApply ins (fun u v =>
        ∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M),
          (1 + siteProbePrimeWeight logR ins p u v)) := by
  cases ins with
  | none =>
    simp [siteProbeVal, siteFreqApply, siteProbePrimeWeight]
  | one P =>
    dsimp [siteProbeVal, siteFreqApply, siteProbePrimeWeight]
    rw [ofReal_probeDivisorSum_eq_bromwich W N hlogR P M]
    refine congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
      (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
    dsimp only
    exact congrArg (P.laplaceWeight (vertLine ξ) * ·)
      (Finset.prod_congr rfl (fun p _ => by ring))
  | two P1 P2 =>
    dsimp [siteProbeVal, siteFreqApply, siteProbePrimeWeight]
    rw [Complex.ofReal_mul]
    rw [ofReal_probeDivisorSum_eq_bromwich W N hlogR P1 M,
      ofReal_probeDivisorSum_eq_bromwich W N hlogR P2 M]
    let S_p : Finset ℕ := (primeUniverse W N).filter (fun p => p ∣ M)
    let f₁ : ℝ → ℂ := fun ξ₁ => P1.laplaceWeight (vertLine ξ₁) *
      ∏ p ∈ S_p, (1 - ((p : ℂ) ^ (-vertLine ξ₁ / (logR : ℂ))))
    let f₂ : ℝ → ℂ := fun ξ₂ => P2.laplaceWeight (vertLine ξ₂) *
      ∏ p ∈ S_p, (1 - ((p : ℂ) ^ (-vertLine ξ₂ / (logR : ℂ))))
    have hmul_int : (∫ ξ₁ : ℝ, f₁ ξ₁) * (∫ ξ₂ : ℝ, f₂ ξ₂) =
        ∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, f₁ ξ₁ * f₂ ξ₂ := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ξ₁ => ?_)
      dsimp only
      rw [← integral_const_mul]
    calc (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ξ₁ : ℝ, f₁ ξ₁) *
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ξ₂ : ℝ, f₂ ξ₂)
        = (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
            ((∫ ξ₁ : ℝ, f₁ ξ₁) * (∫ ξ₂ : ℝ, f₂ ξ₂)) := by ring
      _ = (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
            ∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ, f₁ ξ₁ * f₂ ξ₂ := by rw [hmul_int]
      _ = _ := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun ξ₁ => ?_)
          refine integral_congr_ae (Eventually.of_forall fun ξ₂ => ?_)
          dsimp only [f₁, f₂, S_p]
          have hprod_mul :
              (∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M),
                (1 - ((p : ℂ) ^ (-vertLine ξ₁ / (logR : ℂ))))) *
              (∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M),
                (1 - ((p : ℂ) ^ (-vertLine ξ₂ / (logR : ℂ))))) =
              ∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M),
                (1 + (-((p : ℂ) ^ (-vertLine ξ₁ / (logR : ℂ))) -
                  ((p : ℂ) ^ (-vertLine ξ₂ / (logR : ℂ))) +
                  ((p : ℂ) ^ (-vertLine ξ₁ / (logR : ℂ))) *
                    ((p : ℂ) ^ (-vertLine ξ₂ / (logR : ℂ))))) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun p _ => by ring)
          calc (P1.laplaceWeight (vertLine ξ₁) *
                ∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M),
                  (1 - ((p : ℂ) ^ (-vertLine ξ₁ / (logR : ℂ))))) *
              (P2.laplaceWeight (vertLine ξ₂) *
                ∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M),
                  (1 - ((p : ℂ) ^ (-vertLine ξ₂ / (logR : ℂ)))))
              = (P1.laplaceWeight (vertLine ξ₁) * P2.laplaceWeight (vertLine ξ₂)) *
                  ((∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M),
                    (1 - ((p : ℂ) ^ (-vertLine ξ₁ / (logR : ℂ))))) *
                  (∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M),
                    (1 - ((p : ℂ) ^ (-vertLine ξ₂ / (logR : ℂ)))))) := by ring
            _ = _ := by rw [hprod_mul]

theorem ofReal_prod_siteProbeVal_eq_multiSiteFreqApply {n : ℕ} (W N : ℕ)
    {logR : ℝ} (hlogR : 0 < logR) (cfg : Fin n → SiteInsertion) (M : Fin n → ℕ) :
    (((∏ i : Fin n, siteProbeVal W N logR (M i) (cfg i) : ℝ) : ℂ)) =
      multiSiteFreqApply n cfg (fun u v =>
        ∏ i : Fin n, ∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M i),
          (1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i))) := by
  rw [multiSiteFreqApply_prod n cfg (fun i u₀ v₀ =>
      ∏ p ∈ (primeUniverse W N).filter (fun p => p ∣ M i),
        (1 + siteProbePrimeWeight logR (cfg i) p u₀ v₀)),
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact ofReal_siteProbeVal_eq_siteFreqApply W N hlogR (M i) (cfg i)


/-! ## Section 4b: Perturbation Helpers and `O_n(1 / w₀)` Cross-Site Prime Decoupling -/

lemma norm_prod_one_add_sub_one_le {ι : Type*} (S : Finset ι)
    (d : ι → ℂ) (r : ι → ℝ)
    (hdr : ∀ x ∈ S, ‖d x‖ ≤ r x) (hr0 : ∀ x ∈ S, 0 ≤ r x)
    (hsum : (∑ x ∈ S, r x) ≤ 1 / 2) :
    ‖(∏ x ∈ S, (1 + d x)) - 1‖ ≤ 2 * ∑ x ∈ S, r x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hra0 : 0 ≤ r a := hr0 a (Finset.mem_insert_self a s)
    have hsum_s : (∑ x ∈ s, r x) ≤ 1 / 2 := by
      rw [Finset.sum_insert ha] at hsum; linarith
    have hih := ih (fun x hx => hdr x (Finset.mem_insert_of_mem hx))
      (fun x hx => hr0 x (Finset.mem_insert_of_mem hx)) hsum_s
    set P : ℂ := ∏ x ∈ s, (1 + d x)
    have hP_le : ‖P‖ ≤ 2 := by
      have h1 : ‖P‖ ≤ ‖(1 : ℂ)‖ + ‖P - 1‖ := by
        simpa using norm_add_le (1 : ℂ) (P - 1)
      rw [norm_one] at h1
      linarith
    have halg : (1 + d a) * P - 1 = d a * P + (P - 1) := by ring
    rw [halg]
    have hda : ‖d a‖ ≤ r a := hdr a (Finset.mem_insert_self a s)
    calc ‖d a * P + (P - 1)‖
        ≤ ‖d a * P‖ + ‖P - 1‖ := norm_add_le _ _
      _ = ‖d a‖ * ‖P‖ + ‖P - 1‖ := by rw [norm_mul]
      _ ≤ r a * 2 + 2 * ∑ x ∈ s, r x :=
          add_le_add (mul_le_mul hda hP_le (norm_nonneg _) hra0) hih
      _ = 2 * (r a + ∑ x ∈ s, r x) := by ring

lemma norm_prod_one_add_ge_half {ι : Type*} (S : Finset ι)
    (d : ι → ℂ) (r : ι → ℝ)
    (hdr : ∀ x ∈ S, ‖d x‖ ≤ r x) (hr0 : ∀ x ∈ S, 0 ≤ r x)
    (hsum : (∑ x ∈ S, r x) ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ ‖∏ x ∈ S, (1 + d x)‖ := by
  have hsub := norm_prod_one_add_sub_one_le S d r hdr hr0 (by linarith)
  set P : ℂ := ∏ x ∈ S, (1 + d x)
  have h1 : ‖(1 : ℂ)‖ ≤ ‖P‖ + ‖1 - P‖ := by
    have := norm_add_le P (1 - P)
    simpa using this
  rw [norm_one, norm_sub_rev] at h1
  linarith

lemma norm_prod_one_add_sub_linear_le {ι : Type*} (S : Finset ι)
    (d : ι → ℂ) (r : ι → ℝ)
    (hdr : ∀ x ∈ S, ‖d x‖ ≤ r x) (hr0 : ∀ x ∈ S, 0 ≤ r x)
    (hsum : (∑ x ∈ S, r x) ≤ 1 / 2) :
    ‖(∏ x ∈ S, (1 + d x)) - (1 + ∑ x ∈ S, d x)‖ ≤ 2 * (∑ x ∈ S, r x) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hra0 : 0 ≤ r a := hr0 a (Finset.mem_insert_self a s)
    have hrs0 : 0 ≤ ∑ x ∈ s, r x :=
      Finset.sum_nonneg (fun x hx => hr0 x (Finset.mem_insert_of_mem hx))
    have hsum_s : (∑ x ∈ s, r x) ≤ 1 / 2 := by
      rw [Finset.sum_insert ha] at hsum; linarith
    have hdr_s : ∀ x ∈ s, ‖d x‖ ≤ r x :=
      fun x hx => hdr x (Finset.mem_insert_of_mem hx)
    have hr0_s : ∀ x ∈ s, 0 ≤ r x :=
      fun x hx => hr0 x (Finset.mem_insert_of_mem hx)
    have hih := ih hdr_s hr0_s hsum_s
    have hsub1 := norm_prod_one_add_sub_one_le s d r hdr_s hr0_s hsum_s
    set P : ℂ := ∏ x ∈ s, (1 + d x)
    set Ds : ℂ := ∑ x ∈ s, d x
    have halg : (1 + d a) * P - (1 + (d a + Ds)) = (P - (1 + Ds)) + d a * (P - 1) := by ring
    rw [halg]
    have hda : ‖d a‖ ≤ r a := hdr a (Finset.mem_insert_self a s)
    calc ‖(P - (1 + Ds)) + d a * (P - 1)‖
        ≤ ‖P - (1 + Ds)‖ + ‖d a * (P - 1)‖ := norm_add_le _ _
      _ = ‖P - (1 + Ds)‖ + ‖d a‖ * ‖P - 1‖ := by rw [norm_mul]
      _ ≤ 2 * (∑ x ∈ s, r x) ^ 2 + r a * (2 * ∑ x ∈ s, r x) :=
          add_le_add hih (mul_le_mul hda hsub1 (norm_nonneg _) hra0)
      _ ≤ 2 * (r a + ∑ x ∈ s, r x) ^ 2 := by nlinarith [sq_nonneg (r a)]

lemma sum_primeUniverse_inv_sq_le {W N w₀ : ℕ} (hw₀ : 1 ≤ w₀)
    (hW_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W) :
    (∑ p ∈ primeUniverse W N, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (w₀ : ℝ) := by
  by_cases hN : w₀ + 1 ≤ N
  · have hsub : primeUniverse W N ⊆ Finset.Icc (w₀ + 1) N := by
      intro p hp
      have hgt : w₀ < p := gt_wheel_of_mem_primeUniverse hW_wheel hp
      have hle : p ≤ N := (mem_primeUniverse.mp hp).1.2
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [sum_Icc_eq_sum_range (w₀ + 1) N hN]
    have htel : ∀ K : ℕ,
        (∑ i ∈ Finset.range (K + 1), (1 : ℝ) / (((w₀ + 1 + i : ℕ) : ℝ)) ^ 2) ≤
          1 / (w₀ : ℝ) - 1 / (((w₀ + 1 + K : ℕ) : ℝ)) := by
      intro K
      induction K with
      | zero =>
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.add_zero]
        have hw_pos : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast hw₀
        have hw1_pos : (0 : ℝ) < (((w₀ + 1 : ℕ) : ℝ)) := by positivity
        rw [div_sub_div _ _ hw_pos.ne' hw1_pos.ne',
          div_le_div_iff₀ (sq_pos_of_pos hw1_pos) (mul_pos hw_pos hw1_pos)]
        push_cast; nlinarith
      | succ K ih =>
        rw [Finset.sum_range_succ]
        have hp1 : (0 : ℝ) < (((w₀ + 1 + K : ℕ) : ℝ)) := by positivity
        have hp2 : (0 : ℝ) < (((w₀ + 1 + (K + 1) : ℕ) : ℝ)) := by positivity
        have hstep : (1 : ℝ) / (((w₀ + 1 + (K + 1) : ℕ) : ℝ)) ^ 2 ≤
            1 / (((w₀ + 1 + K : ℕ) : ℝ)) - 1 / (((w₀ + 1 + (K + 1) : ℕ) : ℝ)) := by
          rw [div_sub_div _ _ hp1.ne' hp2.ne',
            div_le_div_iff₀ (sq_pos_of_pos hp2) (mul_pos hp1 hp2)]
          push_cast; nlinarith
        linarith
    have hrem : 0 ≤ (1 : ℝ) / (((w₀ + 1 + (N - (w₀ + 1)) : ℕ) : ℝ)) := by positivity
    linarith [htel (N - (w₀ + 1)), hrem]
  · have hemp : primeUniverse W N = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hgt : w₀ < p := gt_wheel_of_mem_primeUniverse hW_wheel hp
      have hle : p ≤ N := (mem_primeUniverse.mp hp).1.2
      omega
    rw [hemp, Finset.sum_empty]
    positivity

/-- Exact joint multi-site prime factor across `n` distinct shift classes modulo `p > w₀ ≥ n`:
`(p - n)/p * ∏_i A_i + (1/p) * ∑_{i₀} B_{i₀} * ∏_{j ≠ i₀} A_j`,
where `A_i = (1 + X_i / (p - 1))(1 + Y_i / (p - 1))` and `B_i = (1 - X_i)(1 - Y_i)(1 + W_{p, i})`. -/
noncomputable def jointPrimeFactor (n : ℕ) (logR : ℝ) (cfg : Fin n → SiteInsertion)
    (p : ℕ) (s t u v : Fin n → ℂ) : ℂ :=
  let A : Fin n → ℂ := fun i =>
    (1 + ((p : ℂ) ^ (-s i / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))) *
    (1 + ((p : ℂ) ^ (-t i / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ)))
  let B : Fin n → ℂ := fun i =>
    (1 - ((p : ℂ) ^ (-s i / (logR : ℂ)))) *
    (1 - ((p : ℂ) ^ (-t i / (logR : ℂ)))) *
    (1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i))
  ((((p : ℂ) - (n : ℂ)) / (p : ℂ)) * ∏ i : Fin n, A i) +
    (1 / (p : ℂ)) * ∑ i₀ : Fin n, B i₀ * ∏ j ∈ Finset.univ.erase i₀, A j

/-- Product of `jointPrimeFactor` over `primeUniverse W N`. -/
noncomputable def jointPrimeProd (n W N : ℕ) (logR : ℝ) (cfg : Fin n → SiteInsertion)
    (s t u v : Fin n → ℂ) : ℂ :=
  ∏ p ∈ primeUniverse W N, jointPrimeFactor n logR cfg p s t u v

lemma continuous_siteProbePrimeWeight_uv {logR : ℝ} (hlogR : 0 < logR)
    (ins : SiteInsertion) {p : ℕ} (hp1 : 1 ≤ p) :
    Continuous (fun q : ℂ × ℂ => siteProbePrimeWeight logR ins p q.1 q.2) := by
  have hcp1 : Continuous (fun q : ℂ × ℂ => (p : ℂ) ^ (-q.1 / (logR : ℂ))) := by
    have hrw : (fun q : ℂ × ℂ => (p : ℂ) ^ (-q.1 / (logR : ℂ))) =
        (fun q : ℂ × ℂ => Complex.exp (-(((Real.log (p : ℝ) / logR : ℝ) : ℂ)) * q.1)) := by
      ext q; exact (exp_neg_log_div_mul_eq_cpow hp1 hlogR q.1).symm
    rw [hrw]
    exact Complex.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hcp2 : Continuous (fun q : ℂ × ℂ => (p : ℂ) ^ (-q.2 / (logR : ℂ))) := by
    have hrw : (fun q : ℂ × ℂ => (p : ℂ) ^ (-q.2 / (logR : ℂ))) =
        (fun q : ℂ × ℂ => Complex.exp (-(((Real.log (p : ℝ) / logR : ℝ) : ℂ)) * q.2)) := by
      ext q; exact (exp_neg_log_div_mul_eq_cpow hp1 hlogR q.2).symm
    rw [hrw]
    exact Complex.continuous_exp.comp (continuous_const.mul continuous_snd)
  cases ins with
  | none =>
    dsimp [siteProbePrimeWeight]; exact continuous_const
  | one _ =>
    dsimp [siteProbePrimeWeight]; exact hcp1.neg
  | two _ _ =>
    dsimp [siteProbePrimeWeight]
    exact (hcp1.neg.sub hcp2).add (hcp1.mul hcp2)

lemma continuous_jointPrimeProd_param {α : Type*} [TopologicalSpace α]
    (n W N : ℕ) {logR : ℝ} (hlogR : 0 < logR) (cfg : Fin n → SiteInsertion)
    {fs ft fu fv : α → Fin n → ℂ}
    (hfs : ∀ i : Fin n, Continuous (fun a : α => fs a i))
    (hft : ∀ i : Fin n, Continuous (fun a : α => ft a i))
    (hfu : ∀ i : Fin n, Continuous (fun a : α => fu a i))
    (hfv : ∀ i : Fin n, Continuous (fun a : α => fv a i)) :
    Continuous (fun a : α => jointPrimeProd n W N logR cfg (fs a) (ft a) (fu a) (fv a)) := by
  unfold jointPrimeProd
  refine continuous_finsetProd _ (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_primeUniverse.mp hp).1.1
  have hcp_s : ∀ i : Fin n, Continuous (fun a : α => (p : ℂ) ^ (-fs a i / (logR : ℂ))) := by
    intro i
    have hrw : (fun a : α => (p : ℂ) ^ (-fs a i / (logR : ℂ))) =
        (fun a : α => Complex.exp (-(((Real.log (p : ℝ) / logR : ℝ) : ℂ)) * fs a i)) := by
      ext a; exact (exp_neg_log_div_mul_eq_cpow hp1 hlogR (fs a i)).symm
    rw [hrw]; exact Complex.continuous_exp.comp (continuous_const.mul (hfs i))
  have hcp_t : ∀ i : Fin n, Continuous (fun a : α => (p : ℂ) ^ (-ft a i / (logR : ℂ))) := by
    intro i
    have hrw : (fun a : α => (p : ℂ) ^ (-ft a i / (logR : ℂ))) =
        (fun a : α => Complex.exp (-(((Real.log (p : ℝ) / logR : ℝ) : ℂ)) * ft a i)) := by
      ext a; exact (exp_neg_log_div_mul_eq_cpow hp1 hlogR (ft a i)).symm
    rw [hrw]; exact Complex.continuous_exp.comp (continuous_const.mul (hft i))
  have hA : ∀ i : Fin n, Continuous (fun a : α =>
      (1 + ((p : ℂ) ^ (-fs a i / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))) *
      (1 + ((p : ℂ) ^ (-ft a i / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ)))) :=
    fun i => (continuous_const.add ((hcp_s i).div_const _)).mul
      (continuous_const.add ((hcp_t i).div_const _))
  have hB : ∀ i : Fin n, Continuous (fun a : α =>
      (1 - ((p : ℂ) ^ (-fs a i / (logR : ℂ)))) *
      (1 - ((p : ℂ) ^ (-ft a i / (logR : ℂ)))) *
      (1 + siteProbePrimeWeight logR (cfg i) p (fu a i) (fv a i))) := by
    intro i
    refine ((continuous_const.sub (hcp_s i)).mul (continuous_const.sub (hcp_t i))).mul ?_
    exact continuous_const.add
      ((continuous_siteProbePrimeWeight_uv hlogR (cfg i) hp1).comp ((hfu i).prodMk (hfv i)))
  unfold jointPrimeFactor
  refine (continuous_const.mul (continuous_finsetProd _ (fun i _ => hA i))).add ?_
  exact continuous_const.mul (continuous_finsetSum _ (fun i₀ _ =>
    (hB i₀).mul (continuous_finsetProd _ (fun j _ => hA j))))

lemma oneSite_linearization_alg {p : ℕ} (hp2 : 2 ≤ p)
    (X Y Wp : ℂ) :
    (((1 - X) * (1 - Y) * (1 + Wp)) -
        ((1 + X / (((p - 1 : ℕ) : ℂ))) * (1 + Y / (((p - 1 : ℕ) : ℂ))))) / (p : ℂ) =
      (1 + (X * Y) / (((p - 1 : ℕ) : ℂ)) + ((1 - X) * (1 - Y) * Wp) / (p : ℂ)) -
        ((1 + X / (((p - 1 : ℕ) : ℂ))) * (1 + Y / (((p - 1 : ℕ) : ℂ)))) := by
  let pC : ℂ := (p : ℂ)
  let pm1C : ℂ := ((p - 1 : ℕ) : ℂ)
  let A : ℂ := (1 + X / pm1C) * (1 + Y / pm1C)
  let B : ℂ := (1 - X) * (1 - Y) * (1 + Wp)
  let L : ℂ := 1 + (X * Y) / pm1C + ((1 - X) * (1 - Y) * Wp) / pC
  change (B - A) / pC = L - A
  have hp_ne : pC ≠ 0 := by
    dsimp [pC]; exact Nat.cast_ne_zero.mpr (by omega)
  have hpm1_ne : pm1C ≠ 0 := by
    dsimp [pm1C]; exact Nat.cast_ne_zero.mpr (by omega)
  have hpm1_eq : pm1C = pC - 1 := by
    dsimp [pm1C, pC]
    have : ((p - 1 + 1 : ℕ) : ℂ) = (p : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ p)
    push_cast at this
    linear_combination this
  dsimp [A, B, L]
  field_simp [hp_ne, hpm1_ne]
  rw [hpm1_eq]
  ring

/-- Uniform `O_n(1 / w₀)` cross-site prime decoupling bound across all `(s, t, u, v)` with `Re ≥ 1`. -/
theorem norm_jointPrimeProd_sub_prod_oneSite_le {n W N w₀ : ℕ}
    (hw₀ : 12000 * (n + 1) ^ 2 ≤ w₀)
    (hW_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W)
    {logR : ℝ} (hlogR : 0 < logR) (cfg : Fin n → SiteInsertion)
    {s t u v : Fin n → ℂ}
    (hs : ∀ i : Fin n, 1 ≤ (s i).re) (ht : ∀ i : Fin n, 1 ≤ (t i).re)
    (hu : ∀ i : Fin n, 1 ≤ (u i).re) (hv : ∀ i : Fin n, 1 ≤ (v i).re) :
    ‖jointPrimeProd n W N logR cfg s t u v -
        ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)‖ ≤
      ((12000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ)) *
        ∏ i : Fin n, ‖oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)‖ := by
  classical
  have hw₀_ge1 : 1 ≤ w₀ := by
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    nlinarith
  let η : ℕ → ℂ := fun p =>
    jointPrimeFactor n logR cfg p s t u v /
      (∏ i : Fin n, oneSitePrimeFactor logR (cfg i) p (s i) (t i) (u i) (v i)) - 1
  let r_p : ℕ → ℝ := fun p => (6000 * ((n : ℝ) + 1) ^ 2) / (p : ℝ) ^ 2
  have hprime_step : ∀ p ∈ primeUniverse W N,
      (∏ i : Fin n, oneSitePrimeFactor logR (cfg i) p (s i) (t i) (u i) (v i)) ≠ 0 ∧
        ‖η p‖ ≤ r_p p := by
    intro p hp
    have hp_gt : w₀ < p := gt_wheel_of_mem_primeUniverse hW_wheel hp
    have hp_ge : 12000 * (n + 1) ^ 2 < p := lt_of_le_of_lt hw₀ hp_gt
    have hp7 : 7 ≤ p := by
      have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
      omega
    have hp1 : 1 ≤ p := by omega
    have hp2 : 2 ≤ p := by omega
    let X : Fin n → ℂ := fun i => (p : ℂ) ^ (-s i / (logR : ℂ))
    let Y : Fin n → ℂ := fun i => (p : ℂ) ^ (-t i / (logR : ℂ))
    let Wp : Fin n → ℂ := fun i => siteProbePrimeWeight logR (cfg i) p (u i) (v i)
    let A : Fin n → ℂ := fun i =>
      (1 + X i / (((p - 1 : ℕ) : ℂ))) * (1 + Y i / (((p - 1 : ℕ) : ℂ)))
    let B : Fin n → ℂ := fun i => (1 - X i) * (1 - Y i) * (1 + Wp i)
    let L : Fin n → ℂ := fun i => oneSitePrimeFactor logR (cfg i) p (s i) (t i) (u i) (v i)
    have hX1 : ∀ i : Fin n, ‖X i‖ ≤ 1 :=
      fun i => norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one (hs i))
    have hY1 : ∀ i : Fin n, ‖Y i‖ ≤ 1 :=
      fun i => norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one (ht i))
    have hW3 : ∀ i : Fin n, ‖Wp i‖ ≤ 3 := by
      intro i
      have hZu : ‖(p : ℂ) ^ (-u i / (logR : ℂ))‖ ≤ 1 :=
        norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one (hu i))
      have hZv : ‖(p : ℂ) ^ (-v i / (logR : ℂ))‖ ≤ 1 :=
        norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one (hv i))
      cases hci : cfg i with
      | none =>
        dsimp [Wp, siteProbePrimeWeight]; rw [hci]; simp
      | one _ =>
        dsimp [Wp, siteProbePrimeWeight]; rw [hci, norm_neg]; linarith
      | two _ _ =>
        dsimp [Wp, siteProbePrimeWeight]; rw [hci]
        let Zu : ℂ := (p : ℂ) ^ (-u i / (logR : ℂ))
        let Zv : ℂ := (p : ℂ) ^ (-v i / (logR : ℂ))
        have ht1 := (norm_add_le (-Zu - Zv) (Zu * Zv)).trans
          (add_le_add (norm_sub_le (-Zu) Zv) (norm_mul Zu Zv).le)
        rw [norm_neg] at ht1
        have hmul : ‖Zu‖ * ‖Zv‖ ≤ 1 := by nlinarith [norm_nonneg Zu, norm_nonneg Zv]
        linarith
    have hA_bounds : ∀ i : Fin n, (1 / 2 : ℝ) ≤ ‖A i‖ ∧ ‖A i‖ ≤ 3 := by
      intro i
      dsimp [A]
      rw [norm_mul]
      have hpm1_ge6 : (6 : ℝ) ≤ (((p - 1 : ℕ) : ℝ)) := by exact_mod_cast (by omega : 6 ≤ p - 1)
      have hqx : ‖X i / (((p - 1 : ℕ) : ℂ))‖ ≤ 1 / 6 := by
        rw [norm_div, Complex.norm_natCast]
        calc ‖X i‖ / (((p - 1 : ℕ) : ℝ)) ≤ 1 / (((p - 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right (hX1 i) (Nat.cast_nonneg _)
          _ ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hpm1_ge6
      have hqy : ‖Y i / (((p - 1 : ℕ) : ℂ))‖ ≤ 1 / 6 := by
        rw [norm_div, Complex.norm_natCast]
        calc ‖Y i‖ / (((p - 1 : ℕ) : ℝ)) ≤ 1 / (((p - 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right (hY1 i) (Nat.cast_nonneg _)
          _ ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hpm1_ge6
      have h1x_lo : (5 / 6 : ℝ) ≤ ‖1 + X i / (((p - 1 : ℕ) : ℂ))‖ := by
        have h := norm_sub_le (1 + X i / (((p - 1 : ℕ) : ℂ))) (X i / (((p - 1 : ℕ) : ℂ)))
        rw [add_sub_cancel_right, norm_one] at h; linarith
      have h1y_lo : (5 / 6 : ℝ) ≤ ‖1 + Y i / (((p - 1 : ℕ) : ℂ))‖ := by
        have h := norm_sub_le (1 + Y i / (((p - 1 : ℕ) : ℂ))) (Y i / (((p - 1 : ℕ) : ℂ)))
        rw [add_sub_cancel_right, norm_one] at h; linarith
      have h1x_hi : ‖1 + X i / (((p - 1 : ℕ) : ℂ))‖ ≤ 7 / 6 := by
        have h := norm_add_le (1 : ℂ) (X i / (((p - 1 : ℕ) : ℂ)))
        rw [norm_one] at h; linarith
      have h1y_hi : ‖1 + Y i / (((p - 1 : ℕ) : ℂ))‖ ≤ 7 / 6 := by
        have h := norm_add_le (1 : ℂ) (Y i / (((p - 1 : ℕ) : ℂ)))
        rw [norm_one] at h; linarith
      exact ⟨by nlinarith, by nlinarith⟩
    have hA_ne : ∀ i : Fin n, A i ≠ 0 := fun i h0 => by
      have := (hA_bounds i).1; rw [h0, norm_zero] at this; norm_num at this
    let d : Fin n → ℂ := fun i => (L i - A i) / A i
    have hd_le : ∀ i : Fin n, ‖d i‖ ≤ 38 / (p : ℝ) := by
      intro i
      have hlin := oneSite_linearization_alg hp2 (X i) (Y i) (Wp i)
      have hLA : L i - A i = (B i - A i) / (p : ℂ) := hlin.symm
      dsimp [d]
      rw [hLA, div_div, norm_div, norm_mul, Complex.norm_natCast]
      have hB_le : ‖B i‖ ≤ 16 := by
        dsimp [B]
        rw [norm_mul, norm_mul]
        have h1 : ‖1 - X i‖ ≤ 2 := by
          have := norm_sub_le (1 : ℂ) (X i); rw [norm_one] at this; linarith [hX1 i]
        have h2 : ‖1 - Y i‖ ≤ 2 := by
          have := norm_sub_le (1 : ℂ) (Y i); rw [norm_one] at this; linarith [hY1 i]
        have h3 : ‖1 + Wp i‖ ≤ 4 := by
          have := norm_add_le (1 : ℂ) (Wp i); rw [norm_one] at this; linarith [hW3 i]
        have h12 : ‖1 - X i‖ * ‖1 - Y i‖ ≤ 4 := by nlinarith [norm_nonneg (1 - X i), norm_nonneg (1 - Y i)]
        nlinarith [norm_nonneg (1 + Wp i)]
      have hBA : ‖B i - A i‖ ≤ 19 := by
        have := norm_sub_le (B i) (A i)
        linarith [(hA_bounds i).2, hB_le]
      have hden_ge : (p : ℝ) * (1 / 2) ≤ (p : ℝ) * ‖A i‖ :=
        mul_le_mul_of_nonneg_left (hA_bounds i).1 (Nat.cast_nonneg p)
      have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      calc ‖B i - A i‖ / ((p : ℝ) * ‖A i‖)
          ≤ 19 / ((p : ℝ) * (1 / 2)) :=
            (div_le_div_of_nonneg_right hBA (by positivity)).trans
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge)
        _ = 38 / (p : ℝ) := by ring
    have hsum_r_quarter : (∑ _i : Fin n, (38 / (p : ℝ))) ≤ 1 / 4 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hp_cast : (12000 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ (p : ℝ) := by
        have : 12000 * (n + 1) ^ 2 ≤ p := hp_ge.le
        exact_mod_cast this
      have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      rw [mul_div_assoc', div_le_iff₀ hp_pos_r]
      have hn_sq : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    have hprod_d_ge : (1 / 2 : ℝ) ≤ ‖∏ i : Fin n, (1 + d i)‖ :=
      norm_prod_one_add_ge_half Finset.univ d (fun _ => 38 / (p : ℝ))
        (fun i _ => hd_le i) (fun _ _ => by positivity) hsum_r_quarter
    have hprod_d_ne : (∏ i : Fin n, (1 + d i)) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hprod_d_ge; norm_num at hprod_d_ge
    have hL_eq_Ad : ∀ i : Fin n, L i = A i * (1 + d i) := by
      intro i; dsimp [d]; field_simp [hA_ne i]; ring
    have hprod_L_eq : (∏ i : Fin n, L i) = (∏ i : Fin n, A i) * (∏ i : Fin n, (1 + d i)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => hL_eq_Ad i)
    have hprod_A_ne : (∏ i : Fin n, A i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hA_ne i)
    have hprod_L_ne : (∏ i : Fin n, L i) ≠ 0 := by
      rw [hprod_L_eq]; exact mul_ne_zero hprod_A_ne hprod_d_ne
    have hJ_eq : jointPrimeFactor n logR cfg p s t u v =
        (∏ i : Fin n, A i) * (1 + ∑ i : Fin n, d i) := by
      unfold jointPrimeFactor
      have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have herase : ∀ i₀ : Fin n,
          B i₀ * (∏ j ∈ Finset.univ.erase i₀, A j) =
            (∏ i : Fin n, A i) * (B i₀ / A i₀) := by
        intro i₀
        have hmul := Finset.mul_prod_erase Finset.univ A (Finset.mem_univ i₀)
        rw [← hmul]
        field_simp [hA_ne i₀]
      simp_rw [show ∀ i : Fin n,
          (1 + ((p : ℂ) ^ (-s i / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))) *
          (1 + ((p : ℂ) ^ (-t i / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))) = A i from fun _ => rfl,
        show ∀ i : Fin n,
          (1 - ((p : ℂ) ^ (-s i / (logR : ℂ)))) *
          (1 - ((p : ℂ) ^ (-t i / (logR : ℂ)))) *
          (1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i)) = B i from fun _ => rfl,
        herase, ← Finset.mul_sum]
      have hd_sum : (∑ i : Fin n, d i) =
          (1 / (p : ℂ)) * (∑ i : Fin n, B i / A i) - (n : ℂ) / (p : ℂ) := by
        have hEach : ∀ i : Fin n, d i = (1 / (p : ℂ)) * (B i / A i) - 1 / (p : ℂ) := by
          intro i
          have hlin : (B i - A i) / (p : ℂ) = L i - A i :=
            oneSite_linearization_alg hp2 (X i) (Y i) (Wp i)
          dsimp only [d]
          rw [← hlin]
          field_simp [hpC_ne, hA_ne i]
        rw [Finset.sum_congr rfl (fun i _ => hEach i), Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        simp [div_eq_mul_inv]
      rw [hd_sum]
      field_simp [hpC_ne]
      ring
    refine ⟨hprod_L_ne, ?_⟩
    have hη_eq : η p =
        ((1 + ∑ i : Fin n, d i) - (∏ i : Fin n, (1 + d i))) /
          (∏ i : Fin n, (1 + d i)) := by
      dsimp [η]
      rw [hJ_eq, hprod_L_eq, mul_div_mul_left _ _ hprod_A_ne]
      field_simp [hprod_d_ne]
    rw [hη_eq, norm_div, norm_sub_rev]
    have hquad := norm_prod_one_add_sub_linear_le Finset.univ d (fun _ => 38 / (p : ℝ))
      (fun i _ => hd_le i) (fun _ _ => by positivity) (by linarith)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hquad
    calc ‖(∏ i : Fin n, (1 + d i)) - (1 + ∑ i : Fin n, d i)‖ / ‖∏ i : Fin n, (1 + d i)‖
        ≤ (2 * ((n : ℝ) * (38 / (p : ℝ))) ^ 2) / (1 / 2) :=
          (div_le_div_of_nonneg_right hquad (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hprod_d_ge)
      _ = (5776 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by ring
      _ ≤ (6000 * ((n : ℝ) + 1) ^ 2) / (p : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum_rp_le : (∑ p ∈ primeUniverse W N, r_p p) ≤
      (6000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ) := by
    dsimp [r_p]
    have hrw : (∑ p ∈ primeUniverse W N, (6000 * ((n : ℝ) + 1) ^ 2) / (p : ℝ) ^ 2) =
        (6000 * ((n : ℝ) + 1) ^ 2) * ∑ p ∈ primeUniverse W N, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    rw [hrw]
    have hm := mul_le_mul_of_nonneg_left
      (sum_primeUniverse_inv_sq_le (N := N) hw₀_ge1 hW_wheel) (by positivity : 0 ≤ 6000 * ((n : ℝ) + 1) ^ 2)
    linarith [show (6000 * ((n : ℝ) + 1) ^ 2) * (1 / (w₀ : ℝ)) =
      (6000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ) by ring]
  have hsum_rp_half : (∑ p ∈ primeUniverse W N, r_p p) ≤ 1 / 2 := by
    refine hsum_rp_le.trans ?_
    have hw_cast : (12000 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ (w₀ : ℝ) := by exact_mod_cast hw₀
    have hw_pos : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast hw₀_ge1
    rw [div_le_iff₀ hw_pos]
    linarith
  have hprod_eta := norm_prod_one_add_sub_one_le (primeUniverse W N) η r_p
    (fun p hp => (hprime_step p hp).2) (fun p _ => by dsimp [r_p]; positivity) hsum_rp_half
  have hswap_prod :
      (∏ i : Fin n, oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)) =
        ∏ p ∈ primeUniverse W N,
          ∏ i : Fin n, oneSitePrimeFactor logR (cfg i) p (s i) (t i) (u i) (v i) := by
    unfold oneSitePrimeProd
    exact Finset.prod_comm
  have hJ_factor : jointPrimeProd n W N logR cfg s t u v =
      (∏ i : Fin n, oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)) *
        (∏ p ∈ primeUniverse W N, (1 + η p)) := by
    rw [hswap_prod]
    unfold jointPrimeProd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hne := (hprime_step p hp).1
    dsimp [η]
    field_simp [hne]
    ring
  rw [hJ_factor]
  have hsub_fac :
      (∏ i : Fin n, oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)) *
          (∏ p ∈ primeUniverse W N, (1 + η p)) -
        (∏ i : Fin n, oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)) =
      (∏ i : Fin n, oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)) *
        ((∏ p ∈ primeUniverse W N, (1 + η p)) - 1) := by ring
  rw [hsub_fac, norm_mul, ← norm_finset_prod_complex, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖(∏ p ∈ primeUniverse W N, (1 + η p)) - 1‖
      ≤ 2 * ∑ p ∈ primeUniverse W N, r_p p := hprod_eta
    _ ≤ 2 * ((6000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_rp_le (by norm_num)
    _ = (12000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ) := by ring

end TruthMines.UnconditionalPrimeGaps
