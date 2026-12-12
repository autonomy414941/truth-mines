import TruthMines.AbcSingleCenterPadeBarrier.SparseScaleBudgets

/-!
# Self-Boosting Markov Concentration and Restricted-Shift Arc Thresholds

Bounds `(m : ℝ) ^ S_act.card ≤ Real.exp (genConstantW K * (W / Real.log W))` and derives the Fejér
arc-selection cardinality threshold on the restricted shift window `J = Nat.sqrt A / (4 * m)`.
-/

set_option autoImplicit false

namespace TruthMines.AbcSingleCenterPadeBarrier

open scoped Classical Finset BigOperators NumberField
open TruthMines.NumberFieldSubexponentialAbc

/-- Self-boosting Markov concentration bound on the active fractional-part factor
`(m : ℝ) ^ S_act.card ≤ Real.exp (genConstantW K * (W / Real.log W))` under the restricted shift
window `J = Nat.sqrt A / (4 * m)` and sub-quadratic log-valuation growth. -/
lemma active_generator_pow_le {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    {W κ : ℝ} (hWK_le : abcRadFloor K ≤ W) (hκ : 0 < κ)
    {r_gen A : ℕ} (e : Fin r_gen → ℤ)
    (S_unit : Finset (Fin r_gen)) (hS_unit_card : S_unit.card ≤ Module.finrank ℚ K)
    (P_y : Finset (NumberField.FinitePlace K)) (hPy_sub : P_y ⊆ abcFinSupport x hx0 hx1)
    (ψ : {v : NumberField.FinitePlace K // v ∈ P_y} → Fin r_gen)
    (hcover : ∀ ℓ : Fin r_gen, ℓ ∈ S_unit ∨ ∃ v : {v // v ∈ P_y}, ψ v = ℓ)
    (he_ψ : ∀ v : {v // v ∈ P_y},
      ((e (ψ v)).natAbs : ℝ) =
        (torsionCard K : ℝ) * finitePlaceOrdAbs v.val (abcInvolution x))
    (hA_exp :
      Real.exp ((4 * sparseStarC K + 16 * κ + 4 * (torsionCard K : ℝ)) * (W / Real.log W)) ≤
        (A : ℝ))
    (hval_sum :
      abcLogValuationSum hx0 hx1 ≤
        κ * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W)))) :
    let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
    let J : ℕ := Nat.sqrt A / (4 * m)
    let S_act : Finset (Fin r_gen) :=
      Finset.univ.filter (fun ℓ : Fin r_gen => A ≤ 2 * m * J * (e ℓ).natAbs)
    ((m : ℝ) ^ S_act.card) ≤ Real.exp (genConstantW K * (W / Real.log W)) := by
  intro m J S_act
  obtain ⟨hW_pos, _, hW1, _, hlogW_ge64, hloglogW_ge1, _, hΦ_ge64, hW_le_expΦ⟩ :=
    sparse_W_scale_bounds hWK_le
  let n : ℕ := Module.finrank ℚ K
  let n_K : ℝ := (n : ℝ)
  let w_K : ℝ := (torsionCard K : ℝ)
  let C_W : ℝ := genConstantW K
  let C_s : ℝ := sparseStarC K
  let Φ_W : ℝ := W / Real.log W
  let y : K := abcInvolution x
  have hn_ge1 : (1 : ℝ) ≤ n_K := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hw_pos : 0 < w_K := Nat.cast_pos.mpr (torsionCard_pos K)
  have hΦ_ge1 : 1 ≤ Φ_W := by change 1 ≤ W / Real.log W; linarith only [hΦ_ge64]
  have hΦ_pos : 0 < Φ_W := zero_lt_one.trans_le hΦ_ge1
  have hCs_pos : 0 < C_s := by
    have hCW_ge1 : 1 ≤ C_W := one_le_genConstantW K
    have hCH_ge1 : 1 ≤ genConstantH K := one_le_genConstantH K
    have hB0_ge4 : 4 ≤ shellArchFactor K := shellArchFactor_ge_four K
    have hC1_ge4 : 4 ≤ abcScaleC1 K := by
      have hd : abcScaleC1 K = 4 * n_K := rfl
      linarith only [hd, hn_ge1]
    have hCn_pos : 0 < abcNetC K := by
      have hd : abcNetC K = 2048 * genConstantH K * abcScaleC1 K +
          64 * abcScaleC1 K + 128 * C_W + 128 * n_K := rfl
      nlinarith only [hd, hCH_ge1, hC1_ge4, hCW_ge1, hn_ge1]
    have hd : C_s = (C_W + abcNetC K + n_K * (2 * shellArchFactor K + 3000 * C_W) +
        655360 * genConstantH K * abcScaleC1 K + 16 * C_W + 32) + 10 := rfl
    nlinarith only [hd, hCW_ge1, hCn_pos, hn_ge1, hB0_ge4, hCH_ge1, hC1_ge4]
  have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) :=
    (Real.one_le_exp (by positivity)).trans hA_exp
  have hA_rpos : (0 : ℝ) < (A : ℝ) := zero_lt_one.trans_le hA_ge1
  have hlogA_ge : 16 * κ * Φ_W ≤ Real.log (A : ℝ) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hA_exp
    rw [Real.log_exp] at hlog
    have h1 : 0 ≤ (4 * C_s + 4 * w_K) * Φ_W := by positivity
    nlinarith only [hlog, h1]
  have hw_le_fourth_A : w_K ≤ Real.sqrt (Real.sqrt (A : ℝ)) := by
    have h4w : Real.exp (4 * w_K) ≤ (A : ℝ) := by
      refine (Real.exp_le_exp.mpr ?_).trans hA_exp
      have h1 : 4 * w_K ≤ (4 * w_K) * Φ_W := le_mul_of_one_le_right (by positivity) hΦ_ge1
      have h2 : 0 ≤ (4 * C_s + 16 * κ) * Φ_W := by positivity
      linarith only [h1, h2]
    have hsq1 : Real.exp (4 * w_K) = Real.exp (2 * w_K) * Real.exp (2 * w_K) := by
      rw [← Real.exp_add]; congr 1; ring
    have hs1 : Real.exp (2 * w_K) ≤ Real.sqrt (A : ℝ) := by
      rw [← Real.sqrt_mul_self (Real.exp_pos (2 * w_K)).le, ← hsq1]
      exact Real.sqrt_le_sqrt h4w
    have hsq2 : Real.exp (2 * w_K) = Real.exp w_K * Real.exp w_K := by
      rw [← Real.exp_add]; congr 1; ring
    have hs2 : Real.exp w_K ≤ Real.sqrt (Real.sqrt (A : ℝ)) := by
      rw [← Real.sqrt_mul_self (Real.exp_pos w_K).le, ← hsq2]
      exact Real.sqrt_le_sqrt hs1
    exact (self_le_exp w_K).trans hs2
  -- Bound 2 * m * J ≤ sqrt A / 2
  have h2mJ_le : 2 * (m : ℝ) * (J : ℝ) ≤ Real.sqrt (A : ℝ) / 2 := by
    have hnat : 4 * m * J ≤ Nat.sqrt A := by
      dsimp only [J]
      exact Nat.mul_div_le (Nat.sqrt A) (4 * m)
    have hcast : 4 * (m : ℝ) * (J : ℝ) ≤ (Nat.sqrt A : ℝ) := by exact_mod_cast hnat
    have hnsqrt : (Nat.sqrt A : ℝ) ≤ Real.sqrt (A : ℝ) := by
      have hsq_nat : Nat.sqrt A * Nat.sqrt A ≤ A := Nat.sqrt_le A
      have hsq_r : (Nat.sqrt A : ℝ) * (Nat.sqrt A : ℝ) ≤ (A : ℝ) := by exact_mod_cast hsq_nat
      rw [← Real.sqrt_mul_self (Nat.cast_nonneg (Nat.sqrt A))]
      exact Real.sqrt_le_sqrt hsq_r
    linarith only [hcast, hnsqrt]
  -- Active finite places P_act
  let P_act : Finset {v : NumberField.FinitePlace K // v ∈ P_y} :=
    Finset.univ.filter (fun v => ψ v ∈ S_act)
  have hpt_P_act :
      ∀ v ∈ P_act, 4 * κ * Φ_W ≤ Real.posLog (finitePlaceOrdAbs v.val y) := by
    intro v hv
    have hψ_mem : ψ v ∈ S_act := (Finset.mem_filter.mp hv).2
    have hA_le_nat : A ≤ 2 * m * J * (e (ψ v)).natAbs := (Finset.mem_filter.mp hψ_mem).2
    have hA_le_r : (A : ℝ) ≤ (2 * (m : ℝ) * (J : ℝ)) * ((e (ψ v)).natAbs : ℝ) := by
      have hc : (A : ℝ) ≤ 2 * (m : ℝ) * (J : ℝ) * ((e (ψ v)).natAbs : ℝ) := by
        exact_mod_cast hA_le_nat
      linarith only [hc]
    have hA_le_half : (A : ℝ) ≤ (Real.sqrt (A : ℝ) / 2) * ((e (ψ v)).natAbs : ℝ) :=
      hA_le_r.trans (mul_le_mul_of_nonneg_right h2mJ_le (Nat.cast_nonneg _))
    have hsqrtA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_rpos
    have h2sqrt_le : 2 * Real.sqrt (A : ℝ) ≤ ((e (ψ v)).natAbs : ℝ) := by
      have hsq : Real.sqrt (A : ℝ) * Real.sqrt (A : ℝ) = (A : ℝ) :=
        Real.mul_self_sqrt hA_rpos.le
      have hm : (2 * Real.sqrt (A : ℝ)) * Real.sqrt (A : ℝ) ≤
          ((e (ψ v)).natAbs : ℝ) * Real.sqrt (A : ℝ) := by
        nlinarith only [hA_le_half, hsq]
      exact le_of_mul_le_mul_right hm hsqrtA_pos
    rw [he_ψ v] at h2sqrt_le
    have hfourth_ge1 : 1 ≤ Real.sqrt (Real.sqrt (A : ℝ)) :=
      Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hA_ge1)
    have hfourth_le_ord : Real.sqrt (Real.sqrt (A : ℝ)) ≤ finitePlaceOrdAbs v.val y := by
      have hsq2 : Real.sqrt (Real.sqrt (A : ℝ)) * Real.sqrt (Real.sqrt (A : ℝ)) =
          Real.sqrt (A : ℝ) := Real.mul_self_sqrt hsqrtA_pos.le
      have hw_mul : w_K * Real.sqrt (Real.sqrt (A : ℝ)) ≤ 2 * Real.sqrt (A : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hw_le_fourth_A (zero_le_one.trans hfourth_ge1)
        nlinarith only [hm, hsq2, hsqrtA_pos]
      exact le_of_mul_le_mul_left (hw_mul.trans h2sqrt_le) hw_pos
    rw [Real.posLog_eq_log_max_one (finitePlaceOrdAbs_nonneg v.val y)]
    have hlog4 := Real.log_le_log (zero_lt_one.trans_le hfourth_ge1)
      (hfourth_le_ord.trans (le_max_right 1 _))
    rw [log_sqrt_sqrt hA_rpos] at hlog4
    linarith only [hlog4, hlogA_ge]
  -- Sum over P_act.image Subtype.val ⊆ abcFinSupport x hx0 hx1
  let P_act_val : Finset (NumberField.FinitePlace K) := P_act.image Subtype.val
  have hP_val_sub : P_act_val ⊆ abcFinSupport x hx0 hx1 := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    exact hPy_sub v.prop
  have hP_val_card : P_act_val.card = P_act.card :=
    Finset.card_image_of_injective P_act Subtype.val_injective
  have hP_sum_lo :
      (P_act.card : ℝ) * (4 * κ * Φ_W) ≤ abcLogValuationSum hx0 hx1 := by
    rw [← hP_val_card]
    have hpt_val :
        ∀ u ∈ P_act_val, 4 * κ * Φ_W ≤ Real.posLog (finitePlaceOrdAbs u y) := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      exact hpt_P_act v hv
    unfold abcLogValuationSum
    calc
      (P_act_val.card : ℝ) * (4 * κ * Φ_W)
        = ∑ _u ∈ P_act_val, (4 * κ * Φ_W) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ P_act_val, Real.posLog (finitePlaceOrdAbs u y) :=
          Finset.sum_le_sum hpt_val
      _ ≤ ∑ u ∈ abcFinSupport x hx0 hx1, Real.posLog (finitePlaceOrdAbs u y) :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_val_sub fun _ _ _ => Real.posLog_nonneg
  have hP_card_loglog :
      (P_act.card : ℝ) * Real.log (Real.log W) ≤ (1 / 4) * Φ_W := by
    have hcomb := hP_sum_lo.trans hval_sum
    have hlogW_ne : Real.log W ≠ 0 := by linarith only [hlogW_ge64]
    have hloglog_pos : 0 < Real.log (Real.log W) := zero_lt_one.trans_le hloglogW_ge1
    have hmul := mul_le_mul_of_nonneg_right hcomb hloglog_pos.le
    have hrhs_simp :
        (κ * (W ^ 2 / ((Real.log W) ^ 2 * Real.log (Real.log W)))) *
          Real.log (Real.log W) =
        ((1 / 4) * Φ_W) * (4 * κ * Φ_W) := by
      dsimp only [Φ_W]
      field_simp [hlogW_ne, hloglog_pos.ne']
    have hlhs_simp :
        ((P_act.card : ℝ) * (4 * κ * Φ_W)) * Real.log (Real.log W) =
          ((P_act.card : ℝ) * Real.log (Real.log W)) * (4 * κ * Φ_W) := by ring
    rw [hlhs_simp, hrhs_simp] at hmul
    exact le_of_mul_le_mul_right hmul (by positivity)
  -- Bound S_act.card ≤ n + P_act.card
  have hS_act_card : S_act.card ≤ n + P_act.card := by
    have hsub : S_act ⊆ S_unit ∪ P_act.image ψ := by
      intro ℓ hℓ
      rcases hcover ℓ with hu | ⟨v, hv_eq⟩
      · exact Finset.mem_union_left _ hu
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, ?_, hv_eq⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_eq.symm ▸ hℓ⟩
    calc
      S_act.card ≤ (S_unit ∪ P_act.image ψ).card := Finset.card_le_card hsub
      _ ≤ S_unit.card + (P_act.image ψ).card := Finset.card_union_le _ _
      _ ≤ n + P_act.card := Nat.add_le_add hS_unit_card Finset.card_image_le
  -- Bound (m : ℝ) ^ S_act.card ≤ Real.exp (C_W * Φ_W)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    have hm16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
    exact_mod_cast (by omega : 1 ≤ m)
  have hm_le_log : (m : ℝ) ≤ Real.log W := by
    have hm_le : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
    linarith only [hm_le, hlogW_ge64]
  have hm_le_W : (m : ℝ) ≤ W := by
    have hlog_le_W : Real.log W ≤ W := by
      have hsq := log_le_sqrt_of_one_le hW1
      have hsr : Real.sqrt W ≤ W := by
        have hm0 : 1 * Real.sqrt W ≤ Real.sqrt W * Real.sqrt W :=
          mul_le_mul_of_nonneg_right
            (by have := Real.sqrt_le_sqrt hW1; rwa [Real.sqrt_one] at this)
            (Real.sqrt_nonneg W)
        rwa [one_mul, Real.mul_self_sqrt hW_pos.le] at hm0
      exact hsq.trans hsr
    exact hm_le_log.trans hlog_le_W
  have hpow_n : (m : ℝ) ^ n ≤ Real.exp (n_K * Φ_W) := by
    calc
      (m : ℝ) ^ n ≤ (Real.exp Φ_W) ^ n :=
        pow_le_pow_left₀ (zero_le_one.trans hm_ge1) (hm_le_W.trans hW_le_expΦ) n
      _ = Real.exp (n_K * Φ_W) := by rw [← Real.exp_nat_mul]
  have hpow_P : (m : ℝ) ^ P_act.card ≤ Real.exp ((1 / 4) * Φ_W) := by
    calc
      (m : ℝ) ^ P_act.card ≤ (Real.log W) ^ P_act.card :=
        pow_le_pow_left₀ (zero_le_one.trans hm_ge1) hm_le_log P_act.card
      _ = (Real.exp (Real.log (Real.log W))) ^ P_act.card := by
          rw [Real.exp_log (by linarith only [hlogW_ge64])]
      _ = Real.exp ((P_act.card : ℝ) * Real.log (Real.log W)) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((1 / 4) * Φ_W) := Real.exp_le_exp.mpr hP_card_loglog
  have hCW_ge : n_K + 1 / 4 ≤ C_W := by
    have h4 : 1 + 4 * n_K ≤ C_W := by
      dsimp only [C_W]
      unfold genConstantW
      have hub : 0 ≤ unitBalanceConstant K := unitBalanceConstant_nonneg K
      have hfund : 0 ≤ ∑ t : Fin (NumberField.Units.rank K),
          Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K) :=
        Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
      have hhK : (0 : ℝ) ≤ (NumberField.classNumber K : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith only [h4, hn_ge1]
  calc
    (m : ℝ) ^ S_act.card
      ≤ (m : ℝ) ^ (n + P_act.card) := pow_le_pow_right₀ hm_ge1 hS_act_card
    _ = (m : ℝ) ^ n * (m : ℝ) ^ P_act.card := pow_add _ _ _
    _ ≤ Real.exp (n_K * Φ_W) * Real.exp ((1 / 4) * Φ_W) :=
        mul_le_mul hpow_n hpow_P (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((n_K + 1 / 4) * Φ_W) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (C_W * Φ_W) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCW_ge hΦ_pos.le)

/-- Pure `W / Real.log W` arc-threshold lower bound on `#Jset` for the restricted shift window
`J = Nat.sqrt A / (4 * m)`. -/
lemma sparse_pigeonhole_card_ge_arc_threshold {K : Type*} [Field K] [NumberField K]
    {W H_x H_y G_tot : ℝ} {s_card A d R_box N_card : ℕ}
    (hWK_le : abcRadFloor K ≤ W)
    (hHy_ge_half : H_x / 2 ≤ H_y)
    (hHy_le_two : H_y ≤ 2 * H_x)
    (hm_pow_le :
      (Nat.floor ((1 / 4) * Real.log W) : ℝ) ^ s_card ≤
        Real.exp (genConstantW K * (W / Real.log W)))
    (hA_lower : (fieldExponent K : ℝ) * H_y ≤ (A : ℝ) * (genConstantW K * W))
    (hA_upper : (A : ℝ) ≤ genConstantH K * H_y)
    (hA_sqrt_big : 16 * W ≤ Real.sqrt (A : ℝ))
    (hd_ge1 : 1 ≤ d)
    (hd_le_ratio : (d : ℝ) ≤ H_x / (abcScaleC1 K * W))
    (hHxd_hi : H_x / (d : ℝ) ≤ 2 * (abcScaleC1 K * W))
    (hfourth_d_ge :
      Real.exp (sparseStarC K * (W / Real.log W)) ≤
        Real.sqrt (Real.sqrt (d : ℝ)))
    (hR_pow :
      Real.exp (G_tot - abcNetC K * W / Real.log W) ≤
        (2 * shellArchFactor K) ^ (Module.finrank ℚ K) *
          (R_box : ℝ) ^ (Module.finrank ℚ K))
    (hJset_card_raw :
      ((Nat.sqrt A / (4 * Nat.floor ((1 / 4) * Real.log W)) : ℕ) : ℝ) *
          (R_box : ℝ) ^ (Module.finrank ℚ K) ≤
        (N_card : ℝ) *
          ((Nat.floor ((1 / 4) * Real.log W) : ℝ) ^ s_card *
            (544 * ((1 + genConstantW K * W) + 2)) ^ (Module.finrank ℚ K) *
            Real.exp G_tot)) :
    131072 * (Nat.floor ((1 / 4) * Real.log W) : ℝ) ^ 6 *
      (1 + (A : ℝ) / (d : ℝ)) * Real.log (d : ℝ) ≤ (N_card : ℝ) ∧
    1 ≤ Nat.sqrt A / (4 * Nat.floor ((1 / 4) * Real.log W)) ∧
    Nat.sqrt A / (4 * Nat.floor ((1 / 4) * Real.log W)) ≤ A / 4 := by
  obtain ⟨hW_pos, _, hW1, _, hlogW_ge64, _, _, hΦ_ge64, hW_le_expΦ⟩ :=
    sparse_W_scale_bounds hWK_le
  let n : ℕ := Module.finrank ℚ K
  let n_K : ℝ := (n : ℝ)
  let C_W : ℝ := genConstantW K
  let C_H : ℝ := genConstantH K
  let B_0 : ℝ := shellArchFactor K
  let C_1 : ℝ := abcScaleC1 K
  let C_net : ℝ := abcNetC K
  let C_s : ℝ := sparseStarC K
  let Φ_W : ℝ := W / Real.log W
  let G_net : ℝ := C_net * W / Real.log W
  let L_bound : ℝ := 1 + C_W * W
  let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
  let J : ℕ := Nat.sqrt A / (4 * m)
  have hn_ge1 : (1 : ℝ) ≤ n_K := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hn_rpos : 0 < n_K := by linarith only [hn_ge1]
  have hM_rge1 : (1 : ℝ) ≤ (fieldExponent K : ℝ) := Nat.one_le_cast.mpr (fieldExponent_pos K)
  have hCW_ge1 : 1 ≤ C_W := one_le_genConstantW K
  have hCW_pos : 0 < C_W := by linarith only [hCW_ge1]
  have hCH_ge1 : 1 ≤ C_H := one_le_genConstantH K
  have hCH_pos : 0 < C_H := by linarith only [hCH_ge1]
  have hB0_pos : 0 < B_0 := by have := shellArchFactor_ge_four K; linarith only [this]
  have hC1_ge4 : 4 ≤ C_1 := by
    have hd : C_1 = 4 * n_K := rfl
    linarith only [hd, hn_ge1]
  have hCnet_pos : 0 < C_net := by
    have hd : C_net = 2048 * C_H * C_1 + 64 * C_1 + 128 * C_W + 128 * n_K := rfl
    nlinarith only [hd, hCH_ge1, hC1_ge4, hCW_ge1, hn_ge1]
  have hΦ_ge1 : 1 ≤ Φ_W := by change 1 ≤ W / Real.log W; linarith only [hΦ_ge64]
  have hΦ_pos : 0 < Φ_W := by linarith only [hΦ_ge1]
  have hX0_pos : 0 < C_1 * W := mul_pos (by linarith only [hC1_ge4]) hW_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hm_ge1 : 1 ≤ m := by omega
  have hm_le : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
  have hm_le_W : (m : ℝ) ≤ W := by
    have hlog_le_W : Real.log W ≤ W := by
      have hsq := log_le_sqrt_of_one_le hW1
      have hsr : Real.sqrt W ≤ W := by
        have hm0 : 1 * Real.sqrt W ≤ Real.sqrt W * Real.sqrt W :=
          mul_le_mul_of_nonneg_right
            (by have := Real.sqrt_le_sqrt hW1; rwa [Real.sqrt_one] at this)
            (Real.sqrt_nonneg W)
        rwa [one_mul, Real.mul_self_sqrt hW_pos.le] at hm0
      exact hsq.trans hsr
    linarith only [hm_le, hlog_le_W]
  -- Bounds on J = Nat.sqrt A / (4 * m)
  have h8m_le_nsqrt : 8 * m + 1 ≤ Nat.sqrt A := by
    rw [Nat.le_sqrt]
    have hr : ((8 * m + 1 : ℕ) : ℝ) ≤ Real.sqrt (A : ℝ) := by
      push_cast
      linarith only [hm_le_W, hW1, hA_sqrt_big]
    have hA_nn : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
    have hsq := mul_self_le_mul_self (Nat.cast_nonneg _) hr
    rw [Real.mul_self_sqrt hA_nn] at hsq
    exact_mod_cast hsq
  have hJ_ge2 : 2 ≤ J := by
    dsimp only [J]
    have h2 : 4 * m * 2 ≤ Nat.sqrt A := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [h2])
  have hJ_ge1 : 1 ≤ J := by omega
  have hJ_le_A4 : J ≤ A / 4 := by
    have h1 : 4 * J ≤ 4 * m * J := by nlinarith only [hm_ge1]
    have h2 : 4 * m * J ≤ Nat.sqrt A := Nat.mul_div_le (Nat.sqrt A) (4 * m)
    have h3 : Nat.sqrt A ≤ A := Nat.sqrt_le_self A
    omega
  have hsqrtA_le_8WJ : Real.sqrt (A : ℝ) ≤ 8 * W * (J : ℝ) := by
    have hlt_succ : A < (Nat.sqrt A + 1) * (Nat.sqrt A + 1) := Nat.lt_succ_sqrt A
    have hsqrt_le_succ : Real.sqrt (A : ℝ) ≤ ((Nat.sqrt A + 1 : ℕ) : ℝ) := by
      have hr : (A : ℝ) ≤ ((Nat.sqrt A + 1 : ℕ) : ℝ) * ((Nat.sqrt A + 1 : ℕ) : ℝ) := by
        exact_mod_cast hlt_succ.le
      have hs := Real.sqrt_le_sqrt hr
      rwa [Real.sqrt_mul_self (Nat.cast_nonneg _)] at hs
    have hdiv_mod : Nat.sqrt A + 1 ≤ 4 * m * (J + 1) := by
      dsimp only [J]
      have h1 := Nat.div_add_mod (Nat.sqrt A) (4 * m)
      have h2 := Nat.mod_lt (Nat.sqrt A) (by omega : 0 < 4 * m)
      nlinarith
    have hnat_8mJ : Nat.sqrt A + 1 ≤ 8 * m * J := by nlinarith only [hdiv_mod, hJ_ge2]
    have hr_8mJ : ((Nat.sqrt A + 1 : ℕ) : ℝ) ≤ 8 * (m : ℝ) * (J : ℝ) := by
      exact_mod_cast hnat_8mJ
    calc
      Real.sqrt (A : ℝ) ≤ 8 * (m : ℝ) * (J : ℝ) := hsqrt_le_succ.trans hr_8mJ
      _ ≤ 8 * W * (J : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hm_le_W (Nat.cast_nonneg J)
          linarith only [hm]
  have hJ_ge_sqrtd : Real.sqrt (d : ℝ) / (16 * C_W * W) ≤ (J : ℝ) := by
    have hA_ge_d : (d : ℝ) / (2 * C_W) ≤ (A : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (d : ℝ) * (C_1 * W) ≤ H_x := (le_div_iff₀ hX0_pos).mp hd_le_ratio
      have hHx_nn : 0 ≤ H_x := (mul_nonneg hd_pos.le hX0_pos.le).trans h1
      have h2 : H_x / 2 ≤ (fieldExponent K : ℝ) * H_y := by
        calc
          H_x / 2 = 1 * (H_x / 2) := (one_mul _).symm
          _ ≤ (fieldExponent K : ℝ) * H_y :=
              mul_le_mul hM_rge1 hHy_ge_half (div_nonneg hHx_nn (by norm_num)) (by positivity)
      have h3 : H_x / 2 ≤ (A : ℝ) * (C_W * W) := h2.trans hA_lower
      have h4 : (d : ℝ) * (4 * W) ≤ H_x := by
        have : 4 * W ≤ C_1 * W := mul_le_mul_of_nonneg_right hC1_ge4 hW_pos.le
        exact (mul_le_mul_of_nonneg_left this hd_pos.le).trans h1
      have h5 : ((d : ℝ) * 2) * W ≤ ((A : ℝ) * (2 * C_W)) * W := by
        have ha : ((d : ℝ) * 2) * W = ((d : ℝ) * (4 * W)) / 2 := by ring
        have hb : (A : ℝ) * (C_W * W) ≤ ((A : ℝ) * (2 * C_W)) * W := by
          have : 0 ≤ (A : ℝ) * (C_W * W) :=
            mul_nonneg (Nat.cast_nonneg A) (mul_nonneg hCW_pos.le hW_pos.le)
          linarith only [this, show ((A : ℝ) * (2 * C_W)) * W = 2 * ((A : ℝ) * (C_W * W)) by ring]
        calc
          ((d : ℝ) * 2) * W = ((d : ℝ) * (4 * W)) / 2 := ha
          _ ≤ H_x / 2 := div_le_div_of_nonneg_right h4 (by norm_num)
          _ ≤ (A : ℝ) * (C_W * W) := h3
          _ ≤ ((A : ℝ) * (2 * C_W)) * W := hb
      exact le_of_mul_le_mul_right h5 hW_pos |> fun h => by linarith only [h]
    have hA_ge_sq : (d : ℝ) / ((2 * C_W) * (2 * C_W)) ≤ (A : ℝ) := by
      refine (div_le_div_of_nonneg_left hd_pos.le (by positivity) ?_).trans hA_ge_d
      nlinarith only [hCW_ge1]
    have hsqrt_d_le : Real.sqrt (d : ℝ) / (2 * C_W) ≤ Real.sqrt (A : ℝ) := by
      have hs := Real.sqrt_le_sqrt hA_ge_sq
      rw [Real.sqrt_div hd_pos.le, Real.sqrt_mul_self (by positivity)] at hs
      exact hs
    rw [div_le_iff₀ (by positivity)]
    have hcomb := hsqrt_d_le.trans hsqrtA_le_8WJ
    have hm := (div_le_iff₀ (by positivity : 0 < 2 * C_W)).mp hcomb
    linarith only [hm]
  have hJset_after_cancel :
      (J : ℝ) ≤
        (N_card : ℝ) *
          ((2 * B_0) ^ n * (m : ℝ) ^ s_card * ((544 * (L_bound + 2)) ^ n) *
            Real.exp G_net) := by
    have hm1 := mul_le_mul_of_nonneg_left hR_pow (Nat.cast_nonneg J)
    have hm2 :
        (J : ℝ) * (((2 * B_0) ^ n) * ((R_box : ℝ) ^ n)) =
          ((2 * B_0) ^ n) * ((J : ℝ) * ((R_box : ℝ) ^ n)) := by ring
    have hm3 := mul_le_mul_of_nonneg_left hJset_card_raw
      (pow_nonneg (by linarith only [hB0_pos] : 0 ≤ 2 * B_0) n)
    have hexp_split : Real.exp G_tot = Real.exp G_net * Real.exp (G_tot - G_net) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcomb :
        (J : ℝ) * Real.exp (G_tot - G_net) ≤
          ((N_card : ℝ) *
            ((2 * B_0) ^ n * (m : ℝ) ^ s_card * ((544 * (L_bound + 2)) ^ n) *
              Real.exp G_net)) *
            Real.exp (G_tot - G_net) := by
      calc
        (J : ℝ) * Real.exp (G_tot - G_net)
          ≤ (J : ℝ) * (((2 * B_0) ^ n) * ((R_box : ℝ) ^ n)) := hm1
        _ = ((2 * B_0) ^ n) * ((J : ℝ) * ((R_box : ℝ) ^ n)) := hm2
        _ ≤ ((2 * B_0) ^ n) *
              ((N_card : ℝ) *
                ((m : ℝ) ^ s_card * ((544 * (L_bound + 2)) ^ n) * Real.exp G_tot)) := hm3
        _ = ((N_card : ℝ) *
              ((2 * B_0) ^ n * (m : ℝ) ^ s_card * ((544 * (L_bound + 2)) ^ n) *
                Real.exp G_net)) *
              Real.exp (G_tot - G_net) := by
              rw [hexp_split]; ring
    exact le_of_mul_le_mul_right hcomb (Real.exp_pos _)
  have hAd_le : 1 + (A : ℝ) / (d : ℝ) ≤ 5 * C_H * C_1 * W := by
    have h1 : (A : ℝ) ≤ 2 * C_H * H_x := by
      calc
        (A : ℝ) ≤ C_H * H_y := hA_upper
        _ ≤ C_H * (2 * H_x) := mul_le_mul_of_nonneg_left hHy_le_two hCH_pos.le
        _ = 2 * C_H * H_x := by ring
    have h2 : H_x ≤ 2 * (C_1 * W) * (d : ℝ) := (div_le_iff₀ hd_pos).mp hHxd_hi
    have h3 : (A : ℝ) / (d : ℝ) ≤ 4 * C_H * C_1 * W := by
      rw [div_le_iff₀ hd_pos]
      calc
        (A : ℝ) ≤ 2 * C_H * H_x := h1
        _ ≤ 2 * C_H * (2 * (C_1 * W) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hCH_pos.le)
        _ = 4 * C_H * C_1 * W * (d : ℝ) := by ring
    have h4 : (1 : ℝ) ≤ C_H * C_1 * W := by
      have hCC : 1 ≤ C_H * C_1 :=
        one_le_mul_of_one_le_of_one_le hCH_ge1 (by linarith only [hC1_ge4])
      exact one_le_mul_of_one_le_of_one_le hCC hW1
    linarith only [h3, h4]
  have hLHS_le :
      131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)) * Real.log (d : ℝ) ≤
        (1310720 * C_H * C_1 * W ^ 7) * Real.sqrt (Real.sqrt (d : ℝ)) := by
    have hm6 : (m : ℝ) ^ 6 ≤ W ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_W 6
    have hlogd : Real.log (d : ℝ) ≤ 2 * Real.sqrt (Real.sqrt (d : ℝ)) :=
      log_le_two_mul_sqrt_sqrt (Nat.one_le_cast.mpr hd_ge1)
    have h1 : 131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)) ≤
        655360 * C_H * C_1 * W ^ 7 := by
      have hm_mul := mul_le_mul hm6 hAd_le (by positivity) (pow_nonneg hW_pos.le 6)
      linarith only [hm_mul]
    have hm2 := mul_le_mul h1 hlogd (Real.log_nonneg (Nat.one_le_cast.mpr hd_ge1)) (by positivity)
    linarith only [hm2]
  let Denom : ℝ :=
    (2 * B_0) ^ n * (m : ℝ) ^ s_card * ((544 * (L_bound + 2)) ^ n) * Real.exp G_net
  have hDenom_pos : 0 < Denom := by
    dsimp only [Denom]
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm_ge1)
    have : (0 : ℝ) < L_bound := by dsimp only [L_bound]; positivity
    positivity
  have hprod_exp :
      (16 * C_W * W) * (1310720 * C_H * C_1 * W ^ 7) * Denom ≤ Real.exp (C_s * Φ_W) := by
    have hf1 : 32 * C_W * W ≤ Real.exp ((16 * C_W + 17) * Φ_W) := by
      have h32CW : 32 * C_W ≤ Real.exp ((16 * C_W + 16) * Φ_W) := by
        have hle : 32 * C_W ≤ (16 * C_W + 16) * Φ_W := by nlinarith only [hCW_ge1, hΦ_ge64]
        exact (self_le_exp (32 * C_W)).trans (Real.exp_le_exp.mpr hle)
      calc
        32 * C_W * W ≤ Real.exp ((16 * C_W + 16) * Φ_W) * Real.exp Φ_W :=
          mul_le_mul h32CW hW_le_expΦ hW_pos.le (Real.exp_pos _).le
        _ = Real.exp ((16 * C_W + 17) * Φ_W) := by rw [← Real.exp_add]; congr 1; ring
    have hf2 :
        655360 * C_H * C_1 * W ^ 7 ≤ Real.exp ((655360 * C_H * C_1 + 7) * Φ_W) := by
      have hw7 : W ^ 7 ≤ Real.exp (7 * Φ_W) := by
        calc
          W ^ 7 ≤ (Real.exp Φ_W) ^ 7 := pow_le_pow_left₀ hW_pos.le hW_le_expΦ 7
          _ = Real.exp (7 * Φ_W) := by rw [← Real.exp_nat_mul]; norm_num
      have hpos_coef : 0 ≤ 655360 * C_H * C_1 := by positivity
      calc
        655360 * C_H * C_1 * W ^ 7
          ≤ Real.exp (655360 * C_H * C_1) * Real.exp (7 * Φ_W) :=
            mul_le_mul (self_le_exp _) hw7 (pow_nonneg hW_pos.le 7) (Real.exp_pos _).le
        _ = Real.exp (655360 * C_H * C_1 + 7 * Φ_W) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((655360 * C_H * C_1 + 7) * Φ_W) := by
            refine Real.exp_le_exp.mpr ?_
            have hle := le_mul_of_one_le_right hpos_coef hΦ_ge1
            linarith only [hle]
    have hf3 : (2 * B_0) ^ n ≤ Real.exp ((n_K * (2 * B_0)) * Φ_W) := by
      calc
        (2 * B_0) ^ n ≤ (Real.exp (2 * B_0)) ^ n :=
          pow_le_pow_left₀ (by linarith only [hB0_pos]) (self_le_exp _) n
        _ = Real.exp (n_K * (2 * B_0)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((n_K * (2 * B_0)) * Φ_W) :=
            Real.exp_le_exp.mpr
              (le_mul_of_one_le_right (mul_nonneg hn_rpos.le (by linarith only [hB0_pos])) hΦ_ge1)
    have hf4 : (m : ℝ) ^ s_card ≤ Real.exp (C_W * Φ_W) := hm_pow_le
    have hf5 : ((544 * (L_bound + 2)) ^ n) ≤ Real.exp ((n_K * (3000 * C_W)) * Φ_W) := by
      have hL_pos : 0 < L_bound := by dsimp only [L_bound]; positivity
      have hbase : 544 * (L_bound + 2) ≤ Real.exp ((3000 * C_W) * Φ_W) := by
        have h1 : 544 * (L_bound + 2) ≤ (2176 * C_W) * W := by
          have hL_eq : L_bound = 1 + C_W * W := rfl
          have h3 : 3 ≤ 3 * (C_W * W) :=
            le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hCW_ge1 hW1)
          rw [hL_eq]
          linarith only [h3]
        calc
          544 * (L_bound + 2) ≤ (2176 * C_W) * W := h1
          _ ≤ Real.exp (2176 * C_W) * Real.exp Φ_W :=
              mul_le_mul (self_le_exp _) hW_le_expΦ hW_pos.le (Real.exp_pos _).le
          _ = Real.exp (2176 * C_W + Φ_W) := (Real.exp_add _ _).symm
          _ ≤ Real.exp ((3000 * C_W) * Φ_W) := by
              refine Real.exp_le_exp.mpr ?_
              have ha : 2176 * C_W ≤ 2176 * C_W * Φ_W :=
                le_mul_of_one_le_right (by linarith only [hCW_pos]) hΦ_ge1
              have hb : Φ_W ≤ C_W * Φ_W :=
                le_mul_of_one_le_left (by linarith only [hΦ_ge1]) hCW_ge1
              have hCWΦ : 0 ≤ C_W * Φ_W := mul_nonneg hCW_pos.le hΦ_pos.le
              linarith only [ha, hb, hCWΦ]
      calc
        ((544 * (L_bound + 2)) ^ n) ≤ (Real.exp ((3000 * C_W) * Φ_W)) ^ n :=
          pow_le_pow_left₀ (by linarith only [hL_pos]) hbase n
        _ = Real.exp ((n_K * (3000 * C_W)) * Φ_W) := by
            rw [← Real.exp_nat_mul]; congr 1; dsimp only [n_K]; ring
    have hf6 : Real.exp G_net ≤ Real.exp (C_net * Φ_W) := by
      apply Real.exp_le_exp.mpr
      dsimp only [G_net, Φ_W]
      exact (mul_div_assoc C_net W (Real.log W)).le
    have hD_le :
        Denom ≤
          Real.exp ((n_K * (2 * B_0) + C_W + n_K * (3000 * C_W) + C_net) * Φ_W) := by
      dsimp only [Denom]
      have hm34 := mul_le_mul hf3 hf4 (by positivity) (Real.exp_pos _).le
      have hm345 := mul_le_mul hm34 hf5 (by positivity) (by positivity)
      have hm3456 := mul_le_mul hm345 hf6 (by positivity) (by positivity)
      refine hm3456.trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only []
    have hrewrite :
        (16 * C_W * W) * (1310720 * C_H * C_1 * W ^ 7) =
          (32 * C_W * W) * (655360 * C_H * C_1 * W ^ 7) := by ring
    rw [hrewrite]
    have hm12 := mul_le_mul hf1 hf2 (by positivity) (Real.exp_pos _).le
    have hall := mul_le_mul hm12 hD_le hDenom_pos.le (by positivity)
    refine hall.trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcoef :
        (16 * C_W + 17) + (655360 * C_H * C_1 + 7) +
          (n_K * (2 * B_0) + C_W + n_K * (3000 * C_W) + C_net) ≤ C_s := by
      have hd : C_s = (C_W + C_net + n_K * (2 * B_0 + 3000 * C_W) +
          655360 * C_H * C_1 + 16 * C_W + 32) + 10 := rfl
      linarith only [hd]
    have hmul := mul_le_mul_of_nonneg_right hcoef hΦ_pos.le
    linarith only [hmul]
  have hfourth_sq :
      Real.sqrt (d : ℝ) =
        Real.sqrt (Real.sqrt (d : ℝ)) * Real.sqrt (Real.sqrt (d : ℝ)) :=
    (Real.mul_self_sqrt (Real.sqrt_nonneg (d : ℝ))).symm
  have hkey :
      ((1310720 * C_H * C_1 * W ^ 7) * Real.sqrt (Real.sqrt (d : ℝ))) * Denom ≤ (J : ℝ) := by
    have h1 := hprod_exp.trans hfourth_d_ge
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.sqrt (d : ℝ)))
    rw [← hfourth_sq] at h2
    have h3 :
        ((1310720 * C_H * C_1 * W ^ 7) * Real.sqrt (Real.sqrt (d : ℝ))) * Denom =
          (((16 * C_W * W) * (1310720 * C_H * C_1 * W ^ 7) * Denom) *
            Real.sqrt (Real.sqrt (d : ℝ))) / (16 * C_W * W) := by
      field_simp [(by positivity : 16 * C_W * W ≠ 0)]
    rw [h3]
    exact (div_le_div_of_nonneg_right h2 (by positivity)).trans hJ_ge_sqrtd
  have hcard_ge := hkey.trans hJset_after_cancel
  exact ⟨hLHS_le.trans (le_of_mul_le_mul_right hcard_ge hDenom_pos), hJ_ge1, hJ_le_A4⟩


end TruthMines.AbcSingleCenterPadeBarrier
