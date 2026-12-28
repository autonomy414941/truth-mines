module

public import TruthMines.Results.TuranPowerSum.NewtonIdentities

/-!
# Rational First-Escape Extraction and Sublinear Harmonic Growth Bounds

At the rational escape threshold `r = 139/200 = 0.695` and target modulus `q = 101/200 = 0.505`:
1. Any normalized tuple `z : Fin n → ℂ` (`z_0 = 1`) with `max_{1 ≤ l ≤ n} ‖powerSum z l‖ ≤ q`
   admits a minimal first-escape index `k ∈ [2, n - 1]` where the increment projection
   `Re(b_k * conj(C_{k-1}))` drops strictly below `r * a_k * X_{k-1}`.
2. Pre-escape increments satisfy the quadratic radial excess bounds (`radial_R1_step`,
   `radial_direct_step`) and confine the normalized escape excess `t = X_{k-1} / A_{k-1} - r`
   to `(0, 1839/250000)`.
3. Telescoping `A_j / (j + 1)` and `A_j / cHarm j` (`cHarm j = ∏_{i=1}^j (1 + (2/3)/i)`)
   yields both the coarse linear and `α_0 = 2/3` sublinear upper bounds on `1 / k`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

open scoped BigOperators

/-! ### Exact Rational Parameters and Gate Inequalities -/

/-- Target power-sum modulus lower bound `q = 101/200 = 0.505`. -/
noncomputable abbrev qVal : ℝ := (101 : ℝ) / 200

/-- Rational escape cosine `r = 139/200 = 0.695`. -/
noncomputable abbrev rVal : ℝ := (139 : ℝ) / 200

/-- Baseline coherence floor `c = 193/200 = 0.965`. -/
noncomputable abbrev cVal : ℝ := (193 : ℝ) / 200

/-- Rational upper cap `T_max = 1839/250000` on the escape width `t = s - r`. -/
noncomputable abbrev tMaxVal : ℝ := (1839 : ℝ) / 250000

/-- Radial variance coefficient `ξ = (q^2 / r^2 - (1 - r^2)) / 2`. -/
noncomputable abbrev xiVal : ℝ := (qVal ^ 2 / rVal ^ 2 - (1 - rVal ^ 2)) / 2

/-- Radial defect-damping coefficient `κ = q^2 (1 + r) / r^2`. -/
noncomputable abbrev kapVal : ℝ := qVal ^ 2 * (1 + rVal) / rVal ^ 2

/-- Direct radial variance constant `P_0 = q^2 - r^2 (1 - r^2)`. -/
noncomputable abbrev P0Val : ℝ := qVal ^ 2 - rVal ^ 2 * (1 - rVal ^ 2)

theorem qVal_pos : 0 < qVal := by unfold qVal; norm_num
theorem rVal_pos : 0 < rVal := by unfold rVal; norm_num
theorem cVal_pos : 0 < cVal := by unfold cVal; norm_num
theorem qVal_lt_rVal : qVal < rVal := by unfold qVal rVal; norm_num
theorem rVal_lt_one : rVal < 1 := by unfold rVal; norm_num
theorem xiVal_pos : 0 < xiVal := by unfold xiVal qVal rVal; norm_num
theorem kapVal_pos : 0 < kapVal := by unfold kapVal qVal rVal; norm_num
theorem P0Val_pos : 0 < P0Val := by unfold P0Val qVal rVal; norm_num

/-- Gate 1: coarse coherence threshold `q^2 < 4 c^2 (1 - c^2)`. -/
theorem gate1_coherence : qVal ^ 2 < 4 * cVal ^ 2 * (1 - cVal ^ 2) := by
  unfold qVal cVal; norm_num

/-- Rational escape-width cap `q^2 < (r + T_max)^2 (1 - r^2)`. -/
theorem gate_escape_cap : qVal ^ 2 < (rVal + tMaxVal) ^ 2 * (1 - rVal ^ 2) := by
  unfold qVal rVal tMaxVal; norm_num

/-- Gate 2: coarse linear growth condition `P_0 ≤ (1 - r)^2`. -/
theorem gate2_coarse : P0Val ≤ (1 - rVal) ^ 2 := by
  unfold P0Val qVal rVal; norm_num

/-- Gate 3: sublinear `α_0 = 2/3` growth conditions. -/
theorem gate3_sublinear :
    P0Val ≤ (2 / 3 - rVal ^ 2) ^ 2 ∧ 1 / (2 / 3 - rVal ^ 2) ≤ (11 : ℝ) / 2 := by
  unfold P0Val qVal rVal; norm_num

/-- Gate 4: discrete Gronwall slope bound `11/36 + q^2 / (4 c) ≤ 2/5`. -/
theorem gate4_gronwall : (11 : ℝ) / 36 + qVal ^ 2 / (4 * cVal) ≤ 2 / 5 := by
  unfold qVal cVal; norm_num

/-! ### Pre-Escape Sequence Invariants and First-Escape Index -/

section EscapeExtraction

variable {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)

/-- Pre-escape defect `δ_j = X_j - r A_j`. -/
noncomputable def deltaSeq (j : ℕ) : ℝ :=
  XSeq hn z j - rVal * ASeq hn z j

/-- Stepwise increment projection excess `η_j = Re(b_j conj(C_{j-1})) / X_{j-1} - r a_j`. -/
noncomputable def etaSeq (j : ℕ) : ℝ :=
  (bSeq hn z j * star (CSeq hn z (j - 1))).re / XSeq hn z (j - 1) - rVal * aSeq hn z j

theorem aSeq_nonneg (j : ℕ) : 0 ≤ aSeq hn z j := norm_nonneg _
theorem XSeq_nonneg (j : ℕ) : 0 ≤ XSeq hn z j := norm_nonneg _
theorem aSeq_card : aSeq hn z n = 0 := by simp [aSeq, bSeq_card]

theorem ASeq_ge_one (j : ℕ) : 1 ≤ ASeq hn z j := by
  induction j with
  | zero => rw [ASeq_zero]
  | succ m ih => rw [ASeq_succ]; linarith [aSeq_nonneg hn z (m + 1)]

theorem ASeq_pos (j : ℕ) : 0 < ASeq hn z j :=
  lt_of_lt_of_le zero_lt_one (ASeq_ge_one hn z j)

theorem norm_N1_le (hz0 : z ⟨0, hn⟩ = 1)
    (hS : ∀ l ∈ Finset.Icc 1 n, ‖powerSum z l‖ ≤ qVal)
    {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    ‖CSeq hn z (l - 1) - (l : ℂ) * bSeq hn z l‖ ≤ qVal * ASeq hn z (l - 1) := by
  rw [biro_newton_first hn z hz0 hl1]
  have h1 : ‖∑ j ∈ Finset.range l, bSeq hn z j * powerSum z (l - j)‖ ≤
      ∑ j ∈ Finset.range l, ‖bSeq hn z j * powerSum z (l - j)‖ := norm_sum_le _ _
  have h2 : ∑ j ∈ Finset.range l, ‖bSeq hn z j * powerSum z (l - j)‖ ≤
      ∑ j ∈ Finset.range l, aSeq hn z j * qVal := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    have hjl : j < l := Finset.mem_range.1 hj
    exact mul_le_mul_of_nonneg_left
      (hS (l - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (aSeq_nonneg hn z j)
  have h3 : ∑ j ∈ Finset.range l, aSeq hn z j * qVal = qVal * ASeq hn z (l - 1) := by
    rw [← Finset.sum_mul, mul_comm]; unfold ASeq; rw [show l - 1 + 1 = l by omega]
  linarith

theorem norm_N2_le (hz0 : z ⟨0, hn⟩ = 1)
    (hS : ∀ l ∈ Finset.Icc 1 n, ‖powerSum z l‖ ≤ qVal)
    {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    ‖2 * USeq hn z l - (l : ℂ) * CSeq hn z l‖ ≤ qVal * VSeq hn z l := by
  rw [biro_newton_second hn z hz0 l hl1]
  have h1 : ‖∑ j ∈ Finset.range l, CSeq hn z j * powerSum z (l - j)‖ ≤
      ∑ j ∈ Finset.range l, ‖CSeq hn z j * powerSum z (l - j)‖ := norm_sum_le _ _
  have h2 : ∑ j ∈ Finset.range l, ‖CSeq hn z j * powerSum z (l - j)‖ ≤
      ∑ j ∈ Finset.range l, XSeq hn z j * qVal := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    have hjl : j < l := Finset.mem_range.1 hj
    exact mul_le_mul_of_nonneg_left
      (hS (l - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (XSeq_nonneg hn z j)
  have h3 : ∑ j ∈ Finset.range l, XSeq hn z j * qVal = qVal * VSeq hn z l := by
    rw [← Finset.sum_mul, mul_comm]; rfl
  linarith

theorem XSeq_mul_ge_proj (j : ℕ) :
    XSeq hn z j ^ 2 + (bSeq hn z (j + 1) * star (CSeq hn z j)).re ≤
      XSeq hn z (j + 1) * XSeq hn z j := by
  have hre : (CSeq hn z (j + 1) * star (CSeq hn z j)).re ≤
      ‖CSeq hn z (j + 1) * star (CSeq hn z j)‖ := Complex.re_le_norm _
  rw [norm_mul, norm_star] at hre
  have hmul : CSeq hn z (j + 1) * star (CSeq hn z j) =
      CSeq hn z j * star (CSeq hn z j) + bSeq hn z (j + 1) * star (CSeq hn z j) := by
    rw [CSeq_succ, add_mul]
  rw [hmul, Complex.add_re] at hre
  have hself : (CSeq hn z j * star (CSeq hn z j)).re = XSeq hn z j ^ 2 := by
    have h1 := Complex.mul_conj (CSeq hn z j)
    have h2 : star (CSeq hn z j) = (starRingEnd ℂ) (CSeq hn z j) := rfl
    rw [h2, h1, Complex.ofReal_re, Complex.normSq_eq_norm_sq]; rfl
  rw [hself] at hre; exact hre

theorem complex_norm_sub_nat_sq (C b : ℂ) (l : ℕ) :
    ‖C - (l : ℂ) * b‖ ^ 2 = ‖C‖ ^ 2 + (l : ℝ) ^ 2 * ‖b‖ ^ 2 - 2 * (l : ℝ) * (b * star C).re := by
  have h1 : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1, h1, h1]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem prefix_invariants (m : ℕ)
    (hpre : ∀ i, 1 ≤ i → i ≤ m →
      rVal * aSeq hn z i * XSeq hn z (i - 1) ≤ (bSeq hn z i * star (CSeq hn z (i - 1))).re) :
    ∀ j ≤ m,
      1 - rVal ≤ deltaSeq hn z j ∧
      0 < XSeq hn z j ∧
      qVal * ASeq hn z j < XSeq hn z j ∧
      (∀ i, 1 ≤ i → i ≤ j →
        0 ≤ etaSeq hn z i ∧
        XSeq hn z (i - 1) ≤ XSeq hn z i ∧
        etaSeq hn z i ≤ deltaSeq hn z i - deltaSeq hn z (i - 1)) := by
  intro j hjm
  induction j with
  | zero =>
    have hd0 : deltaSeq hn z 0 = 1 - rVal := by unfold deltaSeq; rw [XSeq_zero, ASeq_zero, mul_one]
    have hq1 : qVal < 1 := lt_trans qVal_lt_rVal rVal_lt_one
    refine ⟨by linarith, by rw [XSeq_zero]; norm_num, by rw [XSeq_zero, ASeq_zero, mul_one]; linarith, ?_⟩
    intro i hi1 hi0; omega
  | succ p ih =>
    obtain ⟨hd_p, hX_p, _, hstep_p⟩ := ih (by omega)
    have hp1 : rVal * aSeq hn z (p + 1) * XSeq hn z p ≤
        (bSeq hn z (p + 1) * star (CSeq hn z p)).re := hpre (p + 1) (by omega) hjm
    have heta_nn : 0 ≤ etaSeq hn z (p + 1) := by
      unfold etaSeq; simp only [Nat.add_sub_cancel]; rw [sub_nonneg, le_div_iff₀ hX_p]; linarith
    have hproj := XSeq_mul_ge_proj hn z p
    have hX_diff : rVal * aSeq hn z (p + 1) + etaSeq hn z (p + 1) ≤ XSeq hn z (p + 1) - XSeq hn z p := by
      have hdiv : XSeq hn z p + (bSeq hn z (p + 1) * star (CSeq hn z p)).re / XSeq hn z p ≤
          XSeq hn z (p + 1) := by
        rw [← mul_le_mul_iff_left₀ hX_p, add_mul, div_mul_cancel₀ _ hX_p.ne']; linarith
      unfold etaSeq; simp only [Nat.add_sub_cancel]; linarith
    have hdel_step : etaSeq hn z (p + 1) ≤ deltaSeq hn z (p + 1) - deltaSeq hn z p := by
      unfold deltaSeq; rw [ASeq_succ]; linarith
    have hX_inc : XSeq hn z p ≤ XSeq hn z (p + 1) := by
      have hr_nn : 0 ≤ rVal * aSeq hn z (p + 1) := mul_nonneg rVal_pos.le (aSeq_nonneg hn z _)
      linarith
    have hd_succ : 1 - rVal ≤ deltaSeq hn z (p + 1) := by linarith
    have hq_succ : qVal * ASeq hn z (p + 1) < XSeq hn z (p + 1) := by
      have hA1 : 0 < ASeq hn z (p + 1) := ASeq_pos hn z (p + 1)
      have h1 : deltaSeq hn z (p + 1) = XSeq hn z (p + 1) - rVal * ASeq hn z (p + 1) := rfl
      have h2 : qVal * ASeq hn z (p + 1) < rVal * ASeq hn z (p + 1) :=
        mul_lt_mul_of_pos_right qVal_lt_rVal hA1
      linarith [rVal_lt_one]
    refine ⟨hd_succ, lt_of_lt_of_le hX_p hX_inc, hq_succ, ?_⟩
    intro i hi1 hip
    by_cases hlt : i ≤ p
    · exact hstep_p i hi1 hlt
    · have hieq : i = p + 1 := by omega
      subst hieq; simpa only [Nat.add_sub_cancel] using ⟨heta_nn, hX_inc, hdel_step⟩

private theorem radial_base_bound {j : ℕ}
    (hXj1_pos : 0 < XSeq hn z (j - 1))
    (hN1j : ‖CSeq hn z (j - 1) - (j : ℂ) * bSeq hn z j‖ ≤ qVal * ASeq hn z (j - 1)) :
    ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
      qVal ^ 2 * ASeq hn z (j - 1) ^ 2 - (1 - rVal ^ 2) * XSeq hn z (j - 1) ^ 2 +
        2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j := by
  have hsq := complex_norm_sub_nat_sq (CSeq hn z (j - 1)) (bSeq hn z j) j
  have hN1sq : ‖CSeq hn z (j - 1) - (j : ℂ) * bSeq hn z j‖ ^ 2 ≤ (qVal * ASeq hn z (j - 1)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hN1j 2
  have hproj_eq : (bSeq hn z j * star (CSeq hn z (j - 1))).re =
      XSeq hn z (j - 1) * (rVal * aSeq hn z j + etaSeq hn z j) := by
    unfold etaSeq; field_simp [hXj1_pos.ne']; ring
  rw [hproj_eq] at hsq
  change ‖CSeq hn z (j - 1) - (j : ℂ) * bSeq hn z j‖ ^ 2 =
      XSeq hn z (j - 1) ^ 2 + (j : ℝ) ^ 2 * aSeq hn z j ^ 2 -
        2 * (j : ℝ) * (XSeq hn z (j - 1) * (rVal * aSeq hn z j + etaSeq hn z j)) at hsq
  rw [hsq, mul_pow] at hN1sq
  linear_combination hN1sq

theorem radial_R1_step {j : ℕ}
    (hXj1_pos : 0 < XSeq hn z (j - 1))
    (hdel_ge : 1 - rVal ≤ deltaSeq hn z (j - 1))
    (hN1j : ‖CSeq hn z (j - 1) - (j : ℂ) * bSeq hn z j‖ ≤ qVal * ASeq hn z (j - 1)) :
    ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
      2 * xiVal * XSeq hn z (j - 1) - kapVal * deltaSeq hn z (j - 1) +
        2 * (j : ℝ) * etaSeq hn z j := by
  have hrad := radial_base_bound hn z hXj1_pos hN1j
  have hA_eq : ASeq hn z (j - 1) = (XSeq hn z (j - 1) - deltaSeq hn z (j - 1)) / rVal := by
    unfold deltaSeq; field_simp [rVal_pos.ne']; ring
  have hdel_nn : 0 ≤ deltaSeq hn z (j - 1) := by linarith [rVal_lt_one]
  have hdel_ub : deltaSeq hn z (j - 1) ≤ (1 - rVal) * XSeq hn z (j - 1) := by
    unfold deltaSeq
    have h1 := XSeq_le_ASeq hn z (j - 1)
    nlinarith [rVal_pos]
  have hA_bound : ASeq hn z (j - 1) ^ 2 ≤
      (XSeq hn z (j - 1) ^ 2 - (1 + rVal) * deltaSeq hn z (j - 1) * XSeq hn z (j - 1)) / rVal ^ 2 := by
    rw [hA_eq, div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos rVal_pos)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hdel_nn (sub_nonpos.2 hdel_ub)]
  rw [div_le_iff₀ hXj1_pos]
  have hmul := mul_le_mul_of_nonneg_left hA_bound (sq_nonneg qVal)
  have hrhs : (2 * xiVal * XSeq hn z (j - 1) - kapVal * deltaSeq hn z (j - 1) +
      2 * (j : ℝ) * etaSeq hn z j) * XSeq hn z (j - 1) =
      qVal ^ 2 * ((XSeq hn z (j - 1) ^ 2 - (1 + rVal) * deltaSeq hn z (j - 1) * XSeq hn z (j - 1)) / rVal ^ 2) -
        (1 - rVal ^ 2) * XSeq hn z (j - 1) ^ 2 + 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j := by
    unfold xiVal kapVal; field_simp [rVal_pos.ne']; ring
  rw [hrhs]
  exact hrad.trans (by linear_combination hmul)

theorem radial_direct_step {j : ℕ}
    (hXj1_pos : 0 < XSeq hn z (j - 1))
    (hdel_ge : 1 - rVal ≤ deltaSeq hn z (j - 1))
    (hN1j : ‖CSeq hn z (j - 1) - (j : ℂ) * bSeq hn z j‖ ≤ qVal * ASeq hn z (j - 1)) :
    ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
      P0Val * ASeq hn z (j - 1) ^ 2 + 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j := by
  have hrad := radial_base_bound hn z hXj1_pos hN1j
  have hXge : rVal * ASeq hn z (j - 1) ≤ XSeq hn z (j - 1) := by
    unfold deltaSeq at hdel_ge; linarith [rVal_lt_one]
  have hX2 : rVal ^ 2 * ASeq hn z (j - 1) ^ 2 ≤ XSeq hn z (j - 1) ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg rVal_pos.le (ASeq_pos hn z _).le) hXge 2
    simpa [mul_pow] using h1
  have h1mr2 : 0 ≤ 1 - rVal ^ 2 := by unfold rVal; norm_num
  have hsub := mul_le_mul_of_nonneg_left hX2 h1mr2
  unfold P0Val
  linarith

/-- Bundle of verified invariants at the first-escape index `k` (`r = 139/200`, `q = 101/200`). -/
structure EscapeData where
  hz0 : z ⟨0, hn⟩ = 1
  hS : ∀ l ∈ Finset.Icc 1 n, ‖powerSum z l‖ ≤ qVal
  k : ℕ
  hk2 : 2 ≤ k
  hk_le : k ≤ n - 1
  hmin : ∀ i, 1 ≤ i → i < k →
    rVal * aSeq hn z i * XSeq hn z (i - 1) ≤ (bSeq hn z i * star (CSeq hn z (i - 1))).re
  hre_pos : 0 < (bSeq hn z k * star (CSeq hn z (k - 1))).re
  hkesc : (bSeq hn z k * star (CSeq hn z (k - 1))).re < rVal * aSeq hn z k * XSeq hn z (k - 1)
  hak_pos : 0 < aSeq hn z k
  hXpos : ∀ j < k, 0 < XSeq hn z j
  hXmono : ∀ j, 1 ≤ j → j < k → XSeq hn z (j - 1) ≤ XSeq hn z j
  hdel : ∀ j < k, 1 - rVal ≤ deltaSeq hn z j ∧ deltaSeq hn z j ≤ deltaSeq hn z (k - 1)
  heta_nn : ∀ j, 1 ≤ j → j < k → 0 ≤ etaSeq hn z j
  heta_le_diff : ∀ j, 1 ≤ j → j < k → etaSeq hn z j ≤ deltaSeq hn z j - deltaSeq hn z (j - 1)
  ht_pos : 0 < XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal
  hs_cap : (1 - rVal ^ 2) * (XSeq hn z (k - 1) / ASeq hn z (k - 1)) ^ 2 < qVal ^ 2
  ht_lt_max : XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal < tMaxVal
  hR1 : ∀ j, 1 ≤ j → j < k →
    ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
      2 * xiVal * XSeq hn z (j - 1) - kapVal * deltaSeq hn z (j - 1) + 2 * (j : ℝ) * etaSeq hn z j
  hRad : ∀ j, 1 ≤ j → j < k →
    ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
      P0Val * ASeq hn z (j - 1) ^ 2 + 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j

/-- First-escape extraction theorem at rational `r = 139/200`. -/
theorem nonempty_escapeData (hz0 : z ⟨0, hn⟩ = 1)
    (hS : ∀ l ∈ Finset.Icc 1 n, ‖powerSum z l‖ ≤ qVal) :
    Nonempty (EscapeData hn z) := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have h1 := hS 1 (Finset.mem_Icc.2 ⟨le_rfl, le_rfl⟩)
    have hps : powerSum z 1 = 1 := by unfold powerSum; rw [Fin.sum_univ_one, pow_one]; exact hz0
    rw [hps, norm_one] at h1; unfold qVal at h1; norm_num at h1
  have hex : ∃ m, 1 ≤ m ∧ m ≤ n ∧
      ¬ (rVal * aSeq hn z m * XSeq hn z (m - 1) ≤ (bSeq hn z m * star (CSeq hn z (m - 1))).re) := by
    by_contra hall; push Not at hall
    have hpre := prefix_invariants hn z n (fun i h1 h2 => hall i h1 h2) (n - 1) (by omega)
    have hN1 := norm_N1_le hn z hz0 hS (l := n) (by omega) le_rfl
    rw [bSeq_card, mul_zero, sub_zero] at hN1
    have hq_lt : qVal * ASeq hn z (n - 1) < XSeq hn z (n - 1) := hpre.2.2.1
    unfold XSeq at hq_lt; linarith
  classical
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk1 : 1 ≤ k := hk_spec.1
  have hkn : k ≤ n := hk_spec.2.1
  have hkesc : (bSeq hn z k * star (CSeq hn z (k - 1))).re < rVal * aSeq hn z k * XSeq hn z (k - 1) :=
    lt_of_not_ge hk_spec.2.2
  have hmin : ∀ i, 1 ≤ i → i < k →
      rVal * aSeq hn z i * XSeq hn z (i - 1) ≤ (bSeq hn z i * star (CSeq hn z (i - 1))).re := by
    intro i hi1 hik; by_contra hnot; exact Nat.find_min hex hik ⟨hi1, by omega, hnot⟩
  have hinv := prefix_invariants hn z (k - 1) (fun i hi1 hik1 => hmin i hi1 (by omega))
  have hinv_k1 := hinv (k - 1) le_rfl
  have hN1k := norm_N1_le hn z hz0 hS hk1 hkn
  have hak_pos : 0 < aSeq hn z k := by
    have htri : XSeq hn z (k - 1) - (k : ℝ) * aSeq hn z k ≤
        ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ := by
      have h1 := norm_sub_norm_le (CSeq hn z (k - 1)) ((k : ℂ) * bSeq hn z k)
      rw [norm_mul, Complex.norm_natCast] at h1; exact h1
    have hka : 0 < (k : ℝ) * aSeq hn z k := by linarith [hinv_k1.2.2.1]
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact pos_of_mul_pos_right hka hkR.le
  have hk_le_nm1 : k ≤ n - 1 := by
    by_contra hgt; have hkeq : k = n := by omega
    rw [hkeq, aSeq_card] at hak_pos; linarith
  have hre_pos : 0 < (bSeq hn z k * star (CSeq hn z (k - 1))).re := by
    by_contra hle; push Not at hle
    have hsq := complex_norm_sub_nat_sq (CSeq hn z (k - 1)) (bSeq hn z k) k
    have hkR : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have h2l : 2 * (k : ℝ) * (bSeq hn z k * star (CSeq hn z (k - 1))).re ≤ 0 := by nlinarith
    have hge : XSeq hn z (k - 1) ^ 2 ≤ ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 := by
      change ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 =
          XSeq hn z (k - 1) ^ 2 + (k : ℝ) ^ 2 * aSeq hn z k ^ 2 -
            2 * (k : ℝ) * (bSeq hn z k * star (CSeq hn z (k - 1))).re at hsq
      nlinarith [sq_nonneg ((k : ℝ) * aSeq hn z k)]
    have hN1sq := pow_le_pow_left₀ (norm_nonneg _) hN1k 2
    nlinarith [hinv_k1.2.2.1, mul_nonneg qVal_pos.le (ASeq_pos hn z (k - 1)).le]
  have hcap_X : (1 - rVal ^ 2) * XSeq hn z (k - 1) ^ 2 < qVal ^ 2 * ASeq hn z (k - 1) ^ 2 := by
    set u := (bSeq hn z k * star (CSeq hn z (k - 1))).re
    set v := (bSeq hn z k * star (CSeq hn z (k - 1))).im
    have huv : u ^ 2 + v ^ 2 = aSeq hn z k ^ 2 * XSeq hn z (k - 1) ^ 2 := by
      have h1 : ‖bSeq hn z k * star (CSeq hn z (k - 1))‖ ^ 2 = u ^ 2 + v ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [norm_mul, norm_star, mul_pow] at h1; exact h1.symm
    have hu_sq : u ^ 2 < rVal ^ 2 * (aSeq hn z k ^ 2 * XSeq hn z (k - 1) ^ 2) := by
      have h1 : u ^ 2 < (rVal * aSeq hn z k * XSeq hn z (k - 1)) ^ 2 := sq_lt_sq' (by linarith) hkesc
      linarith [show (rVal * aSeq hn z k * XSeq hn z (k - 1)) ^ 2 =
        rVal ^ 2 * (aSeq hn z k ^ 2 * XSeq hn z (k - 1) ^ 2) by ring]
    have hv_sq : (1 - rVal ^ 2) * (aSeq hn z k ^ 2 * XSeq hn z (k - 1) ^ 2) < v ^ 2 := by linarith
    have hsq := complex_norm_sub_nat_sq (CSeq hn z (k - 1)) (bSeq hn z k) k
    have halg : ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 * aSeq hn z k ^ 2 =
        ((k : ℝ) * aSeq hn z k ^ 2 - u) ^ 2 + v ^ 2 := by
      change ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 =
          XSeq hn z (k - 1) ^ 2 + (k : ℝ) ^ 2 * aSeq hn z k ^ 2 - 2 * (k : ℝ) * u at hsq
      rw [hsq]; nlinarith
    have hgt : (1 - rVal ^ 2) * XSeq hn z (k - 1) ^ 2 * aSeq hn z k ^ 2 <
        ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 * aSeq hn z k ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) * aSeq hn z k ^ 2 - u)]
    have hgt2 : (1 - rVal ^ 2) * XSeq hn z (k - 1) ^ 2 < ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 :=
      lt_of_mul_lt_mul_right hgt (sq_pos_of_pos hak_pos).le
    have hN1sq := pow_le_pow_left₀ (norm_nonneg _) hN1k 2
    linarith [show (qVal * ASeq hn z (k - 1)) ^ 2 = qVal ^ 2 * ASeq hn z (k - 1) ^ 2 by ring]
  have hA_pos : 0 < ASeq hn z (k - 1) := ASeq_pos hn z (k - 1)
  have ht_pos : 0 < XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal := by
    rw [sub_pos, lt_div_iff₀ hA_pos]
    have hd := hinv_k1.1; unfold deltaSeq at hd; linarith [rVal_lt_one]
  have hs_cap : (1 - rVal ^ 2) * (XSeq hn z (k - 1) / ASeq hn z (k - 1)) ^ 2 < qVal ^ 2 := by
    have hAp2 : 0 < ASeq hn z (k - 1) ^ 2 := sq_pos_of_pos hA_pos
    rw [div_pow (XSeq hn z (k - 1)) (ASeq hn z (k - 1)) 2, ← mul_div_assoc, div_lt_iff₀ hAp2]
    exact hcap_X
  have ht_lt_max : XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal < tMaxVal := by
    have hcap := gate_escape_cap
    have h1mr2 : 0 < 1 - rVal ^ 2 := by unfold rVal; norm_num
    have hsq_lt : (XSeq hn z (k - 1) / ASeq hn z (k - 1)) ^ 2 < (rVal + tMaxVal) ^ 2 := by
      nlinarith
    have hrt_nn : 0 ≤ rVal + tMaxVal := by unfold rVal tMaxVal; norm_num
    have hs_lt : XSeq hn z (k - 1) / ASeq hn z (k - 1) < rVal + tMaxVal :=
      lt_of_pow_lt_pow_left₀ 2 hrt_nn hsq_lt
    linarith
  have hk2 : 2 ≤ k := by
    by_contra hlt; have hk_eq : k = 1 := by omega
    rw [hk_eq] at hs_cap
    simp only [Nat.sub_self, XSeq_zero, ASeq_zero, div_one, one_pow, mul_one] at hs_cap
    unfold rVal qVal at hs_cap; norm_num at hs_cap
  have hdel_mono : ∀ a b, a ≤ b → b < k → deltaSeq hn z a ≤ deltaSeq hn z b := by
    intro a b hab hbk; induction b with
    | zero => rw [show a = 0 by omega]
    | succ m ih =>
      by_cases hle : a ≤ m
      · have h1 := ih hle (by omega)
        have hstep := (hinv (m + 1) (by omega)).2.2.2 (m + 1) (by omega) le_rfl
        have hnn := ((hinv (m + 1) (by omega)).2.2.2 (m + 1) (by omega) le_rfl).1
        simp only [Nat.add_sub_cancel] at hstep; linarith
      · rw [show a = m + 1 by omega]
  exact ⟨⟨hz0, hS, k, hk2, hk_le_nm1, hmin, hre_pos, hkesc, hak_pos,
    fun j hjk => (hinv j (by omega)).2.1,
    fun j hj1 hjk => ((hinv j (by omega)).2.2.2 j hj1 le_rfl).2.1,
    fun j hjk => ⟨(hinv j (by omega)).1, hdel_mono j (k - 1) (by omega) (by omega)⟩,
    fun j hj1 hjk => ((hinv j (by omega)).2.2.2 j hj1 le_rfl).1,
    fun j hj1 hjk => ((hinv j (by omega)).2.2.2 j hj1 le_rfl).2.2,
    ht_pos, hs_cap, ht_lt_max,
    fun j hj1 hjk => radial_R1_step hn z (hinv (j - 1) (by omega)).2.1 (hinv (j - 1) (by omega)).1
      (norm_N1_le hn z hz0 hS hj1 (by omega)),
    fun j hj1 hjk => radial_direct_step hn z (hinv (j - 1) (by omega)).2.1 (hinv (j - 1) (by omega)).1
      (norm_N1_le hn z hz0 hS hj1 (by omega))⟩⟩

end EscapeExtraction

/-! ### Sublinear `α_0 = 2/3` Harmonic Product and `1 / k` Growth Bounds -/

/-- Harmonic product `cHarm m = ∏_{i=1}^m (1 + (2/3)/i)`. -/
noncomputable def cHarm : ℕ → ℝ
  | 0 => 1
  | m + 1 => cHarm m * (1 + (2 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ))

theorem cHarm_succ (m : ℕ) :
    cHarm (m + 1) = cHarm m * (1 + (2 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ)) := rfl

theorem cHarm_pos : ∀ m, 0 < cHarm m
  | 0 => by simp [cHarm]
  | m + 1 => by rw [cHarm_succ]; exact mul_pos (cHarm_pos m) (by positivity)

private theorem cHarm_step_cube_le (i : ℕ) (hi : 1 ≤ i) :
    ((3 * (i : ℝ) + 2) / (3 * (i : ℝ))) ^ 3 ≤
      ((3 * (i : ℝ) + 2) / (3 * (i : ℝ) - 1)) ^ 2 := by
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h1 : (0 : ℝ) < 3 * (i : ℝ) := by linarith
  have h2 : (0 : ℝ) < 3 * (i : ℝ) - 1 := by linarith
  have hdiff : ((3 * (i : ℝ) + 2) / (3 * (i : ℝ) - 1)) ^ 2 -
      ((3 * (i : ℝ) + 2) / (3 * (i : ℝ))) ^ 3 =
      (3 * (i : ℝ) + 2) ^ 2 * (9 * (i : ℝ) - 2) / ((3 * (i : ℝ) - 1) ^ 2 * (3 * (i : ℝ)) ^ 3) := by
    field_simp [h1.ne', h2.ne']; ring
  have hnn : 0 ≤ (3 * (i : ℝ) + 2) ^ 2 * (9 * (i : ℝ) - 2) /
      ((3 * (i : ℝ) - 1) ^ 2 * (3 * (i : ℝ)) ^ 3) := by
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg _) (by linarith)
    · positivity
  linarith

theorem cHarm_quot_cube_le {j m : ℕ} (hjm : j ≤ m) :
    (cHarm m / cHarm j) ^ 3 ≤ ((3 * (m : ℝ) + 2) / (3 * (j : ℝ) + 2)) ^ 2 := by
  induction m with
  | zero =>
    rw [show j = 0 by omega]
    simp [cHarm]
  | succ p ih =>
    by_cases hle : j ≤ p
    · have hih := ih hle
      have hp1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le p))
      have h3p : (0 : ℝ) < 3 * ((p + 1 : ℕ) : ℝ) := by linarith
      have hfac_eq : 1 + (2 / 3 : ℝ) / ((p + 1 : ℕ) : ℝ) =
          (3 * ((p + 1 : ℕ) : ℝ) + 2) / (3 * ((p + 1 : ℕ) : ℝ)) := by
        field_simp [h3p.ne']
      have hstep := cHarm_step_cube_le (p + 1) (by omega)
      have h3p_sub : 3 * ((p + 1 : ℕ) : ℝ) - 1 = 3 * (p : ℝ) + 2 := by push_cast; ring
      rw [cHarm_succ, hfac_eq, mul_div_right_comm, mul_pow]
      calc (cHarm p / cHarm j) ^ 3 * ((3 * ((p + 1 : ℕ) : ℝ) + 2) / (3 * ((p + 1 : ℕ) : ℝ))) ^ 3
          ≤ ((3 * (p : ℝ) + 2) / (3 * (j : ℝ) + 2)) ^ 2 *
              ((3 * ((p + 1 : ℕ) : ℝ) + 2) / (3 * ((p + 1 : ℕ) : ℝ) - 1)) ^ 2 :=
            mul_le_mul hih hstep (by positivity) (by positivity)
        _ = ((3 * ((p + 1 : ℕ) : ℝ) + 2) / (3 * (j : ℝ) + 2)) ^ 2 := by
            rw [h3p_sub]
            have hden1 : (3 * (p : ℝ) + 2) ≠ 0 := by positivity
            have hden2 : (3 * (j : ℝ) + 2) ≠ 0 := by positivity
            field_simp [hden1, hden2]
    · rw [show j = p + 1 by omega]
      rw [div_self (cHarm_pos (p + 1)).ne', div_self (by positivity)]
      norm_num

theorem cHarm_cube_le_four_thirds (k : ℕ) (hk : 1 ≤ k) :
    (cHarm (k - 1)) ^ 3 ≤ (4 / 3 : ℝ) ^ 3 * (k : ℝ) ^ 2 := by
  have h0 := cHarm_quot_cube_le (j := 0) (m := k - 1) (Nat.zero_le _)
  simp only [cHarm, div_one, Nat.cast_zero, mul_zero, zero_add] at h0
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnum : 3 * ((k - 1 : ℕ) : ℝ) + 2 = 3 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [hnum] at h0
  have h1 : ((3 * (k : ℝ) - 1) / 2) ^ 2 ≤ (9 / 4 : ℝ) * (k : ℝ) ^ 2 := by nlinarith
  have h2 : (9 / 4 : ℝ) * (k : ℝ) ^ 2 ≤ (4 / 3 : ℝ) ^ 3 * (k : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (k : ℝ)]
  exact h0.trans (h1.trans h2)

theorem cHarm_ratio_mono (m : ℕ) :
    (cHarm m) ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (cHarm (m + 1)) ^ 3 / ((m + 2 : ℕ) : ℝ) ^ 2 := by
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have h1p : (1 + 1 / ((m + 1 : ℕ) : ℝ)) = ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hm1.ne']; ring
  have hdiff : (1 + (2 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 3 - (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ 2 =
      (9 * ((m + 1 : ℕ) : ℝ) + 8) / (27 * ((m + 1 : ℕ) : ℝ) ^ 3) := by
    field_simp [hm1.ne']; ring
  have hfac : 1 ≤ (1 + (2 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 3 / (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [one_le_div (by positivity)]
    have : 0 ≤ (9 * ((m + 1 : ℕ) : ℝ) + 8) / (27 * ((m + 1 : ℕ) : ℝ) ^ 3) := by positivity
    linarith
  have hratio : (cHarm (m + 1)) ^ 3 / ((m + 2 : ℕ) : ℝ) ^ 2 =
      ((cHarm m) ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 2) *
        ((1 + (2 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 3 / (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ 2) := by
    rw [cHarm_succ, h1p, mul_pow]; field_simp [hm1.ne', hm2.ne']
  rw [hratio]
  nlinarith [div_nonneg (pow_nonneg (cHarm_pos m).le 3) (sq_nonneg ((m + 1 : ℕ) : ℝ))]

theorem cHarm_ratio_le_of_le {a b : ℕ} (hab : a ≤ b) :
    (cHarm a) ^ 3 / ((a + 1 : ℕ) : ℝ) ^ 2 ≤ (cHarm b) ^ 3 / ((b + 1 : ℕ) : ℝ) ^ 2 := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ p ih =>
    by_cases hle : a ≤ p
    · exact (ih hle).trans (cHarm_ratio_mono p)
    · rw [show a = p + 1 by omega]

private theorem inv_cHarm_weight_bound {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    ((11 : ℝ) / 2) / cHarm j ≤
      (60 / 13 : ℝ) * (1 - (j : ℝ) / (k : ℝ)) + (397 / 65 : ℝ) / cHarm (k - 1) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  by_cases hj_eq1 : j = 1
  · subst hj_eq1
    have hc1 : cHarm 1 = 5 / 3 := by simp [cHarm]; norm_num
    rw [hc1]
    by_cases hk4 : 4 ≤ k
    · have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hdiv : (1 : ℝ) / (k : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hkR (by norm_num)]; linarith
      have hnn : 0 ≤ (397 / 65 : ℝ) / cHarm (k - 1) := div_nonneg (by norm_num) (cHarm_pos _).le
      linarith
    · have hk23 : k = 2 ∨ k = 3 := by omega
      rcases hk23 with rfl | rfl <;> (simp [cHarm]; norm_num)
  · have hj2 : 2 ≤ j := by omega
    have hk1_ge2 : 2 ≤ k - 1 := by omega
    have hlow := cHarm_ratio_le_of_le hk1_ge2
    have hc2 : cHarm 2 = 20 / 9 := by simp [cHarm]; norm_num
    rw [hc2] at hlow
    have hk_sub : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
    rw [hk_sub] at hlow
    have hquot := cHarm_quot_cube_le (j := j) (m := k - 1) (by omega)
    have hnum_le : (3 * ((k - 1 : ℕ) : ℝ) + 2) / (3 * (j : ℝ) + 2) ≤ (k : ℝ) / (j : ℝ) := by
      have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have hnum_eq : 3 * ((k - 1 : ℕ) : ℝ) + 2 = 3 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
      rw [hnum_eq, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hquot2 : (cHarm (k - 1) / cHarm j) ^ 3 ≤ ((k : ℝ) / (j : ℝ)) ^ 2 := by
      have hnn : 0 ≤ (3 * ((k - 1 : ℕ) : ℝ) + 2) / (3 * (j : ℝ) + 2) := by positivity
      exact hquot.trans (pow_le_pow_left₀ hnn hnum_le 2)
    set r := cHarm (k - 1) / cHarm j
    have hr_pos : 0 < r := div_pos (cHarm_pos _) (cHarm_pos _)
    have hjR_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hjk_le1 : (j : ℝ) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hkR]; exact_mod_cast hjk.le
    -- We prove (11/2) * r ≤ (60/13) * (1 - j/k) * cHarm (k - 1) + 397/65 by cubing/avoiding roots!
    -- Specifically, let t := 1 / r ∈ (0, 1]; since r^3 ≤ (k/j)^2, (j/k)^2 ≤ 1 / r^3 = t^3?
    -- Even better: let s := (cHarm j / cHarm (k - 1)); wait: r ≥ 1 since j ≤ k - 1!
    have hmono : ∀ a b, a ≤ b → cHarm a ≤ cHarm b := by
      intro a b hab; induction b with
      | zero => rw [show a = 0 by omega]
      | succ p ih =>
        by_cases h : a ≤ p
        · refine (ih h).trans ?_
          rw [cHarm_succ]
          nlinarith [cHarm_pos p, show (0 : ℝ) ≤ (2 / 3 : ℝ) / ((p + 1 : ℕ) : ℝ) by positivity]
        · rw [show a = p + 1 by omega]
    have hr_ge1 : 1 ≤ r := by
      dsimp [r]
      rw [one_le_div (cHarm_pos j)]
      exact hmono j (k - 1) (by omega)
    have hr3_mul : r ^ 3 * (j : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have h1 : r ^ 3 ≤ (k : ℝ) ^ 2 / (j : ℝ) ^ 2 := hquot2.trans_eq (div_pow _ _ _)
      exact (le_div_iff₀ (sq_pos_of_pos hjR_pos)).1 h1
    have hu2 : ((j : ℝ) / (k : ℝ)) ^ 2 * r ^ 3 ≤ 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hkR)]
      linarith [hr3_mul]
    have hj2_sq : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      nlinarith
    have hk2_ge_4r3 : 4 * r ^ 3 ≤ (k : ℝ) ^ 2 := by
      nlinarith [pow_nonneg hr_pos.le 3, hr3_mul, hj2_sq]
    have hcH_cube : ((8 : ℝ) / 5 * r) ^ 3 ≤ (cHarm (k - 1)) ^ 3 := by
      have hlow' : ((20 : ℝ) / 9) ^ 3 / ((2 + 1 : ℕ) : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤
          cHarm (k - 1) ^ 3 := (le_div_iff₀ (sq_pos_of_pos hkR)).1 hlow
      have hcoeff : ((20 : ℝ) / 9) ^ 3 / ((2 + 1 : ℕ) : ℝ) ^ 2 = (8000 / 6561 : ℝ) := by
        push_cast; norm_num
      rw [hcoeff] at hlow'
      rw [mul_pow]
      have hcmp : ((8 : ℝ) / 5) ^ 3 ≤ 4 * (8000 / 6561 : ℝ) := by norm_num
      nlinarith [pow_nonneg hr_pos.le 3]
    have hcH_ge : (8 : ℝ) / 5 * r ≤ cHarm (k - 1) := by
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (cHarm_pos _).le (by norm_num : 3 ≠ 0)
      linarith
    by_cases hr3 : r ≤ 3
    · have h1mu : (r ^ 3 - 1) / (2 * r ^ 3) ≤ 1 - (j : ℝ) / (k : ℝ) := by
        have h1 : 1 - ((j : ℝ) / (k : ℝ)) ^ 2 ≤ 2 * (1 - (j : ℝ) / (k : ℝ)) := by
          nlinarith [hjk_le1]
        rw [div_le_iff₀ (by positivity)]
        nlinarith [pow_pos hr_pos 3, hu2, h1]
      have hprod : (60 / 13 : ℝ) * ((r ^ 3 - 1) / (2 * r ^ 3)) * ((8 : ℝ) / 5 * r) =
          (96 / 26 : ℝ) * ((r ^ 3 - 1) / r ^ 2) := by field_simp [hr_pos.ne']; ring
      have hterm1 : (96 / 26 : ℝ) * ((r ^ 3 - 1) / r ^ 2) ≤
          (60 / 13 : ℝ) * (1 - (j : ℝ) / (k : ℝ)) * cHarm (k - 1) := by
        rw [← hprod]
        have hnn1 : 0 ≤ (r ^ 3 - 1) / (2 * r ^ 3) :=
          div_nonneg (by nlinarith [hr_ge1, sq_nonneg r]) (by positivity)
        exact mul_le_mul (by linarith) hcH_ge (by positivity) (by linarith [hjk_le1])
      have hpoly_neg : 235 * r ^ 3 - 794 * r ^ 2 + 480 ≤ 0 := by
        have hid : 235 * r ^ 3 - 794 * r ^ 2 + 480 =
            -235 * (r - 1) * (r + 1) * (3 - r) - ((178 * r - 235) ^ 2 + 24875) / 356 := by ring
        have hfac : 0 ≤ (r - 1) * (r + 1) * (3 - r) :=
          mul_nonneg (mul_nonneg (sub_nonneg.2 hr_ge1) (by linarith)) (sub_nonneg.2 hr3)
        rw [hid]
        nlinarith [sq_nonneg (178 * r - 235), hfac]
      have hpoly : (11 / 2 : ℝ) * r ≤ (96 / 26 : ℝ) * ((r ^ 3 - 1) / r ^ 2) + 397 / 65 := by
        have hr2_pos : 0 < 130 * r ^ 2 := by positivity
        have hdiff : (((96 / 26 : ℝ) * ((r ^ 3 - 1) / r ^ 2) + 397 / 65) - (11 / 2 : ℝ) * r) *
            (130 * r ^ 2) = -(235 * r ^ 3 - 794 * r ^ 2 + 480) := by
          field_simp [hr_pos.ne']; ring
        have hnn : 0 ≤ (((96 / 26 : ℝ) * ((r ^ 3 - 1) / r ^ 2) + 397 / 65) - (11 / 2 : ℝ) * r) *
            (130 * r ^ 2) := by rw [hdiff]; exact neg_nonneg.2 hpoly_neg
        by_contra hlt; push Not at hlt
        exact absurd hnn (not_le.2 (mul_neg_of_neg_of_pos (sub_neg.2 hlt) hr2_pos))
      have hgoal_mul : (11 / 2 : ℝ) * r ≤
          (60 / 13 : ℝ) * (1 - (j : ℝ) / (k : ℝ)) * cHarm (k - 1) + 397 / 65 :=
        hpoly.trans (add_le_add hterm1 le_rfl)
      have hcH_pos := cHarm_pos (k - 1)
      have hdiv_goal : ((11 : ℝ) / 2) / cHarm j = ((11 / 2 : ℝ) * r) / cHarm (k - 1) := by
        dsimp [r]; field_simp [hcH_pos.ne', (cHarm_pos j).ne']
      have hrhs_eq : ((60 / 13 : ℝ) * (1 - (j : ℝ) / (k : ℝ)) + (397 / 65 : ℝ) / cHarm (k - 1)) *
          cHarm (k - 1) = (60 / 13 : ℝ) * (1 - (j : ℝ) / (k : ℝ)) * cHarm (k - 1) + 397 / 65 := by
        rw [add_mul, div_mul_cancel₀ _ hcH_pos.ne']
      rw [hdiv_goal, div_le_iff₀ hcH_pos, hrhs_eq]
      exact hgoal_mul
    · push Not at hr3
      have hcHj_ge : (20 / 9 : ℝ) ≤ cHarm j := by
        have h2 := hmono 2 j hj2
        linarith
      have hlhs_ub : ((11 : ℝ) / 2) / cHarm j ≤ 99 / 40 := by
        rw [div_le_iff₀ (cHarm_pos j)]; linarith
      have hu_lt5 : (j : ℝ) / (k : ℝ) ≤ 1 / 5 := by
        by_contra hgt; push Not at hgt
        have h1 : ((1 / 5 : ℝ)) ^ 2 < ((j : ℝ) / (k : ℝ)) ^ 2 := sq_lt_sq' (by linarith) hgt
        have h2 : (3 : ℝ) ^ 3 < r ^ 3 := pow_lt_pow_left₀ hr3 (by norm_num) (by norm_num)
        nlinarith [hu2]
      have hnn2 : 0 ≤ (397 / 65 : ℝ) / cHarm (k - 1) := div_nonneg (by norm_num) (cHarm_pos _).le
      linarith

/-! ### Normalized Escape Invariants and `1 / k` Bounds -/

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

noncomputable def A : ℝ := ASeq hn z (E.k - 1)
noncomputable def X : ℝ := XSeq hn z (E.k - 1)
noncomputable def s : ℝ := E.X / E.A
noncomputable def t : ℝ := E.s - rVal
noncomputable def V : ℝ := VSeq hn z E.k
noncomputable def Vm : ℝ := ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1)
noncomputable def W : ℝ := ∑ j ∈ Finset.range E.k, ASeq hn z j
noncomputable def M : ℝ := ∑ j ∈ Finset.range E.k, (j : ℝ) * aSeq hn z j
noncomputable def M2 : ℝ := ∑ j ∈ Finset.range E.k, (j : ℝ) ^ 2 * aSeq hn z j
noncomputable def v : ℝ := E.V / ((E.k : ℝ) * E.A)
noncomputable def vm : ℝ := E.Vm / ((E.k : ℝ) * E.A)
noncomputable def dV : ℝ := (E.V - rVal * E.W) / ((E.k : ℝ) * E.A)
noncomputable def th : ℝ := E.dV / E.t

theorem kR_pos : (0 : ℝ) < (E.k : ℝ) := by exact_mod_cast (by have := E.hk2; omega : 0 < E.k)
theorem A_pos : 0 < E.A := ASeq_pos hn z (E.k - 1)
theorem X_pos : 0 < E.X := E.hXpos (E.k - 1) (by have := E.hk2; omega)
theorem kA_pos : 0 < (E.k : ℝ) * E.A := mul_pos E.kR_pos E.A_pos
theorem t_pos : 0 < E.t := E.ht_pos
theorem t_lt_max : E.t < tMaxVal := E.ht_lt_max
theorem s_eq : E.s = rVal + E.t := by unfold t; ring
theorem s_pos : 0 < E.s := div_pos E.X_pos E.A_pos
theorem X_eq_sA : E.X = E.s * E.A := by unfold s; exact (div_mul_cancel₀ E.X E.A_pos.ne').symm

theorem tA_eq : E.t * E.A = deltaSeq hn z (E.k - 1) := by
  have hA : ASeq hn z (E.k - 1) ≠ 0 := E.A_pos.ne'
  unfold t s deltaSeq A X
  rw [sub_mul, div_mul_cancel₀ _ hA]

theorem V_sub_rW_eq : E.V - rVal * E.W = ∑ j ∈ Finset.range E.k, deltaSeq hn z j := by
  unfold V VSeq W deltaSeq; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem dV_bounds : (1 - rVal) / E.A ≤ E.dV ∧ E.dV ≤ E.t := by
  unfold dV
  rw [E.V_sub_rW_eq]
  constructor
  · rw [div_le_div_iff₀ E.A_pos E.kA_pos]
    have hsum : (E.k : ℝ) * (1 - rVal) ≤ ∑ j ∈ Finset.range E.k, deltaSeq hn z j := by
      calc (E.k : ℝ) * (1 - rVal)
          = ∑ _j ∈ Finset.range E.k, (1 - rVal) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range E.k, deltaSeq hn z j :=
            Finset.sum_le_sum fun j hj => (E.hdel j (Finset.mem_range.1 hj)).1
    nlinarith [E.A_pos]
  · rw [div_le_iff₀ E.kA_pos]
    calc ∑ j ∈ Finset.range E.k, deltaSeq hn z j
        ≤ ∑ _j ∈ Finset.range E.k, (E.t * E.A) :=
          Finset.sum_le_sum fun j hj => by rw [E.tA_eq]; exact (E.hdel j (Finset.mem_range.1 hj)).2
      _ = E.t * ((E.k : ℝ) * E.A) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem th_mem : 0 ≤ E.th ∧ E.th ≤ 1 := by
  unfold th
  have hd := E.dV_bounds
  have hd_nn : 0 ≤ E.dV := le_trans (div_nonneg (by linarith [rVal_lt_one]) E.A_pos.le) hd.1
  exact ⟨div_nonneg hd_nn E.t_pos.le, (div_le_one E.t_pos).2 hd.2⟩

theorem dV_eq_th_mul_t : E.dV = E.th * E.t := by
  unfold th; exact (div_mul_cancel₀ E.dV E.t_pos.ne').symm

/-- Exact defect-telescoping conservation inequalities for `∑ η_j`, `∑ j η_j`, and `∑ (k - j) η_j`. -/
theorem eta_weighted_sums :
    (∑ j ∈ Finset.Ico 1 E.k, etaSeq hn z j ≤ E.t * E.A - (1 - rVal)) ∧
    (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j ≤ (E.k : ℝ) * E.A * (E.t - E.dV)) ∧
    (∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (j : ℝ)) * etaSeq hn z j ≤
      (E.k : ℝ) * (E.dV * E.A - (1 - rVal))) := by
  have hd0 : deltaSeq hn z 0 = 1 - rVal := by unfold deltaSeq; rw [XSeq_zero, ASeq_zero, mul_one]
  -- Prove exact telescoping identities for `deltaSeq j - deltaSeq (j - 1)` by induction on `m ≥ 1`:
  have htel : ∀ m, 1 ≤ m →
      (∑ j ∈ Finset.Ico 1 m, (deltaSeq hn z j - deltaSeq hn z (j - 1)) =
        deltaSeq hn z (m - 1) - deltaSeq hn z 0) ∧
      (∑ j ∈ Finset.Ico 1 m, (j : ℝ) * (deltaSeq hn z j - deltaSeq hn z (j - 1)) =
        (m : ℝ) * deltaSeq hn z (m - 1) - ∑ i ∈ Finset.range m, deltaSeq hn z i) ∧
      (∑ j ∈ Finset.Ico 1 m, ((m : ℝ) - (j : ℝ)) * (deltaSeq hn z j - deltaSeq hn z (j - 1)) =
        (∑ i ∈ Finset.range m, deltaSeq hn z i) - (m : ℝ) * deltaSeq hn z 0) := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp
      | succ q =>
        obtain ⟨h1, h2, h3⟩ := ih (by omega)
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        simp only [Nat.add_sub_cancel] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [show q + 1 + 1 - 1 = q + 1 by omega, show q + 1 + 1 = q + 2 by omega,
              hIco, Finset.sum_insert (by simp), Nat.add_sub_cancel, h1]
          ring
        · rw [show q + 1 + 1 - 1 = q + 1 by omega, show q + 1 + 1 = q + 2 by omega,
              hIco, Finset.sum_insert (by simp), Nat.add_sub_cancel, h2,
              show q + 2 = (q + 1) + 1 from rfl, Finset.sum_range_succ _ (q + 1)]
          push_cast; ring
        · rw [show q + 1 + 1 = q + 2 by omega, hIco, Finset.sum_insert (by simp),
              show q + 2 = (q + 1) + 1 from rfl, Finset.sum_range_succ _ (q + 1)]
          have hshift : ∑ x ∈ Finset.Ico 1 (q + 1), (((q + 1 + 1 : ℕ) : ℝ) - (x : ℝ)) *
              (deltaSeq hn z x - deltaSeq hn z (x - 1)) =
              (∑ x ∈ Finset.Ico 1 (q + 1), (((q + 1 : ℕ) : ℝ) - (x : ℝ)) *
                (deltaSeq hn z x - deltaSeq hn z (x - 1))) +
              (∑ x ∈ Finset.Ico 1 (q + 1), (deltaSeq hn z x - deltaSeq hn z (x - 1))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by push_cast; ring
          rw [hshift, h3, h1]; push_cast; ring
  obtain ⟨ht1, ht2, ht3⟩ := htel E.k (by have := E.hk2; omega)
  have hsum_del : ∑ i ∈ Finset.range E.k, deltaSeq hn z i = (E.k : ℝ) * E.A * E.dV := by
    rw [← E.V_sub_rW_eq]; unfold dV; field_simp [E.A_pos.ne', E.kR_pos.ne']
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ j ∈ Finset.Ico 1 E.k, etaSeq hn z j
        ≤ ∑ j ∈ Finset.Ico 1 E.k, (deltaSeq hn z j - deltaSeq hn z (j - 1)) :=
          Finset.sum_le_sum fun j hj => E.heta_le_diff j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
      _ = E.t * E.A - (1 - rVal) := by rw [ht1, ← E.tA_eq, hd0]
  · calc ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j
        ≤ ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * (deltaSeq hn z j - deltaSeq hn z (j - 1)) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (E.heta_le_diff j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2) (Nat.cast_nonneg j)
      _ = (E.k : ℝ) * E.A * (E.t - E.dV) := by rw [ht2, ← E.tA_eq, hsum_del]; ring
  · calc ∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (j : ℝ)) * etaSeq hn z j
        ≤ ∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (j : ℝ)) * (deltaSeq hn z j - deltaSeq hn z (j - 1)) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (E.heta_le_diff j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2)
            (sub_nonneg.2 (by exact_mod_cast (Finset.mem_Ico.1 hj).2.le))
      _ = (E.k : ℝ) * (E.dV * E.A - (1 - rVal)) := by rw [ht3, hsum_del, hd0]; ring

/-- **Coarse Linear `1 / k` Bound**: `1 / k ≤ dV / (1 - r) + (100 / 61) (t - dV)`. -/
theorem inv_k_le_coarse :
    (1 : ℝ) / (E.k : ℝ) ≤ E.dV / (1 - rVal) + (100 / 61 : ℝ) * (E.t - E.dV) := by
  have hstep : ∀ j ∈ Finset.Ico 1 E.k,
      ASeq hn z j / ((j + 1 : ℕ) : ℝ) - ASeq hn z (j - 1) / (j : ℝ) ≤ (100 / 61 : ℝ) * etaSeq hn z j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.1 hj
    have hrad := E.hRad j hj1 hjk
    have h1mr_pos : 0 < 1 - rVal := by unfold rVal; norm_num
    have hX_le : XSeq hn z (j - 1) ≤ ASeq hn z (j - 1) := XSeq_le_ASeq hn z (j - 1)
    have heta_nn : 0 ≤ etaSeq hn z j := E.heta_nn j hj1 hjk
    have hsq_ub : ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
        ((1 - rVal) * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / (1 - rVal)) ^ 2 := by
      have hg2 := mul_le_mul_of_nonneg_right gate2_coarse (sq_nonneg (ASeq hn z (j - 1)))
      have hcross : 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j ≤
          2 * ASeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) heta_nn]
      have hexp : ((1 - rVal) * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / (1 - rVal)) ^ 2 =
          (1 - rVal) ^ 2 * ASeq hn z (j - 1) ^ 2 + 2 * ASeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j +
            ((j : ℝ) * etaSeq hn z j / (1 - rVal)) ^ 2 := by
        field_simp [h1mr_pos.ne']; ring
      rw [hexp]
      exact hrad.trans ((add_le_add hg2 hcross).trans
        (le_add_of_nonneg_right (sq_nonneg ((j : ℝ) * etaSeq hn z j / (1 - rVal)))))
    have hlin : (j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1) ≤
        (1 - rVal) * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / (1 - rVal) := by
      have hnn : 0 ≤ (1 - rVal) * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / (1 - rVal) :=
        add_nonneg (mul_nonneg h1mr_pos.le (ASeq_pos hn z _).le)
          (div_nonneg (mul_nonneg (Nat.cast_nonneg j) heta_nn) h1mr_pos.le)
      nlinarith [sq_abs ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)),
        le_abs_self ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))]
    have hja : (j : ℝ) * aSeq hn z j - ASeq hn z (j - 1) ≤ (200 / 61 : ℝ) * (j : ℝ) * etaSeq hn z j := by
      have : 1 / (1 - rVal) = (200 / 61 : ℝ) := by unfold rVal; norm_num
      have hrX : rVal * XSeq hn z (j - 1) + (1 - rVal) * ASeq hn z (j - 1) ≤ ASeq hn z (j - 1) := by
        nlinarith [rVal_pos]
      rw [div_eq_mul_one_div, this] at hlin
      linarith
    have hjR_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1R_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hAj_eq : ASeq hn z j = ASeq hn z (j - 1) + aSeq hn z j := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, ASeq_succ, show j - 1 + 1 = j by omega]
    have hdiff : ASeq hn z j / ((j + 1 : ℕ) : ℝ) - ASeq hn z (j - 1) / (j : ℝ) =
        ((j : ℝ) * aSeq hn z j - ASeq hn z (j - 1)) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
      rw [hAj_eq]; push_cast; field_simp [hjR_pos.ne', hj1R_pos.ne']; ring
    rw [hdiff, div_le_iff₀ (mul_pos hjR_pos hj1R_pos)]
    have hj1_ge2 : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 1)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) heta_nn]
  have htel : ∀ m, 1 ≤ m →
      ∑ j ∈ Finset.Ico 1 m, (ASeq hn z j / ((j + 1 : ℕ) : ℝ) - ASeq hn z (j - 1) / (j : ℝ)) =
        ASeq hn z (m - 1) / (m : ℝ) - 1 := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp [ASeq_zero]
      | succ q =>
        have h1 := ih (by omega)
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), h1]
        simp only [Nat.add_sub_cancel]; ring
  have hsum := Finset.sum_le_sum hstep
  rw [htel E.k (by have := E.hk2; omega), ← Finset.mul_sum] at hsum
  change E.A / (E.k : ℝ) - 1 ≤ _ at hsum
  have h1 := hsum.trans (mul_le_mul_of_nonneg_left E.eta_weighted_sums.1 (by norm_num))
  have hdiv : (1 : ℝ) / (E.k : ℝ) ≤ (1 + (100 / 61 : ℝ) * (E.t * E.A - (1 - rVal))) / E.A := by
    have : (1 : ℝ) / (E.k : ℝ) = (E.A / (E.k : ℝ)) / E.A := by field_simp [E.A_pos.ne', E.kR_pos.ne']
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) E.A_pos.le
  have hident : (1 + (100 / 61 : ℝ) * (E.t * E.A - (1 - rVal))) / E.A =
      (100 / 61 : ℝ) * E.t + (100 / 61 : ℝ) * ((1 - rVal) / E.A) := by
    unfold rVal; field_simp [E.A_pos.ne']; ring
  rw [hident] at hdiv
  have hdV1 := E.dV_bounds.1
  have hrhs_eq : E.dV / (1 - rVal) + (100 / 61 : ℝ) * (E.t - E.dV) =
      (100 / 61 : ℝ) * E.t + (100 / 61 : ℝ) * E.dV := by
    unfold rVal; ring
  rw [hrhs_eq]
  linarith

/-- **Sublinear `α_0 = 2/3` `1 / k` Bound**. -/
theorem inv_k_le_sublinear (hden : 0 < 1 - (397 / 65 : ℝ) * E.t) :
    let Q := ((3 / 2 : ℝ) * rVal * E.t + (60 / 13 : ℝ) * E.dV) / (1 - (397 / 65 : ℝ) * E.t)
    (1 : ℝ) / (E.k : ℝ) ≤ ((4 / 3 : ℝ) * Q) * Real.sqrt ((4 / 3 : ℝ) * Q) := by
  intro Q
  have hstep : ∀ j ∈ Finset.Ico 1 E.k,
      ASeq hn z j / cHarm j - ASeq hn z (j - 1) / cHarm (j - 1) ≤
        rVal * (E.t * E.A) * ((3 / 2 : ℝ) * (1 / cHarm (j - 1) - 1 / cHarm j)) +
          (((11 : ℝ) / 2) / cHarm j) * etaSeq hn z j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.1 hj
    have hrad := E.hRad j hj1 hjk
    set M : ℝ := 2 / 3 - rVal ^ 2
    have hM_pos : 0 < M := by unfold M rVal; norm_num
    have hX_le : XSeq hn z (j - 1) ≤ ASeq hn z (j - 1) := XSeq_le_ASeq hn z (j - 1)
    have heta_nn : 0 ≤ etaSeq hn z j := E.heta_nn j hj1 hjk
    have hsq_ub : ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
        (M * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / M) ^ 2 := by
      have hg3 := mul_le_mul_of_nonneg_right gate3_sublinear.1 (sq_nonneg (ASeq hn z (j - 1)))
      have hcross : 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j ≤
          2 * ASeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) heta_nn]
      have hexp : (M * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / M) ^ 2 =
          M ^ 2 * ASeq hn z (j - 1) ^ 2 + 2 * ASeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j +
            ((j : ℝ) * etaSeq hn z j / M) ^ 2 := by
        field_simp [hM_pos.ne']; ring
      rw [hexp]
      change _ ≤ M ^ 2 * _ at hg3
      exact hrad.trans ((add_le_add hg3 hcross).trans
        (le_add_of_nonneg_right (sq_nonneg ((j : ℝ) * etaSeq hn z j / M))))
    have hlin : (j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1) ≤
        M * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / M := by
      have hnn : 0 ≤ M * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / M :=
        add_nonneg (mul_nonneg hM_pos.le (ASeq_pos hn z _).le)
          (div_nonneg (mul_nonneg (Nat.cast_nonneg j) heta_nn) hM_pos.le)
      nlinarith [sq_abs ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)),
        le_abs_self ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))]
    have hja : (j : ℝ) * aSeq hn z j - (2 / 3 : ℝ) * ASeq hn z (j - 1) ≤
        rVal * (E.t * E.A) + (11 / 2 : ℝ) * (j : ℝ) * etaSeq hn z j := by
      have hX_eq : rVal * XSeq hn z (j - 1) + M * ASeq hn z (j - 1) =
          (2 / 3 : ℝ) * ASeq hn z (j - 1) + rVal * deltaSeq hn z (j - 1) := by
        dsimp [M]; unfold deltaSeq; ring
      have hdel_le : deltaSeq hn z (j - 1) ≤ E.t * E.A := by
        rw [E.tA_eq]; exact (E.hdel (j - 1) (by omega)).2
      have h11 : 1 / M ≤ (11 / 2 : ℝ) := gate3_sublinear.2
      have hm11 : (j : ℝ) * etaSeq hn z j / M ≤ (11 / 2 : ℝ) * (j : ℝ) * etaSeq hn z j := by
        rw [div_eq_mul_one_div]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) heta_nn]
      nlinarith [rVal_pos]
    have hjR_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hcj_pos := cHarm_pos j
    have hcj1_pos := cHarm_pos (j - 1)
    have hcj_eq : cHarm j = cHarm (j - 1) * (1 + (2 / 3 : ℝ) / (j : ℝ)) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, cHarm_succ, show j - 1 + 1 = j by omega]
    have hAj_eq : ASeq hn z j = ASeq hn z (j - 1) + aSeq hn z j := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, ASeq_succ, show j - 1 + 1 = j by omega]
    have hdiff : ASeq hn z j / cHarm j - ASeq hn z (j - 1) / cHarm (j - 1) =
        ((j : ℝ) * aSeq hn z j - (2 / 3 : ℝ) * ASeq hn z (j - 1)) / ((j : ℝ) * cHarm j) := by
      rw [hAj_eq, hcj_eq]; field_simp [hjR_pos.ne', hcj_pos.ne', hcj1_pos.ne']; ring
    have hinv_diff : (1 : ℝ) / ((j : ℝ) * cHarm j) = (3 / 2 : ℝ) * (1 / cHarm (j - 1) - 1 / cHarm j) := by
      rw [hcj_eq]; field_simp [hjR_pos.ne', hcj1_pos.ne',
        (show cHarm (j - 1) * (1 + (2 / 3 : ℝ) / (j : ℝ)) ≠ 0 by rw [← hcj_eq]; exact hcj_pos.ne')]
      ring
    rw [hdiff]
    have hdiv := div_le_div_of_nonneg_right hja (mul_pos hjR_pos hcj_pos).le
    calc ((j : ℝ) * aSeq hn z j - (2 / 3 : ℝ) * ASeq hn z (j - 1)) / ((j : ℝ) * cHarm j)
        ≤ (rVal * (E.t * E.A) + (11 / 2 : ℝ) * (j : ℝ) * etaSeq hn z j) / ((j : ℝ) * cHarm j) := hdiv
      _ = rVal * (E.t * E.A) * (1 / ((j : ℝ) * cHarm j)) + (((11 : ℝ) / 2) / cHarm j) * etaSeq hn z j := by
          field_simp [hjR_pos.ne', hcj_pos.ne']
      _ = _ := by rw [hinv_diff]
  have htelA : ∀ m, 1 ≤ m →
      ∑ j ∈ Finset.Ico 1 m, (ASeq hn z j / cHarm j - ASeq hn z (j - 1) / cHarm (j - 1)) =
        ASeq hn z (m - 1) / cHarm (m - 1) - 1 := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp [cHarm, ASeq_zero]
      | succ q =>
        have h1 := ih (by omega)
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), h1]; simp only [Nat.add_sub_cancel]; ring
  have htelC : ∀ m, 1 ≤ m →
      ∑ j ∈ Finset.Ico 1 m, (1 / cHarm (j - 1) - 1 / cHarm j) = 1 - 1 / cHarm (m - 1) := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp [cHarm]
      | succ q =>
        have h1 := ih (by omega)
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), h1]; simp only [Nat.add_sub_cancel]; ring
  have hsum := Finset.sum_le_sum hstep
  rw [htelA E.k (by have := E.hk2; omega), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      htelC E.k (by have := E.hk2; omega)] at hsum
  have hw_sum : ∑ j ∈ Finset.Ico 1 E.k, (((11 : ℝ) / 2) / cHarm j) * etaSeq hn z j ≤
      (60 / 13 : ℝ) * (E.dV * E.A - (1 - rVal)) +
        ((397 / 65 : ℝ) / cHarm (E.k - 1)) * (E.t * E.A) := by
    calc ∑ j ∈ Finset.Ico 1 E.k, (((11 : ℝ) / 2) / cHarm j) * etaSeq hn z j
        ≤ ∑ j ∈ Finset.Ico 1 E.k,
            ((60 / 13 : ℝ) * (1 - (j : ℝ) / (E.k : ℝ)) + (397 / 65 : ℝ) / cHarm (E.k - 1)) * etaSeq hn z j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
            (inv_cHarm_weight_bound (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2)
            (E.heta_nn j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2)
      _ = (60 / 13 : ℝ) * ((1 / (E.k : ℝ)) * ∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (j : ℝ)) * etaSeq hn z j) +
            ((397 / 65 : ℝ) / cHarm (E.k - 1)) * ∑ j ∈ Finset.Ico 1 E.k, etaSeq hn z j := by
          conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hk_ne := E.kR_pos.ne'; field_simp [hk_ne]
      _ ≤ (60 / 13 : ℝ) * (E.dV * E.A - (1 - rVal)) +
            ((397 / 65 : ℝ) / cHarm (E.k - 1)) * (E.t * E.A) := by
          have ⟨he1, _, he3⟩ := E.eta_weighted_sums
          have h1 : (1 / (E.k : ℝ)) * ∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (j : ℝ)) * etaSeq hn z j ≤
              E.dV * E.A - (1 - rVal) := by
            rw [one_div, inv_mul_le_iff₀ E.kR_pos]; linarith
          have h2 : ∑ j ∈ Finset.Ico 1 E.k, etaSeq hn z j ≤ E.t * E.A := by linarith [rVal_lt_one]
          have hcH_nn : 0 ≤ (397 / 65 : ℝ) / cHarm (E.k - 1) := div_nonneg (by norm_num) (cHarm_pos _).le
          linarith [mul_le_mul_of_nonneg_left h2 hcH_nn]
  have h1_le : 1 - (60 / 13 : ℝ) * (1 - rVal) ≤ 0 := by unfold rVal; norm_num
  have hrt_nn : 0 ≤ rVal * (E.t * E.A) * ((3 / 2 : ℝ) * (1 / cHarm (E.k - 1))) := by
    positivity [rVal_pos, E.t_pos, E.A_pos, cHarm_pos (E.k - 1)]
  have hAcH : E.A / cHarm (E.k - 1) * (1 - (397 / 65 : ℝ) * E.t) ≤
      E.A * ((3 / 2 : ℝ) * rVal * E.t + (60 / 13 : ℝ) * E.dV) := by
    change E.A / cHarm (E.k - 1) - 1 ≤ _ at hsum
    have hcomb : E.A / cHarm (E.k - 1) ≤
        (3 / 2 : ℝ) * rVal * E.t * E.A + (60 / 13 : ℝ) * E.dV * E.A +
          ((397 / 65 : ℝ) / cHarm (E.k - 1)) * (E.t * E.A) := by
      linarith [hsum, hw_sum, h1_le, hrt_nn]
    have hrew : ((397 / 65 : ℝ) / cHarm (E.k - 1)) * (E.t * E.A) =
        (E.A / cHarm (E.k - 1)) * ((397 / 65 : ℝ) * E.t) := by ring
    linarith
  have hinv_cH : 1 / cHarm (E.k - 1) ≤ Q := by
    dsimp [Q]
    rw [le_div_iff₀ hden]
    have hmulA : E.A * ((1 / cHarm (E.k - 1)) * (1 - (397 / 65 : ℝ) * E.t)) ≤
        E.A * ((3 / 2 : ℝ) * rVal * E.t + (60 / 13 : ℝ) * E.dV) := by
      have : E.A * ((1 / cHarm (E.k - 1)) * (1 - (397 / 65 : ℝ) * E.t)) =
          E.A / cHarm (E.k - 1) * (1 - (397 / 65 : ℝ) * E.t) := by ring
      rw [this]; exact hAcH
    exact le_of_mul_le_mul_left hmulA E.A_pos
  have hQ_nn : 0 ≤ (4 / 3 : ℝ) * Q := by
    have : 0 < 1 / cHarm (E.k - 1) := div_pos one_pos (cHarm_pos _)
    linarith
  have hcube := cHarm_cube_le_four_thirds E.k (by have := E.hk2; omega)
  -- From cHarm(k-1)^3 ≤ (4/3)^3 * k^2, we get (1 / k)^2 ≤ ((4/3) / cHarm(k-1))^3 ≤ ((4/3)*Q)^3 = ((4/3)*Q * sqrt((4/3)*Q))^2!
  have hinvk_sq : ((1 : ℝ) / (E.k : ℝ)) ^ 2 ≤ (((4 / 3 : ℝ) * Q) * Real.sqrt ((4 / 3 : ℝ) * Q)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hQ_nn, ← pow_succ]
    have h1 : ((1 : ℝ) / (E.k : ℝ)) ^ 2 ≤ ((4 / 3 : ℝ) * (1 / cHarm (E.k - 1))) ^ 3 := by
      rw [div_pow, one_pow, mul_div_assoc', mul_one, div_pow]
      rw [div_le_div_iff₀ (sq_pos_of_pos E.kR_pos) (pow_pos (cHarm_pos _) 3)]
      linarith
    have h2 : ((4 / 3 : ℝ) * (1 / cHarm (E.k - 1))) ^ 3 ≤ ((4 / 3 : ℝ) * Q) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity [cHarm_pos (E.k - 1)])
      linarith
    exact h1.trans h2
  have hrhs_nn : 0 ≤ ((4 / 3 : ℝ) * Q) * Real.sqrt ((4 / 3 : ℝ) * Q) :=
    mul_nonneg hQ_nn (Real.sqrt_nonneg _)
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hrhs_nn hinvk_sq

/-! ### `(w, ρ)` Defect-Position Coordinates (`e`, `dVeff`, `emDv`) -/

/-- Normalized total defect increment `e = t - (1 - r) / A`. -/
noncomputable def e : ℝ := E.t - (1 - rVal) / E.A

/-- Effective early-defect weight `dVeff = dV - (1 - r) / A`. -/
noncomputable def dVeff : ℝ := E.dV - (1 - rVal) / E.A

/-- Normalized coordinate `w = e / t ∈ [0, 1]`. -/
noncomputable def w : ℝ := E.e / E.t

/-- Normalized coordinate `ρ = dVeff / e ∈ [0, 1]` (or `0` when `e = 0`). -/
noncomputable def rho : ℝ := if E.e = 0 then 0 else E.dVeff / E.e

theorem e_bounds : 0 ≤ E.e ∧ E.e ≤ E.t := by
  unfold e
  have hd := E.dV_bounds
  have hpos : 0 ≤ (1 - rVal) / E.A := div_nonneg (by linarith [rVal_lt_one]) E.A_pos.le
  exact ⟨by linarith, by linarith⟩

theorem dVeff_bounds : 0 ≤ E.dVeff ∧ E.dVeff ≤ E.e := by
  unfold dVeff e
  have hd := E.dV_bounds
  exact ⟨by linarith, by linarith⟩

theorem w_mem : 0 ≤ E.w ∧ E.w ≤ 1 := by
  unfold w
  exact ⟨div_nonneg E.e_bounds.1 E.t_pos.le, (div_le_one E.t_pos).2 E.e_bounds.2⟩

theorem rho_mem : 0 ≤ E.rho ∧ E.rho ≤ 1 := by
  unfold rho
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have he_pos : 0 < E.e := lt_of_le_of_ne E.e_bounds.1 (Ne.symm h0)
    exact ⟨div_nonneg E.dVeff_bounds.1 he_pos.le, (div_le_one he_pos).2 E.dVeff_bounds.2⟩

theorem e_eq_w_mul_t : E.e = E.w * E.t := by
  unfold w; exact (div_mul_cancel₀ E.e E.t_pos.ne').symm

theorem one_sub_w_mul_t : (1 - E.w) * E.t = (1 - rVal) / E.A := by
  rw [sub_mul, one_mul, ← E.e_eq_w_mul_t]; unfold e; ring

theorem dVeff_eq_rho_mul_e : E.dVeff = E.rho * E.e := by
  unfold rho
  split_ifs with h0
  · have hd := E.dVeff_bounds; linarith
  · exact (div_mul_cancel₀ E.dVeff h0).symm

theorem t_sub_dV_eq_emDv : E.t - E.dV = (1 - E.rho) * E.e := by
  rw [sub_mul, one_mul, ← E.dVeff_eq_rho_mul_e]; unfold e dVeff; ring

theorem dV_eq_w_rho : E.dV = (1 - E.w * (1 - E.rho)) * E.t := by
  have h1 := E.t_sub_dV_eq_emDv
  rw [E.e_eq_w_mul_t] at h1
  linarith

theorem eta_weighted_sums_w :
    (∑ j ∈ Finset.Ico 1 E.k, etaSeq hn z j ≤ E.e * E.A) ∧
    (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j ≤ (E.k : ℝ) * E.A * ((1 - E.rho) * E.e)) ∧
    (∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (j : ℝ)) * etaSeq hn z j ≤ (E.k : ℝ) * E.A * E.dVeff) := by
  obtain ⟨h1, h2, h3⟩ := E.eta_weighted_sums
  refine ⟨?_, ?_, ?_⟩
  · have : E.e * E.A = E.t * E.A - (1 - rVal) := by
      unfold e; rw [sub_mul, div_mul_cancel₀ _ E.A_pos.ne']
    linarith
  · rw [← E.t_sub_dV_eq_emDv]; exact h2
  · have : (E.k : ℝ) * E.A * E.dVeff = (E.k : ℝ) * (E.dV * E.A - (1 - rVal)) := by
      unfold dVeff; have hA := E.A_pos.ne'; field_simp [hA]
    linarith

/-- `(w, e)`-form coarse `1 / k` bound: `1 / k ≤ (1 - w) t / (1 - r) + (100 / 61) e`. -/
theorem inv_k_le_coarse_w :
    (1 : ℝ) / (E.k : ℝ) ≤ ((1 - E.w) * E.t) / (1 - rVal) + (100 / 61 : ℝ) * E.e := by
  -- Notice from the proof of `inv_k_le_coarse`: `1 / k ≤ 1 / A + (100 / 61) * e = (1 - w)*t/(1 - r) + (100/61)*e`!
  -- Wait: even simpler, notice `(1 - w)*t / (1 - r) + (100 / 61) * e ≥ dV / (1 - r) + (100 / 61) * (t - dV)`?
  -- Check: `((1 - w)*t - dV) / (1 - r) + (100 / 61) * (e - (t - dV)) = (-dVeff) * (200 / 61) + dVeff * (100 / 61) = -(100 / 61) * dVeff ≤ 0`!
  -- So `inv_k_le_coarse_w` is TIGHTER than `inv_k_le_coarse`, proved directly from `A / k - 1 ≤ (100 / 61) * ∑ η_j ≤ (100 / 61) * e * A`!
  have hstep : ∀ j ∈ Finset.Ico 1 E.k,
      ASeq hn z j / ((j + 1 : ℕ) : ℝ) - ASeq hn z (j - 1) / (j : ℝ) ≤ (100 / 61 : ℝ) * etaSeq hn z j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.1 hj
    have hrad := E.hRad j hj1 hjk
    have h1mr_pos : 0 < 1 - rVal := by unfold rVal; norm_num
    have hX_le : XSeq hn z (j - 1) ≤ ASeq hn z (j - 1) := XSeq_le_ASeq hn z (j - 1)
    have heta_nn : 0 ≤ etaSeq hn z j := E.heta_nn j hj1 hjk
    have hsq_ub : ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
        ((1 - rVal) * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / (1 - rVal)) ^ 2 := by
      have hg2 := mul_le_mul_of_nonneg_right gate2_coarse (sq_nonneg (ASeq hn z (j - 1)))
      have hcross : 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j ≤
          2 * ASeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) heta_nn]
      have hexp : ((1 - rVal) * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / (1 - rVal)) ^ 2 =
          (1 - rVal) ^ 2 * ASeq hn z (j - 1) ^ 2 + 2 * ASeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j +
            ((j : ℝ) * etaSeq hn z j / (1 - rVal)) ^ 2 := by
        field_simp [h1mr_pos.ne']; ring
      rw [hexp]
      exact hrad.trans ((add_le_add hg2 hcross).trans
        (le_add_of_nonneg_right (sq_nonneg ((j : ℝ) * etaSeq hn z j / (1 - rVal)))))
    have hlin : (j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1) ≤
        (1 - rVal) * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / (1 - rVal) := by
      have hnn : 0 ≤ (1 - rVal) * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / (1 - rVal) :=
        add_nonneg (mul_nonneg h1mr_pos.le (ASeq_pos hn z _).le)
          (div_nonneg (mul_nonneg (Nat.cast_nonneg j) heta_nn) h1mr_pos.le)
      nlinarith [sq_abs ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)),
        le_abs_self ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))]
    have hja : (j : ℝ) * aSeq hn z j - ASeq hn z (j - 1) ≤ (200 / 61 : ℝ) * (j : ℝ) * etaSeq hn z j := by
      have : 1 / (1 - rVal) = (200 / 61 : ℝ) := by unfold rVal; norm_num
      have hrX : rVal * XSeq hn z (j - 1) + (1 - rVal) * ASeq hn z (j - 1) ≤ ASeq hn z (j - 1) := by
        nlinarith [rVal_pos]
      rw [div_eq_mul_one_div, this] at hlin
      linarith
    have hjR_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1R_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hAj_eq : ASeq hn z j = ASeq hn z (j - 1) + aSeq hn z j := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, ASeq_succ, show j - 1 + 1 = j by omega]
    have hdiff : ASeq hn z j / ((j + 1 : ℕ) : ℝ) - ASeq hn z (j - 1) / (j : ℝ) =
        ((j : ℝ) * aSeq hn z j - ASeq hn z (j - 1)) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
      rw [hAj_eq]; push_cast; field_simp [hjR_pos.ne', hj1R_pos.ne']; ring
    rw [hdiff, div_le_iff₀ (mul_pos hjR_pos hj1R_pos)]
    have hj1_ge2 : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 1)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) heta_nn]
  have htel : ∀ m, 1 ≤ m →
      ∑ j ∈ Finset.Ico 1 m, (ASeq hn z j / ((j + 1 : ℕ) : ℝ) - ASeq hn z (j - 1) / (j : ℝ)) =
        ASeq hn z (m - 1) / (m : ℝ) - 1 := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp [ASeq_zero]
      | succ q =>
        have h1 := ih (by omega)
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), h1]; simp only [Nat.add_sub_cancel]; ring
  have hsum := Finset.sum_le_sum hstep
  rw [htel E.k (by have := E.hk2; omega), ← Finset.mul_sum] at hsum
  change E.A / (E.k : ℝ) - 1 ≤ _ at hsum
  have h1 := hsum.trans (mul_le_mul_of_nonneg_left E.eta_weighted_sums_w.1 (by norm_num))
  have hdiv : (1 : ℝ) / (E.k : ℝ) ≤ 1 / E.A + (100 / 61 : ℝ) * E.e := by
    have : (1 : ℝ) / (E.k : ℝ) = (E.A / (E.k : ℝ)) / E.A := by field_simp [E.A_pos.ne', E.kR_pos.ne']
    rw [this, div_le_iff₀ E.A_pos, add_mul, one_div_mul_cancel E.A_pos.ne']
    linarith
  have h1A : 1 / E.A = ((1 - E.w) * E.t) / (1 - rVal) := by
    rw [E.one_sub_w_mul_t]; unfold rVal; field_simp [E.A_pos.ne']
  rwa [← h1A]

/-- `(w, e, dVeff)`-form sublinear `1 / k` bound. -/
theorem inv_k_le_sublinear_w (hden : 0 < 1 - (397 / 65 : ℝ) * E.e) :
    let Q := (((1 - E.w) * E.t) / (1 - rVal) + (3 / 2 : ℝ) * rVal * E.t + (60 / 13 : ℝ) * E.dVeff) /
      (1 - (397 / 65 : ℝ) * E.e)
    (1 : ℝ) / (E.k : ℝ) ≤ ((4 / 3 : ℝ) * Q) * Real.sqrt ((4 / 3 : ℝ) * Q) := by
  intro Q
  have hstep : ∀ j ∈ Finset.Ico 1 E.k,
      ASeq hn z j / cHarm j - ASeq hn z (j - 1) / cHarm (j - 1) ≤
        rVal * (E.t * E.A) * ((3 / 2 : ℝ) * (1 / cHarm (j - 1) - 1 / cHarm j)) +
          (((11 : ℝ) / 2) / cHarm j) * etaSeq hn z j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.1 hj
    have hrad := E.hRad j hj1 hjk
    set M : ℝ := 2 / 3 - rVal ^ 2
    have hM_pos : 0 < M := by unfold M rVal; norm_num
    have hX_le : XSeq hn z (j - 1) ≤ ASeq hn z (j - 1) := XSeq_le_ASeq hn z (j - 1)
    have heta_nn : 0 ≤ etaSeq hn z j := E.heta_nn j hj1 hjk
    have hsq_ub : ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
        (M * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / M) ^ 2 := by
      have hg3 := mul_le_mul_of_nonneg_right gate3_sublinear.1 (sq_nonneg (ASeq hn z (j - 1)))
      have hcross : 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j ≤
          2 * ASeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) heta_nn]
      have hexp : (M * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / M) ^ 2 =
          M ^ 2 * ASeq hn z (j - 1) ^ 2 + 2 * ASeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j +
            ((j : ℝ) * etaSeq hn z j / M) ^ 2 := by
        field_simp [hM_pos.ne']; ring
      rw [hexp]
      change _ ≤ M ^ 2 * _ at hg3
      exact hrad.trans ((add_le_add hg3 hcross).trans
        (le_add_of_nonneg_right (sq_nonneg ((j : ℝ) * etaSeq hn z j / M))))
    have hlin : (j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1) ≤
        M * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / M := by
      have hnn : 0 ≤ M * ASeq hn z (j - 1) + (j : ℝ) * etaSeq hn z j / M :=
        add_nonneg (mul_nonneg hM_pos.le (ASeq_pos hn z _).le)
          (div_nonneg (mul_nonneg (Nat.cast_nonneg j) heta_nn) hM_pos.le)
      nlinarith [sq_abs ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)),
        le_abs_self ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))]
    have hja : (j : ℝ) * aSeq hn z j - (2 / 3 : ℝ) * ASeq hn z (j - 1) ≤
        rVal * (E.t * E.A) + (11 / 2 : ℝ) * (j : ℝ) * etaSeq hn z j := by
      have hX_eq : rVal * XSeq hn z (j - 1) + M * ASeq hn z (j - 1) =
          (2 / 3 : ℝ) * ASeq hn z (j - 1) + rVal * deltaSeq hn z (j - 1) := by
        dsimp [M]; unfold deltaSeq; ring
      have hdel_le : deltaSeq hn z (j - 1) ≤ E.t * E.A := by
        rw [E.tA_eq]; exact (E.hdel (j - 1) (by omega)).2
      have h11 : 1 / M ≤ (11 / 2 : ℝ) := gate3_sublinear.2
      have hm11 : (j : ℝ) * etaSeq hn z j / M ≤ (11 / 2 : ℝ) * (j : ℝ) * etaSeq hn z j := by
        rw [div_eq_mul_one_div]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) heta_nn]
      nlinarith [rVal_pos]
    have hjR_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hcj_pos := cHarm_pos j
    have hcj1_pos := cHarm_pos (j - 1)
    have hcj_eq : cHarm j = cHarm (j - 1) * (1 + (2 / 3 : ℝ) / (j : ℝ)) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, cHarm_succ, show j - 1 + 1 = j by omega]
    have hAj_eq : ASeq hn z j = ASeq hn z (j - 1) + aSeq hn z j := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, ASeq_succ, show j - 1 + 1 = j by omega]
    have hdiff : ASeq hn z j / cHarm j - ASeq hn z (j - 1) / cHarm (j - 1) =
        ((j : ℝ) * aSeq hn z j - (2 / 3 : ℝ) * ASeq hn z (j - 1)) / ((j : ℝ) * cHarm j) := by
      rw [hAj_eq, hcj_eq]; field_simp [hjR_pos.ne', hcj_pos.ne', hcj1_pos.ne']; ring
    have hinv_diff : (1 : ℝ) / ((j : ℝ) * cHarm j) = (3 / 2 : ℝ) * (1 / cHarm (j - 1) - 1 / cHarm j) := by
      rw [hcj_eq]; field_simp [hjR_pos.ne', hcj1_pos.ne',
        (show cHarm (j - 1) * (1 + (2 / 3 : ℝ) / (j : ℝ)) ≠ 0 by rw [← hcj_eq]; exact hcj_pos.ne')]
      ring
    rw [hdiff]
    calc ((j : ℝ) * aSeq hn z j - (2 / 3 : ℝ) * ASeq hn z (j - 1)) / ((j : ℝ) * cHarm j)
        ≤ (rVal * (E.t * E.A) + (11 / 2 : ℝ) * (j : ℝ) * etaSeq hn z j) / ((j : ℝ) * cHarm j) :=
          div_le_div_of_nonneg_right hja (mul_pos hjR_pos hcj_pos).le
      _ = rVal * (E.t * E.A) * (1 / ((j : ℝ) * cHarm j)) + (((11 : ℝ) / 2) / cHarm j) * etaSeq hn z j := by
          field_simp [hjR_pos.ne', hcj_pos.ne']
      _ = _ := by rw [hinv_diff]
  have htelA : ∀ m, 1 ≤ m →
      ∑ j ∈ Finset.Ico 1 m, (ASeq hn z j / cHarm j - ASeq hn z (j - 1) / cHarm (j - 1)) =
        ASeq hn z (m - 1) / cHarm (m - 1) - 1 := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp [cHarm, ASeq_zero]
      | succ q =>
        have h1 := ih (by omega)
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), h1]; simp only [Nat.add_sub_cancel]; ring
  have htelC : ∀ m, 1 ≤ m →
      ∑ j ∈ Finset.Ico 1 m, (1 / cHarm (j - 1) - 1 / cHarm j) = 1 - 1 / cHarm (m - 1) := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp [cHarm]
      | succ q =>
        have h1 := ih (by omega)
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), h1]; simp only [Nat.add_sub_cancel]; ring
  have hsum := Finset.sum_le_sum hstep
  rw [htelA E.k (by have := E.hk2; omega), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      htelC E.k (by have := E.hk2; omega)] at hsum
  have hw_sum : ∑ j ∈ Finset.Ico 1 E.k, (((11 : ℝ) / 2) / cHarm j) * etaSeq hn z j ≤
      (60 / 13 : ℝ) * (E.dVeff * E.A) + ((397 / 65 : ℝ) / cHarm (E.k - 1)) * (E.e * E.A) := by
    calc ∑ j ∈ Finset.Ico 1 E.k, (((11 : ℝ) / 2) / cHarm j) * etaSeq hn z j
        ≤ ∑ j ∈ Finset.Ico 1 E.k,
            ((60 / 13 : ℝ) * (1 - (j : ℝ) / (E.k : ℝ)) + (397 / 65 : ℝ) / cHarm (E.k - 1)) * etaSeq hn z j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
            (inv_cHarm_weight_bound (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2)
            (E.heta_nn j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2)
      _ = (60 / 13 : ℝ) * ((1 / (E.k : ℝ)) * ∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (j : ℝ)) * etaSeq hn z j) +
            ((397 / 65 : ℝ) / cHarm (E.k - 1)) * ∑ j ∈ Finset.Ico 1 E.k, etaSeq hn z j := by
          conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hk_ne := E.kR_pos.ne'; field_simp [hk_ne]
      _ ≤ (60 / 13 : ℝ) * (E.dVeff * E.A) + ((397 / 65 : ℝ) / cHarm (E.k - 1)) * (E.e * E.A) := by
          obtain ⟨he1, _, he3⟩ := E.eta_weighted_sums_w
          have h1 : (1 / (E.k : ℝ)) * ∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (j : ℝ)) * etaSeq hn z j ≤
              E.dVeff * E.A := by
            rw [one_div, inv_mul_le_iff₀ E.kR_pos]; linarith
          have hcH_nn : 0 ≤ (397 / 65 : ℝ) / cHarm (E.k - 1) := div_nonneg (by norm_num) (cHarm_pos _).le
          linarith [mul_le_mul_of_nonneg_left he1 hcH_nn]
  have hrt_nn : 0 ≤ rVal * (E.t * E.A) * ((3 / 2 : ℝ) * (1 / cHarm (E.k - 1))) := by
    positivity [rVal_pos, E.t_pos, E.A_pos, cHarm_pos (E.k - 1)]
  have h1A_eq : (1 : ℝ) = (((1 - E.w) * E.t) / (1 - rVal)) * E.A := by
    rw [E.one_sub_w_mul_t]; have h1mr : (1 - rVal) ≠ 0 := by unfold rVal; norm_num
    field_simp [E.A_pos.ne', h1mr]
  have hinv_cH : 1 / cHarm (E.k - 1) ≤ Q := by
    dsimp [Q]
    rw [le_div_iff₀ hden]
    change E.A / cHarm (E.k - 1) - 1 ≤ _ at hsum
    have hcomb : E.A / cHarm (E.k - 1) * (1 - (397 / 65 : ℝ) * E.e) ≤
        E.A * (((1 - E.w) * E.t) / (1 - rVal) + (3 / 2 : ℝ) * rVal * E.t + (60 / 13 : ℝ) * E.dVeff) := by
      linarith [hsum, hw_sum, hrt_nn, h1A_eq,
        show ((397 / 65 : ℝ) / cHarm (E.k - 1)) * (E.e * E.A) =
          (E.A / cHarm (E.k - 1)) * ((397 / 65 : ℝ) * E.e) by ring]
    have hmulA : E.A * ((1 / cHarm (E.k - 1)) * (1 - (397 / 65 : ℝ) * E.e)) ≤
        E.A * (((1 - E.w) * E.t) / (1 - rVal) + (3 / 2 : ℝ) * rVal * E.t + (60 / 13 : ℝ) * E.dVeff) := by
      have : E.A * ((1 / cHarm (E.k - 1)) * (1 - (397 / 65 : ℝ) * E.e)) =
          E.A / cHarm (E.k - 1) * (1 - (397 / 65 : ℝ) * E.e) := by ring
      rw [this]; exact hcomb
    exact le_of_mul_le_mul_left hmulA E.A_pos
  have hQ_nn : 0 ≤ (4 / 3 : ℝ) * Q := by
    have : 0 < 1 / cHarm (E.k - 1) := div_pos one_pos (cHarm_pos _)
    linarith
  have hcube := cHarm_cube_le_four_thirds E.k (by have := E.hk2; omega)
  have hinvk_sq : ((1 : ℝ) / (E.k : ℝ)) ^ 2 ≤ (((4 / 3 : ℝ) * Q) * Real.sqrt ((4 / 3 : ℝ) * Q)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hQ_nn, ← pow_succ]
    have h1 : ((1 : ℝ) / (E.k : ℝ)) ^ 2 ≤ ((4 / 3 : ℝ) * (1 / cHarm (E.k - 1))) ^ 3 := by
      rw [div_pow, one_pow, mul_div_assoc', mul_one, div_pow]
      rw [div_le_div_iff₀ (sq_pos_of_pos E.kR_pos) (pow_pos (cHarm_pos _) 3)]
      linarith
    have h2 : ((4 / 3 : ℝ) * (1 / cHarm (E.k - 1))) ^ 3 ≤ ((4 / 3 : ℝ) * Q) ^ 3 :=
      pow_le_pow_left₀ (by positivity [cHarm_pos (E.k - 1)]) (by linarith) 3
    exact h1.trans h2
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (mul_nonneg hQ_nn (Real.sqrt_nonneg _)) hinvk_sq

end EscapeData

end TruthMines.TuranPowerSum
