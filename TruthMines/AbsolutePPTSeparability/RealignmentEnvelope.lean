import TruthMines.AbsolutePPTSeparability.RealignmentMap
import TruthMines.AbsolutePPTSeparability.TwoQutritPurity
import TruthMines.AbsolutePPTSeparability.CurvedBoundaryStates

/-!
# Sharp Trace-Centered Realignment Purity Envelope and Exact `9 / 11` Two-Qutrit APPT Maximum

Proves the universal trace-centered realignment purity envelope across arbitrary bipartite
dimensions `m ⊗ n` (`2 ≤ m`, `1 ≤ n`):
- **`realignMap_contraction_le_purity_envelope`**: for every quantum state `ρ` on `ℂ^m ⊗ ℂ^n` with
  `(ρ * ρ).trace.re ≤ (m : ℝ) / n` and every contraction `W` (`(1 - W * Wᴴ).PosSemidef`),
  `((realignMap ρ * Wᴴ).trace).re ≤ 1 / √(m * n) + √(m^2 - 1) * √((ρ * ρ).trace.re - 1 / (m * n))`.
- **`twoQutrit_realignment_le_nine_elevenths`**: combining the envelope with our single-LMI
  Positivstellensatz purity bound `Tr(ρ^2) ≤ 17 / 121` (`TwoQutritPurity.lean`) proves that every
  two-qutrit `IsAbsolutelyPPT` state `ρ` and contraction `W` satisfy
  `((realignMap ρ * Wᴴ).trace).re ≤ 9 / 11 < 1`.
- **`exists_twoQutrit_isAbsolutelyPPT_realignment_eq`**: exact attainment `9 / 11` on `APPT_{3, 3}`,
  proving that `9 / 11` is the exact global maximum of the realignment trace norm over `APPT_{3, 3}`
  (sharpening Arunachalam–Johnston–Russo's qualitative bound `≤ 1` on `3 ⊗ 3`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

private theorem monotone_realignment_envelope {m n : ℝ} {P t : ℝ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hP_hi : P ≤ m / n) :
    (Real.sqrt (m * n))⁻¹ * t + Real.sqrt (m ^ 2 - t ^ 2) * Real.sqrt (P - 1 / (m * n)) ≤
      1 / Real.sqrt (m * n) + Real.sqrt (m ^ 2 - 1) * Real.sqrt (P - 1 / (m * n)) := by
  have hmn_pos : 0 < m * n := by positivity
  have hm2_1_pos : 0 < m ^ 2 - 1 := by nlinarith
  have hm2_t : 0 ≤ m ^ 2 - t ^ 2 := by nlinarith
  have hsqrt_m2_1_pos : 0 < Real.sqrt (m ^ 2 - 1) := Real.sqrt_pos.mpr hm2_1_pos
  let s_inv : ℝ := (Real.sqrt (m * n))⁻¹
  let b_env : ℝ := Real.sqrt (P - 1 / (m * n))
  have hb_le : b_env ≤ s_inv * Real.sqrt (m ^ 2 - 1) := by
    dsimp [b_env, s_inv]
    have hsq_le : P - 1 / (m * n) ≤ ((Real.sqrt (m * n))⁻¹ * Real.sqrt (m ^ 2 - 1)) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hmn_pos.le, Real.sq_sqrt hm2_1_pos.le]
      have h1 : m / n - 1 / (m * n) = (m * n)⁻¹ * (m ^ 2 - 1) := by field_simp
      linarith
    exact le_trans (Real.sqrt_le_sqrt hsq_le) (by rw [Real.sqrt_sq (by positivity)])
  have hrad_diff : Real.sqrt (m ^ 2 - t ^ 2) - Real.sqrt (m ^ 2 - 1) ≤
      (1 - t) / Real.sqrt (m ^ 2 - 1) := by
    have hprod_id : (Real.sqrt (m ^ 2 - t ^ 2) - Real.sqrt (m ^ 2 - 1)) *
        (Real.sqrt (m ^ 2 - t ^ 2) + Real.sqrt (m ^ 2 - 1)) = 1 - t ^ 2 := by
      have h1 : Real.sqrt (m ^ 2 - t ^ 2) ^ 2 = m ^ 2 - t ^ 2 := Real.sq_sqrt hm2_t
      have h2 : Real.sqrt (m ^ 2 - 1) ^ 2 = m ^ 2 - 1 := Real.sq_sqrt hm2_1_pos.le
      nlinarith
    have hge_2 : 2 * Real.sqrt (m ^ 2 - 1) ≤
        Real.sqrt (m ^ 2 - t ^ 2) + Real.sqrt (m ^ 2 - 1) := by
      have : Real.sqrt (m ^ 2 - 1) ≤ Real.sqrt (m ^ 2 - t ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      linarith
    rw [le_div_iff₀ hsqrt_m2_1_pos]
    nlinarith [Real.sqrt_nonneg (m ^ 2 - t ^ 2)]
  have h1 : b_env * (Real.sqrt (m ^ 2 - t ^ 2) - Real.sqrt (m ^ 2 - 1)) ≤
      b_env * ((1 - t) / Real.sqrt (m ^ 2 - 1)) :=
    mul_le_mul_of_nonneg_left hrad_diff (Real.sqrt_nonneg _)
  have h2 : b_env * ((1 - t) / Real.sqrt (m ^ 2 - 1)) ≤
      (s_inv * Real.sqrt (m ^ 2 - 1)) * ((1 - t) / Real.sqrt (m ^ 2 - 1)) :=
    mul_le_mul_of_nonneg_right hb_le (div_nonneg (by linarith) hsqrt_m2_1_pos.le)
  have h3 : (s_inv * Real.sqrt (m ^ 2 - 1)) * ((1 - t) / Real.sqrt (m ^ 2 - 1)) =
      s_inv * (1 - t) := by
    have : Real.sqrt (m ^ 2 - 1) ≠ 0 := hsqrt_m2_1_pos.ne'
    field_simp
  have hs_eq : s_inv = 1 / Real.sqrt (m * n) := (one_div _).symm
  change s_inv * t + Real.sqrt (m ^ 2 - t ^ 2) * b_env ≤
    1 / Real.sqrt (m * n) + Real.sqrt (m ^ 2 - 1) * b_env
  linarith

/-- **Sharp Trace-Centered Realignment Purity Envelope**:
for any quantum state `ρ` on `ℂ^m ⊗ ℂ^n` (`2 ≤ m`, `1 ≤ n`) with `(ρ * ρ).trace.re ≤ (m : ℝ) / n`
and any contraction `W` (`(1 - W * Wᴴ).PosSemidef`),
`((realignMap ρ * Wᴴ).trace).re ≤ 1 / √(m * n) + √(m^2 - 1) * √((ρ * ρ).trace.re - 1 / (m * n))`. -/
theorem realignMap_contraction_le_purity_envelope {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hρ : IsQuantumState ρ)
    (hpurity_le : (ρ * ρ).trace.re ≤ (m : ℝ) / (n : ℝ))
    {W : Matrix (Fin m × Fin m) (Fin n × Fin n) ℂ}
    (hW : ((1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) - W * Wᴴ).PosSemidef) :
    ((realignMap ρ * Wᴴ).trace).re ≤
      1 / Real.sqrt ((m : ℝ) * (n : ℝ)) +
        Real.sqrt ((m : ℝ) ^ 2 - 1) *
          Real.sqrt ((ρ * ρ).trace.re - 1 / ((m : ℝ) * (n : ℝ))) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmn_pos : 0 < (m : ℝ) * (n : ℝ) := by positivity
  let Idx := (Fin m × Fin m) × (Fin n × Fin n)
  let E₀ : Idx → ℂ := realignUnitIdentity m n
  have hE₀_norm : (∑ p : Idx, Complex.normSq (E₀ p)) = 1 :=
    realignUnitIdentity_normSq_sum (by omega) hn
  have hW_frob : (∑ p : Idx, Complex.normSq (W p.1 p.2)) ≤ (m : ℝ) ^ 2 :=
    contraction_frob_le hW
  let cW : ℂ := ∑ p : Idx, E₀ p * star (W p.1 p.2)
  have hcW_le : Complex.normSq cW ≤ 1 :=
    contraction_realignUnitIdentity_normSq_le (by omega) hn hW
  let R : Idx → ℂ := fun p => realignMap ρ p.1 p.2
  have hR_E₀ : (∑ p : Idx, R p * star (E₀ p)) =
      (((Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹ : ℝ) : ℂ) := by
    dsimp [R, E₀, realignUnitIdentity, realignMap]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    trans (((Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹ : ℝ) : ℂ) * ρ.trace
    · simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_eq_single i₁]
      · refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_eq_single j₁]
        · simp [mul_comm]
        · intro j₂ _ hj₂; simp [Ne.symm hj₂]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i₂ _ hi₂
        refine Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => by simp [Ne.symm hi₂]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [hρ.2, mul_one]
  have hR_frob : (∑ p : Idx, Complex.normSq (R p)) = (ρ * ρ).trace.re := by
    have hherm := hρ.1.1
    have htr : (ρ * ρ).trace.re = ∑ q₁ : Fin m × Fin n, ∑ q₂ : Fin m × Fin n,
        Complex.normSq (ρ q₁ q₂) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by
        have hq := congrFun (congrFun hherm q₂) q₁
        simp only [Matrix.conjTranspose_apply] at hq
        rw [← hq]
        simp [Complex.normSq_apply]
    rw [htr]
    dsimp [R, realignMap]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
  let s_inv : ℝ := (Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹
  let R₀ : Idx → ℂ := fun p => R p - (s_inv : ℂ) * E₀ p
  let W₀ : Idx → ℂ := fun p => W p.1 p.2 - star cW * E₀ p
  have hn1 : ∀ z : ℂ, (Complex.normSq z : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj]
  have hsum_EE : (∑ p : Idx, E₀ p * star (E₀ p)) = 1 := by
    simp_rw [← hn1, ← Complex.ofReal_sum, hE₀_norm, Complex.ofReal_one]
  have hpair_split : ((realignMap ρ * Wᴴ).trace).re =
      (Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹ * cW.re + (∑ p : Idx, R₀ p * star (W₀ p)).re := by
    have htr_eq : (realignMap ρ * Wᴴ).trace = ∑ p : Idx, R p * star (W p.1 p.2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, R]
      exact (Fintype.sum_prod_type (fun p : Idx => realignMap ρ p.1 p.2 * star (W p.1 p.2))).symm
    rw [htr_eq]
    have h1 : (∑ p : Idx, R₀ p * star (W₀ p)) =
        (∑ p : Idx, R p * star (W p.1 p.2)) - (s_inv : ℂ) * cW := by
      trans (∑ p : Idx, R p * star (W p.1 p.2)) -
          cW * (∑ p : Idx, R p * star (E₀ p)) -
          (s_inv : ℂ) * (∑ p : Idx, E₀ p * star (W p.1 p.2)) +
          ((s_inv : ℂ) * cW) * (∑ p : Idx, E₀ p * star (E₀ p))
      · simp only [R₀, W₀, star_sub, star_mul, star_star, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      · change (∑ p : Idx, R p * star (W p.1 p.2)) - cW * (∑ p : Idx, R p * star (E₀ p)) -
            (s_inv : ℂ) * cW + ((s_inv : ℂ) * cW) * (∑ p : Idx, E₀ p * star (E₀ p)) = _
        rw [hR_E₀, hsum_EE]; dsimp [s_inv]; ring
    have hre := congrArg Complex.re h1
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    change (∑ p : Idx, R₀ p * star (W₀ p)).re =
      (∑ p : Idx, R p * star (W p.1 p.2)).re -
        (Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹ * cW.re at hre
    linarith
  have hR₀_norm : (∑ p : Idx, Complex.normSq (R₀ p)) =
      (ρ * ρ).trace.re - 1 / ((m : ℝ) * (n : ℝ)) := by
    have h1 : (∑ p : Idx, (Complex.normSq (R₀ p) : ℂ)) =
        (∑ p : Idx, (Complex.normSq (R p) : ℂ)) - ((s_inv ^ 2 : ℝ) : ℂ) := by
      simp_rw [hn1]
      have hstar_s : star (s_inv : ℂ) = (s_inv : ℂ) := by simp
      have hRE_conj : (∑ p : Idx, E₀ p * star (R p)) = (s_inv : ℂ) := by
        have := congrArg star hR_E₀
        simpa [star_sum, star_mul, mul_comm, s_inv] using this
      trans (∑ p : Idx, R p * star (R p)) - (s_inv : ℂ) * (∑ p : Idx, R p * star (E₀ p)) -
          (s_inv : ℂ) * (∑ p : Idx, E₀ p * star (R p)) +
          ((s_inv ^ 2 : ℝ) : ℂ) * (∑ p : Idx, E₀ p * star (E₀ p))
      · simp only [R₀, star_sub, star_mul, hstar_s, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        push_cast
        refine Finset.sum_congr rfl fun p _ => by ring
      · rw [hR_E₀, hRE_conj, hsum_EE]; dsimp [s_inv]; push_cast; ring
    have hre := congrArg Complex.re h1
    simp only [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.ofReal_re] at hre
    have hs2 : s_inv ^ 2 = 1 / ((m : ℝ) * (n : ℝ)) := by
      dsimp [s_inv]; rw [inv_pow, Real.sq_sqrt hmn_pos.le, one_div]
    linarith [hR_frob, hs2]
  have hW₀_norm : (∑ p : Idx, Complex.normSq (W₀ p)) ≤ (m : ℝ) ^ 2 - Complex.normSq cW := by
    have h1 : (∑ p : Idx, (Complex.normSq (W₀ p) : ℂ)) =
        (∑ p : Idx, (Complex.normSq (W p.1 p.2) : ℂ)) - (Complex.normSq cW : ℂ) := by
      simp_rw [hn1]
      have hWE : (∑ p : Idx, W p.1 p.2 * star (E₀ p)) = star cW := by
        simp [cW, star_sum, star_mul]
      trans (∑ p : Idx, W p.1 p.2 * star (W p.1 p.2)) - cW * (∑ p : Idx, W p.1 p.2 * star (E₀ p)) -
          star cW * (∑ p : Idx, E₀ p * star (W p.1 p.2)) +
          (cW * star cW) * (∑ p : Idx, E₀ p * star (E₀ p))
      · simp only [W₀, star_sub, star_mul, star_star, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      · change (∑ p : Idx, W p.1 p.2 * star (W p.1 p.2)) - cW * (∑ p : Idx, W p.1 p.2 * star (E₀ p)) -
            star cW * cW + (cW * star cW) * (∑ p : Idx, E₀ p * star (E₀ p)) = _
        rw [hWE, hsum_EE]; ring
    have hre := congrArg Complex.re h1
    simp only [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.ofReal_re] at hre
    linarith [hW_frob]
  have hR₀_nn : 0 ≤ (ρ * ρ).trace.re - 1 / ((m : ℝ) * (n : ℝ)) := by
    rw [← hR₀_norm]; exact Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
  let t : ℝ := Real.sqrt (Complex.normSq cW)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := by
    dsimp [t]; exact le_trans (Real.sqrt_le_sqrt hcW_le) (by norm_num)
  have htsq : t ^ 2 = Complex.normSq cW := Real.sq_sqrt (Complex.normSq_nonneg cW)
  have hcW_re_le : cW.re ≤ t := by
    dsimp [t]
    have hle : cW.re ^ 2 ≤ Complex.normSq cW := by
      simp [Complex.normSq_apply, sq]; nlinarith [sq_nonneg cW.im]
    exact le_trans (le_abs_self cW.re) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle)
  have hm2_t : 0 ≤ (m : ℝ) ^ 2 - t ^ 2 := by nlinarith
  have hRW_re_le : (∑ p : Idx, R₀ p * star (W₀ p)).re ≤
      Real.sqrt ((m : ℝ) ^ 2 - t ^ 2) *
        Real.sqrt ((ρ * ρ).trace.re - 1 / ((m : ℝ) * (n : ℝ))) := by
    have hcs_RW := complex_frob_re_sq_le (Finset.univ : Finset Idx) R₀ W₀
    rw [hR₀_norm] at hcs_RW
    have hcs_le : ((∑ p : Idx, R₀ p * star (W₀ p)).re) ^ 2 ≤
        (Real.sqrt ((m : ℝ) ^ 2 - t ^ 2) *
          Real.sqrt ((ρ * ρ).trace.re - 1 / ((m : ℝ) * (n : ℝ)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm2_t, Real.sq_sqrt hR₀_nn, htsq]
      calc ((∑ p : Idx, R₀ p * star (W₀ p)).re) ^ 2
          ≤ ((ρ * ρ).trace.re - 1 / ((m : ℝ) * (n : ℝ))) * (∑ p : Idx, Complex.normSq (W₀ p)) := hcs_RW
        _ ≤ ((ρ * ρ).trace.re - 1 / ((m : ℝ) * (n : ℝ))) * ((m : ℝ) ^ 2 - Complex.normSq cW) :=
            mul_le_mul_of_nonneg_left hW₀_norm hR₀_nn
        _ = ((m : ℝ) ^ 2 - Complex.normSq cW) * ((ρ * ρ).trace.re - 1 / ((m : ℝ) * (n : ℝ))) :=
            mul_comm _ _
    have habs := sq_le_sq.mp hcs_le
    have hrad_nn : 0 ≤ Real.sqrt ((m : ℝ) ^ 2 - t ^ 2) *
        Real.sqrt ((ρ * ρ).trace.re - 1 / ((m : ℝ) * (n : ℝ))) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg hrad_nn] at habs
    exact (abs_le.mp habs).2
  have hs_nn : 0 ≤ (Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hs_t : (Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹ * cW.re ≤
      (Real.sqrt ((m : ℝ) * (n : ℝ)))⁻¹ * t := mul_le_mul_of_nonneg_left hcW_re_le hs_nn
  have hmono := monotone_realignment_envelope hmR hnR ht0 ht1 hpurity_le
  rw [hpair_split]
  linarith

/-- **Exact `9 / 11` Global Upper Bound for Realignment on Two-Qutrit `APPT_{3, 3}`**:
every two-qutrit state `ρ` satisfying `IsAbsolutelyPPT ρ` and every `9 × 9` contraction `W`
(`(1 - W * Wᴴ).PosSemidef`) satisfy `((realignMap ρ * Wᴴ).trace).re ≤ 9 / 11`. -/
theorem twoQutrit_realignment_le_nine_elevenths
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hρ : IsAbsolutelyPPT ρ)
    {W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hW : ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) - W * Wᴴ).PosSemidef) :
    ((realignMap ρ * Wᴴ).trace).re ≤ (9 : ℝ) / 11 := by
  have hp17 : (ρ * ρ).trace.re ≤ (17 : ℝ) / 121 :=
    (twoQutrit_purity_le_of_isAbsolutelyPPT hρ).2
  have hp1 : (ρ * ρ).trace.re ≤ ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by norm_num; linarith
  have henv := realignMap_contraction_le_purity_envelope (by norm_num) (by norm_num) hρ.1 hp1 hW
  have hsqrt9 : Real.sqrt (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = 3 := by
    have : ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hrad_le : Real.sqrt (((3 : ℕ) : ℝ) ^ 2 - 1) *
      Real.sqrt ((ρ * ρ).trace.re - 1 / (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ))) ≤ (16 : ℝ) / 33 := by
    have h8 : (0 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ 2 - 1 := by norm_num
    rw [← Real.sqrt_mul h8]
    have hsub : (((3 : ℕ) : ℝ) ^ 2 - 1) *
        ((ρ * ρ).trace.re - 1 / (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ))) ≤ ((16 : ℝ) / 33) ^ 2 := by
      norm_num; linarith
    exact le_trans (Real.sqrt_le_sqrt hsub) (by rw [Real.sqrt_sq (by norm_num)])
  rw [hsqrt9] at henv
  linarith

/-- Unitary conjugation preserves `IsAbsolutelyPPT`. -/
theorem IsAbsolutelyPPT.unitaryConj {m n : ℕ}
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hρ : IsAbsolutelyPPT ρ)
    {U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ) :
    IsAbsolutelyPPT (TruthMines.AbsolutePPTSeparability.unitaryConj U ρ) := by
  have hUinv : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · unfold TruthMines.AbsolutePPTSeparability.unitaryConj
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hρ.1.1.1.eq, Matrix.mul_assoc]
    · have hquad : star x ⬝ᵥ (U * ρ * Uᴴ).mulVec x =
          star (Uᴴ *ᵥ x) ⬝ᵥ ρ.mulVec (Uᴴ *ᵥ x) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hquad]
      exact hρ.1.1.dotProduct_mulVec_nonneg (Uᴴ *ᵥ x)
  · unfold TruthMines.AbsolutePPTSeparability.unitaryConj
    rw [Matrix.trace_mul_comm (U * ρ) Uᴴ, ← Matrix.mul_assoc, hUinv, Matrix.one_mul]
    exact hρ.1.2
  · have hcomp : TruthMines.AbsolutePPTSeparability.unitaryConj V
        (TruthMines.AbsolutePPTSeparability.unitaryConj U ρ) =
        TruthMines.AbsolutePPTSeparability.unitaryConj (V * U) ρ := by
      simp only [TruthMines.AbsolutePPTSeparability.unitaryConj, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    rw [hcomp]
    exact hρ.2 (V * U) (Submonoid.mul_mem _ hV hU)

private noncomputable def qutritDiagOrthogonal (i j : Fin 3) : ℝ :=
  match i.1, j.1 with
  | 0, 0 => (Real.sqrt 3)⁻¹
  | 1, 0 => (Real.sqrt 3)⁻¹
  | 2, 0 => (Real.sqrt 3)⁻¹
  | 0, 1 => (Real.sqrt 2)⁻¹
  | 1, 1 => -(Real.sqrt 2)⁻¹
  | 2, 1 => 0
  | 0, 2 => (Real.sqrt 6)⁻¹
  | 1, 2 => (Real.sqrt 6)⁻¹
  | _, _ => -2 * (Real.sqrt 6)⁻¹

private theorem qutritDiagOrthogonal_transpose_mul_self (k₁ k₂ : Fin 3) :
    (∑ r : Fin 3, qutritDiagOrthogonal r k₁ * qutritDiagOrthogonal r k₂) =
      if k₁ = k₂ then 1 else 0 := by
  have h3 : ((Real.sqrt 3)⁻¹) ^ 2 = (1 : ℝ) / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have h6 : ((Real.sqrt 6)⁻¹) ^ 2 = (1 : ℝ) / 6 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp [Fin.sum_univ_three, qutritDiagOrthogonal] <;>
    nlinarith [h3, h2, h6]

private noncomputable def twoQutritMaxEntUnitary :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p q =>
    if p.1 = p.2 ∧ q.1 = q.2 then
      (qutritDiagOrthogonal p.1 q.1 : ℂ)
    else if p = q then 1 else 0

private theorem twoQutritMaxEntUnitary_mem_unitaryGroup :
    twoQutritMaxEntUnitary ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext q₁ q₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  by_cases hq1 : q₁.1 = q₁.2
  · rw [Fintype.sum_prod_type]
    have hrow : ∀ r : Fin 3,
        (∑ s : Fin 3, star (twoQutritMaxEntUnitary (r, s) q₁) *
          twoQutritMaxEntUnitary (r, s) q₂) =
        star (twoQutritMaxEntUnitary (r, r) q₁) * twoQutritMaxEntUnitary (r, r) q₂ := fun r => by
      rw [Finset.sum_eq_single r]
      · intro s _ hs
        have hne : (r, s) ≠ q₁ := by
          intro h
          rw [Prod.mk.injEq] at h
          exact hs (by rw [h.2, ← hq1, ← h.1])
        simp [twoQutritMaxEntUnitary, Ne.symm hs, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hrow]
    by_cases hq2 : q₂.1 = q₂.2
    · have hterm : ∀ r : Fin 3,
          star (twoQutritMaxEntUnitary (r, r) q₁) * twoQutritMaxEntUnitary (r, r) q₂ =
          ((qutritDiagOrthogonal r q₁.1 * qutritDiagOrthogonal r q₂.1 : ℝ) : ℂ) := fun r => by
        simp [twoQutritMaxEntUnitary, hq1, hq2]
      simp_rw [hterm, ← Complex.ofReal_sum, qutritDiagOrthogonal_transpose_mul_self]
      have heq_iff : (q₁.1 = q₂.1) ↔ (q₁ = q₂) := by
        constructor
        · intro h; exact Prod.ext h (by rw [← hq1, ← hq2, h])
        · intro h; exact congrArg Prod.fst h
      by_cases hk : q₁.1 = q₂.1
      · simp [heq_iff.mp hk]
      · have hne : q₁ ≠ q₂ := fun h => hk (heq_iff.mpr h)
        simp [hk, hne]
    · have h0 : ∀ r : Fin 3, twoQutritMaxEntUnitary (r, r) q₂ = 0 := fun r => by
        have hne : (r, r) ≠ q₂ := fun h => hq2 (by rw [← h])
        simp [twoQutritMaxEntUnitary, hq2, hne]
      have hne : q₁ ≠ q₂ := fun h => hq2 (h ▸ hq1)
      simp [h0, hne]
  · have hcol : ∀ p : Fin 3 × Fin 3,
        twoQutritMaxEntUnitary p q₁ = if p = q₁ then 1 else 0 := fun p => by
      simp [twoQutritMaxEntUnitary, hq1]
    simp_rw [hcol]
    rw [Finset.sum_eq_single q₁]
    · simp [twoQutritMaxEntUnitary, hq1]
    · intro p _ hp; simp [hp]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Exact Sharpness of the `9 / 11` Two-Qutrit APPT Realignment Bound**:
there exist an explicit two-qutrit state `ρ ∈ APPT_{3, 3}` and a `9 × 9` contraction `W`
(`(1 - W * Wᴴ).PosSemidef`) attaining `((realignMap ρ * Wᴴ).trace).re = 9 / 11`. -/
theorem exists_twoQutrit_isAbsolutelyPPT_realignment_eq :
    ∃ (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
      (W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ),
      IsAbsolutelyPPT ρ ∧
      ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) - W * Wᴴ).PosSemidef ∧
      ((realignMap ρ * Wᴴ).trace).re = (9 : ℝ) / 11 := by
  let ρ₀ := curvedDiagState (m := 3) (n := 3) (by norm_num) (by norm_num)
    ((1 : ℝ) / 11) ((1 : ℝ) / 11)
  let U := twoQutritMaxEntUnitary
  let ρ := unitaryConj U ρ₀
  let W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := 1
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ :=
    twoQutritMaxEntUnitary_mem_unitaryGroup
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU_mem)
  refine ⟨ρ, W,
    (curvedDiagState_isAbsolutelyPPT (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (le_refl _)).unitaryConj hU_mem,
    by simpa [W] using
      (Matrix.PosSemidef.zero : (0 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ).PosSemidef),
    ?_⟩
  have hsqrt11 : Real.sqrt (((1 : ℝ) / 11) * ((1 : ℝ) / 11)) = (1 : ℝ) / 11 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  have hZ : curvedTrace 3 3 ((1 : ℝ) / 11) ((1 : ℝ) / 11) = 1 := by
    unfold curvedTrace; rw [hsqrt11]; norm_num
  let p0 : Fin 3 × Fin 3 := (0, 0)
  have hspec : ∀ p : Fin 3 × Fin 3,
      (curvedSpectrum (m := 3) (n := 3) (by norm_num) (by norm_num)
        ((1 : ℝ) / 11) ((1 : ℝ) / 11) p : ℂ) =
      ((1 : ℂ) / 11) + if p = p0 then ((2 : ℂ) / 11) else 0 := by
    intro p
    unfold curvedSpectrum curvedRawSpectrum
    rw [hZ, div_one, hsqrt11]
    change ((if p = p0 then (1 : ℝ) / 11 + 2 * ((1 : ℝ) / 11) else
      if p = ((1 : Fin 3), (1 : Fin 3)) then (1 : ℝ) / 11 else (1 : ℝ) / 11 : ℝ) : ℂ) = _
    by_cases hp : p = p0
    · subst hp; norm_num
    · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num
  have hρ_diag : ∀ i₁ i₂ : Fin 3,
      ρ (i₁, i₁) (i₂, i₂) =
        ((1 : ℂ) / 11) * (if i₁ = i₂ then 1 else 0) + ((2 : ℂ) / 33) := by
    intro i₁ i₂
    have hUU_ii := congrFun (congrFun hUU (i₁, i₁)) (i₂, i₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Prod.mk.injEq, and_self] at hUU_ii
    simp only [ρ, unitaryConj, ρ₀, curvedDiagState, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hspec]
    trans ((1 : ℂ) / 11) * (∑ p : Fin 3 × Fin 3, U (i₁, i₁) p * star (U (i₂, i₂) p)) +
        ∑ p : Fin 3 × Fin 3, if p = p0 then ((2 : ℂ) / 11) * (U (i₁, i₁) p * star (U (i₂, i₂) p)) else 0
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    · rw [hUU_ii, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hU0 : ∀ i : Fin 3, U (i, i) p0 = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) := fun i => by
        fin_cases i <;> simp [U, twoQutritMaxEntUnitary, p0, qutritDiagOrthogonal]
      rw [hU0 i₁, hU0 i₂]
      have h3 : (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) = (1 : ℂ) / 3 := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
          Real.sq_sqrt (by norm_num)]
        norm_num
      rw [h3]
      by_cases hi : i₁ = i₂ <;> simp [hi] <;> ring
  simp only [W, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace, Matrix.diag,
    Fintype.sum_prod_type, realignMap, Matrix.of_apply]
  simp_rw [hρ_diag, Fin.sum_univ_three]
  norm_num

end TruthMines.AbsolutePPTSeparability
