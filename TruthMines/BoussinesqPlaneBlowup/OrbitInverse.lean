import TruthMines.BoussinesqPlaneBlowup.OrbitNorm

/-!
# Inverting an operator along an orbit

If `T v` is a smooth family of invertible operators close to a fixed operator `T₀` in the analytic
norm, the solution of `T v (h v) = g v` is smooth, and its analytic norm is controlled by that of
`g`. There is no loss of radius.
-/

set_option autoImplicit false

open Finset
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {W E F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem enorm_clm_id_le : ‖ContinuousLinearMap.id ℝ E‖ₑ ≤ 1 := by
  rw [enorm_eq_nnnorm]
  exact_mod_cast ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)

theorem orbitNorm_apply_le (ρ : ℝ≥0) {T : W → E →L[ℝ] F} {h : W → E} (hT : ContDiff ℝ ∞ T)
    (hh : ContDiff ℝ ∞ h) :
    orbitNorm ρ (fun v => T v (h v)) ≤ orbitNorm ρ T * orbitNorm ρ h :=
  calc _ ≤ ‖ContinuousLinearMap.id ℝ (E →L[ℝ] F)‖ₑ * orbitNorm ρ T * orbitNorm ρ h :=
        orbitNorm_bilin_le ρ (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hT hh
    _ ≤ 1 * orbitNorm ρ T * orbitNorm ρ h := by gcongr; exact enorm_clm_id_le
    _ = _ := by rw [one_mul]

/-- Partial sums of a Cauchy product. -/
theorem sum_range_antidiagonal_le (f g : ℕ → ℝ≥0∞) (m : ℕ) :
    ∑ n ∈ range m, ∑ p ∈ antidiagonal n, f p.1 * g p.2 ≤ (∑' n, f n) * ∑ n ∈ range m, g n := by
  have h1 : ∑ n ∈ range m, g n = ∑' n, if n ∈ range m then g n else 0 := by
    rw [tsum_eq_sum (s := range m) fun n hn => by simp only [hn, ite_false]]
    exact Finset.sum_congr rfl fun n hn => by simp only [hn, ite_true]
  rw [h1, ennreal_tsum_mul_tsum]
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) (ENNReal.sum_le_tsum (range m))
  refine (Finset.sum_congr rfl fun p hp => ?_).le
  have h2 : p.2 ∈ range m := by
    rw [mem_antidiagonal] at hp
    rw [mem_range] at hn ⊢
    omega
  simp only [h2, ite_true]

/-- An operator close to an invertible one is invertible. -/
theorem exists_equiv_of_near [CompleteSpace E] (T₀ : E ≃L[ℝ] F) {T : E →L[ℝ] F} {K : ℝ≥0}
    (hK : ‖(T₀.symm : F →L[ℝ] E)‖₊ ≤ K) (h : K * ‖T - T₀‖₊ < 1) :
    ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = T := by
  set A : E →L[ℝ] E := (T₀.symm : F →L[ℝ] E).comp ((T₀ : E →L[ℝ] F) - T) with hA
  have hA1 : ‖A‖ < 1 := by
    have h1 : ‖A‖₊ ≤ K * ‖T - T₀‖₊ := by
      calc _ ≤ ‖(T₀.symm : F →L[ℝ] E)‖₊ * ‖(T₀ : E →L[ℝ] F) - T‖₊ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ _ := by rw [← nnnorm_neg ((T₀ : E →L[ℝ] F) - T), neg_sub]; gcongr
    exact_mod_cast h1.trans_lt h
  refine ⟨(ContinuousLinearEquiv.ofUnit (Units.oneSub A hA1)).trans T₀, ?_⟩
  ext x
  change T₀ (x - A x) = T x
  simp [hA]

/-- **Solving along an orbit.** -/
theorem exists_orbit_solution [CompleteSpace E] (T₀ : E ≃L[ℝ] F) {K ρ : ℝ≥0}
    (hK : ‖(T₀.symm : F →L[ℝ] E)‖₊ ≤ K) {T : W → E →L[ℝ] F} (hT : ContDiff ℝ ∞ T)
    (hinv : ∀ v, ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = T v)
    (hsmall : K * orbitNorm ρ (fun v => T v - (T₀ : E →L[ℝ] F)) ≤ 1 / 2) {g : W → F}
    (hg : ContDiff ℝ ∞ g) :
    ∃ h : W → E, ContDiff ℝ ∞ h ∧ (∀ v, T v (h v) = g v) ∧
      orbitNorm ρ h ≤ 2 * K * orbitNorm ρ g := by
  choose e he using hinv
  set h : W → E := fun v => (T v).inverse (g v) with hh
  have hh' : ∀ v, h v = (e v).symm (g v) := fun v => by
    rw [hh]; simp only; rw [← he v, ContinuousLinearMap.inverse_equiv]; rfl
  have hsm : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro v
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (T v) := by
      rw [← he v]; exact contDiffAt_map_inverse (e v)
    exact (h1.comp v hT.contDiffAt).clm_apply hg.contDiffAt
  have hsol : ∀ v, T v (h v) = g v := fun v => by
    rw [hh' v, ← he v]; exact (e v).apply_symm_apply (g v)
  refine ⟨h, hsm, hsol, ?_⟩
  set R : W → E →L[ℝ] F := fun v => T v - (T₀ : E →L[ℝ] F) with hR
  have hRs : ContDiff ℝ ∞ R := hT.sub contDiff_const
  have heq : h = fun v => (T₀.symm : F →L[ℝ] E) (g v - R v (h v)) := by
    funext v
    have h2 : g v - R v (h v) = T₀ (h v) := by
      rw [← hsol v, hR]; simp
    rw [h2]; exact (T₀.symm_apply_apply (h v)).symm
  have hRh : ContDiff ℝ ∞ fun v => R v (h v) := hRs.clm_apply hsm
  set a : ℕ → ℝ≥0∞ := fun n => ‖iteratedFDeriv ℝ n h 0‖ₑ * orbitWeight ρ n with ha
  set r : ℕ → ℝ≥0∞ := fun n => ‖iteratedFDeriv ℝ n R 0‖ₑ * orbitWeight ρ n with hr
  set b : ℕ → ℝ≥0∞ := fun n => ‖iteratedFDeriv ℝ n g 0‖ₑ * orbitWeight ρ n with hb
  have hterm : ∀ n, a n ≤ K * (b n + ∑ p ∈ antidiagonal n, r p.1 * a p.2) := by
    intro n
    have h3 : ‖iteratedFDeriv ℝ n h 0‖ₑ ≤ K * (‖iteratedFDeriv ℝ n g 0‖ₑ +
        ‖iteratedFDeriv ℝ n (fun v => R v (h v)) 0‖ₑ) := by
      have h4 := (T₀.symm : F →L[ℝ] E).norm_iteratedFDeriv_comp_left (x := (0 : W)) (n := n)
        (N := ∞) (f := fun v => g v - R v (h v)) (hg.sub hRh).contDiffAt
        (by exact_mod_cast le_top)
      have h5 : iteratedFDeriv ℝ n (fun v => g v - R v (h v)) 0 =
          iteratedFDeriv ℝ n g 0 - iteratedFDeriv ℝ n (fun v => R v (h v)) 0 :=
        iteratedFDeriv_sub_apply (hg.contDiffAt.of_le (by exact_mod_cast le_top))
          (hRh.contDiffAt.of_le (by exact_mod_cast le_top))
      have h6 : ‖iteratedFDeriv ℝ n h 0‖₊ ≤ K * (‖iteratedFDeriv ℝ n g 0‖₊ +
          ‖iteratedFDeriv ℝ n (fun v => R v (h v)) 0‖₊) := by
        have h7 : ‖iteratedFDeriv ℝ n h 0‖₊ ≤ ‖(T₀.symm : F →L[ℝ] E)‖₊ *
            ‖iteratedFDeriv ℝ n (fun v => g v - R v (h v)) 0‖₊ := by
          conv_lhs => rw [heq]
          exact_mod_cast h4
        refine h7.trans ?_
        rw [h5]
        gcongr
        exact nnnorm_sub_le _ _
      simp only [enorm_eq_nnnorm]
      exact_mod_cast h6
    have h8 := enorm_iteratedFDeriv_bilin_le ρ (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hRs hsm n
    have h9 : ‖iteratedFDeriv ℝ n (fun v => R v (h v)) 0‖ₑ * orbitWeight ρ n ≤
        ∑ p ∈ antidiagonal n, r p.1 * a p.2 := by
      refine h8.trans ?_
      calc _ ≤ 1 * ∑ p ∈ antidiagonal n, r p.1 * a p.2 := by gcongr; exact enorm_clm_id_le
        _ = _ := one_mul _
    calc a n ≤ K * (‖iteratedFDeriv ℝ n g 0‖ₑ +
          ‖iteratedFDeriv ℝ n (fun v => R v (h v)) 0‖ₑ) * orbitWeight ρ n := by
          simp only [ha]; gcongr
      _ = K * (b n + ‖iteratedFDeriv ℝ n (fun v => R v (h v)) 0‖ₑ * orbitWeight ρ n) := by
          simp only [hb]; ring
      _ ≤ _ := by gcongr
  have hsum : ∀ m, ∑ n ∈ range m, a n ≤ 2 * K * orbitNorm ρ g := by
    intro m
    set P := ∑ n ∈ range m, a n with hP
    have hPtop : P ≠ (⊤ : ℝ≥0∞) := (ENNReal.sum_lt_top.mpr fun n _ =>
      ENNReal.mul_lt_top enorm_lt_top ENNReal.coe_lt_top).ne
    have h1 : P ≤ K * orbitNorm ρ g + P / 2 := by
      calc P ≤ ∑ n ∈ range m, K * (b n + ∑ p ∈ antidiagonal n, r p.1 * a p.2) :=
            Finset.sum_le_sum fun n _ => hterm n
        _ = K * (∑ n ∈ range m, b n + ∑ n ∈ range m, ∑ p ∈ antidiagonal n, r p.1 * a p.2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ K * (orbitNorm ρ g + orbitNorm ρ R * P) := by
            gcongr
            · exact ENNReal.sum_le_tsum (range m)
            · exact sum_range_antidiagonal_le r a m
        _ = K * orbitNorm ρ g + (K * orbitNorm ρ R) * P := by ring
        _ ≤ K * orbitNorm ρ g + 1 / 2 * P := by gcongr
        _ = _ := by rw [one_div, mul_comm (2 : ℝ≥0∞)⁻¹, ← div_eq_mul_inv]
    have h2 : P / 2 ≤ K * orbitNorm ρ g := by
      have h3 : P / 2 + P / 2 ≤ K * orbitNorm ρ g + P / 2 := by rwa [ENNReal.add_halves]
      exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hPtop two_ne_zero)).mp h3
    calc P = 2 * (P / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ 2 * (K * orbitNorm ρ g) := by gcongr
      _ = _ := by ring
  rw [orbitNorm, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le hsum

end TruthMines.BoussinesqPlaneBlowup
