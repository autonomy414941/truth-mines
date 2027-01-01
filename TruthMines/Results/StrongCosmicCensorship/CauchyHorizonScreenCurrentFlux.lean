module

public import TruthMines.Results.StrongCosmicCensorship.CauchyHorizonScreenCurrentLift

/-!
# Boosted Screen-Current Coercivity and Rademacher Slice Integration-by-Parts Null Cancellation

Principal transverse-shear divergence coercivity (`dnBoostR4_principal_coercivity4`,
`dnCurrentU4_boxed_div_lower_bound_2theta4`), Rademacher slice integration-by-parts null
cancellation (`slice_rademacher_ibp_null_cancel3`), and clamped base-shear bounds
(`clampedBaseShearF0_properties4`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Topology Metric Set Filter
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (
  spatialProj4 joinTimeSpatial4 joinTimeSpatial4_spatialProj4 continuous_spatialProj4
  continuous_joinTimeSpatial4)

local notation "I₄" => 𝓘(ℝ, Vec4)

/-- Outside the open boost window `(b_min / 2, 2 * b_max)`, both `boostWindowCutoff4 b_min b_max`
and its derivative vanish identically. -/
lemma boostWindowCutoff4_and_deriv_eq_zero_outside
    {b_min b_max t : ℝ} (hb_min : 0 < b_min) (hb_max : 0 < b_max)
    (ht : t ≤ b_min / 2 ∨ 2 * b_max ≤ t) :
    boostWindowCutoff4 b_min b_max t = 0 ∧
    deriv (boostWindowCutoff4 b_min b_max) t = 0 := by
  have hc_d : Continuous (deriv (boostWindowCutoff4 b_min b_max)) :=
    (contDiff_boostWindowCutoff4 b_min b_max).continuous_deriv (by simp)
  have hcl : IsClosed {s : ℝ | deriv (boostWindowCutoff4 b_min b_max) s = 0} :=
    isClosed_eq hc_d continuous_const
  rcases ht with hle | hge
  · refine ⟨boostWindowCutoff4_eq_zero_of_le hb_min hle, ?_⟩
    have hsub : Set.Iio (b_min / 2) ⊆ {s : ℝ | deriv (boostWindowCutoff4 b_min b_max) s = 0} := by
      intro s hs
      have hev : boostWindowCutoff4 b_min b_max =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hs] with r hr
        exact boostWindowCutoff4_eq_zero_of_le hb_min (le_of_lt hr)
      change deriv (boostWindowCutoff4 b_min b_max) s = 0
      rw [hev.deriv_eq, deriv_const]
    have hcl_sub := hcl.closure_subset_iff.mpr hsub
    rw [closure_Iio] at hcl_sub
    exact hcl_sub hle
  · refine ⟨boostWindowCutoff4_eq_zero_of_ge hb_max hge, ?_⟩
    have hsub : Set.Ioi (2 * b_max) ⊆ {s : ℝ | deriv (boostWindowCutoff4 b_min b_max) s = 0} := by
      intro s hs
      have hev : boostWindowCutoff4 b_min b_max =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
        exact boostWindowCutoff4_eq_zero_of_ge hb_max (le_of_lt hr)
      change deriv (boostWindowCutoff4 b_min b_max) s = 0
      rw [hev.deriv_eq, deriv_const]
    have hcl_sub := hcl.closure_subset_iff.mpr hsub
    rw [closure_Ioi] at hcl_sub
    exact hcl_sub hge

/-- Pointwise differentiability and tangential directional derivative bounds (`X 1 = 0`) for
`(H.γ_ch ·).det`, `mat2Inv (H.γ_ch ·)`, and `dnDensity4 H` on a Cauchy-horizon strip. -/
lemma mat2Inv_and_density_dirDeriv4_bounds
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {z : Vec4} (hz_t : z ∈ H.c_ch.target)
    {Ω_lo Ω_hi γ_lo γ_hi C_K : ℝ}
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hΩ_lo : Ω_lo ≤ H.Ω_ch z) (hΩ_hi : H.Ω_ch z ≤ Ω_hi)
    (hγ_b : ∀ v : Fin 2 → ℝ,
      γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
      ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2))
    (hdΩ_ang : |pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K)
    (hdγ_ang : screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
      screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
      screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) :
    (2 * Ω_lo ^ 2 * γ_lo ≤ dnDensity4 H z) ∧
    (dnDensity4 H z ≤ 4 * Ω_hi ^ 2 * γ_hi) ∧
    DifferentiableAt ℝ (dnDensity4 H) z ∧
    (∀ a b : Fin 2, DifferentiableAt ℝ (fun w => mat2Inv (H.γ_ch w) a b) z) ∧
    (∀ (X : Fin 4 → ℝ) {B_X : ℝ}, X 1 = 0 → 0 ≤ B_X → (∀ α : Fin 4, |X α| ≤ B_X) →
      (∀ a b : Fin 2,
        |dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) a b) z| ≤
          (12 * C_K / γ_lo ^ 2 + 96 * γ_hi ^ 2 * C_K / γ_lo ^ 4) * B_X) ∧
      (|dirDeriv4 X (dnDensity4 H) z| ≤
        (24 * Ω_hi * γ_hi * C_K + 48 * Ω_hi ^ 2 * γ_hi * C_K / γ_lo) * B_X)) := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have hΩ_pos : 0 < H.Ω_ch z := lt_of_lt_of_le hΩ_lo_pos hΩ_lo
  have hγ_sym : (H.γ_ch z).IsSymm := H.hγ_symm z hz_t
  obtain ⟨_, _, hγ_entry, hdet_lo, hdet_hi, _, _, _, _, _⟩ :=
    mat2Inv_properties hγ_sym hγ_lo_pos hγ_lh hγ_b
  have hdet_pos : 0 < (H.γ_ch z).det := lt_of_lt_of_le (sq_pos_of_pos hγ_lo_pos) hdet_lo
  have hΩ_d : DifferentiableAt ℝ H.Ω_ch z :=
    ((H.hΩ_smooth.of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt
      one_ne_zero
  have hγ_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun w => H.γ_ch w a b) z := fun a b =>
    (((H.hγ_smooth a b).of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt
      one_ne_zero
  have hdet_fn : (fun w => (H.γ_ch w).det) =
      fun w => H.γ_ch w 0 0 * H.γ_ch w 1 1 - H.γ_ch w 0 1 * H.γ_ch w 1 0 := by
    ext w; exact Matrix.det_fin_two (H.γ_ch w)
  have hdet_d : DifferentiableAt ℝ (fun w => (H.γ_ch w).det) z := by
    rw [hdet_fn]
    exact ((hγ_d 0 0).fun_mul (hγ_d 1 1)).sub ((hγ_d 0 1).fun_mul (hγ_d 1 0))
  have hρ_d : DifferentiableAt ℝ (dnDensity4 H) z := by
    unfold dnDensity4
    exact ((hΩ_d.pow 2).const_mul 2).fun_mul (hdet_d.sqrt hdet_pos.ne')
  have hmat2Inv_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun w => mat2Inv (H.γ_ch w) a b) z := by
    intro a b
    have hnum_d : DifferentiableAt ℝ (fun w =>
        if a = 0 then (if b = 0 then H.γ_ch w 1 1 else -H.γ_ch w 0 1)
        else (if b = 0 then -H.γ_ch w 1 0 else H.γ_ch w 0 0)) z := by
      fin_cases a <;> fin_cases b <;> dsimp
      · exact hγ_d 1 1
      · exact (hγ_d 0 1).neg
      · exact (hγ_d 1 0).neg
      · exact hγ_d 0 0
    have heq : (fun w => mat2Inv (H.γ_ch w) a b) =
        fun w => (if a = 0 then (if b = 0 then H.γ_ch w 1 1 else -H.γ_ch w 0 1)
          else (if b = 0 then -H.γ_ch w 1 0 else H.γ_ch w 0 0)) / (H.γ_ch w).det := by
      ext w; dsimp [mat2Inv]; ring
    rw [heq]
    simp only [div_eq_mul_inv]
    exact hnum_d.fun_mul (hdet_d.inv hdet_pos.ne')
  have hρ_lo : 2 * Ω_lo ^ 2 * γ_lo ≤ dnDensity4 H z := by
    unfold dnDensity4
    have h1 : Ω_lo ^ 2 ≤ (H.Ω_ch z) ^ 2 := pow_le_pow_left₀ hΩ_lo_pos.le hΩ_lo 2
    have h2 : γ_lo ≤ Real.sqrt (H.γ_ch z).det := by
      rw [← Real.sqrt_sq hγ_lo_pos.le]; exact Real.sqrt_le_sqrt hdet_lo
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 hγ_lo_pos.le (by positivity)
  have hρ_hi : dnDensity4 H z ≤ 4 * Ω_hi ^ 2 * γ_hi := by
    unfold dnDensity4
    have h1 : (H.Ω_ch z) ^ 2 ≤ Ω_hi ^ 2 := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 2
    have h2 : Real.sqrt (H.γ_ch z).det ≤ 2 * γ_hi := by
      have hs : (2 * γ_hi) ^ 2 = 4 * γ_hi ^ 2 := by ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * γ_hi), hs]
      exact Real.sqrt_le_sqrt hdet_hi
    calc 2 * (H.Ω_ch z) ^ 2 * Real.sqrt (H.γ_ch z).det
        ≤ 2 * Ω_hi ^ 2 * (2 * γ_hi) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
            (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * Ω_hi ^ 2 * γ_hi := by ring
  refine ⟨hρ_lo, hρ_hi, hρ_d, hmat2Inv_d, ?_⟩
  intro X B_X hX1 hBX_nn hX_b
  have hdΩ_X : |dirDeriv4 X H.Ω_ch z| ≤ 3 * C_K * B_X := by
    unfold dirDeriv4
    rw [Fin.sum_univ_four, hX1, zero_mul, add_zero]
    have h0 : |pderiv4 0 H.Ω_ch z| ≤ C_K := by
      linarith [hdΩ_ang, abs_nonneg (pderiv4 2 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
    have h2 : |pderiv4 2 H.Ω_ch z| ≤ C_K := by
      linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
    have h3 : |pderiv4 3 H.Ω_ch z| ≤ C_K := by
      linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z), abs_nonneg (pderiv4 2 H.Ω_ch z)]
    have m0 : |X 0 * pderiv4 0 H.Ω_ch z| ≤ B_X * C_K := by
      rw [abs_mul]; exact mul_le_mul (hX_b 0) h0 (abs_nonneg _) hBX_nn
    have m2 : |X 2 * pderiv4 2 H.Ω_ch z| ≤ B_X * C_K := by
      rw [abs_mul]; exact mul_le_mul (hX_b 2) h2 (abs_nonneg _) hBX_nn
    have m3 : |X 3 * pderiv4 3 H.Ω_ch z| ≤ B_X * C_K := by
      rw [abs_mul]; exact mul_le_mul (hX_b 3) h3 (abs_nonneg _) hBX_nn
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add m0 m2)) m3)
    linarith only [htri]
  have hdγ_X : ∀ a b : Fin 2, |dirDeriv4 X (fun w => H.γ_ch w a b) z| ≤ 3 * C_K * B_X := by
    intro a b
    have hsingle : ∀ c : Fin 4,
        |pderiv4 c (fun w => H.γ_ch w a b) z| ≤ screenMatAbsSum2 (pderivScreenMat4 c H.γ_ch z) := by
      intro c; dsimp [screenMatAbsSum2, pderivScreenMat4]
      exact le_trans
        (Finset.single_le_sum (f := fun b' : Fin 2 => |pderiv4 c (fun w => H.γ_ch w a b') z|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
        (Finset.single_le_sum (f := fun a' : Fin 2 => ∑ b' : Fin 2, |pderiv4 c (fun w => H.γ_ch w a' b') z|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    have s0 := Finset.sum_nonneg fun a' (_ : a' ∈ Finset.univ) =>
      Finset.sum_nonneg fun b' (_ : b' ∈ Finset.univ) =>
        abs_nonneg (pderivScreenMat4 0 H.γ_ch z a' b')
    have s2 := Finset.sum_nonneg fun a' (_ : a' ∈ Finset.univ) =>
      Finset.sum_nonneg fun b' (_ : b' ∈ Finset.univ) =>
        abs_nonneg (pderivScreenMat4 2 H.γ_ch z a' b')
    have s3 := Finset.sum_nonneg fun a' (_ : a' ∈ Finset.univ) =>
      Finset.sum_nonneg fun b' (_ : b' ∈ Finset.univ) =>
        abs_nonneg (pderivScreenMat4 3 H.γ_ch z a' b')
    change 0 ≤ screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) at s0
    change 0 ≤ screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) at s2
    change 0 ≤ screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) at s3
    have h0 : |pderiv4 0 (fun w => H.γ_ch w a b) z| ≤ C_K :=
      (hsingle 0).trans (by linarith only [hdγ_ang, s2, s3])
    have h2 : |pderiv4 2 (fun w => H.γ_ch w a b) z| ≤ C_K :=
      (hsingle 2).trans (by linarith only [hdγ_ang, s0, s3])
    have h3 : |pderiv4 3 (fun w => H.γ_ch w a b) z| ≤ C_K :=
      (hsingle 3).trans (by linarith only [hdγ_ang, s0, s2])
    unfold dirDeriv4
    rw [Fin.sum_univ_four, hX1, zero_mul, add_zero]
    have m0 : |X 0 * pderiv4 0 (fun w => H.γ_ch w a b) z| ≤ B_X * C_K := by
      rw [abs_mul]; exact mul_le_mul (hX_b 0) h0 (abs_nonneg _) hBX_nn
    have m2 : |X 2 * pderiv4 2 (fun w => H.γ_ch w a b) z| ≤ B_X * C_K := by
      rw [abs_mul]; exact mul_le_mul (hX_b 2) h2 (abs_nonneg _) hBX_nn
    have m3 : |X 3 * pderiv4 3 (fun w => H.γ_ch w a b) z| ≤ B_X * C_K := by
      rw [abs_mul]; exact mul_le_mul (hX_b 3) h3 (abs_nonneg _) hBX_nn
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add m0 m2)) m3)
    linarith only [htri]
  have hddet_X : |dirDeriv4 X (fun w => (H.γ_ch w).det) z| ≤ 24 * γ_hi * C_K * B_X := by
    have heq : dirDeriv4 X (fun w => (H.γ_ch w).det) z =
        (dirDeriv4 X (fun w => H.γ_ch w 0 0) z * H.γ_ch z 1 1 +
          H.γ_ch z 0 0 * dirDeriv4 X (fun w => H.γ_ch w 1 1) z) -
        (dirDeriv4 X (fun w => H.γ_ch w 0 1) z * H.γ_ch z 1 0 +
          H.γ_ch z 0 1 * dirDeriv4 X (fun w => H.γ_ch w 1 0) z) := by
      conv_lhs => rw [hdet_fn]
      rw [dirDeriv4_sub X ((hγ_d 0 0).fun_mul (hγ_d 1 1)) ((hγ_d 0 1).fun_mul (hγ_d 1 0)),
        dirDeriv4_mul X (hγ_d 0 0) (hγ_d 1 1), dirDeriv4_mul X (hγ_d 0 1) (hγ_d 1 0)]
    rw [heq]
    have t1 : |dirDeriv4 X (fun w => H.γ_ch w 0 0) z * H.γ_ch z 1 1| ≤
        (3 * C_K * B_X) * (2 * γ_hi) := by
      rw [abs_mul]; exact mul_le_mul (hdγ_X 0 0) (hγ_entry 1 1) (abs_nonneg _) (by positivity)
    have t2 : |H.γ_ch z 0 0 * dirDeriv4 X (fun w => H.γ_ch w 1 1) z| ≤
        (2 * γ_hi) * (3 * C_K * B_X) := by
      rw [abs_mul]; exact mul_le_mul (hγ_entry 0 0) (hdγ_X 1 1) (abs_nonneg _) (by positivity)
    have t3 : |dirDeriv4 X (fun w => H.γ_ch w 0 1) z * H.γ_ch z 1 0| ≤
        (3 * C_K * B_X) * (2 * γ_hi) := by
      rw [abs_mul]; exact mul_le_mul (hdγ_X 0 1) (hγ_entry 1 0) (abs_nonneg _) (by positivity)
    have t4 : |H.γ_ch z 0 1 * dirDeriv4 X (fun w => H.γ_ch w 1 0) z| ≤
        (2 * γ_hi) * (3 * C_K * B_X) := by
      rw [abs_mul]; exact mul_le_mul (hγ_entry 0 1) (hdγ_X 1 0) (abs_nonneg _) (by positivity)
    have htri := (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add t1 t2))
      ((abs_add_le _ _).trans (add_le_add t3 t4)))
    linarith only [htri]
  have hdinv_X : ∀ a b : Fin 2,
      |dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) a b) z| ≤
        (12 * C_K / γ_lo ^ 2 + 96 * γ_hi ^ 2 * C_K / γ_lo ^ 4) * B_X := by
    intro a b
    let num : Vec4 → ℝ := fun w =>
      if a = 0 then (if b = 0 then H.γ_ch w 1 1 else -H.γ_ch w 0 1)
      else (if b = 0 then -H.γ_ch w 1 0 else H.γ_ch w 0 0)
    have hnum_d : DifferentiableAt ℝ num z := by
      fin_cases a <;> fin_cases b <;> dsimp [num]
      · exact hγ_d 1 1
      · exact (hγ_d 0 1).neg
      · exact (hγ_d 1 0).neg
      · exact hγ_d 0 0
    have hnum_val : |num z| ≤ 2 * γ_hi := by
      fin_cases a <;> fin_cases b <;> dsimp [num] <;> try rw [abs_neg]
      · exact hγ_entry 1 1
      · exact hγ_entry 0 1
      · exact hγ_entry 1 0
      · exact hγ_entry 0 0
    have hdnum_val : |dirDeriv4 X num z| ≤ 3 * C_K * B_X := by
      fin_cases a <;> fin_cases b
      · exact hdγ_X 1 1
      · have heq : num = fun w => (-1 : ℝ) * H.γ_ch w 0 1 := by ext w; dsimp [num]; ring
        rw [heq, dirDeriv4_const_mul X (hγ_d 0 1) (-1), abs_mul, show |(-1 : ℝ)| = 1 by norm_num,
          one_mul]
        exact hdγ_X 0 1
      · have heq : num = fun w => (-1 : ℝ) * H.γ_ch w 1 0 := by ext w; dsimp [num]; ring
        rw [heq, dirDeriv4_const_mul X (hγ_d 1 0) (-1), abs_mul, show |(-1 : ℝ)| = 1 by norm_num,
          one_mul]
        exact hdγ_X 1 0
      · exact hdγ_X 0 0
    have heq : (fun w => mat2Inv (H.γ_ch w) a b) = fun w => num w / (H.γ_ch w).det := by
      ext w; dsimp [mat2Inv, num]; ring
    rw [heq, dirDeriv4_div X hnum_d hdet_d hdet_pos.ne', abs_div, abs_of_nonneg (sq_nonneg ((H.γ_ch z).det))]
    have hdet2 : (γ_lo ^ 2) ^ 2 ≤ ((H.γ_ch z).det) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg γ_lo) hdet_lo 2
    have h1 : |dirDeriv4 X num z * (H.γ_ch z).det| ≤ (3 * C_K * B_X) * (4 * γ_hi ^ 2) := by
      rw [abs_mul, abs_of_pos hdet_pos]
      exact mul_le_mul hdnum_val hdet_hi hdet_pos.le (by positivity)
    have h2 : |num z * dirDeriv4 X (fun w => (H.γ_ch w).det) z| ≤
        (2 * γ_hi) * (24 * γ_hi * C_K * B_X) := by
      rw [abs_mul]; exact mul_le_mul hnum_val hddet_X (abs_nonneg _) (by positivity)
    have hdet_le_num : |dirDeriv4 X num z * (H.γ_ch z).det -
        num z * dirDeriv4 X (fun w => (H.γ_ch w).det) z| ≤
        |dirDeriv4 X num z| * (H.γ_ch z).det + (2 * γ_hi) * (24 * γ_hi * C_K * B_X) := by
      refine (abs_sub _ _).trans (add_le_add ?_ h2)
      rw [abs_mul, abs_of_pos hdet_pos]
    calc |dirDeriv4 X num z * (H.γ_ch z).det -
          num z * dirDeriv4 X (fun w => (H.γ_ch w).det) z| / ((H.γ_ch z).det) ^ 2
        ≤ (|dirDeriv4 X num z| * (H.γ_ch z).det + (2 * γ_hi) * (24 * γ_hi * C_K * B_X)) /
            ((H.γ_ch z).det) ^ 2 :=
          div_le_div_of_nonneg_right hdet_le_num (sq_nonneg _)
      _ = |dirDeriv4 X num z| / (H.γ_ch z).det +
            (48 * γ_hi ^ 2 * C_K * B_X) / ((H.γ_ch z).det) ^ 2 := by
          field_simp [hdet_pos.ne']; ring
      _ ≤ (3 * C_K * B_X) / γ_lo ^ 2 + (48 * γ_hi ^ 2 * C_K * B_X) / (γ_lo ^ 2) ^ 2 :=
          add_le_add
            ((div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hγ_lo_pos) hdet_lo).trans
              (div_le_div_of_nonneg_right hdnum_val (sq_nonneg _)))
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hdet2)
      _ ≤ (12 * C_K / γ_lo ^ 2 + 96 * γ_hi ^ 2 * C_K / γ_lo ^ 4) * B_X := by
          have hlo1 : 0 ≤ (C_K / γ_lo ^ 2) * B_X := by positivity
          have hlo2 : 0 ≤ (γ_hi ^ 2 * C_K / γ_lo ^ 4) * B_X := by positivity
          have hrew : (3 * C_K * B_X) / γ_lo ^ 2 + (48 * γ_hi ^ 2 * C_K * B_X) / (γ_lo ^ 2) ^ 2 =
              (3 * (C_K / γ_lo ^ 2)) * B_X + (48 * (γ_hi ^ 2 * C_K / γ_lo ^ 4)) * B_X := by ring
          have hrhs : (12 * C_K / γ_lo ^ 2 + 96 * γ_hi ^ 2 * C_K / γ_lo ^ 4) * B_X =
              12 * ((C_K / γ_lo ^ 2) * B_X) + 96 * ((γ_hi ^ 2 * C_K / γ_lo ^ 4) * B_X) := by ring
          linarith only [hlo1, hlo2, hrew, hrhs]
  have hdρ_X : |dirDeriv4 X (dnDensity4 H) z| ≤
      (24 * Ω_hi * γ_hi * C_K + 48 * Ω_hi ^ 2 * γ_hi * C_K / γ_lo) * B_X := by
    have heq : dnDensity4 H = fun w => (2 * (H.Ω_ch w * H.Ω_ch w)) * Real.sqrt (H.γ_ch w).det := by
      ext w; unfold dnDensity4; ring
    have hd1 := dirDeriv4_mul X ((hΩ_d.fun_mul hΩ_d).const_mul 2) (hdet_d.sqrt hdet_pos.ne')
    rw [heq, hd1, dirDeriv4_const_mul X (hΩ_d.fun_mul hΩ_d) 2, dirDeriv4_mul X hΩ_d hΩ_d,
      dirDeriv4_sqrt X hdet_d hdet_pos]
    have hsqrt_hi : Real.sqrt (H.γ_ch z).det ≤ 2 * γ_hi := by
      have hs : (2 * γ_hi) ^ 2 = 4 * γ_hi ^ 2 := by ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * γ_hi), hs]
      exact Real.sqrt_le_sqrt hdet_hi
    have hsqrt_lo : γ_lo ≤ Real.sqrt (H.γ_ch z).det := by
      rw [← Real.sqrt_sq hγ_lo_pos.le]; exact Real.sqrt_le_sqrt hdet_lo
    have p1 : |2 * (dirDeriv4 X H.Ω_ch z * H.Ω_ch z + H.Ω_ch z * dirDeriv4 X H.Ω_ch z) *
        Real.sqrt (H.γ_ch z).det| ≤ 24 * Ω_hi * γ_hi * C_K * B_X := by
      have hr : 2 * (dirDeriv4 X H.Ω_ch z * H.Ω_ch z + H.Ω_ch z * dirDeriv4 X H.Ω_ch z) *
          Real.sqrt (H.γ_ch z).det =
          4 * H.Ω_ch z * Real.sqrt (H.γ_ch z).det * dirDeriv4 X H.Ω_ch z := by ring
      rw [hr, abs_mul, abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num,
        abs_of_pos hΩ_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc 4 * H.Ω_ch z * Real.sqrt (H.γ_ch z).det * |dirDeriv4 X H.Ω_ch z|
          ≤ 4 * Ω_hi * (2 * γ_hi) * (3 * C_K * B_X) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΩ_hi (by norm_num)) hsqrt_hi
              (Real.sqrt_nonneg _) (by positivity)) hdΩ_X (abs_nonneg _) (by positivity)
        _ = 24 * Ω_hi * γ_hi * C_K * B_X := by ring
    have p2 : |(2 * (H.Ω_ch z * H.Ω_ch z)) *
        (dirDeriv4 X (fun w => (H.γ_ch w).det) z / (2 * Real.sqrt (H.γ_ch z).det))| ≤
        (48 * Ω_hi ^ 2 * γ_hi * C_K / γ_lo) * B_X := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * (H.Ω_ch z * H.Ω_ch z)),
        abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hdet_pos))]
      have hΩ2 : H.Ω_ch z * H.Ω_ch z ≤ Ω_hi ^ 2 := by
        rw [← sq]; exact pow_le_pow_left₀ hΩ_pos.le hΩ_hi 2
      have hdiv : |dirDeriv4 X (fun w => (H.γ_ch w).det) z| / (2 * Real.sqrt (H.γ_ch z).det) ≤
          (24 * γ_hi * C_K * B_X) / (2 * γ_lo) :=
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt_lo two_pos.le)).trans
          (div_le_div_of_nonneg_right hddet_X (by positivity))
      calc (2 * (H.Ω_ch z * H.Ω_ch z)) *
            (|dirDeriv4 X (fun w => (H.γ_ch w).det) z| / (2 * Real.sqrt (H.γ_ch z).det))
          ≤ (2 * Ω_hi ^ 2) * ((24 * γ_hi * C_K * B_X) / (2 * γ_lo)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΩ2 two_pos.le) hdiv
              (by positivity) (by positivity)
        _ ≤ (48 * Ω_hi ^ 2 * γ_hi * C_K / γ_lo) * B_X := by
            have hnn : 0 ≤ (Ω_hi ^ 2 * γ_hi * C_K / γ_lo) * B_X := by positivity
            have hl : (2 * Ω_hi ^ 2) * ((24 * γ_hi * C_K * B_X) / (2 * γ_lo)) =
                24 * ((Ω_hi ^ 2 * γ_hi * C_K / γ_lo) * B_X) := by ring
            have hr : (48 * Ω_hi ^ 2 * γ_hi * C_K / γ_lo) * B_X =
                48 * ((Ω_hi ^ 2 * γ_hi * C_K / γ_lo) * B_X) := by ring
            linarith only [hnn, hl, hr]
    exact (abs_add_le _ _).trans ((add_le_add p1 p2).trans_eq (by ring))
  exact ⟨hdinv_X, hdρ_X⟩


private lemma abs_le_of_sq_le_23B {x B : ℝ} (hB : 0 ≤ B) (h : x ^ 2 ≤ B ^ 2) : |x| ≤ B := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hB]; exact Real.sqrt_le_sqrt h

private lemma pderiv4_comp_real {g : ℝ → ℝ} {f : Vec4 → ℝ} {z : Vec4}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) (α : Fin 4) :
    pderiv4 α (fun w => g (f w)) z = deriv g (f z) * pderiv4 α f z := by
  unfold pderiv4
  have hd := hg.hasDerivAt.comp_hasFDerivAt z hf.hasFDerivAt
  change fderiv ℝ (g ∘ f) z (basisVec4 α) = _
  rw [hd.fderiv]
  simp

private lemma dirDeriv4_comp_real (X : Fin 4 → ℝ) {g : ℝ → ℝ} {f : Vec4 → ℝ} {z : Vec4}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    dirDeriv4 X (fun w => g (f w)) z = deriv g (f z) * dirDeriv4 X f z := by
  unfold dirDeriv4
  simp only [Fin.sum_univ_four, pderiv4_comp_real hg hf 0, pderiv4_comp_real hg hf 1,
    pderiv4_comp_real hg hf 2, pderiv4_comp_real hg hf 3]
  ring

private lemma dirDeriv4_neg_fn (X : Fin 4 → ℝ) {f : Vec4 → ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f z) :
    dirDeriv4 X (fun w => -f w) z = -dirDeriv4 X f z := by
  have heq : (fun w => -f w) = fun w => (-1 : ℝ) * f w := by ext w; ring
  rw [heq, dirDeriv4_const_mul X hf (-1)]; ring

private lemma dirDeriv4_basis (c : Fin 4) (f : Vec4 → ℝ) (z : Vec4) :
    dirDeriv4 (fun α => if α = c then 1 else 0) f z = pderiv4 c f z := by
  unfold dirDeriv4
  rw [Finset.sum_eq_single c
    (fun α _ hne => by simp [hne])
    (fun h => absurd (Finset.mem_univ c) h)]
  simp

private lemma mat2_symm_trace_eq_mat2NormSq
    {γ C : Matrix (Fin 2) (Fin 2) ℝ} (hγi : (mat2Inv γ).IsSymm) (hC : C.IsSymm) :
    (∑ A : Fin 2, ∑ B : Fin 2, ∑ C' : Fin 2, ∑ D : Fin 2,
      mat2Inv γ A B * mat2Inv γ C' D * C B C' * C A D) = mat2NormSq γ C := by
  have hγ10 : mat2Inv γ 1 0 = mat2Inv γ 0 1 := by simpa using congrArg (fun M => M 0 1) hγi
  have hC10 : C 1 0 = C 0 1 := by simpa using congrArg (fun M => M 0 1) hC
  unfold mat2NormSq
  simp only [Fin.sum_univ_two, hγ10, hC10]
  ring

private lemma mat2_symm_Cu_quad_eq
    {γ C : Matrix (Fin 2) (Fin 2) ℝ} (u : Fin 2 → ℝ) (hC : C.IsSymm) :
    (∑ A : Fin 2, ∑ B : Fin 2, ∑ C' : Fin 2, ∑ D : Fin 2,
      mat2Inv γ A B * C B C' * C A D * u C' * u D) =
    ∑ A : Fin 2, ∑ B : Fin 2,
      mat2Inv γ A B * (∑ D : Fin 2, C A D * u D) * (∑ C' : Fin 2, C B C' * u C') := by
  have hC10 : C 1 0 = C 0 1 := by simpa using congrArg (fun M => M 0 1) hC
  simp only [Fin.sum_univ_two, hC10]
  ring

/-- Pointwise bounds and tangential (`∂₂`, `∂₃`, and `dnNullP4`) directional derivative bounds
for the renormalized shear endomorphism `dnEndoQ04 H` on a Cauchy-horizon strip. -/
lemma dnEndoQ04_bounds_and_dirDeriv4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {Ω_lo Ω_hi γ_lo γ_hi C_K : ℝ}
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K) :
    ∃ C_Q0 : ℝ, 0 < C_Q0 ∧
      ∀ z ∈ H.c_ch.target,
        Ω_lo ≤ H.Ω_ch z → H.Ω_ch z ≤ Ω_hi →
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) →
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) →
        (|pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K) →
        (screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) →
        (|pderiv4 1 H.Ω_ch z| +
          screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z) +
          screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
            C_K * H.M_V (z 1)) →
        (screenMatAbsSum2
          (pderivScreenMat4 0 (pderivScreenMat4 1 H.γ_ch) z +
            H.b_shift z 0 • pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z +
            H.b_shift z 1 • pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
          C_K * (1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z))) →
        (dnShearC4 H z).IsSymm ∧
        0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z) ∧
        1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
          C_Q0 * Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) ∧
        (∀ A C : Fin 2,
          DifferentiableAt ℝ (fun w => dnEndoQ04 H w A C) z ∧
          |dnEndoQ04 H z A C| ≤ C_Q0) ∧
        (∀ c : Fin 4, (c = 2 ∨ c = 3) → ∀ A C : Fin 2,
          |pderiv4 c (fun w => dnEndoQ04 H w A C) z| ≤
            C_Q0 * (1 + H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)))) ∧
        (∀ A C : Fin 2,
          |dirDeriv4 (dnNullP4 H z) (fun w => dnEndoQ04 H w A C) z| ≤ C_Q0) := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  let c_inv : ℝ := 2 * γ_hi / γ_lo ^ 2
  let c_dinv : ℝ := 12 * C_K / γ_lo ^ 2 + 96 * γ_hi ^ 2 * C_K / γ_lo ^ 4
  let c_C : ℝ := 16 * γ_hi ^ 2 / γ_lo
  let c_sh : ℝ := 1 + 16 * Ω_hi ^ 2 * c_C
  let K_X : ℝ := 2 * c_dinv * c_C + 32 * c_inv ^ 2 * c_dinv * c_C ^ 3
  let K_DC : ℝ := 2 * c_inv + 32 * c_inv ^ 3 * c_C ^ 2
  let C_ang : ℝ := K_X + K_DC * (24 * C_K * c_C / Ω_lo + C_K / Ω_lo ^ 2)
  let C_P : ℝ := K_X * (1 + C_K) +
    K_DC * (C_K * c_sh / (4 * Ω_lo ^ 2) + (24 * C_K * c_C / Ω_lo) * (1 + C_K))
  let C_Q0 : ℝ := 1 + c_sh + 2 * c_inv * c_C + C_ang + C_P
  have hc_inv_nn : 0 ≤ c_inv := by dsimp [c_inv]; positivity
  have hc_dinv_nn : 0 ≤ c_dinv := by dsimp [c_dinv]; positivity
  have hc_C_nn : 0 ≤ c_C := by dsimp [c_C]; positivity
  have hc_sh_nn : 0 ≤ c_sh := add_nonneg zero_le_one (mul_nonneg (by positivity) hc_C_nn)
  have hK_X_nn : 0 ≤ K_X :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two hc_dinv_nn) hc_C_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c_inv)) hc_dinv_nn)
        (pow_nonneg hc_C_nn 3))
  have hK_DC_nn : 0 ≤ K_DC :=
    add_nonneg (mul_nonneg zero_le_two hc_inv_nn)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc_inv_nn 3)) (sq_nonneg c_C))
  have hC_ang_nn : 0 ≤ C_ang :=
    add_nonneg hK_X_nn (mul_nonneg hK_DC_nn
      (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_K_nn) hc_C_nn) hΩ_lo_pos.le)
        (div_nonneg hC_K_nn (sq_nonneg Ω_lo))))
  have hC_P_nn : 0 ≤ C_P :=
    add_nonneg (mul_nonneg hK_X_nn (add_nonneg zero_le_one hC_K_nn))
      (mul_nonneg hK_DC_nn (add_nonneg
        (div_nonneg (mul_nonneg hC_K_nn hc_sh_nn) (by positivity))
        (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_K_nn) hc_C_nn)
          hΩ_lo_pos.le) (add_nonneg zero_le_one hC_K_nn))))
  have hC_Q0_pos : 0 < C_Q0 := by
    dsimp [C_Q0]
    have h2 : 0 ≤ 2 * c_inv * c_C := mul_nonneg (mul_nonneg zero_le_two hc_inv_nn) hc_C_nn
    linarith only [hc_sh_nn, h2, hC_ang_nn, hC_P_nn]
  refine ⟨C_Q0, hC_Q0_pos, ?_⟩
  intro z hz_t hΩ_lo hΩ_hi hγ_b hb_b hdΩ_ang hdγ_ang hd1_all hdP_d1γ
  have hΩ_pos : 0 < H.Ω_ch z := lt_of_lt_of_le hΩ_lo_pos hΩ_lo
  have hγ_sym : (H.γ_ch z).IsSymm := H.hγ_symm z hz_t
  obtain ⟨_, _, _, _, _, _, _, _, hγi_entry, _⟩ :=
    mat2Inv_properties hγ_sym hγ_lo_pos hγ_lh hγ_b
  obtain ⟨_, _, _, hmat2Inv_d, hmat2Inv_X⟩ :=
    mat2Inv_and_density_dirDeriv4_bounds H hz_t hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
      hΩ_lo hΩ_hi hγ_b hdΩ_ang hdγ_ang
  obtain ⟨hnormC, _⟩ := mat2NormSq_and_parseval hγ_sym hγ_lo_pos hγ_lh hγ_b
  have hC_sym : (dnShearC4 H z).IsSymm := by
    ext a b
    have hev : (fun w => H.γ_ch w b a) =ᶠ[𝓝 z] fun w => H.γ_ch w a b := by
      filter_upwards [H.c_ch.open_target.mem_nhds hz_t] with w hw
      simpa using congrArg (fun M => M a b) (H.hγ_symm w hw)
    dsimp [dnShearC4]
    rw [pderiv4_eq_of_eventuallyEq hev 1]
  let N_fn : Vec4 → ℝ := fun w => mat2NormSq (H.γ_ch w) (dnShearC4 H w)
  let N_z : ℝ := N_fn z
  have hN_nn : 0 ≤ N_z :=
    le_trans (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (hnormC (dnShearC4 H z)).1
  have h1N_pos : 0 < 1 + N_z := by linarith only [hN_nn]
  have hsq1N_pos : 0 < Real.sqrt (1 + N_z) := Real.sqrt_pos.mpr h1N_pos
  have hsq1N_ge1 : 1 ≤ Real.sqrt (1 + N_z) :=
    Real.one_le_sqrt.mpr (by linarith only [hN_nn])
  have hsqN_le : Real.sqrt N_z ≤ Real.sqrt (1 + N_z) :=
    Real.sqrt_le_sqrt (by linarith only [hN_nn])
  have hC_entry : ∀ a b : Fin 2, |dnShearC4 H z a b| ≤ c_C * Real.sqrt N_z := by
    intro a b
    have hsingle : (dnShearC4 H z a b) ^ 2 ≤ ∑ a' : Fin 2, ∑ b' : Fin 2, (dnShearC4 H z a' b') ^ 2 :=
      le_trans
        (Finset.single_le_sum (f := fun b' : Fin 2 => (dnShearC4 H z a b') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
        (Finset.single_le_sum (f := fun a' : Fin 2 => ∑ b' : Fin 2, (dnShearC4 H z a' b') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    refine abs_le_of_sq_le_23B (mul_nonneg hc_C_nn (Real.sqrt_nonneg N_z)) ?_
    rw [mul_pow, Real.sq_sqrt hN_nn]
    have hlo := (hnormC (dnShearC4 H z)).1
    have hc_pos : 0 < γ_lo / (16 * γ_hi ^ 2) := by positivity
    have hinv_eq : c_C = (γ_lo / (16 * γ_hi ^ 2))⁻¹ := by dsimp [c_C]; field_simp
    rw [hinv_eq, inv_pow, le_inv_mul_iff₀ (sq_pos_of_pos hc_pos)]
    exact (mul_le_mul_of_nonneg_left hsingle (sq_nonneg _)).trans hlo
  have hsh_le : 1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
      C_Q0 * Real.sqrt (1 + N_z) := by
    have hsum_le : screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
        16 * Ω_hi ^ 2 * c_C * Real.sqrt N_z := by
      unfold screenMatAbsSum2 pderivScreenMat4
      have hterm : ∀ a b : Fin 2,
          |pderiv4 1 (fun w => H.γ_ch w a b) z| ≤ 4 * Ω_hi ^ 2 * (c_C * Real.sqrt N_z) := by
        intro a b
        have hid : pderiv4 1 (fun w => H.γ_ch w a b) z =
            (4 * (H.Ω_ch z) ^ 2) * dnShearC4 H z a b := by
          dsimp [dnShearC4]; field_simp [hΩ_pos.ne']
        rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 4 * (H.Ω_ch z) ^ 2)]
        have hΩ2 : 4 * (H.Ω_ch z) ^ 2 ≤ 4 * Ω_hi ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΩ_pos.le hΩ_hi 2) zero_le_four
        exact mul_le_mul hΩ2 (hC_entry a b) (abs_nonneg _) (by positivity)
      simp only [Fin.sum_univ_two, Matrix.of_apply]
      have h00 := hterm 0 0; have h01 := hterm 0 1
      have h10 := hterm 1 0; have h11 := hterm 1 1
      linarith only [h00, h01, h10, h11]
    have h1 : 1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
        c_sh * Real.sqrt (1 + N_z) := by
      have hm := mul_le_mul_of_nonneg_left hsqN_le
        (mul_nonneg (by positivity : 0 ≤ 16 * Ω_hi ^ 2) hc_C_nn)
      dsimp [c_sh]; rw [add_mul, one_mul]
      linarith only [hsq1N_ge1, hsum_le, hm]
    have hc_le : c_sh ≤ C_Q0 := by
      dsimp [C_Q0]
      have h2 : 0 ≤ 2 * c_inv * c_C := mul_nonneg (mul_nonneg zero_le_two hc_inv_nn) hc_C_nn
      linarith only [h2, hC_ang_nn, hC_P_nn]
    exact h1.trans (mul_le_mul_of_nonneg_right hc_le hsq1N_pos.le)
  -- Differentiability of Ω_ch, pderiv4 1 γ_ch, dnShearC4, N_fn, dnEndoQ04 at z
  have hΩ_d : DifferentiableAt ℝ H.Ω_ch z :=
    ((H.hΩ_smooth.of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt
      one_ne_zero
  have hd1γ_d : ∀ a b : Fin 2,
      DifferentiableAt ℝ (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z := fun a b =>
    (((contDiffOn_pderiv4_top 1 H.c_ch.open_target (H.hγ_smooth a b)).of_le hle1).contDiffAt
      (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
  have h4Ω2_d : DifferentiableAt ℝ (fun w => 4 * (H.Ω_ch w * H.Ω_ch w)) z :=
    (hΩ_d.fun_mul hΩ_d).const_mul 4
  have hC_eq : ∀ a b : Fin 2, (fun w => dnShearC4 H w a b) =
      fun w => pderiv4 1 (fun r => H.γ_ch r a b) w / (4 * (H.Ω_ch w * H.Ω_ch w)) := by
    intro a b; ext w; dsimp [dnShearC4]; ring
  have hC_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun w => dnShearC4 H w a b) z := by
    intro a b; rw [hC_eq a b]; simp only [div_eq_mul_inv]
    exact (hd1γ_d a b).fun_mul (h4Ω2_d.inv (by positivity))
  have hN_d : DifferentiableAt ℝ N_fn z := by
    dsimp [N_fn, mat2NormSq]
    exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
        (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)).fun_mul (hC_d c d)
  have hden_d : DifferentiableAt ℝ (fun w => Real.sqrt (1 + N_fn w)) z :=
    ((differentiableAt_const (1 : ℝ)).fun_add hN_d).sqrt h1N_pos.ne'
  have hQ0_d : ∀ A C : Fin 2, DifferentiableAt ℝ (fun w => dnEndoQ04 H w A C) z := by
    intro A C
    unfold dnEndoQ04
    simp only [div_eq_mul_inv]
    refine ((DifferentiableAt.fun_sum fun B _ =>
      (hmat2Inv_d A B).fun_mul (hC_d B C)).fun_neg).fun_mul ?_
    exact hden_d.inv hsq1N_pos.ne'
  have hQ0_val : ∀ A C : Fin 2, |dnEndoQ04 H z A C| ≤ C_Q0 := by
    intro A C
    unfold dnEndoQ04
    rw [abs_div, abs_neg, abs_of_pos hsq1N_pos]
    have hnum : |∑ B : Fin 2, mat2Inv (H.γ_ch z) A B * dnShearC4 H z B C| ≤
        2 * c_inv * c_C * Real.sqrt N_z := by
      rw [Fin.sum_univ_two]
      have b0 : |mat2Inv (H.γ_ch z) A 0 * dnShearC4 H z 0 C| ≤ c_inv * (c_C * Real.sqrt N_z) := by
        rw [abs_mul]; exact mul_le_mul (hγi_entry A 0) (hC_entry 0 C) (abs_nonneg _) hc_inv_nn
      have b1 : |mat2Inv (H.γ_ch z) A 1 * dnShearC4 H z 1 C| ≤ c_inv * (c_C * Real.sqrt N_z) := by
        rw [abs_mul]; exact mul_le_mul (hγi_entry A 1) (hC_entry 1 C) (abs_nonneg _) hc_inv_nn
      have htri := abs_add_le (mat2Inv (H.γ_ch z) A 0 * dnShearC4 H z 0 C)
        (mat2Inv (H.γ_ch z) A 1 * dnShearC4 H z 1 C)
      linarith only [htri, b0, b1]
    have h1 : |∑ B : Fin 2, mat2Inv (H.γ_ch z) A B * dnShearC4 H z B C| / Real.sqrt (1 + N_z) ≤
        2 * c_inv * c_C := by
      rw [div_le_iff₀ hsq1N_pos]
      exact hnum.trans (mul_le_mul_of_nonneg_left hsqN_le
        (mul_nonneg (mul_nonneg zero_le_two hc_inv_nn) hc_C_nn))
    exact h1.trans (by dsimp [C_Q0]; linarith only [hc_sh_nn, hC_ang_nn, hC_P_nn])
  -- General tangential directional derivative estimate for X with X 1 = 0
  have hQ0_dir : ∀ (X : Fin 4 → ℝ) {B_X : ℝ}, X 1 = 0 → 0 ≤ B_X → (∀ α : Fin 4, |X α| ≤ B_X) →
      ∀ A C : Fin 2,
        |dirDeriv4 X (fun w => dnEndoQ04 H w A C) z| ≤
          K_X * B_X + K_DC *
            ((∑ a : Fin 2, ∑ b : Fin 2, |dirDeriv4 X (fun w => dnShearC4 H w a b) z|) /
              Real.sqrt (1 + N_z)) := by
    intro X B_X hX1 hBX_nn hX_b A C
    have hdinv := (hmat2Inv_X X hX1 hBX_nn hX_b).1
    let DC : ℝ := ∑ a : Fin 2, ∑ b : Fin 2, |dirDeriv4 X (fun w => dnShearC4 H w a b) z|
    have hDC_nn : 0 ≤ DC := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdC_le : ∀ a b : Fin 2, |dirDeriv4 X (fun w => dnShearC4 H w a b) z| ≤ DC := fun a b =>
      le_trans
        (Finset.single_le_sum (f := fun b' : Fin 2 => |dirDeriv4 X (fun w => dnShearC4 H w a b') z|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
        (Finset.single_le_sum
          (f := fun a' : Fin 2 => ∑ b' : Fin 2, |dirDeriv4 X (fun w => dnShearC4 H w a' b') z|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    have hdN_le : |dirDeriv4 X N_fn z| ≤
        32 * (c_dinv * c_inv * c_C ^ 2) * B_X * N_z +
          32 * (c_inv ^ 2 * c_C) * Real.sqrt N_z * DC := by
      have hterm : ∀ a b c d : Fin 2,
          |dirDeriv4 X (fun w =>
            mat2Inv (H.γ_ch w) a c * mat2Inv (H.γ_ch w) b d *
              dnShearC4 H w a b * dnShearC4 H w c d) z| ≤
            2 * (c_dinv * c_inv * c_C ^ 2) * B_X * N_z +
              2 * (c_inv ^ 2 * c_C) * Real.sqrt N_z * DC := by
        intro a b c d
        have hd12 := dirDeriv4_mul X (hmat2Inv_d a c) (hmat2Inv_d b d)
        have hd123 := dirDeriv4_mul X ((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)) (hC_d a b)
        have hd1234 := dirDeriv4_mul X
          (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)) (hC_d c d)
        rw [hd1234, hd123, hd12]
        have hre : ((dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) a c) z * mat2Inv (H.γ_ch z) b d +
            mat2Inv (H.γ_ch z) a c * dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) b d) z) *
            dnShearC4 H z a b +
            mat2Inv (H.γ_ch z) a c * mat2Inv (H.γ_ch z) b d *
              dirDeriv4 X (fun w => dnShearC4 H w a b) z) * dnShearC4 H z c d +
            mat2Inv (H.γ_ch z) a c * mat2Inv (H.γ_ch z) b d *
              dnShearC4 H z a b * dirDeriv4 X (fun w => dnShearC4 H w c d) z =
          dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) a c) z * mat2Inv (H.γ_ch z) b d *
              dnShearC4 H z a b * dnShearC4 H z c d +
            mat2Inv (H.γ_ch z) a c * dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) b d) z *
              dnShearC4 H z a b * dnShearC4 H z c d +
            mat2Inv (H.γ_ch z) a c * mat2Inv (H.γ_ch z) b d *
              dirDeriv4 X (fun w => dnShearC4 H w a b) z * dnShearC4 H z c d +
            mat2Inv (H.γ_ch z) a c * mat2Inv (H.γ_ch z) b d *
              dnShearC4 H z a b * dirDeriv4 X (fun w => dnShearC4 H w c d) z := by ring
        rw [hre]
        have hCC : |dnShearC4 H z a b| * |dnShearC4 H z c d| ≤ c_C ^ 2 * N_z := by
          calc |dnShearC4 H z a b| * |dnShearC4 H z c d|
              ≤ (c_C * Real.sqrt N_z) * (c_C * Real.sqrt N_z) :=
                mul_le_mul (hC_entry a b) (hC_entry c d) (abs_nonneg _)
                  (mul_nonneg hc_C_nn (Real.sqrt_nonneg N_z))
            _ = c_C ^ 2 * (Real.sqrt N_z) ^ 2 := by ring
            _ = c_C ^ 2 * N_z := by rw [Real.sq_sqrt hN_nn]
        have p1 : |dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) a c) z * mat2Inv (H.γ_ch z) b d *
            dnShearC4 H z a b * dnShearC4 H z c d| ≤ (c_dinv * c_inv * c_C ^ 2) * B_X * N_z := by
          rw [abs_mul, abs_mul, abs_mul, mul_assoc (_ * _)]
          calc |dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) a c) z| * |mat2Inv (H.γ_ch z) b d| *
                (|dnShearC4 H z a b| * |dnShearC4 H z c d|)
              ≤ ((c_dinv * B_X) * c_inv) * (c_C ^ 2 * N_z) :=
                mul_le_mul (mul_le_mul (hdinv a c) (hγi_entry b d) (abs_nonneg _)
                  (mul_nonneg hc_dinv_nn hBX_nn)) hCC
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (mul_nonneg (mul_nonneg hc_dinv_nn hBX_nn) hc_inv_nn)
            _ = (c_dinv * c_inv * c_C ^ 2) * B_X * N_z := by ring
        have p2 : |mat2Inv (H.γ_ch z) a c * dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) b d) z *
            dnShearC4 H z a b * dnShearC4 H z c d| ≤ (c_dinv * c_inv * c_C ^ 2) * B_X * N_z := by
          rw [abs_mul, abs_mul, abs_mul, mul_assoc (_ * _)]
          calc |mat2Inv (H.γ_ch z) a c| * |dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) b d) z| *
                (|dnShearC4 H z a b| * |dnShearC4 H z c d|)
              ≤ (c_inv * (c_dinv * B_X)) * (c_C ^ 2 * N_z) :=
                mul_le_mul (mul_le_mul (hγi_entry a c) (hdinv b d) (abs_nonneg _) hc_inv_nn)
                  hCC (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (mul_nonneg hc_inv_nn (mul_nonneg hc_dinv_nn hBX_nn))
            _ = (c_dinv * c_inv * c_C ^ 2) * B_X * N_z := by ring
        have p3 : |mat2Inv (H.γ_ch z) a c * mat2Inv (H.γ_ch z) b d *
            dirDeriv4 X (fun w => dnShearC4 H w a b) z * dnShearC4 H z c d| ≤
            (c_inv ^ 2 * c_C) * Real.sqrt N_z * DC := by
          rw [abs_mul, abs_mul, abs_mul]
          calc |mat2Inv (H.γ_ch z) a c| * |mat2Inv (H.γ_ch z) b d| *
                |dirDeriv4 X (fun w => dnShearC4 H w a b) z| * |dnShearC4 H z c d|
              ≤ c_inv * c_inv * DC * (c_C * Real.sqrt N_z) :=
                mul_le_mul (mul_le_mul (mul_le_mul (hγi_entry a c) (hγi_entry b d)
                  (abs_nonneg _) hc_inv_nn) (hdC_le a b) (abs_nonneg _) (mul_nonneg hc_inv_nn hc_inv_nn))
                  (hC_entry c d) (abs_nonneg _) (mul_nonneg (mul_nonneg hc_inv_nn hc_inv_nn) hDC_nn)
            _ = (c_inv ^ 2 * c_C) * Real.sqrt N_z * DC := by ring
        have p4 : |mat2Inv (H.γ_ch z) a c * mat2Inv (H.γ_ch z) b d *
            dnShearC4 H z a b * dirDeriv4 X (fun w => dnShearC4 H w c d) z| ≤
            (c_inv ^ 2 * c_C) * Real.sqrt N_z * DC := by
          rw [abs_mul, abs_mul, abs_mul]
          calc |mat2Inv (H.γ_ch z) a c| * |mat2Inv (H.γ_ch z) b d| *
                |dnShearC4 H z a b| * |dirDeriv4 X (fun w => dnShearC4 H w c d) z|
              ≤ c_inv * c_inv * (c_C * Real.sqrt N_z) * DC :=
                mul_le_mul (mul_le_mul (mul_le_mul (hγi_entry a c) (hγi_entry b d)
                  (abs_nonneg _) hc_inv_nn) (hC_entry a b) (abs_nonneg _)
                  (mul_nonneg hc_inv_nn hc_inv_nn)) (hdC_le c d) (abs_nonneg _)
                  (mul_nonneg (mul_nonneg hc_inv_nn hc_inv_nn)
                    (mul_nonneg hc_C_nn (Real.sqrt_nonneg N_z)))
            _ = (c_inv ^ 2 * c_C) * Real.sqrt N_z * DC := by ring
        have htri := (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p1 p2)) p3)) p4)
        linarith only [htri]
      have hsum_eq : dirDeriv4 X N_fn z =
          ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            dirDeriv4 X (fun w =>
              mat2Inv (H.γ_ch w) a c * mat2Inv (H.γ_ch w) b d *
                dnShearC4 H w a b * dnShearC4 H w c d) z := by
        dsimp [N_fn, mat2NormSq]
        rw [dirDeriv4_sum X Finset.univ fun a _ =>
          DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun c _ =>
            DifferentiableAt.fun_sum fun d _ =>
              (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)).fun_mul (hC_d c d)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [dirDeriv4_sum X Finset.univ fun b _ =>
          DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
            (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)).fun_mul (hC_d c d)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [dirDeriv4_sum X Finset.univ fun c _ =>
          DifferentiableAt.fun_sum fun d _ =>
            (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)).fun_mul (hC_d c d)]
        refine Finset.sum_congr rfl fun c _ => ?_
        exact dirDeriv4_sum X Finset.univ fun d _ =>
          (((hmat2Inv_d a c).fun_mul (hmat2Inv_d b d)).fun_mul (hC_d a b)).fun_mul (hC_d c d)
      rw [hsum_eq]
      calc |∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) a c * mat2Inv (H.γ_ch w) b d *
              dnShearC4 H w a b * dnShearC4 H w c d) z|
          ≤ ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
              (2 * (c_dinv * c_inv * c_C ^ 2) * B_X * N_z +
                2 * (c_inv ^ 2 * c_C) * Real.sqrt N_z * DC) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ =>
                    hterm a b c d))))
        _ = 32 * (c_dinv * c_inv * c_C ^ 2) * B_X * N_z +
              32 * (c_inv ^ 2 * c_C) * Real.sqrt N_z * DC := by
            simp only [Fin.sum_univ_two]; ring
    let num : Vec4 → ℝ := fun w => -(∑ B : Fin 2, mat2Inv (H.γ_ch w) A B * dnShearC4 H w B C)
    have hnum_d : DifferentiableAt ℝ num z :=
      (DifferentiableAt.fun_sum fun B _ => (hmat2Inv_d A B).fun_mul (hC_d B C)).fun_neg
    have hnum_val : |num z| ≤ 2 * c_inv * c_C * Real.sqrt N_z := by
      dsimp [num]; rw [abs_neg, Fin.sum_univ_two]
      have b0 : |mat2Inv (H.γ_ch z) A 0 * dnShearC4 H z 0 C| ≤ c_inv * (c_C * Real.sqrt N_z) := by
        rw [abs_mul]; exact mul_le_mul (hγi_entry A 0) (hC_entry 0 C) (abs_nonneg _) hc_inv_nn
      have b1 : |mat2Inv (H.γ_ch z) A 1 * dnShearC4 H z 1 C| ≤ c_inv * (c_C * Real.sqrt N_z) := by
        rw [abs_mul]; exact mul_le_mul (hγi_entry A 1) (hC_entry 1 C) (abs_nonneg _) hc_inv_nn
      have htri := abs_add_le (mat2Inv (H.γ_ch z) A 0 * dnShearC4 H z 0 C)
        (mat2Inv (H.γ_ch z) A 1 * dnShearC4 H z 1 C)
      linarith only [htri, b0, b1]
    have hdnum_val : |dirDeriv4 X num z| ≤
        2 * c_dinv * c_C * B_X * Real.sqrt N_z + 2 * c_inv * DC := by
      dsimp [num]
      rw [dirDeriv4_neg_fn X (DifferentiableAt.fun_sum fun B _ => (hmat2Inv_d A B).fun_mul (hC_d B C)),
        abs_neg, dirDeriv4_sum X Finset.univ fun B _ => (hmat2Inv_d A B).fun_mul (hC_d B C),
        Fin.sum_univ_two, dirDeriv4_mul X (hmat2Inv_d A 0) (hC_d 0 C),
        dirDeriv4_mul X (hmat2Inv_d A 1) (hC_d 1 C)]
      have b01 : |dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) A 0) z * dnShearC4 H z 0 C| ≤
          (c_dinv * B_X) * (c_C * Real.sqrt N_z) := by
        rw [abs_mul]; exact mul_le_mul (hdinv A 0) (hC_entry 0 C) (abs_nonneg _)
          (mul_nonneg hc_dinv_nn hBX_nn)
      have b02 : |mat2Inv (H.γ_ch z) A 0 * dirDeriv4 X (fun w => dnShearC4 H w 0 C) z| ≤
          c_inv * DC := by
        rw [abs_mul]; exact mul_le_mul (hγi_entry A 0) (hdC_le 0 C) (abs_nonneg _) hc_inv_nn
      have b11 : |dirDeriv4 X (fun w => mat2Inv (H.γ_ch w) A 1) z * dnShearC4 H z 1 C| ≤
          (c_dinv * B_X) * (c_C * Real.sqrt N_z) := by
        rw [abs_mul]; exact mul_le_mul (hdinv A 1) (hC_entry 1 C) (abs_nonneg _)
          (mul_nonneg hc_dinv_nn hBX_nn)
      have b12 : |mat2Inv (H.γ_ch z) A 1 * dirDeriv4 X (fun w => dnShearC4 H w 1 C) z| ≤
          c_inv * DC := by
        rw [abs_mul]; exact mul_le_mul (hγi_entry A 1) (hdC_le 1 C) (abs_nonneg _) hc_inv_nn
      have htri := (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add b01 b02))
        ((abs_add_le _ _).trans (add_le_add b11 b12)))
      linarith only [htri]
    have hQ_eq : (fun w => dnEndoQ04 H w A C) = fun w => num w / Real.sqrt (1 + N_fn w) := rfl
    rw [hQ_eq, dirDeriv4_div X hnum_d hden_d hsq1N_pos.ne']
    have hdden : dirDeriv4 X (fun w => Real.sqrt (1 + N_fn w)) z =
        dirDeriv4 X N_fn z / (2 * Real.sqrt (1 + N_z)) := by
      rw [dirDeriv4_sqrt X ((differentiableAt_const (1 : ℝ)).fun_add hN_d) h1N_pos,
        dirDeriv4_add X (differentiableAt_const (1 : ℝ)) hN_d,
        dirDeriv4_const, zero_add]
    rw [hdden, Real.sq_sqrt h1N_pos.le]
    have hquot_split : (dirDeriv4 X num z * Real.sqrt (1 + N_z) -
          num z * (dirDeriv4 X N_fn z / (2 * Real.sqrt (1 + N_z)))) / (1 + N_z) =
        dirDeriv4 X num z / Real.sqrt (1 + N_z) -
          (num z * dirDeriv4 X N_fn z) / (2 * (1 + N_z) * Real.sqrt (1 + N_z)) := by
      have hs2 : Real.sqrt (1 + N_z) * Real.sqrt (1 + N_z) = 1 + N_z :=
        Real.mul_self_sqrt h1N_pos.le
      field_simp [h1N_pos.ne', hsq1N_pos.ne']
      rw [sq, hs2]
    rw [hquot_split]
    have t1 : |dirDeriv4 X num z / Real.sqrt (1 + N_z)| ≤
        2 * c_dinv * c_C * B_X + 2 * c_inv * (DC / Real.sqrt (1 + N_z)) := by
      rw [abs_div, abs_of_pos hsq1N_pos]
      calc |dirDeriv4 X num z| / Real.sqrt (1 + N_z)
          ≤ (2 * c_dinv * c_C * B_X * Real.sqrt N_z + 2 * c_inv * DC) / Real.sqrt (1 + N_z) :=
            div_le_div_of_nonneg_right hdnum_val hsq1N_pos.le
        _ ≤ (2 * c_dinv * c_C * B_X * Real.sqrt (1 + N_z) + 2 * c_inv * DC) /
              Real.sqrt (1 + N_z) :=
            div_le_div_of_nonneg_right
              (add_le_add_left (mul_le_mul_of_nonneg_left hsqN_le
                (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc_dinv_nn) hc_C_nn) hBX_nn)) _)
              hsq1N_pos.le
        _ = 2 * c_dinv * c_C * B_X + 2 * c_inv * (DC / Real.sqrt (1 + N_z)) := by
            field_simp [hsq1N_pos.ne']
    have t2 : |(num z * dirDeriv4 X N_fn z) / (2 * (1 + N_z) * Real.sqrt (1 + N_z))| ≤
        32 * c_inv ^ 2 * c_dinv * c_C ^ 3 * B_X +
          32 * c_inv ^ 3 * c_C ^ 2 * (DC / Real.sqrt (1 + N_z)) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 + N_z) * Real.sqrt (1 + N_z))]
      have hprod : |num z| * |dirDeriv4 X N_fn z| ≤
          (32 * c_inv ^ 2 * c_dinv * c_C ^ 3 * B_X) * (2 * (1 + N_z) * Real.sqrt (1 + N_z)) +
          (32 * c_inv ^ 3 * c_C ^ 2 * DC) * (2 * (1 + N_z)) := by
        calc |num z| * |dirDeriv4 X N_fn z|
            ≤ (2 * c_inv * c_C * Real.sqrt N_z) *
                (32 * (c_dinv * c_inv * c_C ^ 2) * B_X * N_z +
                  32 * (c_inv ^ 2 * c_C) * Real.sqrt N_z * DC) :=
              mul_le_mul hnum_val hdN_le (abs_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc_inv_nn) hc_C_nn)
                  (Real.sqrt_nonneg N_z))
          _ = (32 * c_inv ^ 2 * c_dinv * c_C ^ 3 * B_X) * (2 * N_z * Real.sqrt N_z) +
                (32 * c_inv ^ 3 * c_C ^ 2 * DC) * (2 * (Real.sqrt N_z) ^ 2) := by ring
          _ ≤ (32 * c_inv ^ 2 * c_dinv * c_C ^ 3 * B_X) * (2 * (1 + N_z) * Real.sqrt (1 + N_z)) +
                (32 * c_inv ^ 3 * c_C ^ 2 * DC) * (2 * (1 + N_z)) := by
              rw [Real.sq_sqrt hN_nn]
              have hN1 : 2 * N_z * Real.sqrt N_z ≤ 2 * (1 + N_z) * Real.sqrt (1 + N_z) :=
                mul_le_mul (by linarith only [hN_nn]) hsqN_le (Real.sqrt_nonneg N_z)
                  (by linarith only [hN_nn])
              have hN2 : 2 * N_z ≤ 2 * (1 + N_z) := by linarith only []
              exact add_le_add
                (mul_le_mul_of_nonneg_left hN1
                  (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c_inv))
                    hc_dinv_nn) (pow_nonneg hc_C_nn 3)) hBX_nn))
                (mul_le_mul_of_nonneg_left hN2
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc_inv_nn 3))
                    (sq_nonneg c_C)) hDC_nn))
      calc (|num z| * |dirDeriv4 X N_fn z|) / (2 * (1 + N_z) * Real.sqrt (1 + N_z))
          ≤ ((32 * c_inv ^ 2 * c_dinv * c_C ^ 3 * B_X) * (2 * (1 + N_z) * Real.sqrt (1 + N_z)) +
              (32 * c_inv ^ 3 * c_C ^ 2 * DC) * (2 * (1 + N_z))) /
              (2 * (1 + N_z) * Real.sqrt (1 + N_z)) :=
            div_le_div_of_nonneg_right hprod (by positivity)
        _ = 32 * c_inv ^ 2 * c_dinv * c_C ^ 3 * B_X +
              32 * c_inv ^ 3 * c_C ^ 2 * (DC / Real.sqrt (1 + N_z)) := by
            field_simp [h1N_pos.ne', hsq1N_pos.ne']
    have htri := (abs_sub _ _).trans (add_le_add t1 t2)
    dsimp [K_X, K_DC, DC] at htri ⊢
    linarith only [htri]
  -- Helper bounding |dirDeriv4 X (dnShearC4 · a b) z| for tangential X (X 1 = 0)
  have hdC_dir : ∀ (X : Fin 4 → ℝ) {B_X : ℝ}, X 1 = 0 → 0 ≤ B_X → (∀ α : Fin 4, |X α| ≤ B_X) →
      (∑ a : Fin 2, ∑ b : Fin 2, |dirDeriv4 X (fun w => dnShearC4 H w a b) z|) ≤
        (∑ a : Fin 2, ∑ b : Fin 2,
          |dirDeriv4 X (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z|) / (4 * Ω_lo ^ 2) +
        (24 * C_K * c_C / Ω_lo) * B_X * Real.sqrt (1 + N_z) := by
    intro X B_X hX1 hBX_nn hX_b
    have hdΩ_X : |dirDeriv4 X H.Ω_ch z| ≤ 3 * C_K * B_X := by
      unfold dirDeriv4; rw [Fin.sum_univ_four, hX1, zero_mul, add_zero]
      have h0 : |pderiv4 0 H.Ω_ch z| ≤ C_K := by
        linarith [hdΩ_ang, abs_nonneg (pderiv4 2 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
      have h2 : |pderiv4 2 H.Ω_ch z| ≤ C_K := by
        linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z), abs_nonneg (pderiv4 3 H.Ω_ch z)]
      have h3 : |pderiv4 3 H.Ω_ch z| ≤ C_K := by
        linarith [hdΩ_ang, abs_nonneg (pderiv4 0 H.Ω_ch z), abs_nonneg (pderiv4 2 H.Ω_ch z)]
      have m0 : |X 0 * pderiv4 0 H.Ω_ch z| ≤ B_X * C_K := by
        rw [abs_mul]; exact mul_le_mul (hX_b 0) h0 (abs_nonneg _) hBX_nn
      have m2 : |X 2 * pderiv4 2 H.Ω_ch z| ≤ B_X * C_K := by
        rw [abs_mul]; exact mul_le_mul (hX_b 2) h2 (abs_nonneg _) hBX_nn
      have m3 : |X 3 * pderiv4 3 H.Ω_ch z| ≤ B_X * C_K := by
        rw [abs_mul]; exact mul_le_mul (hX_b 3) h3 (abs_nonneg _) hBX_nn
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add m0 m2)) m3)
      linarith only [htri]
    have hsingle : ∀ a b : Fin 2,
        |dirDeriv4 X (fun w => dnShearC4 H w a b) z| ≤
          |dirDeriv4 X (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z| / (4 * Ω_lo ^ 2) +
            (6 * C_K * c_C / Ω_lo) * B_X * Real.sqrt (1 + N_z) := by
      intro a b
      rw [hC_eq a b, dirDeriv4_div X (hd1γ_d a b) h4Ω2_d (by positivity),
        dirDeriv4_const_mul X (hΩ_d.fun_mul hΩ_d) 4, dirDeriv4_mul X hΩ_d hΩ_d]
      have hsp : (dirDeriv4 X (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z *
            (4 * (H.Ω_ch z * H.Ω_ch z)) -
          pderiv4 1 (fun r => H.γ_ch r a b) z *
            (4 * (dirDeriv4 X H.Ω_ch z * H.Ω_ch z + H.Ω_ch z * dirDeriv4 X H.Ω_ch z))) /
            (4 * (H.Ω_ch z * H.Ω_ch z)) ^ 2 =
          dirDeriv4 X (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z / (4 * (H.Ω_ch z) ^ 2) -
            dnShearC4 H z a b * (2 * dirDeriv4 X H.Ω_ch z / H.Ω_ch z) := by
        dsimp [dnShearC4]; field_simp [hΩ_pos.ne']; ring
      rw [hsp]
      have p1 : |dirDeriv4 X (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z /
          (4 * (H.Ω_ch z) ^ 2)| ≤
          |dirDeriv4 X (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z| / (4 * Ω_lo ^ 2) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (H.Ω_ch z) ^ 2)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΩ_lo_pos.le hΩ_lo 2) zero_le_four)
      have p2 : |dnShearC4 H z a b * (2 * dirDeriv4 X H.Ω_ch z / H.Ω_ch z)| ≤
          (6 * C_K * c_C / Ω_lo) * B_X * Real.sqrt (1 + N_z) := by
        rw [abs_mul, abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hΩ_pos]
        have h1 : |dnShearC4 H z a b| ≤ c_C * Real.sqrt (1 + N_z) :=
          (hC_entry a b).trans (mul_le_mul_of_nonneg_left hsqN_le hc_C_nn)
        have h2 : 2 * |dirDeriv4 X H.Ω_ch z| / H.Ω_ch z ≤ 6 * C_K * B_X / Ω_lo :=
          (div_le_div_of_nonneg_left (by positivity) hΩ_lo_pos hΩ_lo).trans
            ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdΩ_X zero_le_two)
              hΩ_lo_pos.le).trans_eq (by ring))
        calc |dnShearC4 H z a b| * (2 * |dirDeriv4 X H.Ω_ch z| / H.Ω_ch z)
            ≤ (c_C * Real.sqrt (1 + N_z)) * (6 * C_K * B_X / Ω_lo) :=
              mul_le_mul h1 h2 (by positivity) (mul_nonneg hc_C_nn hsq1N_pos.le)
          _ = (6 * C_K * c_C / Ω_lo) * B_X * Real.sqrt (1 + N_z) := by ring
      exact (abs_sub _ _).trans (add_le_add p1 p2)
    simp only [Fin.sum_univ_two]
    have s00 := hsingle 0 0; have s01 := hsingle 0 1
    have s10 := hsingle 1 0; have s11 := hsingle 1 1
    rw [add_div, add_div, add_div]
    have h24_eq : (24 * C_K * c_C / Ω_lo) * B_X * Real.sqrt (1 + N_z) =
        4 * ((6 * C_K * c_C / Ω_lo) * B_X * Real.sqrt (1 + N_z)) := by ring
    linarith only [s00, s01, s10, s11, h24_eq]
  have hang_bound : ∀ c : Fin 4, (c = 2 ∨ c = 3) → ∀ A C : Fin 2,
      |pderiv4 c (fun w => dnEndoQ04 H w A C) z| ≤
        C_Q0 * (1 + H.M_V (z 1) / Real.sqrt (1 + N_z)) := by
    intro c hc A C
    let ec : Fin 4 → ℝ := fun α => if α = c then 1 else 0
    have hec1 : ec 1 = 0 := by rcases hc with rfl | rfl <;> simp [ec]
    have hec_b : ∀ α : Fin 4, |ec α| ≤ 1 := by
      intro α; dsimp [ec]; split_ifs <;> norm_num
    rw [← dirDeriv4_basis c (fun w => dnEndoQ04 H w A C) z]
    have hq_ec := hQ0_dir ec hec1 zero_le_one hec_b A C
    have hdc_ec := hdC_dir ec hec1 zero_le_one hec_b
    dsimp [ec] at hdc_ec
    simp_rw [dirDeriv4_basis c] at hdc_ec
    have hd23_sum : (∑ a : Fin 2, ∑ b : Fin 2,
        |pderiv4 c (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z|) ≤
        C_K * H.M_V (z 1) := by
      have heq : (∑ a : Fin 2, ∑ b : Fin 2,
          |pderiv4 c (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z|) =
          screenMatAbsSum2 (pderivScreenMat4 c (pderivScreenMat4 1 H.γ_ch) z) := rfl
      rw [heq]
      have s1 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have s2 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have s3 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      rcases hc with rfl | rfl <;>
        linarith [hd1_all, abs_nonneg (pderiv4 1 H.Ω_ch z), s1, s2, s3]
    have hMV_nn : 0 ≤ H.M_V (z 1) := by
      have hz1 : z 1 ∈ Set.Ioo (-H.V_0) 0 := by
        have ht := hz_t; rw [H.htarget_eq] at ht; exact ht.2.1
      linarith [H.hM_V_ge_one (z 1) hz1]
    have hdiv_le : (∑ a : Fin 2, ∑ b : Fin 2, |dirDeriv4 ec (fun w => dnShearC4 H w a b) z|) /
        Real.sqrt (1 + N_z) ≤
        (C_K / Ω_lo ^ 2) * (H.M_V (z 1) / Real.sqrt (1 + N_z)) +
          24 * C_K * c_C / Ω_lo := by
      have h1 : (∑ a : Fin 2, ∑ b : Fin 2, |dirDeriv4 ec (fun w => dnShearC4 H w a b) z|) ≤
          (C_K / Ω_lo ^ 2) * H.M_V (z 1) + (24 * C_K * c_C / Ω_lo) * Real.sqrt (1 + N_z) := by
        dsimp [ec]; simp_rw [dirDeriv4_basis c]
        have h4 : (∑ a : Fin 2, ∑ b : Fin 2,
            |pderiv4 c (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z|) / (4 * Ω_lo ^ 2) ≤
            (C_K / Ω_lo ^ 2) * H.M_V (z 1) := by
          calc (∑ a : Fin 2, ∑ b : Fin 2,
                |pderiv4 c (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z|) / (4 * Ω_lo ^ 2)
              ≤ (C_K * H.M_V (z 1)) / (4 * Ω_lo ^ 2) :=
                div_le_div_of_nonneg_right hd23_sum (by positivity)
            _ ≤ (C_K / Ω_lo ^ 2) * H.M_V (z 1) := by
                have hnn : 0 ≤ (C_K / Ω_lo ^ 2) * H.M_V (z 1) :=
                  mul_nonneg (div_nonneg hC_K_nn (sq_nonneg Ω_lo)) hMV_nn
                have hr : (C_K * H.M_V (z 1)) / (4 * Ω_lo ^ 2) =
                    (1 / 4 : ℝ) * ((C_K / Ω_lo ^ 2) * H.M_V (z 1)) := by ring
                linarith only [hnn, hr]
        linarith only [hdc_ec, h4]
      calc (∑ a : Fin 2, ∑ b : Fin 2, |dirDeriv4 ec (fun w => dnShearC4 H w a b) z|) /
            Real.sqrt (1 + N_z)
          ≤ ((C_K / Ω_lo ^ 2) * H.M_V (z 1) + (24 * C_K * c_C / Ω_lo) * Real.sqrt (1 + N_z)) /
              Real.sqrt (1 + N_z) :=
            div_le_div_of_nonneg_right h1 hsq1N_pos.le
        _ = (C_K / Ω_lo ^ 2) * (H.M_V (z 1) / Real.sqrt (1 + N_z)) +
              24 * C_K * c_C / Ω_lo := by
            field_simp [hsq1N_pos.ne']
    have hstep1 : |dirDeriv4 ec (fun w => dnEndoQ04 H w A C) z| ≤
        C_ang * (1 + H.M_V (z 1) / Real.sqrt (1 + N_z)) := by
      have hm := mul_le_mul_of_nonneg_left hdiv_le hK_DC_nn
      have hq' := hq_ec.trans (add_le_add le_rfl hm)
      have hrat_nn : 0 ≤ H.M_V (z 1) / Real.sqrt (1 + N_z) := div_nonneg hMV_nn hsq1N_pos.le
      have hKx_rat : 0 ≤ K_X * (H.M_V (z 1) / Real.sqrt (1 + N_z)) := mul_nonneg hK_X_nn hrat_nn
      have h24_rat : 0 ≤ (K_DC * (24 * C_K * c_C / Ω_lo)) * (H.M_V (z 1) / Real.sqrt (1 + N_z)) :=
        mul_nonneg (mul_nonneg hK_DC_nn
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_K_nn) hc_C_nn) hΩ_lo_pos.le)) hrat_nn
      have hck_1 : 0 ≤ K_DC * (C_K / Ω_lo ^ 2) :=
        mul_nonneg hK_DC_nn (div_nonneg hC_K_nn (sq_nonneg Ω_lo))
      dsimp [C_ang]
      linarith only [hq', hKx_rat, h24_rat, hck_1]
    have hc_le : C_ang ≤ C_Q0 := by
      dsimp [C_Q0]
      have h2 : 0 ≤ 2 * c_inv * c_C := mul_nonneg (mul_nonneg zero_le_two hc_inv_nn) hc_C_nn
      linarith only [hc_sh_nn, h2, hC_P_nn]
    exact hstep1.trans (mul_le_mul_of_nonneg_right hc_le
      (add_nonneg zero_le_one (div_nonneg hMV_nn hsq1N_pos.le)))
  have hP_bound : ∀ A C : Fin 2,
      |dirDeriv4 (dnNullP4 H z) (fun w => dnEndoQ04 H w A C) z| ≤ C_Q0 := by
    intro A C
    let P := dnNullP4 H z
    have hP1 : P 1 = 0 := rfl
    have hP_b : ∀ α : Fin 4, |P α| ≤ 1 + C_K := by
      intro α; fin_cases α <;> simp [P, dnNullP4] <;>
        linarith [hb_b, hC_K_nn, abs_nonneg (H.b_shift z 0), abs_nonneg (H.b_shift z 1)]
    have h1CK_nn : 0 ≤ 1 + C_K := add_nonneg zero_le_one hC_K_nn
    have hq_P := hQ0_dir P hP1 h1CK_nn hP_b A C
    have hdc_P := hdC_dir P hP1 h1CK_nn hP_b
    have hdP_sum : (∑ a : Fin 2, ∑ b : Fin 2,
        |dirDeriv4 P (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z|) ≤
        C_K * c_sh * Real.sqrt (1 + N_z) := by
      have heq : (∑ a : Fin 2, ∑ b : Fin 2,
          |dirDeriv4 P (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z|) =
          screenMatAbsSum2
            (pderivScreenMat4 0 (pderivScreenMat4 1 H.γ_ch) z +
              H.b_shift z 0 • pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z +
              H.b_shift z 1 • pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) := by
        unfold screenMatAbsSum2 dirDeriv4
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp [P, dnNullP4, pderivScreenMat4, Fin.sum_univ_four]
      have hsh1 : 1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
          c_sh * Real.sqrt (1 + N_z) := by
        have hsum_le : screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
            16 * Ω_hi ^ 2 * c_C * Real.sqrt N_z := by
          unfold screenMatAbsSum2 pderivScreenMat4
          have hterm : ∀ a b : Fin 2,
              |pderiv4 1 (fun w => H.γ_ch w a b) z| ≤ 4 * Ω_hi ^ 2 * (c_C * Real.sqrt N_z) := by
            intro a b
            have hid : pderiv4 1 (fun w => H.γ_ch w a b) z =
                (4 * (H.Ω_ch z) ^ 2) * dnShearC4 H z a b := by
              dsimp [dnShearC4]; field_simp [hΩ_pos.ne']
            rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 4 * (H.Ω_ch z) ^ 2)]
            have hΩ2 : 4 * (H.Ω_ch z) ^ 2 ≤ 4 * Ω_hi ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΩ_pos.le hΩ_hi 2) zero_le_four
            exact mul_le_mul hΩ2 (hC_entry a b) (abs_nonneg _) (by positivity)
          simp only [Fin.sum_univ_two, Matrix.of_apply]
          linarith only [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]
        have hm := mul_le_mul_of_nonneg_left hsqN_le
          (mul_nonneg (by positivity : 0 ≤ 16 * Ω_hi ^ 2) hc_C_nn)
        dsimp [c_sh]; rw [add_mul, one_mul]
        linarith only [hsq1N_ge1, hsum_le, hm]
      rw [heq]
      exact hdP_d1γ.trans ((mul_le_mul_of_nonneg_left hsh1 hC_K_nn).trans_eq (by ring))
    have hdiv_le : (∑ a : Fin 2, ∑ b : Fin 2, |dirDeriv4 P (fun w => dnShearC4 H w a b) z|) /
        Real.sqrt (1 + N_z) ≤
        C_K * c_sh / (4 * Ω_lo ^ 2) + (24 * C_K * c_C / Ω_lo) * (1 + C_K) := by
      have h1 : (∑ a : Fin 2, ∑ b : Fin 2, |dirDeriv4 P (fun w => dnShearC4 H w a b) z|) ≤
          (C_K * c_sh / (4 * Ω_lo ^ 2) + (24 * C_K * c_C / Ω_lo) * (1 + C_K)) *
            Real.sqrt (1 + N_z) := by
        have h4 : (∑ a : Fin 2, ∑ b : Fin 2,
            |dirDeriv4 P (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z|) / (4 * Ω_lo ^ 2) ≤
            (C_K * c_sh / (4 * Ω_lo ^ 2)) * Real.sqrt (1 + N_z) :=
          (div_le_div_of_nonneg_right hdP_sum (by positivity)).trans_eq (by ring)
        calc (∑ a : Fin 2, ∑ b : Fin 2, |dirDeriv4 P (fun w => dnShearC4 H w a b) z|)
            ≤ (C_K * c_sh / (4 * Ω_lo ^ 2)) * Real.sqrt (1 + N_z) +
                (24 * C_K * c_C / Ω_lo) * (1 + C_K) * Real.sqrt (1 + N_z) :=
              hdc_P.trans (add_le_add h4 le_rfl)
          _ = (C_K * c_sh / (4 * Ω_lo ^ 2) + (24 * C_K * c_C / Ω_lo) * (1 + C_K)) *
                Real.sqrt (1 + N_z) := by ring
      rw [div_le_iff₀ hsq1N_pos]
      exact h1
    have hstep1 : |dirDeriv4 P (fun w => dnEndoQ04 H w A C) z| ≤ C_P :=
      hq_P.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv_le hK_DC_nn))
    exact hstep1.trans (by
      dsimp [C_Q0]
      have h2 : 0 ≤ 2 * c_inv * c_C := mul_nonneg (mul_nonneg zero_le_two hc_inv_nn) hc_C_nn
      linarith only [hc_sh_nn, h2, hC_ang_nn])
  exact ⟨hC_sym, hN_nn, hsh_le, fun A C => ⟨hQ0_d A C, hQ0_val A C⟩, hang_bound, hP_bound⟩


/-- Differentiability at `z = Φ y` of all double-null screen-current fields (`dnVel4`, `dnLapseBT4`,
`dnBoostZ4`, `dnBoostQ4`, `dnBoostR4`, `dnScreenLift4`, `dnCoeffXi4`, and `dnCurrentU4`). -/
lemma differentiableAt_dnCurrent_fields4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {y : Vec4} (hyU : y ∈ U_sub)
    (hΩ_pos : 0 < H.Ω_ch (Φ y))
    (hmat2Inv_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun w => mat2Inv (H.γ_ch w) a b) (Φ y))
    (hQ0_d : ∀ A C : Fin 2, DifferentiableAt ℝ (fun w => dnEndoQ04 H w A C) (Φ y))
    (hq_nn : 0 ≤ dnBoostQ4 H Φ Φ_inv (Φ y)) :
    let z := Φ y
    (∀ β : Fin 4, DifferentiableAt ℝ (fun w => dnVel4 Φ Φ_inv w β) z) ∧
    DifferentiableAt ℝ (dnLapseBT4 H Φ Φ_inv) z ∧
    (∀ A : Fin 2, DifferentiableAt ℝ (fun w => dnBoostZ4 H Φ Φ_inv w A) z) ∧
    DifferentiableAt ℝ (dnBoostQ4 H Φ Φ_inv) z ∧
    (∀ C : Fin 2, DifferentiableAt ℝ (fun w => dnBoostR4 H Φ Φ_inv w C) z) ∧
    (∀ A : Fin 2, ∀ α : Fin 4, DifferentiableAt ℝ (fun w => dnScreenLift4 H Φ Φ_inv w A α) z) ∧
    (∀ A : Fin 2, DifferentiableAt ℝ (fun w => dnCoeffXi4 H Φ Φ_inv w A) z) ∧
    (∀ α : Fin 4, DifferentiableAt ℝ (fun w => dnCurrentU4 H Φ Φ_inv w α) z) := by
  intro z
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hz_im : z ∈ Φ '' U_sub := ⟨y, hyU, rfl⟩
  have hz_t : z ∈ H.c_ch.target := hΦ_targ hz_im
  have hΦ_inv_d : DifferentiableAt ℝ Φ_inv z :=
    ((hΦ_inv_smooth.of_le hle1).contDiffAt (hΦ_open.mem_nhds hz_im)).differentiableAt one_ne_zero
  have hΩ_d : DifferentiableAt ℝ H.Ω_ch z :=
    ((H.hΩ_smooth.of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt
      one_ne_zero
  have hγ_d : ∀ a b : Fin 2, DifferentiableAt ℝ (fun w => H.γ_ch w a b) z := fun a b =>
    (((H.hγ_smooth a b).of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt
      one_ne_zero
  have hb_d : ∀ a : Fin 2, DifferentiableAt ℝ (fun w => H.b_shift w a) z := fun a =>
    (((H.hb_smooth a).of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt
      one_ne_zero
  have hv_d : ∀ β : Fin 4, DifferentiableAt ℝ (fun w => dnVel4 Φ Φ_inv w β) z := by
    intro β
    have hp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => pderiv4 0 (fun r => Φ r β) q) U_sub :=
      contDiffOn_pderiv4_top 0 hU_open
        ((EuclideanSpace.proj (𝕜 := ℝ) β).contDiff.comp_contDiffOn hΦ_smooth)
    have hz_inv : Φ_inv z ∈ U_sub := by dsimp [z]; rw [hΦ_left y hyU]; exact hyU
    have hp_d : DifferentiableAt ℝ (fun q => pderiv4 0 (fun r => Φ r β) q) (Φ_inv z) :=
      ((hp_sm.of_le hle1).contDiffAt (hU_open.mem_nhds hz_inv)).differentiableAt one_ne_zero
    exact hp_d.comp z hΦ_inv_d
  have hv1_pos : 0 < dnVel4 Φ Φ_inv z 1 := by
    dsimp [dnVel4, z]; rw [hΦ_left y hyU]; exact (hpos_time y hyU).2
  have hbT_pos : 0 < dnLapseBT4 H Φ Φ_inv z := by
    unfold dnLapseBT4; exact mul_pos (mul_pos two_pos (sq_pos_of_pos hΩ_pos)) hv1_pos
  have hbT_d : DifferentiableAt ℝ (dnLapseBT4 H Φ Φ_inv) z := by
    unfold dnLapseBT4; exact ((hΩ_d.pow 2).const_mul 2).fun_mul (hv_d 1)
  have hw_d : ∀ A : Fin 2, DifferentiableAt ℝ (fun w => dnCovW4 H Φ Φ_inv w A) z := fun A => by
    unfold dnCovW4
    exact DifferentiableAt.fun_sum fun B _ =>
      (hγ_d A B).fun_mul ((hv_d _).fun_sub ((hb_d B).fun_mul (hv_d 0)))
  have hZ_d : ∀ A : Fin 2, DifferentiableAt ℝ (fun w => dnBoostZ4 H Φ Φ_inv w A) z := fun A => by
    unfold dnBoostZ4; simp only [div_eq_mul_inv]
    exact (hw_d A).fun_mul (hbT_d.inv hbT_pos.ne')
  have hq_d : DifferentiableAt ℝ (dnBoostQ4 H Φ Φ_inv) z := by
    unfold dnBoostQ4
    exact DifferentiableAt.fun_sum fun A _ => DifferentiableAt.fun_sum fun B _ =>
      ((hmat2Inv_d A B).fun_mul (hZ_d A)).fun_mul (hZ_d B)
  have h1q_pos : 0 < 1 + dnBoostQ4 H Φ Φ_inv z := by linarith only [hq_nn]
  have hR_d : ∀ C : Fin 2, DifferentiableAt ℝ (fun w => dnBoostR4 H Φ Φ_inv w C) z := fun C => by
    unfold dnBoostR4; simp only [div_eq_mul_inv]
    exact (DifferentiableAt.fun_sum fun D _ => (hmat2Inv_d C D).fun_mul (hZ_d D)).fun_mul
      (((differentiableAt_const (1 : ℝ)).fun_add hq_d).sqrt h1q_pos.ne' |>.inv
        (Real.sqrt_pos.mpr h1q_pos).ne')
  have hP_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun w => dnNullP4 H w α) z := by
    intro α; fin_cases α <;> dsimp [dnNullP4]
    · exact differentiableAt_const 1
    · exact differentiableAt_const 0
    · exact hb_d 0
    · exact hb_d 1
  have hS_d : ∀ A : Fin 2, ∀ α : Fin 4,
      DifferentiableAt ℝ (fun w => dnScreenLift4 H Φ Φ_inv w A α) z := fun A α => by
    unfold dnScreenLift4
    exact (differentiableAt_const _).fun_add ((hZ_d A).fun_mul (hP_d α))
  have hXi_d : ∀ A : Fin 2, DifferentiableAt ℝ (fun w => dnCoeffXi4 H Φ Φ_inv w A) z := fun A => by
    unfold dnCoeffXi4
    exact DifferentiableAt.fun_sum fun C _ => (hQ0_d A C).fun_mul (hR_d C)
  have hU_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun w => dnCurrentU4 H Φ Φ_inv w α) z := fun α => by
    unfold dnCurrentU4
    exact DifferentiableAt.fun_sum fun A _ => (hXi_d A).fun_mul (hS_d A α)
  exact ⟨hv_d, hbT_d, hZ_d, hq_d, hR_d, hS_d, hXi_d, hU_d⟩

private lemma mat2_symm_q_deriv_split
    {γ : Matrix (Fin 2) (Fin 2) ℝ} (hγi : (mat2Inv γ).IsSymm)
    (dγi : Fin 2 → Fin 2 → ℝ) (Z dZ : Fin 2 → ℝ) :
    (∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
      ((dγi D₁ D₂ * Z D₁ + mat2Inv γ D₁ D₂ * dZ D₁) * Z D₂ +
        mat2Inv γ D₁ D₂ * Z D₁ * dZ D₂)) =
    (∑ D₁ : Fin 2, ∑ D₂ : Fin 2, dγi D₁ D₂ * Z D₁ * Z D₂) +
      2 * (∑ D : Fin 2, (∑ D₂ : Fin 2, mat2Inv γ D D₂ * Z D₂) * dZ D) := by
  have hγ10 : mat2Inv γ 1 0 = mat2Inv γ 0 1 := by simpa using congrArg (fun M => M 0 1) hγi
  simp only [Fin.sum_univ_two, hγ10]
  ring

/-- **Principal Shear Coercivity of `dnBoostR4` (`dnBoostR4_principal_coercivity4`):**
On any positive `b_T` window `[bT_lo / 2, 2 * bT_hi]`, contracting `dnEndoQ04 H z A C` against
`dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (dnBoostR4 H Φ Φ_inv · C) z` produces the globally
nonnegative principal term `(√(1 + |C|_γ²) - 1) / (1 + q)^{3/2}` up to an error bounded by
`C_R * (1 + √q + chartMetricDerivSumPub4 g_chart y)`. -/
lemma dnBoostR4_principal_coercivity4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    {g_chart : Sym2Field4}
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {Ω_lo Ω_hi γ_lo γ_hi C_K C_Q0 C_vel : ℝ}
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hC_Q0_pos : 0 < C_Q0) (hC_vel_pos : 0 < C_vel) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ y ∈ U_sub,
        let z := Φ y
        Ω_lo ≤ H.Ω_ch z → H.Ω_ch z ≤ Ω_hi →
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) →
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) →
        (|pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K) →
        (screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) →
        (dnShearC4 H z).IsSymm →
        0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z) →
        (∀ A C : Fin 2, DifferentiableAt ℝ (fun w => dnEndoQ04 H w A C) z ∧
          |dnEndoQ04 H z A C| ≤ C_Q0) →
        0 ≤ dnBoostQ4 H Φ Φ_inv z →
        (∀ A : Fin 2, |dnBoostZ4 H Φ Φ_inv z A| ≤
          C_vel * Real.sqrt (dnBoostQ4 H Φ Φ_inv z)) →
        (∀ A D : Fin 2,
          |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostZ4 H Φ Φ_inv w D) z +
            dnShearC4 H z A D| ≤
            C_vel * (1 + dnBoostQ4 H Φ Φ_inv z + chartMetricDerivSumPub4 g_chart y)) →
        (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) -
          C_R * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) ≤
        ∑ A : Fin 2, ∑ C : Fin 2,
          dnEndoQ04 H z A C *
            dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostR4 H Φ Φ_inv w C) z := by
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  let c_inv : ℝ := 2 * γ_hi / γ_lo ^ 2
  let c_dinv : ℝ := 12 * C_K / γ_lo ^ 2 + 96 * γ_hi ^ 2 * C_K / γ_lo ^ 4
  let B_S : ℝ := (1 + C_K) * (1 + C_vel)
  let c_u : ℝ := 2 * c_inv * C_vel
  let c_e1 : ℝ := 2 * c_dinv * B_S * C_vel + 2 * c_u * c_dinv * B_S * C_vel ^ 2
  let c_M : ℝ := c_inv + c_u ^ 2
  let C_R : ℝ := 1 + 4 * C_Q0 * c_e1 + 8 * C_Q0 * c_M * C_vel
  have hc_inv_nn : 0 ≤ c_inv := by dsimp [c_inv]; positivity
  have hc_dinv_nn : 0 ≤ c_dinv := by dsimp [c_dinv]; positivity
  have hB_S_nn : 0 ≤ B_S :=
    mul_nonneg (add_nonneg zero_le_one hC_K_nn) (add_nonneg zero_le_one hC_vel_pos.le)
  have hc_u_nn : 0 ≤ c_u := mul_nonneg (mul_nonneg zero_le_two hc_inv_nn) hC_vel_pos.le
  have hc_e1_nn : 0 ≤ c_e1 :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc_dinv_nn) hB_S_nn) hC_vel_pos.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc_u_nn) hc_dinv_nn) hB_S_nn)
        (sq_nonneg C_vel))
  have hc_M_nn : 0 ≤ c_M := add_nonneg hc_inv_nn (sq_nonneg c_u)
  have hC_R_pos : 0 < C_R := by
    dsimp [C_R]
    have h1 : 0 ≤ 4 * C_Q0 * c_e1 :=
      mul_nonneg (mul_nonneg zero_le_four hC_Q0_pos.le) hc_e1_nn
    have h2 : 0 ≤ 8 * C_Q0 * c_M * C_vel :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_Q0_pos.le) hc_M_nn) hC_vel_pos.le
    linarith only [h1, h2]
  refine ⟨C_R, hC_R_pos, ?_⟩
  intro y hyU z hΩ_lo hΩ_hi hγ_b hb_b hdΩ_ang hdγ_ang hC_sym hN_nn hQ0 hq_nn hZ_b hdZ_SA
  have hz_t : z ∈ H.c_ch.target := hΦ_targ ⟨y, hyU, rfl⟩
  have hΩ_pos : 0 < H.Ω_ch z := lt_of_lt_of_le hΩ_lo_pos hΩ_lo
  have hγ_sym : (H.γ_ch z).IsSymm := H.hγ_symm z hz_t
  obtain ⟨_, _, _, _, _, hγi_sym, _, _, hγi_entry, _⟩ :=
    mat2Inv_properties hγ_sym hγ_lo_pos hγ_lh hγ_b
  obtain ⟨_, _, _, hmat2Inv_d, hmat2Inv_X⟩ :=
    mat2Inv_and_density_dirDeriv4_bounds H hz_t hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
      hΩ_lo hΩ_hi hγ_b hdΩ_ang hdγ_ang
  obtain ⟨_, hparseval⟩ := mat2NormSq_and_parseval hγ_sym hγ_lo_pos hγ_lh hγ_b
  obtain ⟨_, _, hZ_d, hq_d, _, _, _, _⟩ :=
    differentiableAt_dnCurrent_fields4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth
      hpos_time hyU hΩ_pos hmat2Inv_d (fun A C => (hQ0 A C).1) hq_nn
  let q : ℝ := dnBoostQ4 H Φ Φ_inv z
  let N_z : ℝ := mat2NormSq (H.γ_ch z) (dnShearC4 H z)
  let Z : Fin 2 → ℝ := dnBoostZ4 H Φ Φ_inv z
  let u_fn : Fin 2 → Vec4 → ℝ := fun C w =>
    ∑ D : Fin 2, mat2Inv (H.γ_ch w) C D * dnBoostZ4 H Φ Φ_inv w D
  let uZ : Fin 2 → ℝ := fun C => u_fn C z
  have h1q_pos : 0 < 1 + q := by linarith only [hq_nn]
  have hsq1q_pos : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr h1q_pos
  have h1N_pos : 0 < 1 + N_z := by linarith only [hN_nn]
  have hsq1N_pos : 0 < Real.sqrt (1 + N_z) := Real.sqrt_pos.mpr h1N_pos
  have hsqq_le : Real.sqrt q ≤ Real.sqrt (1 + q) := Real.sqrt_le_sqrt (by linarith only [hq_nn])
  have hsq1q_le : Real.sqrt (1 + q) ≤ 1 + Real.sqrt q := by
    rw [← Real.sqrt_sq (add_nonneg zero_le_one (Real.sqrt_nonneg q))]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt hq_nn]
    linarith [Real.sqrt_nonneg q]
  have hu_d : ∀ C : Fin 2, DifferentiableAt ℝ (u_fn C) z := fun C =>
    DifferentiableAt.fun_sum fun D _ => (hmat2Inv_d C D).fun_mul (hZ_d D)
  have huZ_b : ∀ C : Fin 2, |uZ C| ≤ c_u * Real.sqrt q := by
    intro C
    dsimp [uZ, u_fn]; rw [Fin.sum_univ_two]
    have b0 : |mat2Inv (H.γ_ch z) C 0 * Z 0| ≤ c_inv * (C_vel * Real.sqrt q) := by
      rw [abs_mul]; exact mul_le_mul (hγi_entry C 0) (hZ_b 0) (abs_nonneg _) hc_inv_nn
    have b1 : |mat2Inv (H.γ_ch z) C 1 * Z 1| ≤ c_inv * (C_vel * Real.sqrt q) := by
      rw [abs_mul]; exact mul_le_mul (hγi_entry C 1) (hZ_b 1) (abs_nonneg _) hc_inv_nn
    have htri := abs_add_le (mat2Inv (H.γ_ch z) C 0 * Z 0) (mat2Inv (H.γ_ch z) C 1 * Z 1)
    dsimp [c_u]; linarith only [htri, b0, b1]
  let M_mat : Fin 2 → Fin 2 → ℝ := fun C D =>
    mat2Inv (H.γ_ch z) C D / Real.sqrt (1 + q) -
      (uZ C * uZ D) / ((1 + q) * Real.sqrt (1 + q))
  have hM_b : ∀ C D : Fin 2, |M_mat C D| ≤ c_M / Real.sqrt (1 + q) := by
    intro C D
    dsimp [M_mat]
    have p1 : |mat2Inv (H.γ_ch z) C D / Real.sqrt (1 + q)| ≤ c_inv / Real.sqrt (1 + q) := by
      rw [abs_div, abs_of_pos hsq1q_pos]
      exact div_le_div_of_nonneg_right (hγi_entry C D) hsq1q_pos.le
    have p2 : |(uZ C * uZ D) / ((1 + q) * Real.sqrt (1 + q))| ≤ c_u ^ 2 / Real.sqrt (1 + q) := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos h1q_pos hsq1q_pos)]
      have hprod : |uZ C| * |uZ D| ≤ c_u ^ 2 * (1 + q) := by
        calc |uZ C| * |uZ D| ≤ (c_u * Real.sqrt q) * (c_u * Real.sqrt q) :=
              mul_le_mul (huZ_b C) (huZ_b D) (abs_nonneg _)
                (mul_nonneg hc_u_nn (Real.sqrt_nonneg q))
          _ = c_u ^ 2 * (Real.sqrt q) ^ 2 := by ring
          _ = c_u ^ 2 * q := by rw [Real.sq_sqrt hq_nn]
          _ ≤ c_u ^ 2 * (1 + q) := mul_le_mul_of_nonneg_left (by linarith only []) (sq_nonneg c_u)
      calc (|uZ C| * |uZ D|) / ((1 + q) * Real.sqrt (1 + q))
          ≤ (c_u ^ 2 * (1 + q)) / ((1 + q) * Real.sqrt (1 + q)) :=
            div_le_div_of_nonneg_right hprod (mul_pos h1q_pos hsq1q_pos).le
        _ = c_u ^ 2 / Real.sqrt (1 + q) := by field_simp [h1q_pos.ne', hsq1q_pos.ne']
    refine (abs_sub _ _).trans ?_
    calc |mat2Inv (H.γ_ch z) C D / Real.sqrt (1 + q)| +
          |(uZ C * uZ D) / ((1 + q) * Real.sqrt (1 + q))|
        ≤ c_inv / Real.sqrt (1 + q) + c_u ^ 2 / Real.sqrt (1 + q) := add_le_add p1 p2
      _ = c_M / Real.sqrt (1 + q) := by dsimp [c_M]; ring
  -- Expand dirDeriv4 S_A (dnBoostR4 · C) z into err_γ A C + ∑ D, M_mat C D * dirDeriv4 S_A Z_D
  let err_γ : Fin 2 → Fin 2 → ℝ := fun A C =>
    (∑ D : Fin 2,
      dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => mat2Inv (H.γ_ch w) C D) z * Z D) /
        Real.sqrt (1 + q) -
    (uZ C * (∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
      dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => mat2Inv (H.γ_ch w) D₁ D₂) z *
        Z D₁ * Z D₂)) / (2 * (1 + q) * Real.sqrt (1 + q))
  have hdR_decomp : ∀ A C : Fin 2,
      dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostR4 H Φ Φ_inv w C) z =
        err_γ A C + ∑ D : Fin 2, M_mat C D *
          dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostZ4 H Φ Φ_inv w D) z := by
    intro A C
    let SA := dnScreenLift4 H Φ Φ_inv z A
    have hden_d : DifferentiableAt ℝ (fun w => Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv w)) z :=
      ((differentiableAt_const (1 : ℝ)).fun_add hq_d).sqrt h1q_pos.ne'
    have hR_eq : (fun w => dnBoostR4 H Φ Φ_inv w C) =
        fun w => u_fn C w / Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv w) := rfl
    rw [hR_eq, dirDeriv4_div SA (hu_d C) hden_d hsq1q_pos.ne',
      dirDeriv4_sqrt SA ((differentiableAt_const (1 : ℝ)).fun_add hq_d) h1q_pos,
      dirDeriv4_add SA (differentiableAt_const (1 : ℝ)) hq_d, dirDeriv4_const, zero_add]
    change (dirDeriv4 SA (u_fn C) z * Real.sqrt (1 + q) -
        uZ C * (dirDeriv4 SA (dnBoostQ4 H Φ Φ_inv) z / (2 * Real.sqrt (1 + q)))) /
        (Real.sqrt (1 + q)) ^ 2 = _
    rw [Real.sq_sqrt h1q_pos.le]
    have hdu : dirDeriv4 SA (u_fn C) z =
        (∑ D : Fin 2, dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) C D) z * Z D) +
          (∑ D : Fin 2, mat2Inv (H.γ_ch z) C D *
            dirDeriv4 SA (fun w => dnBoostZ4 H Φ Φ_inv w D) z) := by
      dsimp [u_fn]
      rw [dirDeriv4_sum SA Finset.univ fun D _ => (hmat2Inv_d C D).fun_mul (hZ_d D)]
      simp only [Fin.sum_univ_two,
        dirDeriv4_mul SA (hmat2Inv_d C 0) (hZ_d 0),
        dirDeriv4_mul SA (hmat2Inv_d C 1) (hZ_d 1)]
      dsimp [Z]; ring
    have hdq : dirDeriv4 SA (dnBoostQ4 H Φ Φ_inv) z =
        (∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
          dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) D₁ D₂) z * Z D₁ * Z D₂) +
        2 * (∑ D : Fin 2, uZ D * dirDeriv4 SA (fun w => dnBoostZ4 H Φ Φ_inv w D) z) := by
      unfold dnBoostQ4
      rw [dirDeriv4_sum SA Finset.univ fun D₁ _ =>
        DifferentiableAt.fun_sum fun D₂ _ => ((hmat2Inv_d D₁ D₂).fun_mul (hZ_d D₁)).fun_mul (hZ_d D₂)]
      have hinner : ∀ D₁ : Fin 2,
          dirDeriv4 SA (fun w => ∑ D₂ : Fin 2,
            mat2Inv (H.γ_ch w) D₁ D₂ * dnBoostZ4 H Φ Φ_inv w D₁ * dnBoostZ4 H Φ Φ_inv w D₂) z =
          ∑ D₂ : Fin 2,
            ((dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) D₁ D₂) z * Z D₁ +
                mat2Inv (H.γ_ch z) D₁ D₂ * dirDeriv4 SA (fun w => dnBoostZ4 H Φ Φ_inv w D₁) z) *
              Z D₂ +
              mat2Inv (H.γ_ch z) D₁ D₂ * Z D₁ *
                dirDeriv4 SA (fun w => dnBoostZ4 H Φ Φ_inv w D₂) z) := by
        intro D₁
        rw [dirDeriv4_sum SA Finset.univ fun D₂ _ =>
          ((hmat2Inv_d D₁ D₂).fun_mul (hZ_d D₁)).fun_mul (hZ_d D₂)]
        refine Finset.sum_congr rfl fun D₂ _ => ?_
        rw [dirDeriv4_mul SA ((hmat2Inv_d D₁ D₂).fun_mul (hZ_d D₁)) (hZ_d D₂),
          dirDeriv4_mul SA (hmat2Inv_d D₁ D₂) (hZ_d D₁)]
      conv_lhs => arg 2; ext D₁; rw [hinner D₁]
      exact mat2_symm_q_deriv_split hγi_sym
        (fun D₁ D₂ => dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) D₁ D₂) z)
        Z (fun D => dirDeriv4 SA (fun w => dnBoostZ4 H Φ Φ_inv w D) z)
    rw [hdu, hdq]
    dsimp [err_γ, M_mat, SA]
    have hs2 : Real.sqrt (1 + q) * Real.sqrt (1 + q) = 1 + q := Real.mul_self_sqrt h1q_pos.le
    simp only [Fin.sum_univ_two]
    field_simp [h1q_pos.ne', hsq1q_pos.ne']
    try rw [sq (Real.sqrt (1 + q)), hs2]
    ring
  have herr_γ_b : ∀ A C : Fin 2, |err_γ A C| ≤ c_e1 * (1 + Real.sqrt q) := by
    intro A C
    let SA := dnScreenLift4 H Φ Φ_inv z A
    have hSA1 : SA 1 = 0 := by fin_cases A <;> simp [SA, dnScreenLift4, dnNullP4]
    have hSA_b : ∀ α : Fin 4, |SA α| ≤ B_S * (1 + Real.sqrt q) := by
      intro α
      have hP_b : |dnNullP4 H z α| ≤ 1 + C_K := by
        fin_cases α <;> simp [dnNullP4] <;>
          linarith [hb_b, hC_K_nn, abs_nonneg (H.b_shift z 0), abs_nonneg (H.b_shift z 1)]
      have h0 : |(if α = (if A = 0 then 2 else 3) then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have h1 : |Z A * dnNullP4 H z α| ≤ (C_vel * Real.sqrt q) * (1 + C_K) := by
        rw [abs_mul]
        exact mul_le_mul (hZ_b A) hP_b (abs_nonneg _)
          (mul_nonneg hC_vel_pos.le (Real.sqrt_nonneg q))
      dsimp [SA, dnScreenLift4, B_S]
      have htri := (abs_add_le _ _).trans (add_le_add h0 h1)
      have hck_nn : 0 ≤ C_K := hC_K_nn
      have hcv_nn : 0 ≤ (1 + C_K) * C_vel :=
        mul_nonneg (add_nonneg zero_le_one hC_K_nn) hC_vel_pos.le
      have hsq_nn : 0 ≤ (1 + C_K) * Real.sqrt q :=
        mul_nonneg (add_nonneg zero_le_one hC_K_nn) (Real.sqrt_nonneg q)
      linarith only [htri, hck_nn, hcv_nn, hsq_nn]
    have hdinv_SA := (hmat2Inv_X SA hSA1
      (mul_nonneg hB_S_nn (add_nonneg zero_le_one (Real.sqrt_nonneg q))) hSA_b).1
    have p1 : |(∑ D : Fin 2, dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) C D) z * Z D) /
        Real.sqrt (1 + q)| ≤ 2 * c_dinv * B_S * C_vel * (1 + Real.sqrt q) := by
      rw [abs_div, abs_of_pos hsq1q_pos, div_le_iff₀ hsq1q_pos, Fin.sum_univ_two]
      have m : ∀ D : Fin 2, |dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) C D) z * Z D| ≤
          (c_dinv * (B_S * (1 + Real.sqrt q))) * (C_vel * Real.sqrt (1 + q)) := by
        intro D; rw [abs_mul]
        exact mul_le_mul (hdinv_SA C D)
          ((hZ_b D).trans (mul_le_mul_of_nonneg_left hsqq_le hC_vel_pos.le))
          (abs_nonneg _)
          (mul_nonneg hc_dinv_nn (mul_nonneg hB_S_nn (add_nonneg zero_le_one (Real.sqrt_nonneg q))))
      have htri := (abs_add_le _ _).trans (add_le_add (m 0) (m 1))
      linarith only [htri]
    have p2 : |(uZ C * (∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
        dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) D₁ D₂) z * Z D₁ * Z D₂)) /
        (2 * (1 + q) * Real.sqrt (1 + q))| ≤
        2 * c_u * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 + q) * Real.sqrt (1 + q)),
        div_le_iff₀ (by positivity : 0 < 2 * (1 + q) * Real.sqrt (1 + q))]
      have m : ∀ D₁ D₂ : Fin 2,
          |dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) D₁ D₂) z * Z D₁ * Z D₂| ≤
            c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q := by
        intro D₁ D₂; rw [abs_mul, abs_mul]
        have hZZ : |Z D₁| * |Z D₂| ≤ C_vel ^ 2 * q := by
          calc |Z D₁| * |Z D₂| ≤ (C_vel * Real.sqrt q) * (C_vel * Real.sqrt q) :=
                mul_le_mul (hZ_b D₁) (hZ_b D₂) (abs_nonneg _)
                  (mul_nonneg hC_vel_pos.le (Real.sqrt_nonneg q))
            _ = C_vel ^ 2 * (Real.sqrt q) ^ 2 := by ring
            _ = C_vel ^ 2 * q := by rw [Real.sq_sqrt hq_nn]
        rw [mul_assoc]
        calc |dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) D₁ D₂) z| * (|Z D₁| * |Z D₂|)
            ≤ (c_dinv * (B_S * (1 + Real.sqrt q))) * (C_vel ^ 2 * q) :=
              mul_le_mul (hdinv_SA D₁ D₂) hZZ (by positivity)
                (mul_nonneg hc_dinv_nn (mul_nonneg hB_S_nn
                  (add_nonneg zero_le_one (Real.sqrt_nonneg q))))
          _ = c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q := by ring
      have hsum4 : |∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
          dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) D₁ D₂) z * Z D₁ * Z D₂| ≤
          4 * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q := by
        calc |∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
              dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) D₁ D₂) z * Z D₁ * Z D₂|
            ≤ ∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
                (c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D₁ _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D₂ _ => m D₁ D₂))
          _ = 4 * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q := by
              simp only [Fin.sum_univ_two]; ring
      have hq32 : q * Real.sqrt q ≤ (1 + q) * Real.sqrt (1 + q) :=
        mul_le_mul (by linarith only []) hsqq_le (Real.sqrt_nonneg q) h1q_pos.le
      calc |uZ C| * |∑ D₁ : Fin 2, ∑ D₂ : Fin 2,
            dirDeriv4 SA (fun w => mat2Inv (H.γ_ch w) D₁ D₂) z * Z D₁ * Z D₂|
          ≤ (c_u * Real.sqrt q) * (4 * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q) * q) :=
            mul_le_mul (huZ_b C) hsum4 (abs_nonneg _)
              (mul_nonneg hc_u_nn (Real.sqrt_nonneg q))
        _ = (2 * c_u * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q)) *
              (2 * (q * Real.sqrt q)) := by ring
        _ ≤ (2 * c_u * c_dinv * B_S * C_vel ^ 2 * (1 + Real.sqrt q)) *
              (2 * (1 + q) * Real.sqrt (1 + q)) := by
            have h2q : 2 * (q * Real.sqrt q) ≤ 2 * (1 + q) * Real.sqrt (1 + q) := by
              linarith only [hq32]
            exact mul_le_mul_of_nonneg_left h2q
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc_u_nn)
                hc_dinv_nn) hB_S_nn) (sq_nonneg C_vel))
                (add_nonneg zero_le_one (Real.sqrt_nonneg q)))
    dsimp [err_γ]
    have htri := (abs_sub _ _).trans (add_le_add p1 p2)
    dsimp [c_e1]; linarith only [htri]
  -- Split total contraction into principal part + rem1 + rem2
  let princ : ℝ := ∑ A : Fin 2, ∑ C : Fin 2,
    dnEndoQ04 H z A C * (∑ D : Fin 2, M_mat C D * (-dnShearC4 H z A D))
  let rem1 : ℝ := ∑ A : Fin 2, ∑ C : Fin 2, dnEndoQ04 H z A C * err_γ A C
  let rem2 : ℝ := ∑ A : Fin 2, ∑ C : Fin 2,
    dnEndoQ04 H z A C * (∑ D : Fin 2, M_mat C D *
      (dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostZ4 H Φ Φ_inv w D) z +
        dnShearC4 H z A D))
  have htotal_split : (∑ A : Fin 2, ∑ C : Fin 2,
      dnEndoQ04 H z A C *
        dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostR4 H Φ Φ_inv w C) z) =
      princ + rem1 + rem2 := by
    have hrew : (∑ A : Fin 2, ∑ C : Fin 2,
        dnEndoQ04 H z A C *
          dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostR4 H Φ Φ_inv w C) z) =
      ∑ A : Fin 2, ∑ C : Fin 2,
        dnEndoQ04 H z A C *
          (err_γ A C + ∑ D : Fin 2, M_mat C D *
            dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostZ4 H Φ Φ_inv w D) z) :=
      Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by rw [hdR_decomp A C]
    rw [hrew]
    dsimp [princ, rem1, rem2]
    simp only [Fin.sum_univ_two]; ring
  -- Lower bound on princ
  have hprinc_lo : (Real.sqrt (1 + N_z) - 1) / ((1 + q) * Real.sqrt (1 + q)) ≤ princ := by
    let Cu : Fin 2 → ℝ := fun A => ∑ D : Fin 2, dnShearC4 H z A D * uZ D
    have hp_eq : princ =
        ((N_z * (1 + q) - (∑ A : Fin 2, ∑ B : Fin 2, mat2Inv (H.γ_ch z) A B * Cu A * Cu B)) /
          ((1 + q) * Real.sqrt (1 + q))) / Real.sqrt (1 + N_z) := by
      have htr := mat2_symm_trace_eq_mat2NormSq (C := dnShearC4 H z) hγi_sym hC_sym
      have hcu := mat2_symm_Cu_quad_eq (γ := H.γ_ch z) uZ hC_sym
      dsimp [princ, dnEndoQ04, M_mat, N_z, Cu] at htr hcu ⊢
      rw [← htr, ← hcu]
      simp only [Fin.sum_univ_two]
      field_simp [h1q_pos.ne', hsq1q_pos.ne', hsq1N_pos.ne']
      ring
    rw [hp_eq]
    have hcs : (∑ A : Fin 2, ∑ B : Fin 2, mat2Inv (H.γ_ch z) A B * Cu A * Cu B) ≤ q * N_z :=
      hparseval (dnShearC4 H z) Z hC_sym
    have hnum_ge : N_z ≤
        N_z * (1 + q) - (∑ A : Fin 2, ∑ B : Fin 2, mat2Inv (H.γ_ch z) A B * Cu A * Cu B) := by
      linarith only [hcs]
    have hN_ge_sq : Real.sqrt (1 + N_z) - 1 ≤ N_z / Real.sqrt (1 + N_z) := by
      rw [le_div_iff₀ hsq1N_pos, sub_mul, Real.mul_self_sqrt h1N_pos.le, one_mul]
      have hge1 : 1 ≤ Real.sqrt (1 + N_z) :=
        Real.one_le_sqrt.mpr (by linarith only [hN_nn])
      linarith only [hge1]
    calc (Real.sqrt (1 + N_z) - 1) / ((1 + q) * Real.sqrt (1 + q))
        ≤ (N_z / Real.sqrt (1 + N_z)) / ((1 + q) * Real.sqrt (1 + q)) :=
          div_le_div_of_nonneg_right hN_ge_sq (mul_pos h1q_pos hsq1q_pos).le
      _ = (N_z / ((1 + q) * Real.sqrt (1 + q))) / Real.sqrt (1 + N_z) := by ring
      _ ≤ ((N_z * (1 + q) - (∑ A : Fin 2, ∑ B : Fin 2, mat2Inv (H.γ_ch z) A B * Cu A * Cu B)) /
            ((1 + q) * Real.sqrt (1 + q))) / Real.sqrt (1 + N_z) :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hnum_ge (mul_pos h1q_pos hsq1q_pos).le)
            hsq1N_pos.le
  -- Upper bounds on |rem1| and |rem2|
  have hdg_nn := chartMetricDerivSumPub4_nonneg g_chart y
  have hrem1_b : |rem1| ≤ 4 * C_Q0 * c_e1 * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) := by
    have hm : ∀ A C : Fin 2, |dnEndoQ04 H z A C * err_γ A C| ≤ C_Q0 * (c_e1 * (1 + Real.sqrt q)) := by
      intro A C; rw [abs_mul]
      exact mul_le_mul (hQ0 A C).2 (herr_γ_b A C) (abs_nonneg _) hC_Q0_pos.le
    have hsum : |rem1| ≤ 4 * C_Q0 * c_e1 * (1 + Real.sqrt q) := by
      dsimp [rem1]
      calc |∑ A : Fin 2, ∑ C : Fin 2, dnEndoQ04 H z A C * err_γ A C|
          ≤ ∑ A : Fin 2, ∑ C : Fin 2, (C_Q0 * (c_e1 * (1 + Real.sqrt q))) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => hm A C))
        _ = 4 * C_Q0 * c_e1 * (1 + Real.sqrt q) := by simp only [Fin.sum_univ_two]; ring
    exact hsum.trans (mul_le_mul_of_nonneg_left (by linarith only [hdg_nn])
      (mul_nonneg (mul_nonneg zero_le_four hC_Q0_pos.le) hc_e1_nn))
  have hrem2_b : |rem2| ≤
      8 * C_Q0 * c_M * C_vel * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) := by
    have hrat_le : (1 + q + chartMetricDerivSumPub4 g_chart y) / Real.sqrt (1 + q) ≤
        1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y := by
      have hge1 : 1 ≤ Real.sqrt (1 + q) :=
        Real.one_le_sqrt.mpr (by linarith only [hq_nn])
      have hdg_div : chartMetricDerivSumPub4 g_chart y / Real.sqrt (1 + q) ≤
          chartMetricDerivSumPub4 g_chart y :=
        div_le_self hdg_nn hge1
      have h1q_div : (1 + q) / Real.sqrt (1 + q) = Real.sqrt (1 + q) := by
        rw [div_eq_iff hsq1q_pos.ne', Real.mul_self_sqrt h1q_pos.le]
      rw [add_div, h1q_div]
      linarith only [hsq1q_le, hdg_div]
    have hm : ∀ A C D : Fin 2,
        |M_mat C D * (dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A)
          (fun w => dnBoostZ4 H Φ Φ_inv w D) z + dnShearC4 H z A D)| ≤
        c_M * C_vel * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) := by
      intro A C D; rw [abs_mul]
      calc |M_mat C D| * |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A)
              (fun w => dnBoostZ4 H Φ Φ_inv w D) z + dnShearC4 H z A D|
          ≤ (c_M / Real.sqrt (1 + q)) * (C_vel * (1 + q + chartMetricDerivSumPub4 g_chart y)) :=
            mul_le_mul (hM_b C D) (hdZ_SA A D) (abs_nonneg _)
              (div_nonneg hc_M_nn hsq1q_pos.le)
        _ = c_M * C_vel * ((1 + q + chartMetricDerivSumPub4 g_chart y) / Real.sqrt (1 + q)) := by
            ring
        _ ≤ c_M * C_vel * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) :=
            mul_le_mul_of_nonneg_left hrat_le (mul_nonneg hc_M_nn hC_vel_pos.le)
    have hm2 : ∀ A C : Fin 2,
        |dnEndoQ04 H z A C * (∑ D : Fin 2, M_mat C D *
          (dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostZ4 H Φ Φ_inv w D) z +
            dnShearC4 H z A D))| ≤
        2 * C_Q0 * c_M * C_vel * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) := by
      intro A C; rw [abs_mul]
      have hd_sum : |∑ D : Fin 2, M_mat C D *
          (dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostZ4 H Φ Φ_inv w D) z +
            dnShearC4 H z A D)| ≤
          2 * (c_M * C_vel * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y)) := by
        rw [Fin.sum_univ_two]
        have htri := (abs_add_le _ _).trans (add_le_add (hm A C 0) (hm A C 1))
        linarith only [htri]
      calc |dnEndoQ04 H z A C| * |∑ D : Fin 2, M_mat C D *
              (dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostZ4 H Φ Φ_inv w D) z +
                dnShearC4 H z A D)|
          ≤ C_Q0 * (2 * (c_M * C_vel * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y))) :=
            mul_le_mul (hQ0 A C).2 hd_sum (abs_nonneg _) hC_Q0_pos.le
        _ = 2 * C_Q0 * c_M * C_vel * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) := by
            ring
    dsimp [rem2]
    calc |∑ A : Fin 2, ∑ C : Fin 2, dnEndoQ04 H z A C * (∑ D : Fin 2, M_mat C D *
            (dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostZ4 H Φ Φ_inv w D) z +
              dnShearC4 H z A D))|
        ≤ ∑ A : Fin 2, ∑ C : Fin 2,
            (2 * C_Q0 * c_M * C_vel * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => hm2 A C))
      _ = 8 * C_Q0 * c_M * C_vel * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) := by
          simp only [Fin.sum_univ_two]; ring
  rw [htotal_split]
  have hr1 := (neg_le_abs rem1)
  have hr2 := (neg_le_abs rem2)
  have h1_extra : 0 ≤ 1 * (1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y) := by
    linarith [Real.sqrt_nonneg q, hdg_nn]
  dsimp [C_R]
  linarith only [hprinc_lo, hr1, hr2, hrem1_b, hrem2_b, h1_extra]


/-- Weighted smooth double-null density `W(w) = χ_y(Φ_inv w) * χ_{b_T}(b_T(w)) * ρ_DN(w)`. -/
def dnWeightW4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4)
    (χ_y : Vec4 → ℝ) (bT_lo bT_hi : ℝ) (w : Vec4) : ℝ :=
  χ_y (Φ_inv w) * boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv w) * dnDensity4 H w

private lemma sum4_2_div_rearrange
    (dW : Fin 4 → ℝ) (Wz : ℝ) (ξ : Fin 2 → ℝ)
    (dξ S dS : Fin 2 → Fin 4 → ℝ) :
    (∑ α : Fin 4,
      (dW α * (∑ A : Fin 2, ξ A * S A α) +
        Wz * (∑ A : Fin 2, (dξ A α * S A α + ξ A * dS A α)))) =
    ∑ A : Fin 2,
      (ξ A * (∑ α : Fin 4, S A α * dW α) +
        Wz * (∑ α : Fin 4, S A α * dξ A α) +
        Wz * ξ A * (∑ α : Fin 4, dS A α)) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two]
  ring

/-- **Global Pointwise Divergence Lower Bound for `W · U` (`dnCurrentU4_div_lower_bound4`):**
Combines `dnScreenLift_koszul_bounds4`, `dnEndoQ04_bounds_and_dirDeriv4`, and
`dnBoostR4_principal_coercivity4` into the global pointwise coordinate divergence lower bound for
`dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi * dnCurrentU4 H Φ Φ_inv · α` (`α ∈ {0, 2, 3}`) across the
entire `(u, θ)` box, vanishing identically outside `(bT_lo / 2, 2 * bT_hi)`. -/
lemma dnCurrentU4_div_lower_bound4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    {g_chart : Sym2Field4}
    (hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hpull_metric : ∀ q ∈ U_sub, ∀ a b : Fin 4,
      g_chart q a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) q *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ q)) (H.γ_ch (Φ q)) (H.b_shift (Φ q)) α β *
          pderiv4 b (fun w => Φ w β) q)
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ Ω_lo Ω_hi γ_lo γ_hi C_K bT_lo bT_hi : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ)
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hbT_lo_pos : 0 < bT_lo) (hbT_lh : bT_lo ≤ bT_hi)
    (hstrip_full : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi ∧
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) ∧
        (|pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K) ∧
        (screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) ∧
        ((∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) z| +
            |pderiv4 2 (fun w => H.b_shift w a) z| +
            |pderiv4 3 (fun w => H.b_shift w a) z|)) ≤ C_K) ∧
        (|pderiv4 1 H.Ω_ch z| +
          screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z) +
          screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
            C_K * H.M_V (z 1)) ∧
        (screenMatAbsSum2
          (pderivScreenMat4 0 (pderivScreenMat4 1 H.γ_ch) z +
            H.b_shift z 0 • pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z +
            H.b_shift z 1 • pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
          C_K * (1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z)))) :
    ∃ C_div : ℝ, 0 < C_div ∧
      ∀ (χ_y : Vec4 → ℝ) (y : Vec4),
        y ∈ U_sub →
        DifferentiableAt ℝ χ_y y →
        0 ≤ χ_y y → χ_y y ≤ 1 →
        let z := Φ y
        z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) →
        (z 2, z 3) ∈ Metric.closedBall θ_0 (3 * δ_θ) →
          0 ≤ dnBoostQ4 H Φ Φ_inv z ∧
          0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z) ∧
          1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
            C_div * Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) ∧
          0 ≤ dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi z ∧
          dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi z ≤ 4 * Ω_hi ^ 2 * γ_hi ∧
          (χ_y y = 1 → dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc bT_lo bT_hi →
            2 * Ω_lo ^ 2 * γ_lo ≤ dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi z) ∧
          (∀ A : Fin 2, |dnCoeffXi4 H Φ Φ_inv z A| ≤ C_div) ∧
          (dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) →
            dnBoostQ4 H Φ Φ_inv z ≤ C_div * pderiv4 0 (fun w => Φ w 0) y) ∧
          (∀ α : Fin 4,
            DifferentiableAt ℝ (fun w =>
              dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi w * dnCurrentU4 H Φ Φ_inv w α) z) ∧
          (dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi z *
              (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
              ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) -
            C_div *
              (if dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) then
                (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
                  (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
                H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))
              else 0) ≤
          pderiv4 0 (fun w =>
              dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi w * dnCurrentU4 H Φ Φ_inv w 0) z +
            pderiv4 2 (fun w =>
              dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi w * dnCurrentU4 H Φ Φ_inv w 2) z +
            pderiv4 3 (fun w =>
              dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi w * dnCurrentU4 H Φ Φ_inv w 3) z) := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have hbT_hi_pos : 0 < bT_hi := lt_of_lt_of_le hbT_lo_pos hbT_lh
  have hstrip_7 : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi ∧
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) ∧
        (|pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K) ∧
        (screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) ∧
        ((∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) z| +
            |pderiv4 2 (fun w => H.b_shift w a) z| +
            |pderiv4 3 (fun w => H.b_shift w a) z|)) ≤ C_K) := by
    intro z h0 h1 h23
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, _⟩ := hstrip_full z h0 h1 h23
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨C_vel, hC_vel_pos, hvel⟩ :=
    dnScreenLift_koszul_bounds4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth
      hM_near hpull_metric hpos_time hδ_u_pos hδ_θ_pos hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
      hbT_lo_pos hbT_lh hstrip_7
  obtain ⟨C_Q0, hC_Q0_pos, hQ0_strip⟩ :=
    dnEndoQ04_bounds_and_dirDeriv4 H hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
  obtain ⟨C_R, hC_R_pos, hR_coerc⟩ :=
    dnBoostR4_principal_coercivity4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth
      (g_chart := g_chart) hpos_time hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn hC_Q0_pos hC_vel_pos
  obtain ⟨C_cut, hC_cut_nn, hcut_b⟩ := exists_bound_deriv_boostWindowCutoff4 bT_lo bT_hi
  let ρ_hi : ℝ := 4 * Ω_hi ^ 2 * γ_hi
  let c_dρ : ℝ := 24 * Ω_hi * γ_hi * C_K + 48 * Ω_hi ^ 2 * γ_hi * C_K / γ_lo
  let B_S : ℝ := (1 + C_K) * (1 + C_vel)
  let B_ξ : ℝ := 2 * C_Q0 * C_vel
  let C_W : ℝ := 2 * B_ξ * (ρ_hi * C_vel + ρ_hi * C_cut * C_vel + c_dρ * B_S)
  let C_divS : ℝ := 2 * ρ_hi * B_ξ * (C_vel + C_vel * C_K)
  let C_dQ : ℝ := 4 * ρ_hi * C_Q0 * C_vel * (1 + C_vel)
  let C_div : ℝ := 1 + C_Q0 + C_vel + B_ξ + C_W + C_divS + C_dQ + ρ_hi * C_R
  have hρ_hi_nn : 0 ≤ ρ_hi := by dsimp [ρ_hi]; positivity
  have hc_dρ_nn : 0 ≤ c_dρ := by dsimp [c_dρ]; positivity
  have hB_S_nn : 0 ≤ B_S :=
    mul_nonneg (add_nonneg zero_le_one hC_K_nn) (add_nonneg zero_le_one hC_vel_pos.le)
  have hB_ξ_nn : 0 ≤ B_ξ :=
    mul_nonneg (mul_nonneg zero_le_two hC_Q0_pos.le) hC_vel_pos.le
  have hC_W_nn : 0 ≤ C_W :=
    mul_nonneg (mul_nonneg zero_le_two hB_ξ_nn)
      (add_nonneg (add_nonneg (mul_nonneg hρ_hi_nn hC_vel_pos.le)
        (mul_nonneg (mul_nonneg hρ_hi_nn hC_cut_nn) hC_vel_pos.le))
        (mul_nonneg hc_dρ_nn hB_S_nn))
  have hC_divS_nn : 0 ≤ C_divS :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hρ_hi_nn) hB_ξ_nn)
      (add_nonneg hC_vel_pos.le (mul_nonneg hC_vel_pos.le hC_K_nn))
  have hC_dQ_nn : 0 ≤ C_dQ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four hρ_hi_nn) hC_Q0_pos.le)
      hC_vel_pos.le) (add_nonneg zero_le_one hC_vel_pos.le)
  have hC_div_pos : 0 < C_div := by
    dsimp [C_div]
    have hρR_nn : 0 ≤ ρ_hi * C_R := mul_nonneg hρ_hi_nn hC_R_pos.le
    linarith only [hC_Q0_pos, hC_vel_pos, hB_ξ_nn, hC_W_nn, hC_divS_nn, hC_dQ_nn, hρR_nn]
  refine ⟨C_div, hC_div_pos, ?_⟩
  intro χ_y y hyU hχ_d hχ_nn hχ_le1 z hz0 hz23
  have hz_im : z ∈ Φ '' U_sub := ⟨y, hyU, rfl⟩
  have hz_t : z ∈ H.c_ch.target := hΦ_targ hz_im
  have hz1 : z 1 ∈ Set.Ioo (-H.V_0) 0 := by
    have ht := hz_t; rw [H.htarget_eq] at ht; exact ht.2.1
  have hz0_4 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
    ⟨by linarith only [hz0.1, hδ_u_pos], by linarith only [hz0.2, hδ_u_pos]⟩
  have hz23_4 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) :=
    Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) hz23
  obtain ⟨hΩ_lo, hΩ_hi, hγ_b, hb_b, hdΩ_ang, hdγ_ang, hdb_ang, hd1_all, hdP_d1γ⟩ :=
    hstrip_full z hz0_4 hz1 hz23_4
  obtain ⟨hρ_lo, hρ_hi, hρ_d, hmat2Inv_d, hmat2Inv_X⟩ :=
    mat2Inv_and_density_dirDeriv4_bounds H hz_t hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
      hΩ_lo hΩ_hi hγ_b hdΩ_ang hdγ_ang
  obtain ⟨hC_sym, hN_nn, hsh_le, hQ0, hQ0_ang, hQ0_P⟩ :=
    hQ0_strip z hz_t hΩ_lo hΩ_hi hγ_b hb_b hdΩ_ang hdγ_ang hd1_all hdP_d1γ
  obtain ⟨hq_nn, hZ_b, hR_b, hχ_comp_b, hvel_win⟩ := hvel y hyU hz0 hz23
  have hΩ_pos : 0 < H.Ω_ch z := lt_of_lt_of_le hΩ_lo_pos hΩ_lo
  obtain ⟨_, hbT_d, hZ_d, _, hR_d, hS_d, hXi_d, hU_d⟩ :=
    differentiableAt_dnCurrent_fields4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth
      hpos_time hyU hΩ_pos hmat2Inv_d (fun A C => (hQ0 A C).1) hq_nn
  let W : Vec4 → ℝ := dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi
  have hΦ_inv_d : DifferentiableAt ℝ Φ_inv z :=
    ((hΦ_inv_smooth.of_le hle1).contDiffAt (hΦ_open.mem_nhds hz_im)).differentiableAt one_ne_zero
  have hχ_inv_d : DifferentiableAt ℝ (fun w => χ_y (Φ_inv w)) z := by
    have hχ_at : DifferentiableAt ℝ χ_y (Φ_inv z) := by dsimp [z]; rwa [hΦ_left y hyU]
    exact DifferentiableAt.comp (g := χ_y) (f := Φ_inv) z hχ_at hΦ_inv_d
  have hcut_diff : Differentiable ℝ (boostWindowCutoff4 bT_lo bT_hi) :=
    (contDiff_boostWindowCutoff4 bT_lo bT_hi).differentiable (by simp)
  have hcut_comp_d : DifferentiableAt ℝ
      (fun w => boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv w)) z :=
    DifferentiableAt.comp (g := boostWindowCutoff4 bT_lo bT_hi) (f := dnLapseBT4 H Φ Φ_inv) z
      (hcut_diff (dnLapseBT4 H Φ Φ_inv z)) hbT_d
  have hW_d : DifferentiableAt ℝ W z :=
    (hχ_inv_d.fun_mul hcut_comp_d).fun_mul hρ_d
  have hWU_d : ∀ α : Fin 4,
      DifferentiableAt ℝ (fun w => W w * dnCurrentU4 H Φ Φ_inv w α) z := fun α =>
    hW_d.fun_mul (hU_d α)
  have hχ_z : χ_y (Φ_inv z) = χ_y y := by dsimp [z]; rw [hΦ_left y hyU]
  have hcut_Icc := boostWindowCutoff4_mem_Icc bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z)
  have hW_nn : 0 ≤ W z := by
    dsimp [W, dnWeightW4]; rw [hχ_z]
    exact mul_nonneg (mul_nonneg hχ_nn hcut_Icc.1) (le_trans (by positivity) hρ_lo)
  have hW_hi : W z ≤ ρ_hi := by
    dsimp [W, dnWeightW4, ρ_hi]; rw [hχ_z]
    have h1 : χ_y y * boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z) ≤ 1 := by
      calc χ_y y * boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z)
          ≤ 1 * 1 := mul_le_mul hχ_le1 hcut_Icc.2 hcut_Icc.1 zero_le_one
        _ = 1 := one_mul 1
    calc χ_y y * boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z) * dnDensity4 H z
        ≤ 1 * (4 * Ω_hi ^ 2 * γ_hi) :=
          mul_le_mul h1 hρ_hi (le_trans (by positivity) hρ_lo) zero_le_one
      _ = 4 * Ω_hi ^ 2 * γ_hi := one_mul _
  have hW_lo : χ_y y = 1 → dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc bT_lo bT_hi →
      2 * Ω_lo ^ 2 * γ_lo ≤ W z := by
    intro hχ1 hbT_in
    dsimp [W, dnWeightW4]; rw [hχ_z, hχ1,
      boostWindowCutoff4_eq_one hbT_lo_pos hbT_lh hbT_in, one_mul, one_mul]
    exact hρ_lo
  have hXi_b : ∀ A : Fin 2, |dnCoeffXi4 H Φ Φ_inv z A| ≤ B_ξ := by
    intro A
    unfold dnCoeffXi4; rw [Fin.sum_univ_two]
    have m0 : |dnEndoQ04 H z A 0 * dnBoostR4 H Φ Φ_inv z 0| ≤ C_Q0 * C_vel := by
      rw [abs_mul]; exact mul_le_mul (hQ0 A 0).2 (hR_b 0) (abs_nonneg _) hC_Q0_pos.le
    have m1 : |dnEndoQ04 H z A 1 * dnBoostR4 H Φ Φ_inv z 1| ≤ C_Q0 * C_vel := by
      rw [abs_mul]; exact mul_le_mul (hQ0 A 1).2 (hR_b 1) (abs_nonneg _) hC_Q0_pos.le
    have htri := (abs_add_le _ _).trans (add_le_add m0 m1)
    dsimp [B_ξ]; linarith only [htri]
  have hXi_div : ∀ A : Fin 2, |dnCoeffXi4 H Φ Φ_inv z A| ≤ C_div := fun A =>
    (hXi_b A).trans (by
      dsimp [C_div]
      have hρR_nn : 0 ≤ ρ_hi * C_R := mul_nonneg hρ_hi_nn hC_R_pos.le
      linarith only [hC_Q0_pos, hC_vel_pos, hC_W_nn, hC_divS_nn, hC_dQ_nn, hρR_nn])
  have hsh_div : 1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
      C_div * Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) :=
    hsh_le.trans (mul_le_mul_of_nonneg_right
      (by
        dsimp [C_div]
        have hρR_nn : 0 ≤ ρ_hi * C_R := mul_nonneg hρ_hi_nn hC_R_pos.le
        linarith only [hC_vel_pos, hB_ξ_nn, hC_W_nn, hC_divS_nn, hC_dQ_nn, hρR_nn])
      (Real.sqrt_nonneg _))
  have hq_div : dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) →
      dnBoostQ4 H Φ Φ_inv z ≤ C_div * pderiv4 0 (fun w => Φ w 0) y := by
    intro hwin
    exact (hvel_win hwin).1.trans (mul_le_mul_of_nonneg_right
      (by
        dsimp [C_div]
        have hρR_nn : 0 ≤ ρ_hi * C_R := mul_nonneg hρ_hi_nn hC_R_pos.le
        linarith only [hC_Q0_pos, hB_ξ_nn, hC_W_nn, hC_divS_nn, hC_dQ_nn, hρR_nn])
      (hpos_time y hyU).1.le)
  refine ⟨hq_nn, hN_nn, hsh_div, hW_nn, hW_hi, hW_lo, hXi_div, hq_div, hWU_d, ?_⟩
  -- Divergence lower bound
  have hMV_nn : 0 ≤ H.M_V (z 1) := by linarith [H.hM_V_ge_one (z 1) hz1]
  have hdg_nn := chartMetricDerivSumPub4_nonneg g_chart y
  have hsumχ_nn : 0 ≤ ∑ μ : Fin 4, |pderiv4 μ χ_y y| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have herr_nn : 0 ≤ (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
      (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
      H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) :=
    add_nonneg (mul_nonneg (add_nonneg zero_le_one hsumχ_nn)
      (add_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hdg_nn))
      (div_nonneg hMV_nn (Real.sqrt_nonneg _))
  by_cases hopen : bT_lo / 2 < dnLapseBT4 H Φ Φ_inv z ∧ dnLapseBT4 H Φ Φ_inv z < 2 * bT_hi
  · -- Inside open boost window (bT_lo / 2, 2 * bT_hi)
    have hwin : dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) :=
      ⟨le_of_lt hopen.1, le_of_lt hopen.2⟩
    simp only [hwin, ↓reduceIte]
    obtain ⟨_, hdbt_SA, hdZ_P, hdZ_SA⟩ := hvel_win hwin
    have hcoerc := hR_coerc y hyU hΩ_lo hΩ_hi hγ_b hb_b hdΩ_ang hdγ_ang hC_sym hN_nn
      hQ0 hq_nn hZ_b hdZ_SA
    -- Rewrite 3-term tangential divergence as full 4-term divergence
    have hp1_zero : pderiv4 1 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 1) z = 0 := by
      have hfn0 : (fun w => W w * dnCurrentU4 H Φ Φ_inv w 1) = fun _ => (0 : ℝ) := by
        ext w; rw [dnCurrentU4_one_eq_zero, mul_zero]
      rw [hfn0, pderiv4_const]
    have hdiv_eq4 : pderiv4 0 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 0) z +
        pderiv4 2 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 2) z +
        pderiv4 3 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 3) z =
        ∑ α : Fin 4, pderiv4 α (fun w => W w * dnCurrentU4 H Φ Φ_inv w α) z := by
      rw [Fin.sum_univ_four, hp1_zero]; ring
    rw [hdiv_eq4]
    have hdiv_expand : (∑ α : Fin 4, pderiv4 α (fun w => W w * dnCurrentU4 H Φ Φ_inv w α) z) =
        ∑ A : Fin 2,
          (dnCoeffXi4 H Φ Φ_inv z A * dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) W z +
            W z * dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnCoeffXi4 H Φ Φ_inv w A) z +
            W z * dnCoeffXi4 H Φ Φ_inv z A *
              (∑ α : Fin 4, pderiv4 α (fun w => dnScreenLift4 H Φ Φ_inv w A α) z)) := by
      have hα_exp : ∀ α : Fin 4,
          pderiv4 α (fun w => W w * dnCurrentU4 H Φ Φ_inv w α) z =
            pderiv4 α W z * (∑ A : Fin 2, dnCoeffXi4 H Φ Φ_inv z A * dnScreenLift4 H Φ Φ_inv z A α) +
              W z * (∑ A : Fin 2,
                (pderiv4 α (fun w => dnCoeffXi4 H Φ Φ_inv w A) z * dnScreenLift4 H Φ Φ_inv z A α +
                  dnCoeffXi4 H Φ Φ_inv z A *
                    pderiv4 α (fun w => dnScreenLift4 H Φ Φ_inv w A α) z)) := by
        intro α
        rw [pderiv4_mul hW_d (hU_d α) α]
        unfold dnCurrentU4
        rw [pderiv4_sum Finset.univ (fun A _ => (hXi_d A).fun_mul (hS_d A α)) α]
        congr 2
        exact Finset.sum_congr rfl fun A _ => pderiv4_mul (hXi_d A) (hS_d A α) α
      conv_lhs => arg 2; ext α; rw [hα_exp α]
      exact sum4_2_div_rearrange (fun α => pderiv4 α W z) (W z)
        (dnCoeffXi4 H Φ Φ_inv z)
        (fun A α => pderiv4 α (fun w => dnCoeffXi4 H Φ Φ_inv w A) z)
        (dnScreenLift4 H Φ Φ_inv z)
        (fun A α => pderiv4 α (fun w => dnScreenLift4 H Φ Φ_inv w A α) z)
    rw [hdiv_expand]
    let q : ℝ := dnBoostQ4 H Φ Φ_inv z
    let N_z : ℝ := mat2NormSq (H.γ_ch z) (dnShearC4 H z)
    let E_base : ℝ := 1 + Real.sqrt q + chartMetricDerivSumPub4 g_chart y
    have hE_ge1 : 1 ≤ E_base := by
      dsimp [E_base]; linarith [Real.sqrt_nonneg q, hdg_nn]
    have h1q_le_E : 1 + Real.sqrt q ≤ E_base := by
      dsimp [E_base]; linarith only [hdg_nn]
    -- Piece A: |∑ A, ξ A * dirDeriv4 S_A W z| ≤ C_W * (1 + ∑ μ, |∂_μ χ_y y|) * E_base
    have hpiece_W : |∑ A : Fin 2,
        dnCoeffXi4 H Φ Φ_inv z A * dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) W z| ≤
        C_W * ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base) := by
      have hA : ∀ A : Fin 2,
          |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) W z| ≤
            (ρ_hi * C_vel + ρ_hi * C_cut * C_vel + c_dρ * B_S) *
              ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base) := by
        intro A
        let SA := dnScreenLift4 H Φ Φ_inv z A
        have hSA1 : SA 1 = 0 := by fin_cases A <;> simp [SA, dnScreenLift4, dnNullP4]
        have hSA_b : ∀ α : Fin 4, |SA α| ≤ B_S * (1 + Real.sqrt q) := by
          intro α
          have hP_b : |dnNullP4 H z α| ≤ 1 + C_K := by
            fin_cases α <;> simp [dnNullP4] <;>
              linarith [hb_b, hC_K_nn, abs_nonneg (H.b_shift z 0), abs_nonneg (H.b_shift z 1)]
          have h0 : |(if α = (if A = 0 then 2 else 3) then (1 : ℝ) else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          have h1 : |dnBoostZ4 H Φ Φ_inv z A * dnNullP4 H z α| ≤
              (C_vel * Real.sqrt q) * (1 + C_K) := by
            rw [abs_mul]; exact mul_le_mul (hZ_b A) hP_b (abs_nonneg _)
              (mul_nonneg hC_vel_pos.le (Real.sqrt_nonneg q))
          dsimp [SA, dnScreenLift4, B_S]
          have htri := (abs_add_le _ _).trans (add_le_add h0 h1)
          have hcv_nn : 0 ≤ (1 + C_K) * C_vel :=
            mul_nonneg (add_nonneg zero_le_one hC_K_nn) hC_vel_pos.le
          have hsq_nn : 0 ≤ (1 + C_K) * Real.sqrt q :=
            mul_nonneg (add_nonneg zero_le_one hC_K_nn) (Real.sqrt_nonneg q)
          linarith only [htri, hC_K_nn, hcv_nn, hsq_nn]
        have hdρ_SA := (hmat2Inv_X SA hSA1
          (mul_nonneg hB_S_nn (add_nonneg zero_le_one (Real.sqrt_nonneg q))) hSA_b).2
        have hdW_eq : dirDeriv4 SA W z =
            (dirDeriv4 SA (χ_y ∘ Φ_inv) z *
                boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z) +
              χ_y y * (deriv (boostWindowCutoff4 bT_lo bT_hi) (dnLapseBT4 H Φ Φ_inv z) *
                dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z)) * dnDensity4 H z +
            (χ_y y * boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z)) *
              dirDeriv4 SA (dnDensity4 H) z := by
          have hW_fn : W = fun w =>
              ((fun r => χ_y (Φ_inv r)) w *
                (fun r => boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv r)) w) *
              dnDensity4 H w := rfl
          rw [hW_fn, dirDeriv4_mul SA (hχ_inv_d.fun_mul hcut_comp_d) hρ_d,
            dirDeriv4_mul SA hχ_inv_d hcut_comp_d,
            dirDeriv4_comp_real SA (hcut_diff (dnLapseBT4 H Φ Φ_inv z)) hbT_d, hχ_z]
          rfl
        rw [hdW_eq]
        have h1_cut : χ_y y * boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z) ≤ 1 := by
          calc χ_y y * boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z)
              ≤ 1 * 1 := mul_le_mul hχ_le1 hcut_Icc.2 hcut_Icc.1 zero_le_one
            _ = 1 := one_mul 1
        have t1 : |dirDeriv4 SA (χ_y ∘ Φ_inv) z *
            boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z) * dnDensity4 H z| ≤
            (ρ_hi * C_vel) * ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hcut_Icc.1,
            abs_of_nonneg (le_trans (by positivity) hρ_lo)]
          have hb1 : |dirDeriv4 SA (χ_y ∘ Φ_inv) z| *
              boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z) ≤
              C_vel * (∑ μ : Fin 4, |pderiv4 μ χ_y y|) := by
            calc |dirDeriv4 SA (χ_y ∘ Φ_inv) z| *
                  boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z)
                ≤ (C_vel * (∑ μ : Fin 4, |pderiv4 μ χ_y y|)) * 1 :=
                  mul_le_mul (hχ_comp_b χ_y hχ_d A) hcut_Icc.2 hcut_Icc.1
                    (mul_nonneg hC_vel_pos.le hsumχ_nn)
              _ = C_vel * (∑ μ : Fin 4, |pderiv4 μ χ_y y|) := mul_one _
          have hb2 : (∑ μ : Fin 4, |pderiv4 μ χ_y y|) ≤
              (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base := by
            calc (∑ μ : Fin 4, |pderiv4 μ χ_y y|)
                ≤ (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * 1 := by linarith only []
              _ ≤ (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base :=
                  mul_le_mul_of_nonneg_left hE_ge1 (add_nonneg zero_le_one hsumχ_nn)
          calc |dirDeriv4 SA (χ_y ∘ Φ_inv) z| *
                boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z) * dnDensity4 H z
              ≤ (C_vel * (∑ μ : Fin 4, |pderiv4 μ χ_y y|)) * ρ_hi :=
                mul_le_mul hb1 hρ_hi (le_trans (by positivity) hρ_lo)
                  (mul_nonneg hC_vel_pos.le hsumχ_nn)
            _ = (ρ_hi * C_vel) * (∑ μ : Fin 4, |pderiv4 μ χ_y y|) := by ring
            _ ≤ (ρ_hi * C_vel) * ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base) :=
                mul_le_mul_of_nonneg_left hb2 (mul_nonneg hρ_hi_nn hC_vel_pos.le)
        have t2 : |χ_y y * (deriv (boostWindowCutoff4 bT_lo bT_hi) (dnLapseBT4 H Φ Φ_inv z) *
            dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z) * dnDensity4 H z| ≤
            (ρ_hi * C_cut * C_vel) * ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hχ_nn,
            abs_of_nonneg (le_trans (by positivity) hρ_lo)]
          have hb1 : χ_y y * (|deriv (boostWindowCutoff4 bT_lo bT_hi) (dnLapseBT4 H Φ Φ_inv z)| *
              |dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z|) * dnDensity4 H z ≤
              1 * (C_cut * (C_vel * E_base)) * ρ_hi :=
            mul_le_mul
              (mul_le_mul hχ_le1
                (mul_le_mul (hcut_b _) (hdbt_SA A) (abs_nonneg _) hC_cut_nn)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one)
              hρ_hi (le_trans (by positivity) hρ_lo)
              (mul_nonneg zero_le_one (mul_nonneg hC_cut_nn
                (mul_nonneg hC_vel_pos.le (le_trans zero_le_one hE_ge1))))
          have hb2 : E_base ≤ (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base := by
            calc E_base = 1 * E_base := (one_mul _).symm
              _ ≤ (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base :=
                  mul_le_mul_of_nonneg_right (by linarith only [hsumχ_nn])
                    (le_trans zero_le_one hE_ge1)
          calc χ_y y * (|deriv (boostWindowCutoff4 bT_lo bT_hi) (dnLapseBT4 H Φ Φ_inv z)| *
                |dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z|) * dnDensity4 H z
              ≤ (ρ_hi * C_cut * C_vel) * E_base := hb1.trans_eq (by ring)
            _ ≤ (ρ_hi * C_cut * C_vel) * ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base) :=
                mul_le_mul_of_nonneg_left hb2
                  (mul_nonneg (mul_nonneg hρ_hi_nn hC_cut_nn) hC_vel_pos.le)
        have t3 : |(χ_y y * boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z)) *
            dirDeriv4 SA (dnDensity4 H) z| ≤
            (c_dρ * B_S) * ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hχ_nn hcut_Icc.1)]
          have hb2 : 1 + Real.sqrt q ≤ (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base := by
            calc 1 + Real.sqrt q ≤ 1 * E_base := by rw [one_mul]; exact h1q_le_E
              _ ≤ (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base :=
                  mul_le_mul_of_nonneg_right (by linarith only [hsumχ_nn])
                    (le_trans zero_le_one hE_ge1)
          calc (χ_y y * boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z)) *
                |dirDeriv4 SA (dnDensity4 H) z|
              ≤ 1 * (c_dρ * (B_S * (1 + Real.sqrt q))) :=
                mul_le_mul h1_cut hdρ_SA (abs_nonneg _) zero_le_one
            _ = (c_dρ * B_S) * (1 + Real.sqrt q) := by ring
            _ ≤ (c_dρ * B_S) * ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base) :=
                mul_le_mul_of_nonneg_left hb2 (mul_nonneg hc_dρ_nn hB_S_nn)
        have hre : (dirDeriv4 SA (χ_y ∘ Φ_inv) z *
              boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z) +
            χ_y y * (deriv (boostWindowCutoff4 bT_lo bT_hi) (dnLapseBT4 H Φ Φ_inv z) *
              dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z)) * dnDensity4 H z =
            dirDeriv4 SA (χ_y ∘ Φ_inv) z *
              boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z) * dnDensity4 H z +
            χ_y y * (deriv (boostWindowCutoff4 bT_lo bT_hi) (dnLapseBT4 H Φ Φ_inv z) *
              dirDeriv4 SA (dnLapseBT4 H Φ Φ_inv) z) * dnDensity4 H z := by ring
        rw [hre]
        have htri := (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)
        linarith only [htri]
      rw [Fin.sum_univ_two]
      have m : ∀ A : Fin 2,
          |dnCoeffXi4 H Φ Φ_inv z A * dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) W z| ≤
            B_ξ * ((ρ_hi * C_vel + ρ_hi * C_cut * C_vel + c_dρ * B_S) *
              ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base)) := by
        intro A; rw [abs_mul]
        exact mul_le_mul (hXi_b A) (hA A) (abs_nonneg _) hB_ξ_nn
      have htri := (abs_add_le _ _).trans (add_le_add (m 0) (m 1))
      dsimp [C_W]; linarith only [htri]
    -- Piece B: |∑ A, W z * ξ A * ∑ α, pderiv4 α (S_A α) z| ≤ C_divS * E_base
    have hpiece_divS : |∑ A : Fin 2, W z * dnCoeffXi4 H Φ Φ_inv z A *
        (∑ α : Fin 4, pderiv4 α (fun w => dnScreenLift4 H Φ Φ_inv w A α) z)| ≤
        C_divS * E_base := by
      have hA : ∀ A : Fin 2,
          |∑ α : Fin 4, pderiv4 α (fun w => dnScreenLift4 H Φ Φ_inv w A α) z| ≤
            (C_vel + C_vel * C_K) * E_base := by
        intro A
        have hb_d : ∀ a : Fin 2, DifferentiableAt ℝ (fun w => H.b_shift w a) z := fun a =>
          (((H.hb_smooth a).of_le hle1).contDiffAt
            (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt one_ne_zero
        have hid : (∑ α : Fin 4, pderiv4 α (fun w => dnScreenLift4 H Φ Φ_inv w A α) z) =
            dirDeriv4 (dnNullP4 H z) (fun w => dnBoostZ4 H Φ Φ_inv w A) z +
              dnBoostZ4 H Φ Φ_inv z A *
                (pderiv4 2 (fun w => H.b_shift w 0) z + pderiv4 3 (fun w => H.b_shift w 1) z) := by
          rw [Fin.sum_univ_four]
          have p0 : pderiv4 0 (fun w => dnScreenLift4 H Φ Φ_inv w A 0) z =
              pderiv4 0 (fun w => dnBoostZ4 H Φ Φ_inv w A) z := by
            have hfn : (fun w => dnScreenLift4 H Φ Φ_inv w A 0) =
                fun w => dnBoostZ4 H Φ Φ_inv w A := by
              ext w; fin_cases A <;> simp [dnScreenLift4, dnNullP4]
            rw [hfn]
          have p1 : pderiv4 1 (fun w => dnScreenLift4 H Φ Φ_inv w A 1) z = 0 := by
            have hfn : (fun w => dnScreenLift4 H Φ Φ_inv w A 1) = fun _ => (0 : ℝ) := by
              ext w; fin_cases A <;> simp [dnScreenLift4, dnNullP4]
            rw [hfn, pderiv4_const]
          have p2 : pderiv4 2 (fun w => dnScreenLift4 H Φ Φ_inv w A 2) z =
              pderiv4 2 (fun w => dnBoostZ4 H Φ Φ_inv w A) z * H.b_shift z 0 +
                dnBoostZ4 H Φ Φ_inv z A * pderiv4 2 (fun w => H.b_shift w 0) z := by
            have hfn : (fun w => dnScreenLift4 H Φ Φ_inv w A 2) =
                fun w => (if (2 : Fin 4) = (if A = 0 then 2 else 3) then (1 : ℝ) else 0) +
                  dnBoostZ4 H Φ Φ_inv w A * H.b_shift w 0 := by
              ext w; rfl
            rw [hfn, pderiv4_add (differentiableAt_const _) ((hZ_d A).fun_mul (hb_d 0)) 2,
              pderiv4_const, zero_add, pderiv4_mul (hZ_d A) (hb_d 0) 2]
          have p3 : pderiv4 3 (fun w => dnScreenLift4 H Φ Φ_inv w A 3) z =
              pderiv4 3 (fun w => dnBoostZ4 H Φ Φ_inv w A) z * H.b_shift z 1 +
                dnBoostZ4 H Φ Φ_inv z A * pderiv4 3 (fun w => H.b_shift w 1) z := by
            have hfn : (fun w => dnScreenLift4 H Φ Φ_inv w A 3) =
                fun w => (if (3 : Fin 4) = (if A = 0 then 2 else 3) then (1 : ℝ) else 0) +
                  dnBoostZ4 H Φ Φ_inv w A * H.b_shift w 1 := by
              ext w; rfl
            rw [hfn, pderiv4_add (differentiableAt_const _) ((hZ_d A).fun_mul (hb_d 1)) 3,
              pderiv4_const, zero_add, pderiv4_mul (hZ_d A) (hb_d 1) 3]
          rw [p0, p1, p2, p3]
          unfold dirDeriv4 dnNullP4
          simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
          dsimp; ring
        rw [hid]
        have hdb_23 : |pderiv4 2 (fun w => H.b_shift w 0) z +
            pderiv4 3 (fun w => H.b_shift w 1) z| ≤ C_K := by
          have hsum := hdb_ang
          rw [Fin.sum_univ_two] at hsum
          have htri := abs_add_le (pderiv4 2 (fun w => H.b_shift w 0) z)
            (pderiv4 3 (fun w => H.b_shift w 1) z)
          linarith [htri, hsum,
            abs_nonneg (pderiv4 1 (fun w => H.b_shift w 0) z),
            abs_nonneg (pderiv4 3 (fun w => H.b_shift w 0) z),
            abs_nonneg (pderiv4 1 (fun w => H.b_shift w 1) z),
            abs_nonneg (pderiv4 2 (fun w => H.b_shift w 1) z)]
        have t2 : |dnBoostZ4 H Φ Φ_inv z A *
            (pderiv4 2 (fun w => H.b_shift w 0) z + pderiv4 3 (fun w => H.b_shift w 1) z)| ≤
            (C_vel * C_K) * E_base := by
          rw [abs_mul]
          have hsq_E : Real.sqrt q ≤ E_base := by dsimp [E_base]; linarith only [hdg_nn]
          calc |dnBoostZ4 H Φ Φ_inv z A| *
                |pderiv4 2 (fun w => H.b_shift w 0) z + pderiv4 3 (fun w => H.b_shift w 1) z|
              ≤ (C_vel * Real.sqrt q) * C_K :=
                mul_le_mul (hZ_b A) hdb_23 (abs_nonneg _)
                  (mul_nonneg hC_vel_pos.le (Real.sqrt_nonneg q))
            _ = (C_vel * C_K) * Real.sqrt q := by ring
            _ ≤ (C_vel * C_K) * E_base :=
                mul_le_mul_of_nonneg_left hsq_E (mul_nonneg hC_vel_pos.le hC_K_nn)
        have htri := (abs_add_le _ _).trans (add_le_add (hdZ_P A) t2)
        linarith only [htri]
      rw [Fin.sum_univ_two]
      have m : ∀ A : Fin 2,
          |W z * dnCoeffXi4 H Φ Φ_inv z A *
            (∑ α : Fin 4, pderiv4 α (fun w => dnScreenLift4 H Φ Φ_inv w A α) z)| ≤
          ρ_hi * B_ξ * ((C_vel + C_vel * C_K) * E_base) := by
        intro A; rw [abs_mul, abs_mul, abs_of_nonneg hW_nn]
        exact mul_le_mul (mul_le_mul hW_hi (hXi_b A) (abs_nonneg _) hρ_hi_nn)
          (hA A) (abs_nonneg _) (mul_nonneg hρ_hi_nn hB_ξ_nn)
      have htri := (abs_add_le _ _).trans (add_le_add (m 0) (m 1))
      dsimp [C_divS]; linarith only [htri]
    -- Piece C: W z * ∑ A, dirDeriv4 S_A (ξ A) z
    have hpiece_Xi : W z * (Real.sqrt (1 + N_z) - 1) / ((1 + q) * Real.sqrt (1 + q)) -
        (C_dQ * (E_base + H.M_V (z 1) / Real.sqrt (1 + N_z)) + ρ_hi * C_R * E_base) ≤
        ∑ A : Fin 2, W z *
          dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnCoeffXi4 H Φ Φ_inv w A) z := by
      have hsplit_Xi : (∑ A : Fin 2, W z *
          dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnCoeffXi4 H Φ Φ_inv w A) z) =
          W z * (∑ A : Fin 2, ∑ C : Fin 2,
            dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnEndoQ04 H w A C) z *
              dnBoostR4 H Φ Φ_inv z C) +
          W z * (∑ A : Fin 2, ∑ C : Fin 2,
            dnEndoQ04 H z A C *
              dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostR4 H Φ Φ_inv w C) z) := by
        have hA : ∀ A : Fin 2,
            dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnCoeffXi4 H Φ Φ_inv w A) z =
              (∑ C : Fin 2,
                dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnEndoQ04 H w A C) z *
                  dnBoostR4 H Φ Φ_inv z C) +
              (∑ C : Fin 2,
                dnEndoQ04 H z A C *
                  dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostR4 H Φ Φ_inv w C) z) := by
          intro A
          unfold dnCoeffXi4
          rw [dirDeriv4_sum (dnScreenLift4 H Φ Φ_inv z A) Finset.univ
            fun C _ => ((hQ0 A C).1).fun_mul (hR_d C)]
          simp only [Fin.sum_univ_two,
            dirDeriv4_mul (dnScreenLift4 H Φ Φ_inv z A) (hQ0 A 0).1 (hR_d 0),
            dirDeriv4_mul (dnScreenLift4 H Φ Φ_inv z A) (hQ0 A 1).1 (hR_d 1)]
          ring
        simp only [Fin.sum_univ_two, hA 0, hA 1]; ring
      rw [hsplit_Xi]
      have hdQ_b : |W z * (∑ A : Fin 2, ∑ C : Fin 2,
          dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnEndoQ04 H w A C) z *
            dnBoostR4 H Φ Φ_inv z C)| ≤
          C_dQ * (E_base + H.M_V (z 1) / Real.sqrt (1 + N_z)) := by
        have hAC : ∀ A C : Fin 2,
            |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnEndoQ04 H w A C) z *
              dnBoostR4 H Φ Φ_inv z C| ≤
              C_Q0 * C_vel * (1 + C_vel) * (E_base + H.M_V (z 1) / Real.sqrt (1 + N_z)) := by
          intro A C; rw [abs_mul]
          have hSA_Q : dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnEndoQ04 H w A C) z =
              pderiv4 (if A = 0 then 2 else 3) (fun w => dnEndoQ04 H w A C) z +
                dnBoostZ4 H Φ Φ_inv z A *
                  dirDeriv4 (dnNullP4 H z) (fun w => dnEndoQ04 H w A C) z := by
            unfold dirDeriv4 dnScreenLift4 dnNullP4
            fin_cases A <;> simp [Fin.sum_univ_four] <;> ring
          have hangA : |pderiv4 (if A = 0 then 2 else 3) (fun w => dnEndoQ04 H w A C) z| ≤
              C_Q0 * (1 + H.M_V (z 1) / Real.sqrt (1 + N_z)) := by
            fin_cases A <;> [exact hQ0_ang 2 (Or.inl rfl) 0 C; exact hQ0_ang 3 (Or.inr rfl) 1 C]
          have hZP_Q : |dnBoostZ4 H Φ Φ_inv z A *
              dirDeriv4 (dnNullP4 H z) (fun w => dnEndoQ04 H w A C) z| ≤
              (C_vel * Real.sqrt q) * C_Q0 := by
            rw [abs_mul]
            exact mul_le_mul (hZ_b A) (hQ0_P A C) (abs_nonneg _)
              (mul_nonneg hC_vel_pos.le (Real.sqrt_nonneg q))
          have hdQ_le : |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnEndoQ04 H w A C) z| ≤
              C_Q0 * (1 + C_vel) * (E_base + H.M_V (z 1) / Real.sqrt (1 + N_z)) := by
            rw [hSA_Q]
            have htri := (abs_add_le _ _).trans (add_le_add hangA hZP_Q)
            have hrat_nn : 0 ≤ H.M_V (z 1) / Real.sqrt (1 + N_z) :=
              div_nonneg hMV_nn (Real.sqrt_nonneg _)
            have hm1 : 0 ≤ C_Q0 * (Real.sqrt q + chartMetricDerivSumPub4 g_chart y) :=
              mul_nonneg hC_Q0_pos.le (add_nonneg (Real.sqrt_nonneg q) hdg_nn)
            have hm2 : 0 ≤ (C_Q0 * C_vel) *
                (1 + chartMetricDerivSumPub4 g_chart y + H.M_V (z 1) / Real.sqrt (1 + N_z)) :=
              mul_nonneg (mul_nonneg hC_Q0_pos.le hC_vel_pos.le)
                (add_nonneg (add_nonneg zero_le_one hdg_nn) hrat_nn)
            dsimp [E_base] at hm1 hm2 ⊢
            linarith only [htri, hm1, hm2]
          calc |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnEndoQ04 H w A C) z| *
                |dnBoostR4 H Φ Φ_inv z C|
              ≤ (C_Q0 * (1 + C_vel) * (E_base + H.M_V (z 1) / Real.sqrt (1 + N_z))) * C_vel :=
                mul_le_mul hdQ_le (hR_b C) (abs_nonneg _)
                  (mul_nonneg (mul_nonneg hC_Q0_pos.le (add_nonneg zero_le_one hC_vel_pos.le))
                    (add_nonneg (le_trans zero_le_one hE_ge1)
                      (div_nonneg hMV_nn (Real.sqrt_nonneg _))))
            _ = C_Q0 * C_vel * (1 + C_vel) * (E_base + H.M_V (z 1) / Real.sqrt (1 + N_z)) := by
                ring
        rw [abs_mul, abs_of_nonneg hW_nn]
        have hsum4 : |∑ A : Fin 2, ∑ C : Fin 2,
            dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnEndoQ04 H w A C) z *
              dnBoostR4 H Φ Φ_inv z C| ≤
            4 * (C_Q0 * C_vel * (1 + C_vel) * (E_base + H.M_V (z 1) / Real.sqrt (1 + N_z))) := by
          calc |∑ A : Fin 2, ∑ C : Fin 2,
                dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnEndoQ04 H w A C) z *
                  dnBoostR4 H Φ Φ_inv z C|
              ≤ ∑ A : Fin 2, ∑ C : Fin 2,
                  (C_Q0 * C_vel * (1 + C_vel) * (E_base + H.M_V (z 1) / Real.sqrt (1 + N_z))) :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => hAC A C))
            _ = 4 * (C_Q0 * C_vel * (1 + C_vel) *
                  (E_base + H.M_V (z 1) / Real.sqrt (1 + N_z))) := by
                simp only [Fin.sum_univ_two]; ring
        calc W z * |∑ A : Fin 2, ∑ C : Fin 2,
              dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnEndoQ04 H w A C) z *
                dnBoostR4 H Φ Φ_inv z C|
            ≤ ρ_hi * (4 * (C_Q0 * C_vel * (1 + C_vel) *
                (E_base + H.M_V (z 1) / Real.sqrt (1 + N_z)))) :=
              mul_le_mul hW_hi hsum4 (abs_nonneg _) hρ_hi_nn
          _ = C_dQ * (E_base + H.M_V (z 1) / Real.sqrt (1 + N_z)) := by dsimp [C_dQ]; ring
      have hW_coerc : W z * (Real.sqrt (1 + N_z) - 1) / ((1 + q) * Real.sqrt (1 + q)) -
          ρ_hi * C_R * E_base ≤
          W z * (∑ A : Fin 2, ∑ C : Fin 2,
            dnEndoQ04 H z A C *
              dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnBoostR4 H Φ Φ_inv w C) z) := by
        have hm1 := mul_le_mul_of_nonneg_left hcoerc hW_nn
        have hm2 : W z * (C_R * E_base) ≤ ρ_hi * C_R * E_base :=
          (mul_le_mul_of_nonneg_right hW_hi
            (mul_nonneg hC_R_pos.le (le_trans zero_le_one hE_ge1))).trans_eq (by ring)
        rw [mul_sub, mul_div_assoc'] at hm1
        linarith only [hm1, hm2]
      have hn := neg_le_abs (W z * (∑ A : Fin 2, ∑ C : Fin 2,
        dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnEndoQ04 H w A C) z *
          dnBoostR4 H Φ Φ_inv z C))
      linarith only [hW_coerc, hn, hdQ_b]
    -- Combine Pieces A, B, C
    have hsplit3 : (∑ A : Fin 2,
        (dnCoeffXi4 H Φ Φ_inv z A * dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) W z +
          W z * dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnCoeffXi4 H Φ Φ_inv w A) z +
          W z * dnCoeffXi4 H Φ Φ_inv z A *
            (∑ α : Fin 4, pderiv4 α (fun w => dnScreenLift4 H Φ Φ_inv w A α) z))) =
        (∑ A : Fin 2, dnCoeffXi4 H Φ Φ_inv z A * dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) W z) +
        (∑ A : Fin 2, W z *
          dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (fun w => dnCoeffXi4 H Φ Φ_inv w A) z) +
        (∑ A : Fin 2, W z * dnCoeffXi4 H Φ Φ_inv z A *
          (∑ α : Fin 4, pderiv4 α (fun w => dnScreenLift4 H Φ Φ_inv w A α) z)) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hsplit3]
    have hnW := neg_le_abs (∑ A : Fin 2,
      dnCoeffXi4 H Φ Φ_inv z A * dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) W z)
    have hnS := neg_le_abs (∑ A : Fin 2, W z * dnCoeffXi4 H Φ Φ_inv z A *
      (∑ α : Fin 4, pderiv4 α (fun w => dnScreenLift4 H Φ Φ_inv w A α) z))
    have hE_le_full : E_base ≤ (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base := by
      calc E_base = 1 * E_base := (one_mul _).symm
        _ ≤ (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base :=
            mul_le_mul_of_nonneg_right (by linarith only [hsumχ_nn]) (le_trans zero_le_one hE_ge1)
    have hm_divS := mul_le_mul_of_nonneg_left hE_le_full hC_divS_nn
    have hm_CdQ := mul_le_mul_of_nonneg_left hE_le_full hC_dQ_nn
    have hm_ρR := mul_le_mul_of_nonneg_left hE_le_full (mul_nonneg hρ_hi_nn hC_R_pos.le)
    have hrat_nn : 0 ≤ H.M_V (z 1) / Real.sqrt (1 + N_z) :=
      div_nonneg hMV_nn (Real.sqrt_nonneg _)
    have hextra1 : 0 ≤ (1 + C_Q0 + C_vel + B_ξ) *
        ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) * E_base + H.M_V (z 1) / Real.sqrt (1 + N_z)) :=
      mul_nonneg (by linarith only [hC_Q0_pos, hC_vel_pos, hB_ξ_nn]) herr_nn
    have hextra2 : 0 ≤ (C_W + C_divS + ρ_hi * C_R) * (H.M_V (z 1) / Real.sqrt (1 + N_z)) :=
      mul_nonneg (add_nonneg (add_nonneg hC_W_nn hC_divS_nn) (mul_nonneg hρ_hi_nn hC_R_pos.le))
        hrat_nn
    dsimp [C_div, E_base, q, N_z] at hpiece_W hpiece_divS hpiece_Xi hm_divS hm_CdQ hm_ρR hextra1 hextra2 ⊢
    linarith only [hpiece_W, hpiece_divS, hpiece_Xi, hnW, hnS,
      hm_divS, hm_CdQ, hm_ρR, hextra1, hextra2]
  · -- Outside open boost window: both boostWindowCutoff4 and deriv boostWindowCutoff4 vanish!
    have hout : dnLapseBT4 H Φ Φ_inv z ≤ bT_lo / 2 ∨ 2 * bT_hi ≤ dnLapseBT4 H Φ Φ_inv z := by
      by_cases h1 : dnLapseBT4 H Φ Φ_inv z ≤ bT_lo / 2
      · exact Or.inl h1
      · exact Or.inr (le_of_not_gt fun h2 => hopen ⟨lt_of_not_ge h1, h2⟩)
    obtain ⟨hcut0, hdcut0⟩ :=
      boostWindowCutoff4_and_deriv_eq_zero_outside hbT_lo_pos hbT_hi_pos hout
    have hW0 : W z = 0 := by dsimp [W, dnWeightW4]; rw [hcut0]; ring
    have hpW0 : ∀ α : Fin 4, pderiv4 α W z = 0 := by
      intro α
      have hW_fn : W = fun w =>
          ((fun r => χ_y (Φ_inv r)) w *
            (fun r => boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv r)) w) *
          dnDensity4 H w := rfl
      rw [hW_fn, pderiv4_mul (hχ_inv_d.fun_mul hcut_comp_d) hρ_d α,
        pderiv4_mul hχ_inv_d hcut_comp_d α,
        pderiv4_comp_real (hcut_diff (dnLapseBT4 H Φ Φ_inv z)) hbT_d α,
        hcut0, hdcut0]
      ring
    have hpWU0 : ∀ α : Fin 4, pderiv4 α (fun w => W w * dnCurrentU4 H Φ Φ_inv w α) z = 0 := by
      intro α
      rw [pderiv4_mul hW_d (hU_d α) α, hpW0 α, hW0]
      ring
    have hW0' : dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi z = 0 := hW0
    rw [hpWU0 0, hpWU0 2, hpWU0 3, hW0']
    simp only [zero_mul, zero_div, zero_sub, add_zero]
    split_ifs
    · exact neg_nonpos.mpr (mul_nonneg hC_div_pos.le herr_nn)
    · simp


/-- Smooth 1D quadratic bell cutoff `Real.smoothTransition ((r₂² - (t - c)²) / (r₂² - r₁²))`:
equals `1` on `[c - r₁, c + r₁]` and vanishes outside `(c - r₂, c + r₂)`. -/
def quadBellCutoff1D (c r₁ r₂ t : ℝ) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - (t - c) ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

lemma quadBellCutoff1D_properties {c r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ContDiff ℝ (⊤ : ℕ∞) (quadBellCutoff1D c r₁ r₂) ∧
    (∀ t : ℝ, 0 ≤ quadBellCutoff1D c r₁ r₂ t ∧ quadBellCutoff1D c r₁ r₂ t ≤ 1) ∧
    (∀ t : ℝ, |t - c| ≤ r₁ → quadBellCutoff1D c r₁ r₂ t = 1) ∧
    (∀ t : ℝ, r₂ ≤ |t - c| → quadBellCutoff1D c r₁ r₂ t = 0) ∧
    (∃ C_d : ℝ, 0 ≤ C_d ∧ ∀ t : ℝ, |deriv (quadBellCutoff1D c r₁ r₂) t| ≤ C_d) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by
    have : r₁ ^ 2 < r₂ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr₁, abs_of_pos hr₂]; exact hr)
    linarith only [this]
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (quadBellCutoff1D c r₁ r₂) := by
    unfold quadBellCutoff1D
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)
  have hIcc : ∀ t : ℝ, 0 ≤ quadBellCutoff1D c r₁ r₂ t ∧ quadBellCutoff1D c r₁ r₂ t ≤ 1 :=
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hone : ∀ t : ℝ, |t - c| ≤ r₁ → quadBellCutoff1D c r₁ r₂ t = 1 := by
    intro t ht
    unfold quadBellCutoff1D
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hden]
    have hsq : (t - c) ^ 2 ≤ r₁ ^ 2 := by
      rw [← sq_abs (t - c)]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    linarith only [hsq]
  have hzero : ∀ t : ℝ, r₂ ≤ |t - c| → quadBellCutoff1D c r₁ r₂ t = 0 := by
    intro t ht
    unfold quadBellCutoff1D
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hden.le
    have hsq : r₂ ^ 2 ≤ (t - c) ^ 2 := by
      rw [← sq_abs (t - c)]; exact pow_le_pow_left₀ hr₂.le ht 2
    linarith only [hsq]
  have hbd : ∃ C_d : ℝ, 0 ≤ C_d ∧ ∀ t : ℝ, |deriv (quadBellCutoff1D c r₁ r₂) t| ≤ C_d := by
    have hc : Continuous fun t => |deriv (quadBellCutoff1D c r₁ r₂) t| :=
      continuous_abs.comp (hcd.continuous_deriv (by simp))
    have hne : (Set.Icc (c - r₂ - 1) (c + r₂ + 1)).Nonempty :=
      ⟨c, by linarith only [hr₂], by linarith only [hr₂]⟩
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
    refine ⟨|deriv (quadBellCutoff1D c r₁ r₂) t₀|, abs_nonneg _, fun t => ?_⟩
    by_cases hin : |t - c| ≤ r₂
    · have ha := abs_le.mp hin
      exact ht₀ ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
    · have hgt : r₂ < |t - c| := lt_of_not_ge hin
      have hev : quadBellCutoff1D c r₁ r₂ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have hop : IsOpen {s : ℝ | r₂ < |s - c|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
        filter_upwards [hop.mem_nhds hgt] with s hs
        exact hzero s (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact abs_nonneg _
  exact ⟨hcd, hIcc, hone, hzero, hbd⟩

/-- Smooth `(u, θ)` box cutoff `χ_{u,θ}(w)` on `Vec4`:
equals `1` on `[u_0 - δ_u, u_0 + δ_u] × ℝ × closedBall θ_0 δ_θ` and vanishes outside
`[u_0 - 2 δ_u, u_0 + 2 δ_u] × ℝ × closedBall θ_0 ((3/2) δ_θ)`. -/
def dnBoxCutoffUTheta4 (u_0 : ℝ) (θ_0 : ℝ × ℝ) (δ_u δ_θ : ℝ) (w : Vec4) : ℝ :=
  quadBellCutoff1D u_0 δ_u (2 * δ_u) (w 0) *
    quadBellCutoff1D θ_0.1 δ_θ ((3 / 2 : ℝ) * δ_θ) (w 2) *
    quadBellCutoff1D θ_0.2 δ_θ ((3 / 2 : ℝ) * δ_θ) (w 3)

lemma dnBoxCutoffUTheta4_properties {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ : ℝ}
    (hδ_u : 0 < δ_u) (hδ_θ : 0 < δ_θ) :
    ContDiff ℝ (⊤ : ℕ∞) (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) ∧
    (∀ w : Vec4, 0 ≤ dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w ∧
      dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w ≤ 1) ∧
    (∀ w : Vec4, w 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) →
      (w 2, w 3) ∈ Metric.closedBall θ_0 δ_θ →
      dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w = 1) ∧
    (∀ w : Vec4, dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w ≠ 0 →
      w 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
      (w 2, w 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ)) ∧
    (∃ C_box : ℝ, 0 ≤ C_box ∧
      ∀ w : Vec4,
        pderiv4 1 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) w = 0 ∧
        (∑ α : Fin 4, |pderiv4 α (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) w|) ≤ C_box) := by
  obtain ⟨hcd0, hI0, hone0, hzero0, C0, hC0_nn, hd0⟩ :=
    quadBellCutoff1D_properties (c := u_0) hδ_u (by linarith only [hδ_u] : δ_u < 2 * δ_u)
  obtain ⟨hcd2, hI2, hone2, hzero2, C2, hC2_nn, hd2⟩ :=
    quadBellCutoff1D_properties (c := θ_0.1) hδ_θ
      (by linarith only [hδ_θ] : δ_θ < (3 / 2 : ℝ) * δ_θ)
  obtain ⟨hcd3, hI3, hone3, hzero3, C3, hC3_nn, hd3⟩ :=
    quadBellCutoff1D_properties (c := θ_0.2) hδ_θ
      (by linarith only [hδ_θ] : δ_θ < (3 / 2 : ℝ) * δ_θ)
  let f0 : Vec4 → ℝ := fun w => quadBellCutoff1D u_0 δ_u (2 * δ_u) (w 0)
  let f2 : Vec4 → ℝ := fun w => quadBellCutoff1D θ_0.1 δ_θ ((3 / 2 : ℝ) * δ_θ) (w 2)
  let f3 : Vec4 → ℝ := fun w => quadBellCutoff1D θ_0.2 δ_θ ((3 / 2 : ℝ) * δ_θ) (w 3)
  have hf0_cd : ContDiff ℝ (⊤ : ℕ∞) f0 := hcd0.comp (coordCLM4 0).contDiff
  have hf2_cd : ContDiff ℝ (⊤ : ℕ∞) f2 := hcd2.comp (coordCLM4 2).contDiff
  have hf3_cd : ContDiff ℝ (⊤ : ℕ∞) f3 := hcd3.comp (coordCLM4 3).contDiff
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) :=
    (hf0_cd.mul hf2_cd).mul hf3_cd
  have hIcc : ∀ w : Vec4, 0 ≤ dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w ∧
      dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w ≤ 1 := by
    intro w
    unfold dnBoxCutoffUTheta4
    refine ⟨mul_nonneg (mul_nonneg (hI0 _).1 (hI2 _).1) (hI3 _).1, ?_⟩
    have h12 : quadBellCutoff1D u_0 δ_u (2 * δ_u) (w 0) *
        quadBellCutoff1D θ_0.1 δ_θ ((3 / 2 : ℝ) * δ_θ) (w 2) ≤ 1 := by
      calc quadBellCutoff1D u_0 δ_u (2 * δ_u) (w 0) *
            quadBellCutoff1D θ_0.1 δ_θ ((3 / 2 : ℝ) * δ_θ) (w 2)
          ≤ 1 * 1 := mul_le_mul (hI0 _).2 (hI2 _).2 (hI2 _).1 zero_le_one
        _ = 1 := one_mul 1
    calc quadBellCutoff1D u_0 δ_u (2 * δ_u) (w 0) *
          quadBellCutoff1D θ_0.1 δ_θ ((3 / 2 : ℝ) * δ_θ) (w 2) *
          quadBellCutoff1D θ_0.2 δ_θ ((3 / 2 : ℝ) * δ_θ) (w 3)
        ≤ 1 * 1 := mul_le_mul h12 (hI3 _).2 (hI3 _).1 zero_le_one
      _ = 1 := one_mul 1
  have hone : ∀ w : Vec4, w 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) →
      (w 2, w 3) ∈ Metric.closedBall θ_0 δ_θ →
      dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w = 1 := by
    intro w hw0 hw23
    rw [Metric.mem_closedBall, Prod.dist_eq] at hw23
    have ha0 : |w 0 - u_0| ≤ δ_u := abs_le.mpr ⟨by linarith [hw0.1], by linarith [hw0.2]⟩
    have ha2 : |w 2 - θ_0.1| ≤ δ_θ := by
      simpa [Real.dist_eq] using (le_max_left _ _).trans hw23
    have ha3 : |w 3 - θ_0.2| ≤ δ_θ := by
      simpa [Real.dist_eq] using (le_max_right _ _).trans hw23
    unfold dnBoxCutoffUTheta4
    rw [hone0 _ ha0, hone2 _ ha2, hone3 _ ha3]; ring
  have hsupp : ∀ w : Vec4, dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w ≠ 0 →
      w 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
      (w 2, w 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ) := by
    intro w hne
    unfold dnBoxCutoffUTheta4 at hne
    have h0 : |w 0 - u_0| < 2 * δ_u := by
      by_contra hge
      rw [hzero0 _ (le_of_not_gt hge), zero_mul, zero_mul] at hne
      exact hne rfl
    have h2 : |w 2 - θ_0.1| < (3 / 2 : ℝ) * δ_θ := by
      by_contra hge
      rw [hzero2 _ (le_of_not_gt hge), mul_zero, zero_mul] at hne
      exact hne rfl
    have h3 : |w 3 - θ_0.2| < (3 / 2 : ℝ) * δ_θ := by
      by_contra hge
      rw [hzero3 _ (le_of_not_gt hge), mul_zero] at hne
      exact hne rfl
    have ha0 := abs_le.mp (le_of_lt h0)
    refine ⟨⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩, ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le (by simpa [Real.dist_eq] using le_of_lt h2)
      (by simpa [Real.dist_eq] using le_of_lt h3)
  have hpd_coord : ∀ (φ : ℝ → ℝ) (i α : Fin 4) (w : Vec4),
      Differentiable ℝ φ →
      pderiv4 α (fun q : Vec4 => φ (q i)) w = if α = i then deriv φ (w i) else 0 := by
    intro φ i α w hφ
    have hpr : DifferentiableAt ℝ (fun q : Vec4 => q i) w :=
      (coordCLM4 i).differentiableAt
    rw [pderiv4_comp_real (hφ (w i)) hpr α]
    have hpi : pderiv4 α (fun q : Vec4 => q i) w = if α = i then 1 else 0 := by
      unfold pderiv4
      have hf : fderiv ℝ (fun q : Vec4 => q i) w = coordCLM4 i := (coordCLM4 i).fderiv
      rw [hf, coordCLM4_apply, basisVec4_apply]
      by_cases h : α = i
      · subst h; simp
      · have h' : i ≠ α := fun heq => h heq.symm
        simp [h, h']
    rw [hpi]
    split_ifs <;> ring
  refine ⟨hcd, hIcc, hone, hsupp, 4 * (C0 + C2 + C3), by positivity, fun w => ?_⟩
  have hdf0 := hcd0.differentiable (by simp)
  have hdf2 := hcd2.differentiable (by simp)
  have hdf3 := hcd3.differentiable (by simp)
  have hd_f0 : DifferentiableAt ℝ f0 w := (hf0_cd.differentiable (by simp)) w
  have hd_f2 : DifferentiableAt ℝ f2 w := (hf2_cd.differentiable (by simp)) w
  have hd_f3 : DifferentiableAt ℝ f3 w := (hf3_cd.differentiable (by simp)) w
  have hp_all : ∀ α : Fin 4,
      pderiv4 α (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) w =
        ((if α = 0 then deriv (quadBellCutoff1D u_0 δ_u (2 * δ_u)) (w 0) else 0) * f2 w +
          f0 w * (if α = 2 then deriv (quadBellCutoff1D θ_0.1 δ_θ ((3 / 2 : ℝ) * δ_θ)) (w 2) else 0)) *
          f3 w +
        (f0 w * f2 w) *
          (if α = 3 then deriv (quadBellCutoff1D θ_0.2 δ_θ ((3 / 2 : ℝ) * δ_θ)) (w 3) else 0) := by
    intro α
    change pderiv4 α (fun q => (f0 q * f2 q) * f3 q) w = _
    rw [pderiv4_mul (hd_f0.fun_mul hd_f2) hd_f3 α, pderiv4_mul hd_f0 hd_f2 α,
      hpd_coord _ 0 α w hdf0, hpd_coord _ 2 α w hdf2, hpd_coord _ 3 α w hdf3]
  refine ⟨by rw [hp_all 1]; simp, ?_⟩
  have hα_b : ∀ α : Fin 4,
      |pderiv4 α (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) w| ≤ C0 + C2 + C3 := by
    intro α
    rw [hp_all α]
    have hcases : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> decide
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add]
    · rw [abs_mul, abs_mul, abs_of_nonneg (hI2 _).1, abs_of_nonneg (hI3 _).1]
      have h1 : |deriv (quadBellCutoff1D u_0 δ_u (2 * δ_u)) (w 0)| * f2 w * f3 w ≤ C0 * 1 * 1 :=
        mul_le_mul (mul_le_mul (hd0 _) (hI2 _).2 (hI2 _).1 hC0_nn) (hI3 _).2 (hI3 _).1
          (by linarith only [hC0_nn])
      linarith only [h1, hC2_nn, hC3_nn]
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_mul, abs_of_nonneg (hI0 _).1, abs_of_nonneg (hI3 _).1]
      have h1 : f0 w * |deriv (quadBellCutoff1D θ_0.1 δ_θ ((3 / 2 : ℝ) * δ_θ)) (w 2)| * f3 w ≤
          1 * C2 * 1 :=
        mul_le_mul (mul_le_mul (hI0 _).2 (hd2 _) (abs_nonneg _) zero_le_one) (hI3 _).2 (hI3 _).1
          (by linarith only [hC2_nn])
      linarith only [h1, hC0_nn, hC3_nn]
    · rw [abs_mul, abs_mul, abs_of_nonneg (hI0 _).1, abs_of_nonneg (hI2 _).1]
      have h1 : f0 w * f2 w *
          |deriv (quadBellCutoff1D θ_0.2 δ_θ ((3 / 2 : ℝ) * δ_θ)) (w 3)| ≤ 1 * 1 * C3 :=
        mul_le_mul (mul_le_mul (hI0 _).2 (hI2 _).2 (hI2 _).1 zero_le_one) (hd3 _) (abs_nonneg _)
          (by norm_num)
      linarith only [h1, hC0_nn, hC2_nn]
  rw [Fin.sum_univ_four]
  linarith only [hα_b 0, hα_b 1, hα_b 2, hα_b 3]

/-- Smooth `y`-collar cutoff `χ_y(y)` on `Vec4`:
equals `1` when `y 0 ≥ -τ_sub` and `‖spatialProj4 y‖ ≤ r_sub / 2`, and vanishes when
`y 0 ≤ -5 * τ_sub / 4` or `‖spatialProj4 y‖ ≥ 3 * r_sub / 4`. -/
def yCollarCutoff4 (τ_sub r_sub : ℝ) (y : Vec4) : ℝ :=
  Real.smoothTransition ((y 0 + 5 * τ_sub / 4) / (τ_sub / 4)) *
    Real.smoothTransition
      (((9 / 16 : ℝ) * r_sub ^ 2 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) / ((5 / 16 : ℝ) * r_sub ^ 2))

lemma yCollarCutoff4_properties {τ_sub r_sub : ℝ} (hτ : 0 < τ_sub) (hr : 0 < r_sub) :
    ContDiff ℝ (⊤ : ℕ∞) (yCollarCutoff4 τ_sub r_sub) ∧
    (∀ y : Vec4, 0 ≤ yCollarCutoff4 τ_sub r_sub y ∧ yCollarCutoff4 τ_sub r_sub y ≤ 1) ∧
    (∀ y : Vec4, -τ_sub ≤ y 0 → spatialProj4 y ∈ Metric.ball (0 : Vec3) (r_sub / 2) →
      yCollarCutoff4 τ_sub r_sub y = 1) ∧
    (∀ y : Vec4, yCollarCutoff4 τ_sub r_sub y ≠ 0 →
      -5 * τ_sub / 4 < y 0 ∧ spatialProj4 y ∈ Metric.closedBall (0 : Vec3) (3 * r_sub / 4)) ∧
    (∃ C_χy : ℝ, 0 ≤ C_χy ∧
      ∀ y : Vec4, y 0 ≤ 2 * τ_sub →
        (∑ μ : Fin 4, |pderiv4 μ (yCollarCutoff4 τ_sub r_sub) y|) ≤ C_χy) := by
  have hpr : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec4 => y i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (yCollarCutoff4 τ_sub r_sub) := by
    unfold yCollarCutoff4
    refine (Real.smoothTransition.contDiff.comp (((hpr 0).add contDiff_const).div_const _)).mul ?_
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((((hpr 1).pow 2).add ((hpr 2).pow 2)).add ((hpr 3).pow 2))).div_const _)
  have hIcc : ∀ y : Vec4, 0 ≤ yCollarCutoff4 τ_sub r_sub y ∧ yCollarCutoff4 τ_sub r_sub y ≤ 1 := by
    intro y
    unfold yCollarCutoff4
    refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
    calc Real.smoothTransition ((y 0 + 5 * τ_sub / 4) / (τ_sub / 4)) *
          Real.smoothTransition
            (((9 / 16 : ℝ) * r_sub ^ 2 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) /
              ((5 / 16 : ℝ) * r_sub ^ 2))
        ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hnorm_sq : ∀ y : Vec4, ‖spatialProj4 y‖ ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h0 : spatialProj4 y 0 = y 1 := rfl
    have h1 : spatialProj4 y 1 = y 2 := rfl
    have h2 : spatialProj4 y 2 = y 3 := rfl
    rw [h0, h1, h2]
  have hone : ∀ y : Vec4, -τ_sub ≤ y 0 → spatialProj4 y ∈ Metric.ball (0 : Vec3) (r_sub / 2) →
      yCollarCutoff4 τ_sub r_sub y = 1 := by
    intro y hy0 hy'
    rw [Metric.mem_ball, dist_zero_right] at hy'
    have hsq : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ (r_sub / 2) ^ 2 := by
      rw [← hnorm_sq y]; exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hy') 2
    unfold yCollarCutoff4
    have h1 : 1 ≤ (y 0 + 5 * τ_sub / 4) / (τ_sub / 4) := by
      rw [one_le_div (by positivity)]; linarith only [hy0]
    have h2 : 1 ≤ ((9 / 16 : ℝ) * r_sub ^ 2 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) /
        ((5 / 16 : ℝ) * r_sub ^ 2) := by
      rw [one_le_div (by positivity)]; linarith only [hsq]
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
  have hsupp : ∀ y : Vec4, yCollarCutoff4 τ_sub r_sub y ≠ 0 →
      -5 * τ_sub / 4 < y 0 ∧ spatialProj4 y ∈ Metric.closedBall (0 : Vec3) (3 * r_sub / 4) := by
    intro y hne
    unfold yCollarCutoff4 at hne
    have h1 : -5 * τ_sub / 4 < y 0 := by
      by_contra hle
      have hnp : (y 0 + 5 * τ_sub / 4) / (τ_sub / 4) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hle]) (by positivity)
      rw [Real.smoothTransition.zero_of_nonpos hnp, zero_mul] at hne
      exact hne rfl
    have h2 : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 < (3 * r_sub / 4) ^ 2 := by
      by_contra hge
      have hnp : ((9 / 16 : ℝ) * r_sub ^ 2 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) /
          ((5 / 16 : ℝ) * r_sub ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hge]) (by positivity)
      rw [Real.smoothTransition.zero_of_nonpos hnp, mul_zero] at hne
      exact hne rfl
    refine ⟨h1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [← Real.sqrt_sq (norm_nonneg (spatialProj4 y)),
      ← Real.sqrt_sq (by positivity : 0 ≤ 3 * r_sub / 4), hnorm_sq y]
    exact Real.sqrt_le_sqrt (le_of_lt h2)
  have hbd : ∃ C_χy : ℝ, 0 ≤ C_χy ∧
      ∀ y : Vec4, y 0 ≤ 2 * τ_sub →
        (∑ μ : Fin 4, |pderiv4 μ (yCollarCutoff4 τ_sub r_sub) y|) ≤ C_χy := by
    let g_sum : Vec4 → ℝ := fun y => ∑ μ : Fin 4, |pderiv4 μ (yCollarCutoff4 τ_sub r_sub) y|
    have hg_cont : Continuous g_sum :=
      continuous_finsetSum _ fun μ _ =>
        continuous_abs.comp (((hcd.continuous_fderiv (by simp)).clm_apply continuous_const))
    let R_big : ℝ := 2 * τ_sub + r_sub + 1
    have hK_ne : (Metric.closedBall (0 : Vec4) R_big).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (by dsimp [R_big]; positivity)⟩
    obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : Vec4) R_big).exists_isMaxOn
      hK_ne hg_cont.continuousOn
    refine ⟨g_sum y₀, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun y hy_top => ?_⟩
    by_cases hbox : -3 * τ_sub / 2 ≤ y 0 ∧ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ r_sub ^ 2
    · apply hy₀
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy0_sq : y 0 ^ 2 ≤ (2 * τ_sub) ^ 2 := by
        have ha : |y 0| ≤ 2 * τ_sub := abs_le.mpr ⟨by linarith [hbox.1, hτ], hy_top⟩
        rw [← sq_abs (y 0)]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      have hnorm4 : ‖y‖ ^ 2 ≤ R_big ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
        have hr_nn : 0 ≤ τ_sub * r_sub := mul_nonneg hτ.le hr.le
        dsimp [R_big]
        linarith only [hy0_sq, hbox.2, hτ, hr, hr_nn]
      have hR_nn : 0 ≤ R_big := by dsimp [R_big]; positivity
      rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq hR_nn]
      exact Real.sqrt_le_sqrt hnorm4
    · have hzero_nhds : yCollarCutoff4 τ_sub r_sub =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        by_cases h1 : -3 * τ_sub / 2 ≤ y 0
        · have h2 : r_sub ^ 2 < y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 :=
            lt_of_not_ge fun hle => hbox ⟨h1, hle⟩
          have h9 : (9 / 16 : ℝ) * r_sub ^ 2 < y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
            have hr2_pos : 0 < r_sub ^ 2 := sq_pos_of_pos hr
            linarith only [h2, hr2_pos]
          have hop : IsOpen {q : Vec4 | (9 / 16 : ℝ) * r_sub ^ 2 < q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2} :=
            isOpen_lt continuous_const
              ((((hpr 1).continuous.pow 2).add ((hpr 2).continuous.pow 2)).add
                ((hpr 3).continuous.pow 2))
          filter_upwards [hop.mem_nhds h9] with q hq
          unfold yCollarCutoff4
          have hnp : ((9 / 16 : ℝ) * r_sub ^ 2 - (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2)) /
              ((5 / 16 : ℝ) * r_sub ^ 2) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [show (9/16:ℝ)*r_sub^2 < q 1^2 + q 2^2 + q 3^2 from hq]) (by positivity)
          rw [Real.smoothTransition.zero_of_nonpos hnp, mul_zero]
        · have hlt : y 0 < -3 * τ_sub / 2 := lt_of_not_ge h1
          have hlt5 : y 0 < -5 * τ_sub / 4 := by linarith only [hlt, hτ]
          have hop : IsOpen {q : Vec4 | q 0 < -5 * τ_sub / 4} :=
            isOpen_lt (hpr 0).continuous continuous_const
          filter_upwards [hop.mem_nhds hlt5] with q hq
          unfold yCollarCutoff4
          have hnp : (q 0 + 5 * τ_sub / 4) / (τ_sub / 4) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [show q 0 < -5 * τ_sub / 4 from hq])
              (by positivity)
          rw [Real.smoothTransition.zero_of_nonpos hnp, zero_mul]
      have hg0 : g_sum y = 0 := by
        dsimp [g_sum]
        refine Finset.sum_eq_zero fun μ _ => ?_
        rw [pderiv4_eq_of_eventuallyEq hzero_nhds μ, pderiv4_const, abs_zero]
      change g_sum y ≤ g_sum y₀
      rw [hg0]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact ⟨hcd, hIcc, hone, hsupp, hbd⟩


/-- Box-localized smooth double-null density
`W_box(w) = χ_{u,θ}(w) * χ_y(Φ_inv w) * χ_{b_T}(b_T(w)) * ρ_DN(w)`. -/
def dnBoxedWeightW4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4)
    (χ_y : Vec4 → ℝ) (u_0 : ℝ) (θ_0 : ℝ × ℝ) (δ_u δ_θ bT_lo bT_hi : ℝ) (w : Vec4) : ℝ :=
  dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w * dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi w

/-- Smoothness (`ContDiffAt ℝ 1`) at every `z = Φ y` (`y ∈ U_sub`) of
`w ↦ dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi w * dnCurrentU4 H Φ Φ_inv w α`. -/
lemma contDiffAt_dnBoxedWeightW4_mul_dnCurrentU4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {χ_y : Vec4 → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ_y)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ bT_lo bT_hi : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ)
    {y : Vec4} (hyU : y ∈ U_sub) (α : Fin 4) :
    ContDiffAt ℝ 1
      (fun w => dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi w *
        dnCurrentU4 H Φ Φ_inv w α)
      (Φ y) := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let z := Φ y
  have hz_im : z ∈ Φ '' U_sub := ⟨y, hyU, rfl⟩
  have hz_t : z ∈ H.c_ch.target := hΦ_targ hz_im
  have hht := hz_t; rw [H.htarget_eq] at hht
  obtain ⟨Ω_lo_z, _, γ_lo_z, γ_hi_z, _, hΩ_lo_z, _, hγ_lo_z, hγ_lh_z, _, hbd_z⟩ :=
    H.hstrip_bounds {z 0} {(z 2, z 3)}
      isCompact_singleton (Set.singleton_subset_iff.mpr hht.1)
      isCompact_singleton (Set.singleton_subset_iff.mpr hht.2.2)
  obtain ⟨hΩ_z, _, hγ_z, _, _, _, _, _, _⟩ := hbd_z z rfl hht.2.1 rfl
  have hΩ_pos : 0 < H.Ω_ch z := lt_of_lt_of_le hΩ_lo_z hΩ_z
  have hγ_sym : (H.γ_ch z).IsSymm := H.hγ_symm z hz_t
  obtain ⟨_, _, _, hdet_lo, _, _, _, _, _, hquad_z⟩ :=
    mat2Inv_properties hγ_sym hγ_lo_z hγ_lh_z hγ_z
  have hdet_pos : 0 < (H.γ_ch z).det := lt_of_lt_of_le (sq_pos_of_pos hγ_lo_z) hdet_lo
  obtain ⟨hnormC_z, _⟩ := mat2NormSq_and_parseval hγ_sym hγ_lo_z hγ_lh_z hγ_z
  have hN_nn : 0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z) :=
    le_trans (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (hnormC_z (dnShearC4 H z)).1
  have hq_nn : 0 ≤ dnBoostQ4 H Φ Φ_inv z :=
    le_trans (by positivity) (hquad_z (dnBoostZ4 H Φ Φ_inv z)).2.2.1
  have hΦ_inv_cd : ContDiffAt ℝ 1 Φ_inv z :=
    (hΦ_inv_smooth.of_le hle1).contDiffAt (hΦ_open.mem_nhds hz_im)
  have hΩ_cd : ContDiffAt ℝ 1 H.Ω_ch z :=
    (H.hΩ_smooth.of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)
  have hγ_cd : ∀ a b : Fin 2, ContDiffAt ℝ 1 (fun w => H.γ_ch w a b) z := fun a b =>
    ((H.hγ_smooth a b).of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)
  have hb_cd : ∀ a : Fin 2, ContDiffAt ℝ 1 (fun w => H.b_shift w a) z := fun a =>
    ((H.hb_smooth a).of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)
  have hd1γ_cd : ∀ a b : Fin 2,
      ContDiffAt ℝ 1 (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z := fun a b =>
    ((contDiffOn_pderiv4_top 1 H.c_ch.open_target (H.hγ_smooth a b)).of_le hle1).contDiffAt
      (H.c_ch.open_target.mem_nhds hz_t)
  have hdet_fn : (fun w => (H.γ_ch w).det) =
      fun w => H.γ_ch w 0 0 * H.γ_ch w 1 1 - H.γ_ch w 0 1 * H.γ_ch w 1 0 := by
    ext w; exact Matrix.det_fin_two (H.γ_ch w)
  have hdet_cd : ContDiffAt ℝ 1 (fun w => (H.γ_ch w).det) z := by
    rw [hdet_fn]; exact ((hγ_cd 0 0).mul (hγ_cd 1 1)).sub ((hγ_cd 0 1).mul (hγ_cd 1 0))
  have hmat2Inv_cd : ∀ a b : Fin 2, ContDiffAt ℝ 1 (fun w => mat2Inv (H.γ_ch w) a b) z := by
    intro a b
    have hnum_cd : ContDiffAt ℝ 1 (fun w =>
        if a = 0 then (if b = 0 then H.γ_ch w 1 1 else -H.γ_ch w 0 1)
        else (if b = 0 then -H.γ_ch w 1 0 else H.γ_ch w 0 0)) z := by
      fin_cases a <;> fin_cases b <;> dsimp
      · exact hγ_cd 1 1
      · exact (hγ_cd 0 1).neg
      · exact (hγ_cd 1 0).neg
      · exact hγ_cd 0 0
    have heq : (fun w => mat2Inv (H.γ_ch w) a b) =
        fun w => (if a = 0 then (if b = 0 then H.γ_ch w 1 1 else -H.γ_ch w 0 1)
          else (if b = 0 then -H.γ_ch w 1 0 else H.γ_ch w 0 0)) * ((H.γ_ch w).det)⁻¹ := by
      ext w; dsimp [mat2Inv]; ring
    rw [heq]; exact hnum_cd.mul (hdet_cd.inv hdet_pos.ne')
  have hρ_cd : ContDiffAt ℝ 1 (dnDensity4 H) z := by
    unfold dnDensity4
    exact (contDiffAt_const.mul (hΩ_cd.pow 2)).mul (hdet_cd.sqrt hdet_pos.ne')
  have hC_cd : ∀ a b : Fin 2, ContDiffAt ℝ 1 (fun w => dnShearC4 H w a b) z := fun a b => by
    have heq : (fun w => dnShearC4 H w a b) =
        fun w => (4 * (H.Ω_ch w) ^ 2)⁻¹ * pderiv4 1 (fun r => H.γ_ch r a b) w := rfl
    rw [heq]
    exact ((contDiffAt_const.mul (hΩ_cd.pow 2)).inv (by positivity)).mul (hd1γ_cd a b)
  have hN_cd : ContDiffAt ℝ 1 (fun w => mat2NormSq (H.γ_ch w) (dnShearC4 H w)) z := by
    unfold mat2NormSq
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ =>
        (((hmat2Inv_cd a c).mul (hmat2Inv_cd b d)).mul (hC_cd a b)).mul (hC_cd c d)
  have h1N_pos : 0 < 1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z) := by linarith only [hN_nn]
  have hQ0_cd : ∀ A C : Fin 2, ContDiffAt ℝ 1 (fun w => dnEndoQ04 H w A C) z := fun A C => by
    unfold dnEndoQ04; simp only [div_eq_mul_inv]
    exact ((ContDiffAt.sum fun B _ => (hmat2Inv_cd A B).mul (hC_cd B C)).neg).mul
      (((contDiffAt_const.add hN_cd).sqrt h1N_pos.ne').inv (Real.sqrt_pos.mpr h1N_pos).ne')
  have hv_cd : ∀ β : Fin 4, ContDiffAt ℝ 1 (fun w => dnVel4 Φ Φ_inv w β) z := fun β => by
    have hp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => pderiv4 0 (fun r => Φ r β) q) U_sub :=
      contDiffOn_pderiv4_top 0 hU_open
        ((EuclideanSpace.proj (𝕜 := ℝ) β).contDiff.comp_contDiffOn hΦ_smooth)
    have hz_inv : Φ_inv z ∈ U_sub := by dsimp [z]; rw [hΦ_left y hyU]; exact hyU
    have hp_cd : ContDiffAt ℝ 1 (fun q => pderiv4 0 (fun r => Φ r β) q) (Φ_inv z) :=
      (hp_sm.of_le hle1).contDiffAt (hU_open.mem_nhds hz_inv)
    exact hp_cd.comp z hΦ_inv_cd
  have hv1_pos : 0 < dnVel4 Φ Φ_inv z 1 := by
    dsimp [dnVel4, z]; rw [hΦ_left y hyU]; exact (hpos_time y hyU).2
  have hbT_pos : 0 < dnLapseBT4 H Φ Φ_inv z := by
    unfold dnLapseBT4; exact mul_pos (mul_pos two_pos (sq_pos_of_pos hΩ_pos)) hv1_pos
  have hbT_cd : ContDiffAt ℝ 1 (dnLapseBT4 H Φ Φ_inv) z := by
    unfold dnLapseBT4; exact (contDiffAt_const.mul (hΩ_cd.pow 2)).mul (hv_cd 1)
  have hw_cd : ∀ A : Fin 2, ContDiffAt ℝ 1 (fun w => dnCovW4 H Φ Φ_inv w A) z := fun A => by
    unfold dnCovW4
    exact ContDiffAt.sum fun B _ =>
      (hγ_cd A B).mul ((hv_cd _).sub ((hb_cd B).mul (hv_cd 0)))
  have hZ_cd : ∀ A : Fin 2, ContDiffAt ℝ 1 (fun w => dnBoostZ4 H Φ Φ_inv w A) z := fun A => by
    unfold dnBoostZ4; simp only [div_eq_mul_inv]
    exact (hw_cd A).mul (hbT_cd.inv hbT_pos.ne')
  have hq_cd : ContDiffAt ℝ 1 (dnBoostQ4 H Φ Φ_inv) z := by
    unfold dnBoostQ4
    exact ContDiffAt.sum fun A _ => ContDiffAt.sum fun B _ =>
      ((hmat2Inv_cd A B).mul (hZ_cd A)).mul (hZ_cd B)
  have h1q_pos : 0 < 1 + dnBoostQ4 H Φ Φ_inv z := by linarith only [hq_nn]
  have hR_cd : ∀ C : Fin 2, ContDiffAt ℝ 1 (fun w => dnBoostR4 H Φ Φ_inv w C) z := fun C => by
    unfold dnBoostR4; simp only [div_eq_mul_inv]
    exact (ContDiffAt.sum fun D _ => (hmat2Inv_cd C D).mul (hZ_cd D)).mul
      (((contDiffAt_const.add hq_cd).sqrt h1q_pos.ne').inv (Real.sqrt_pos.mpr h1q_pos).ne')
  have hP_cd : ∀ β : Fin 4, ContDiffAt ℝ 1 (fun w => dnNullP4 H w β) z := by
    intro β; fin_cases β <;> dsimp [dnNullP4]
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact hb_cd 0
    · exact hb_cd 1
  have hS_cd : ∀ A : Fin 2,
      ContDiffAt ℝ 1 (fun w => dnScreenLift4 H Φ Φ_inv w A α) z := fun A => by
    unfold dnScreenLift4
    exact contDiffAt_const.add ((hZ_cd A).mul (hP_cd α))
  have hXi_cd : ∀ A : Fin 2, ContDiffAt ℝ 1 (fun w => dnCoeffXi4 H Φ Φ_inv w A) z := fun A => by
    unfold dnCoeffXi4
    exact ContDiffAt.sum fun C _ => (hQ0_cd A C).mul (hR_cd C)
  have hU_cd : ContDiffAt ℝ 1 (fun w => dnCurrentU4 H Φ Φ_inv w α) z := by
    unfold dnCurrentU4
    exact ContDiffAt.sum fun A _ => (hXi_cd A).mul (hS_cd A)
  have hbox_cd : ContDiffAt ℝ 1 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z :=
    ((dnBoxCutoffUTheta4_properties hδ_u_pos hδ_θ_pos).1.of_le hle1).contDiffAt
  have hχ_inv_cd : ContDiffAt ℝ 1 (fun w => χ_y (Φ_inv w)) z :=
    ((hχ_cd.of_le hle1).contDiffAt).comp z hΦ_inv_cd
  have hcut_cd : ContDiffAt ℝ 1
      (fun w => boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv w)) z :=
    (((contDiff_boostWindowCutoff4 bT_lo bT_hi).of_le hle1).contDiffAt).comp z hbT_cd
  have hW_cd : ContDiffAt ℝ 1
      (dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi) z := by
    unfold dnBoxedWeightW4 dnWeightW4
    exact hbox_cd.mul ((hχ_inv_cd.mul hcut_cd).mul hρ_cd)
  exact hW_cd.mul hU_cd

open scoped Classical in
/-- Global pointwise divergence lower bound for `dnBoxedWeightW4 * dnCurrentU4` valid across the
**entire** collar `y ∈ U_sub`. -/
lemma dnCurrentU4_boxed_div_lower_bound4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    {g_chart : Sym2Field4}
    (hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hpull_metric : ∀ q ∈ U_sub, ∀ a b : Fin 4,
      g_chart q a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) q *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ q)) (H.γ_ch (Φ q)) (H.b_shift (Φ q)) α β *
          pderiv4 b (fun w => Φ w β) q)
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ Ω_lo Ω_hi γ_lo γ_hi C_K bT_lo bT_hi : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ)
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hbT_lo_pos : 0 < bT_lo) (hbT_lh : bT_lo ≤ bT_hi)
    (hstrip_full : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi ∧
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) ∧
        (|pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K) ∧
        (screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) ∧
        ((∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) z| +
            |pderiv4 2 (fun w => H.b_shift w a) z| +
            |pderiv4 3 (fun w => H.b_shift w a) z|)) ≤ C_K) ∧
        (|pderiv4 1 H.Ω_ch z| +
          screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z) +
          screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
            C_K * H.M_V (z 1)) ∧
        (screenMatAbsSum2
          (pderivScreenMat4 0 (pderivScreenMat4 1 H.γ_ch) z +
            H.b_shift z 0 • pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z +
            H.b_shift z 1 • pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
          C_K * (1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z)))) :
    ∃ C_bdiv : ℝ, 0 < C_bdiv ∧
      ∀ (χ_y : Vec4 → ℝ) (y : Vec4),
        ContDiff ℝ (⊤ : ℕ∞) χ_y →
        y ∈ U_sub →
        0 ≤ χ_y y → χ_y y ≤ 1 →
        let z := Φ y
        let Wb := dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi
        let inWin : Prop :=
          z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
          (z 2, z 3) ∈ Metric.closedBall θ_0 (3 * δ_θ) ∧
          dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)
        0 ≤ Wb z ∧ Wb z ≤ 4 * Ω_hi ^ 2 * γ_hi ∧
        (Wb z ≠ 0 →
          z 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
          (z 2, z 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ) ∧
          0 ≤ dnBoostQ4 H Φ Φ_inv z ∧
          0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z) ∧
          1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
            C_bdiv * Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) ∧
          (∀ A : Fin 2, |dnCoeffXi4 H Φ Φ_inv z A| ≤ C_bdiv)) ∧
        (χ_y y = 1 →
          z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) →
          (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ →
          dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc bT_lo bT_hi →
          2 * Ω_lo ^ 2 * γ_lo ≤ Wb z) ∧
        (inWin → 0 ≤ dnBoostQ4 H Φ Φ_inv z ∧
          dnBoostQ4 H Φ Φ_inv z ≤ C_bdiv * pderiv4 0 (fun w => Φ w 0) y) ∧
        (Wb z *
            (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) -
          C_bdiv *
            (if inWin then
              (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
                (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
              H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))
            else 0) ≤
        pderiv4 0 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 0) z +
          pderiv4 2 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 2) z +
          pderiv4 3 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 3) z) := by
  classical
  have hstrip_7 : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi ∧
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) ∧
        (|pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K) ∧
        (screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) ∧
        ((∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) z| +
            |pderiv4 2 (fun w => H.b_shift w a) z| +
            |pderiv4 3 (fun w => H.b_shift w a) z|)) ≤ C_K) := by
    intro z h0 h1 h23
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, _⟩ := hstrip_full z h0 h1 h23
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨C_vel, hC_vel_pos, hvel⟩ :=
    dnScreenLift_koszul_bounds4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth
      hM_near hpull_metric hpos_time hδ_u_pos hδ_θ_pos hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
      hbT_lo_pos hbT_lh hstrip_7
  obtain ⟨C_div, hC_div_pos, hdiv_raw⟩ :=
    dnCurrentU4_div_lower_bound4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth
      hM_near hpull_metric hpos_time hδ_u_pos hδ_θ_pos hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
      hbT_lo_pos hbT_lh hstrip_full
  obtain ⟨hbox_cd, hbox_Icc, hbox_one, hbox_supp, C_box, hC_box_nn, hbox_pd⟩ :=
    dnBoxCutoffUTheta4_properties (u_0 := u_0) (θ_0 := θ_0) hδ_u_pos hδ_θ_pos
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have hbT_hi_pos : 0 < bT_hi := lt_of_lt_of_le hbT_lo_pos hbT_lh
  let ρ_hi : ℝ := 4 * Ω_hi ^ 2 * γ_hi
  let B_S : ℝ := (1 + C_K) * (1 + C_vel)
  let C_extra : ℝ := 2 * ρ_hi * C_div * B_S * C_box
  let C_bdiv : ℝ := C_div + C_extra
  have hρ_hi_nn : 0 ≤ ρ_hi := by dsimp [ρ_hi]; positivity
  have hB_S_nn : 0 ≤ B_S :=
    mul_nonneg (add_nonneg zero_le_one hC_K_nn) (add_nonneg zero_le_one hC_vel_pos.le)
  have hC_extra_nn : 0 ≤ C_extra :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hρ_hi_nn) hC_div_pos.le) hB_S_nn)
      hC_box_nn
  have hC_bdiv_pos : 0 < C_bdiv := add_pos_of_pos_of_nonneg hC_div_pos hC_extra_nn
  refine ⟨C_bdiv, hC_bdiv_pos, ?_⟩
  intro χ_y y hχ_cd hyU hχ_nn hχ_le1 z Wb inWin
  have hχ_d : DifferentiableAt ℝ χ_y y := (hχ_cd.differentiable (by simp)) y
  have hbox_d : DifferentiableAt ℝ (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z :=
    (hbox_cd.differentiable (by simp)) z
  have hz1 : z 1 ∈ Set.Ioo (-H.V_0) 0 := by
    have ht := hΦ_targ ⟨y, hyU, rfl⟩; rw [H.htarget_eq] at ht; exact ht.2.1
  have hMV_nn : 0 ≤ H.M_V (z 1) := by linarith [H.hM_V_ge_one (z 1) hz1]
  have hdg_nn := chartMetricDerivSumPub4_nonneg g_chart y
  have hsumχ_nn : 0 ≤ ∑ μ : Fin 4, |pderiv4 μ χ_y y| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have herr_nn : 0 ≤ (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
      (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
      H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) :=
    add_nonneg (mul_nonneg (add_nonneg zero_le_one hsumχ_nn)
      (add_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hdg_nn))
      (div_nonneg hMV_nn (Real.sqrt_nonneg _))
  have hwin_q : inWin → 0 ≤ dnBoostQ4 H Φ Φ_inv z ∧
      dnBoostQ4 H Φ Φ_inv z ≤ C_bdiv * pderiv4 0 (fun w => Φ w 0) y := by
    intro hw
    obtain ⟨hq_nn, _, _, _, _, _, _, hq_le_v0, _, _⟩ :=
      hdiv_raw χ_y y hyU hχ_d hχ_nn hχ_le1 hw.1 hw.2.1
    exact ⟨hq_nn, (hq_le_v0 hw.2.2).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C_bdiv]; linarith only [hC_extra_nn])
        (hpos_time y hyU).1.le)⟩
  by_cases hin3 : z 0 ∈ Set.Ioo (u_0 - (5 / 2 : ℝ) * δ_u) (u_0 + (5 / 2 : ℝ) * δ_u) ∧
      (z 2, z 3) ∈ Metric.ball θ_0 ((7 / 4 : ℝ) * δ_θ)
  · have hz0_3 : z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) :=
      ⟨by linarith only [hin3.1.1, hδ_u_pos], by linarith only [hin3.1.2, hδ_u_pos]⟩
    have hz23_3 : (z 2, z 3) ∈ Metric.closedBall θ_0 (3 * δ_θ) :=
      Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos])) hin3.2
    obtain ⟨hq_nn, hN_nn, hsh_le, hW_nn, hW_hi, hW_lo, hXi_b, _, hWU_d, hdiv_z⟩ :=
      hdiv_raw χ_y y hyU hχ_d hχ_nn hχ_le1 hz0_3 hz23_3
    obtain ⟨_, hZ_b, _, _, _⟩ := hvel y hyU hz0_3 hz23_3
    let W := dnWeightW4 H Φ Φ_inv χ_y bT_lo bT_hi
    have hWb_nn : 0 ≤ Wb z := mul_nonneg (hbox_Icc z).1 hW_nn
    have hWb_hi : Wb z ≤ 4 * Ω_hi ^ 2 * γ_hi := by
      calc dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z * W z
          ≤ 1 * (4 * Ω_hi ^ 2 * γ_hi) := mul_le_mul (hbox_Icc z).2 hW_hi hW_nn zero_le_one
        _ = 4 * Ω_hi ^ 2 * γ_hi := one_mul _
    have hWb_supp : Wb z ≠ 0 →
        z 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ) ∧
        0 ≤ dnBoostQ4 H Φ Φ_inv z ∧
        0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z) ∧
        1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
          C_bdiv * Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) ∧
        (∀ A : Fin 2, |dnCoeffXi4 H Φ Φ_inv z A| ≤ C_bdiv) := by
      intro hne
      have hb_ne : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z ≠ 0 :=
        fun h0 => hne (by dsimp [Wb, dnBoxedWeightW4]; rw [h0, zero_mul])
      obtain ⟨hs0, hs23⟩ := hbox_supp z hb_ne
      refine ⟨hs0, hs23, hq_nn, hN_nn,
        hsh_le.trans (mul_le_mul_of_nonneg_right (by dsimp [C_bdiv]; linarith only [hC_extra_nn])
          (Real.sqrt_nonneg _)),
        fun A => (hXi_b A).trans (by dsimp [C_bdiv]; linarith only [hC_extra_nn])⟩
    have hWb_lo : χ_y y = 1 → z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) →
        (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ →
        dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc bT_lo bT_hi →
        2 * Ω_lo ^ 2 * γ_lo ≤ Wb z := by
      intro hχ1 h0 h23 hbT
      dsimp [Wb, dnBoxedWeightW4]
      rw [hbox_one z h0 h23, one_mul]
      exact hW_lo hχ1 hbT
    refine ⟨hWb_nn, hWb_hi, hWb_supp, hWb_lo, hwin_q, ?_⟩
    have hpd_Wb : ∀ α : Fin 4,
        pderiv4 α (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w α) z =
          pderiv4 α (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z *
              (W z * dnCurrentU4 H Φ Φ_inv z α) +
            dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z *
              pderiv4 α (fun w => W w * dnCurrentU4 H Φ Φ_inv w α) z := by
      intro α
      have heq : (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w α) =
          fun w => dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w * (W w * dnCurrentU4 H Φ Φ_inv w α) := by
        ext w; dsimp [Wb, dnBoxedWeightW4]; ring
      rw [heq]
      exact pderiv4_mul hbox_d (hWU_d α) α
    rw [hpd_Wb 0, hpd_Wb 2, hpd_Wb 3]
    have hdiv_z' :
        W z * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) -
          C_div *
            (if dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) then
              (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
                (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
              H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))
            else 0) ≤
        pderiv4 0 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 0) z +
          pderiv4 2 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 2) z +
          pderiv4 3 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 3) z := hdiv_z
    clear hdiv_z; rename' hdiv_z' => hdiv_z
    by_cases hbT_in : dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)
    · have hinW : inWin := ⟨hz0_3, hz23_3, hbT_in⟩
      simp only [hinW, ↓reduceIte]
      simp only [hbT_in, ↓reduceIte] at hdiv_z
      have hm_box := mul_le_mul_of_nonneg_left hdiv_z (hbox_Icc z).1
      have hextra_id : pderiv4 0 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z *
            (W z * dnCurrentU4 H Φ Φ_inv z 0) +
          pderiv4 2 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z *
            (W z * dnCurrentU4 H Φ Φ_inv z 2) +
          pderiv4 3 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z *
            (W z * dnCurrentU4 H Φ Φ_inv z 3) =
          W z * (∑ A : Fin 2, dnCoeffXi4 H Φ Φ_inv z A *
            dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A)
              (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z) := by
        have hp1_box := (hbox_pd z).1
        unfold dnCurrentU4 dirDeriv4
        simp only [Fin.sum_univ_four, Fin.sum_univ_two, hp1_box, mul_zero]
        ring
      have hextra_b : |pderiv4 0 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z *
            (W z * dnCurrentU4 H Φ Φ_inv z 0) +
          pderiv4 2 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z *
            (W z * dnCurrentU4 H Φ Φ_inv z 2) +
          pderiv4 3 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z *
            (W z * dnCurrentU4 H Φ Φ_inv z 3)| ≤
          C_extra * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z)) := by
        rw [hextra_id, abs_mul, abs_of_nonneg hW_nn]
        have hb_b : |H.b_shift z 0| + |H.b_shift z 1| ≤ C_K := by
          have h0_4 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
            ⟨by linarith only [hz0_3.1, hδ_u_pos], by linarith only [hz0_3.2, hδ_u_pos]⟩
          have h23_4 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) :=
            Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) hz23_3
          exact (hstrip_7 z h0_4 hz1 h23_4).2.2.2.1
        have hA_b : ∀ A : Fin 2,
            |dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z| ≤
              B_S * C_box * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z)) := by
          intro A
          have hSA_b : ∀ α : Fin 4,
              |dnScreenLift4 H Φ Φ_inv z A α| ≤
                B_S * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z)) := by
            intro α
            have hP_b : |dnNullP4 H z α| ≤ 1 + C_K := by
              fin_cases α <;> simp [dnNullP4] <;>
                linarith [hb_b, hC_K_nn, abs_nonneg (H.b_shift z 0), abs_nonneg (H.b_shift z 1)]
            have h0 : |(if α = (if A = 0 then 2 else 3) then (1 : ℝ) else 0)| ≤ 1 := by
              split_ifs <;> norm_num
            have h1 : |dnBoostZ4 H Φ Φ_inv z A * dnNullP4 H z α| ≤
                (C_vel * Real.sqrt (dnBoostQ4 H Φ Φ_inv z)) * (1 + C_K) := by
              rw [abs_mul]; exact mul_le_mul (hZ_b A) hP_b (abs_nonneg _)
                (mul_nonneg hC_vel_pos.le (Real.sqrt_nonneg _))
            dsimp [dnScreenLift4, B_S]
            have htri := (abs_add_le _ _).trans (add_le_add h0 h1)
            have hcv_nn : 0 ≤ (1 + C_K) * C_vel :=
              mul_nonneg (add_nonneg zero_le_one hC_K_nn) hC_vel_pos.le
            have hsq_nn : 0 ≤ (1 + C_K) * Real.sqrt (dnBoostQ4 H Φ Φ_inv z) :=
              mul_nonneg (add_nonneg zero_le_one hC_K_nn) (Real.sqrt_nonneg _)
            linarith only [htri, hC_K_nn, hcv_nn, hsq_nn]
          unfold dirDeriv4
          calc |∑ α : Fin 4, dnScreenLift4 H Φ Φ_inv z A α *
                pderiv4 α (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z|
              ≤ ∑ α : Fin 4, |dnScreenLift4 H Φ Φ_inv z A α *
                  pderiv4 α (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ α : Fin 4, (B_S * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z))) *
                  |pderiv4 α (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z| := by
                refine Finset.sum_le_sum fun α _ => ?_
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hSA_b α) (abs_nonneg _)
            _ = (B_S * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z))) *
                  (∑ α : Fin 4, |pderiv4 α (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z|) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (B_S * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z))) * C_box :=
                mul_le_mul_of_nonneg_left (hbox_pd z).2
                  (mul_nonneg hB_S_nn (add_nonneg zero_le_one (Real.sqrt_nonneg _)))
            _ = B_S * C_box * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z)) := by ring
        have hsum2 : |∑ A : Fin 2, dnCoeffXi4 H Φ Φ_inv z A *
            dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z| ≤
            2 * C_div * (B_S * C_box * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z))) := by
          rw [Fin.sum_univ_two]
          have m : ∀ A : Fin 2,
              |dnCoeffXi4 H Φ Φ_inv z A *
                dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z| ≤
                C_div * (B_S * C_box * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z))) := by
            intro A; rw [abs_mul]
            exact mul_le_mul (hXi_b A) (hA_b A) (abs_nonneg _) hC_div_pos.le
          have htri := (abs_add_le _ _).trans (add_le_add (m 0) (m 1))
          linarith only [htri]
        calc W z * |∑ A : Fin 2, dnCoeffXi4 H Φ Φ_inv z A *
              dirDeriv4 (dnScreenLift4 H Φ Φ_inv z A) (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z|
            ≤ ρ_hi * (2 * C_div * (B_S * C_box * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z)))) :=
              mul_le_mul hW_hi hsum2 (abs_nonneg _) hρ_hi_nn
          _ = C_extra * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z)) := by dsimp [C_extra]; ring
      have hn_ex := neg_le_abs (pderiv4 0 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z *
          (W z * dnCurrentU4 H Φ Φ_inv z 0) +
        pderiv4 2 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z *
          (W z * dnCurrentU4 H Φ Φ_inv z 2) +
        pderiv4 3 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z *
          (W z * dnCurrentU4 H Φ Φ_inv z 3))
      have hbox_err : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z * (C_div *
          ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
            (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
          H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)))) ≤
          C_div * ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
            (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
          H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))) := by
        calc dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z * (C_div * _)
            ≤ 1 * (C_div * _) :=
              mul_le_mul_of_nonneg_right (hbox_Icc z).2 (mul_nonneg hC_div_pos.le herr_nn)
          _ = C_div * _ := one_mul _
      have hex_le : C_extra * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z)) ≤
          C_extra * ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
            (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
          H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))) := by
        apply mul_le_mul_of_nonneg_left _ hC_extra_nn
        have h1 : 1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) ≤
            1 * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) := by
          linarith only [hdg_nn]
        have h2 : 1 * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) ≤
            (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
              (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) :=
          mul_le_mul_of_nonneg_right (by linarith only [hsumχ_nn])
            (add_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hdg_nn)
        have hrat : 0 ≤ H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) :=
          div_nonneg hMV_nn (Real.sqrt_nonneg _)
        linarith only [h1, h2, hrat]
      have hWb_eq : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z *
          (W z * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z))) =
          Wb z * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) := by
        dsimp [Wb, dnBoxedWeightW4]; ring
      have hrhs_dist : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z *
          (pderiv4 0 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 0) z +
            pderiv4 2 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 2) z +
            pderiv4 3 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 3) z) =
          dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z *
            pderiv4 0 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 0) z +
          dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z *
            pderiv4 2 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 2) z +
          dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z *
            pderiv4 3 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 3) z := by ring
      rw [mul_sub, hWb_eq, hrhs_dist] at hm_box
      dsimp [C_bdiv]
      linarith only [hm_box, hbox_err, hn_ex, hextra_b, hex_le]
    · have hnotW : ¬ inWin := fun hw => hbT_in hw.2.2
      simp only [hnotW, ↓reduceIte]
      have hout : dnLapseBT4 H Φ Φ_inv z ≤ bT_lo / 2 ∨ 2 * bT_hi ≤ dnLapseBT4 H Φ Φ_inv z := by
        by_cases h1 : dnLapseBT4 H Φ Φ_inv z ≤ bT_lo / 2
        · exact Or.inl h1
        · exact Or.inr (le_of_not_gt fun h2 => hbT_in ⟨le_of_not_ge h1, le_of_lt h2⟩)
      have hcut0 := (boostWindowCutoff4_and_deriv_eq_zero_outside hbT_lo_pos hbT_hi_pos hout).1
      have hW0 : W z = 0 := by dsimp [W, dnWeightW4]; rw [hcut0]; ring
      have hWb0 : Wb z = 0 := by
        change dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z * W z = 0
        rw [hW0, mul_zero]
      simp only [hbT_in, ↓reduceIte] at hdiv_z
      rw [hW0, zero_mul, zero_div, mul_zero, sub_zero] at hdiv_z
      have hm_box := mul_nonneg (hbox_Icc z).1 hdiv_z
      have hrhs_dist : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z *
          (pderiv4 0 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 0) z +
            pderiv4 2 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 2) z +
            pderiv4 3 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 3) z) =
          dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z *
            pderiv4 0 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 0) z +
          dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z *
            pderiv4 2 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 2) z +
          dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z *
            pderiv4 3 (fun w => W w * dnCurrentU4 H Φ Φ_inv w 3) z := by ring
      rw [hrhs_dist] at hm_box
      rw [hWb0, hW0]
      simp only [zero_mul, zero_div, mul_zero, sub_zero, zero_add]
      linarith only [hm_box]
  · have hbox_ev0 : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      have hop : IsOpen ({w : Vec4 | w 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
          (w 2, w 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ)}ᶜ) := by
        rw [isOpen_compl_iff]
        exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
          (Metric.isClosed_closedBall.preimage
            ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.prodMk
              (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous))
      have hz_mem : z ∈ {w : Vec4 | w 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
          (w 2, w 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ)}ᶜ := by
        rintro ⟨h0, h23⟩
        apply hin3
        refine ⟨⟨by linarith only [h0.1, hδ_u_pos], by linarith only [h0.2, hδ_u_pos]⟩, ?_⟩
        exact (Metric.closedBall_subset_ball (by linarith only [hδ_θ_pos])) h23
      filter_upwards [hop.mem_nhds hz_mem] with w hw
      by_contra hne
      exact hw (hbox_supp w hne)
    have hWb_ev0 : ∀ α : Fin 4,
        (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w α) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      intro α
      filter_upwards [hbox_ev0] with w hw
      dsimp [Wb, dnBoxedWeightW4]; rw [hw, zero_mul, zero_mul]
    have hWb0 : Wb z = 0 := by
      dsimp [Wb, dnBoxedWeightW4]; rw [hbox_ev0.self_of_nhds, zero_mul]
    have hpd0 : ∀ α : Fin 4, pderiv4 α (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w α) z = 0 := by
      intro α; rw [pderiv4_eq_of_eventuallyEq (hWb_ev0 α) α, pderiv4_const]
    refine ⟨by rw [hWb0], by rw [hWb0]; positivity,
      fun hne => absurd hWb0 hne, ?_, hwin_q, ?_⟩
    · intro _ h0 h23 _
      exfalso; apply hin3
      refine ⟨⟨by linarith only [h0.1, hδ_u_pos], by linarith only [h0.2, hδ_u_pos]⟩,
        (Metric.closedBall_subset_ball (by linarith only [hδ_θ_pos])) h23⟩
    · rw [hpd0 0, hpd0 2, hpd0 3, hWb0]
      simp only [zero_mul, zero_div, zero_sub, add_zero]
      by_cases hw : inWin
      · simp only [hw, ↓reduceIte]
        exact neg_nonpos.mpr (mul_nonneg hC_bdiv_pos.le herr_nn)
      · simp only [hw, ↓reduceIte]; norm_num

/-- **3D Constant-`V` Slice Rademacher Integration by Parts (`slice_rademacher_ibp_null_cancel3`):**
On a constant-`V` slice `O_V ⊆ ℝ × (ℝ × ℝ)` containing a compact support set `K_supp ⊆ O_V`,
integrating the tangential coordinate divergence `∂_u(W U⁰) + ∂_{θ¹}(W U²) + ∂_{θ²}(W U³)` against
a Lipschitz function `f : ℝ × (ℝ × ℝ) → ℝ` that is invariant along `P = (1, b_shift)` on `K_supp`
kills the `Z_A P` part of `dnCurrentU4` identically and bounds the integral by
`C_f * ∫_{O_V} |W| * (|ξ⁰| + |ξ¹|)`. -/
lemma slice_rademacher_ibp_null_cancel3
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T) (Φ Φ_inv : Vec4 → Vec4)
    (W_fn : Vec4 → ℝ) (V : ℝ)
    {O_V K_supp : Set (ℝ × (ℝ × ℝ))}
    (hOV_open : IsOpen O_V) (hK_comp : IsCompact K_supp) (hK_sub : K_supp ⊆ O_V)
    {C_f : ℝ≥0} {f : (ℝ × (ℝ × ℝ)) → ℝ} (hf_lip : LipschitzWith C_f f)
    (hWU_cd : ∀ α : Fin 4, ∀ x ∈ O_V,
      ContDiffAt ℝ 1 (fun w => W_fn w * dnCurrentU4 H Φ Φ_inv w α) (mkNullVec4 x.1 V x.2))
    (hW_cont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => W_fn (mkNullVec4 x.1 V x.2)) O_V)
    (hXi_cont : ∀ A : Fin 2,
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dnCoeffXi4 H Φ Φ_inv (mkNullVec4 x.1 V x.2) A) O_V)
    (hW_zero_out : ∀ x ∈ O_V, x ∉ K_supp → W_fn (mkNullVec4 x.1 V x.2) = 0)
    (hP_inv : ∀ x ∈ K_supp,
      let z := mkNullVec4 x.1 V x.2
      lineDeriv ℝ f x (1, (H.b_shift z 0, H.b_shift z 1)) = 0) :
    let ι_V : (ℝ × (ℝ × ℝ)) → Vec4 := fun x => mkNullVec4 x.1 V x.2
    let div_slice : (ℝ × (ℝ × ℝ)) → ℝ := fun x =>
      pderiv4 0 (fun w => W_fn w * dnCurrentU4 H Φ Φ_inv w 0) (ι_V x) +
      pderiv4 2 (fun w => W_fn w * dnCurrentU4 H Φ Φ_inv w 2) (ι_V x) +
      pderiv4 3 (fun w => W_fn w * dnCurrentU4 H Φ Φ_inv w 3) (ι_V x)
    IntegrableOn (fun x => div_slice x * f x) O_V ∧
    |∫ x in O_V, div_slice x * f x| ≤
      (C_f : ℝ) * ∫ x in O_V,
        |W_fn (ι_V x)| *
          (|dnCoeffXi4 H Φ Φ_inv (ι_V x) 0| + |dnCoeffXi4 H Φ Φ_inv (ι_V x) 1|) := by
  classical
  intro ι_V div_slice
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × (ℝ × ℝ))) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  -- Affine slice embedding ι_V x = mkNullVec4 0 V (0, 0) + L_slice x
  let L_slice : (ℝ × (ℝ × ℝ)) →L[ℝ] Vec4 :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (basisVec4 0) +
    ContinuousLinearMap.smulRight
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (basisVec4 2) +
    ContinuousLinearMap.smulRight
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (basisVec4 3)
  have hι_eq : ι_V = fun x => mkNullVec4 0 V (0, 0) + L_slice x := by
    ext x i
    fin_cases i <;> simp [ι_V, L_slice, mkNullVec4_apply, basisVec4_apply]
  have hι_cd : ContDiff ℝ 1 ι_V := by
    rw [hι_eq]; exact contDiff_const.add L_slice.contDiff
  have hι_fd : ∀ x : ℝ × (ℝ × ℝ), HasFDerivAt ι_V L_slice x := by
    intro x; rw [hι_eq]
    simpa using (hasFDerivAt_const (mkNullVec4 0 V (0, 0)) x).fun_add (L_slice.hasFDerivAt (x := x))
  let v0 : ℝ × (ℝ × ℝ) := (1, (0, 0))
  let v2 : ℝ × (ℝ × ℝ) := (0, (1, 0))
  let v3 : ℝ × (ℝ × ℝ) := (0, (0, 1))
  have hLv0 : L_slice v0 = basisVec4 0 := by
    ext i; fin_cases i <;> simp [L_slice, v0, basisVec4_apply]
  have hLv2 : L_slice v2 = basisVec4 2 := by
    ext i; fin_cases i <;> simp [L_slice, v2, basisVec4_apply]
  have hLv3 : L_slice v3 = basisVec4 3 := by
    ext i; fin_cases i <;> simp [L_slice, v3, basisVec4_apply]
  -- Zero-extended C^1_c functions G α on ℝ × (ℝ × ℝ)
  let G : Fin 4 → (ℝ × (ℝ × ℝ)) → ℝ := fun α x =>
    if x ∈ O_V then W_fn (ι_V x) * dnCurrentU4 H Φ Φ_inv (ι_V x) α else 0
  have hG_out : ∀ α : Fin 4, ∀ x ∉ K_supp, G α x = 0 := by
    intro α x hxK
    dsimp [G]
    by_cases hxO : x ∈ O_V
    · simp only [hxO, ↓reduceIte]; dsimp [ι_V]; rw [hW_zero_out x hxO hxK, zero_mul]
    · simp only [hxO, ↓reduceIte]
  have hG_ev_out : ∀ α : Fin 4, ∀ x ∉ K_supp, G α =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    intro α x hxK
    filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact hG_out α y hy
  have hG_ev_in : ∀ α : Fin 4, ∀ x ∈ O_V,
      G α =ᶠ[𝓝 x] fun y => W_fn (ι_V y) * dnCurrentU4 H Φ Φ_inv (ι_V y) α := by
    intro α x hxO
    filter_upwards [hOV_open.mem_nhds hxO] with y hy
    dsimp [G]; simp only [hy, ↓reduceIte]
  have hG_cd : ∀ α : Fin 4, ContDiff ℝ 1 (G α) := by
    intro α
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxO : x ∈ O_V
    · have h1 : ContDiffAt ℝ 1 (fun w => W_fn w * dnCurrentU4 H Φ Φ_inv w α) (ι_V x) :=
        hWU_cd α x hxO
      exact (h1.comp x hι_cd.contDiffAt).congr_of_eventuallyEq (hG_ev_in α x hxO)
    · have hxK : x ∉ K_supp := fun hk => hxO (hK_sub hk)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hG_ev_out α x hxK)
  have hG_comp : ∀ α : Fin 4, HasCompactSupport (G α) := by
    intro α
    refine HasCompactSupport.of_support_subset_isCompact hK_comp ?_
    intro x hx
    by_contra hxK
    exact hx (hG_out α x hxK)
  have hG_fderiv_in : ∀ x ∈ O_V,
      fderiv ℝ (G 0) x v0 = pderiv4 0 (fun w => W_fn w * dnCurrentU4 H Φ Φ_inv w 0) (ι_V x) ∧
      fderiv ℝ (G 2) x v2 = pderiv4 2 (fun w => W_fn w * dnCurrentU4 H Φ Φ_inv w 2) (ι_V x) ∧
      fderiv ℝ (G 3) x v3 = pderiv4 3 (fun w => W_fn w * dnCurrentU4 H Φ Φ_inv w 3) (ι_V x) := by
    intro x hxO
    have hd : ∀ α : Fin 4,
        HasFDerivAt (G α)
          ((fderiv ℝ (fun w => W_fn w * dnCurrentU4 H Φ Φ_inv w α) (ι_V x)).comp L_slice) x := by
      intro α
      have h1 : ContDiffAt ℝ 1 (fun w => W_fn w * dnCurrentU4 H Φ Φ_inv w α) (ι_V x) :=
        hWU_cd α x hxO
      have h2 := (h1.differentiableAt one_ne_zero).hasFDerivAt.comp x (hι_fd x)
      exact h2.congr_of_eventuallyEq (hG_ev_in α x hxO)
    refine ⟨?_, ?_, ?_⟩
    · rw [(hd 0).fderiv, ContinuousLinearMap.comp_apply, hLv0]; rfl
    · rw [(hd 2).fderiv, ContinuousLinearMap.comp_apply, hLv2]; rfl
    · rw [(hd 3).fderiv, ContinuousLinearMap.comp_apply, hLv3]; rfl
  have hG_fderiv_outK : ∀ (α : Fin 4) (v : ℝ × (ℝ × ℝ)), ∀ x ∉ K_supp, fderiv ℝ (G α) x v = 0 := by
    intro α v x hxK
    have hd : HasFDerivAt (G α) (0 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (hG_ev_out α x hxK)
    rw [hd.fderiv]; simp
  have hG_fderiv_out : ∀ (α : Fin 4) (v : ℝ × (ℝ × ℝ)), ∀ x ∉ O_V, fderiv ℝ (G α) x v = 0 :=
    fun α v x hxO => hG_fderiv_outK α v x fun hk => hxO (hK_sub hk)
  -- Each term (fderiv ℝ (G α) x v_α) * f x is continuous with compact support!
  have hterm_int : ∀ (α : Fin 4) (v : ℝ × (ℝ × ℝ)),
      Integrable (fun x => fderiv ℝ (G α) x v * f x) volume := by
    intro α v
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (((hG_cd α).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hf_lip.continuous
    · refine HasCompactSupport.of_support_subset_isCompact hK_comp ?_
      intro x hx
      by_contra hxK
      exact hx (by dsimp; rw [hG_fderiv_outK α v x hxK, zero_mul])
  have hind_eq : O_V.indicator (fun x => div_slice x * f x) =
      fun x => (fderiv ℝ (G 0) x v0 + fderiv ℝ (G 2) x v2 + fderiv ℝ (G 3) x v3) * f x := by
    ext x
    by_cases hxO : x ∈ O_V
    · obtain ⟨e0, e2, e3⟩ := hG_fderiv_in x hxO
      rw [Set.indicator_of_mem hxO, e0, e2, e3]
    · rw [Set.indicator_of_notMem hxO, hG_fderiv_out 0 v0 x hxO,
        hG_fderiv_out 2 v2 x hxO, hG_fderiv_out 3 v3 x hxO]
      ring
  have hdiv_int_all : Integrable
      (fun x => (fderiv ℝ (G 0) x v0 + fderiv ℝ (G 2) x v2 + fderiv ℝ (G 3) x v3) * f x) volume := by
    have heq : (fun x => (fderiv ℝ (G 0) x v0 + fderiv ℝ (G 2) x v2 + fderiv ℝ (G 3) x v3) * f x) =
        fun x => fderiv ℝ (G 0) x v0 * f x + fderiv ℝ (G 2) x v2 * f x +
          fderiv ℝ (G 3) x v3 * f x := by ext x; ring
    rw [heq]
    exact ((hterm_int 0 v0).add (hterm_int 2 v2)).add (hterm_int 3 v3)
  have hdiv_int_OV : IntegrableOn (fun x => div_slice x * f x) O_V :=
    (integrable_indicator_iff hOV_open.measurableSet).mp (hind_eq ▸ hdiv_int_all)
  refine ⟨hdiv_int_OV, ?_⟩
  -- Apply Rademacher IBP to (G 0, v0), (G 2, v2), (G 3, v3)
  have hibp_one : ∀ (α : Fin 4) (v : ℝ × (ℝ × ℝ)),
      ∫ x, fderiv ℝ (G α) x v * f x = -(∫ x, lineDeriv ℝ f x v * G α x) := by
    intro α v
    obtain ⟨D_α, hG_lip⟩ :=
      ContDiff.lipschitzWith_of_hasCompactSupport (hG_comp α) (hG_cd α) one_ne_zero
    have heq := hf_lip.integral_lineDeriv_mul_eq
      (μ := (volume : Measure (ℝ × (ℝ × ℝ)))) hG_lip (hG_comp α) v
    have hrhs : (fun x => lineDeriv ℝ (G α) x (-v) * f x) =
        fun x => -(fderiv ℝ (G α) x v * f x) := by
      ext x
      rw [((hG_cd α).differentiable one_ne_zero x).lineDeriv_eq_fderiv, map_neg, neg_mul]
    rw [hrhs, integral_neg] at heq
    linarith only [heq]
  have hint_lhs : ∫ x in O_V, div_slice x * f x =
      -((∫ x, lineDeriv ℝ f x v0 * G 0 x) +
        (∫ x, lineDeriv ℝ f x v2 * G 2 x) +
        (∫ x, lineDeriv ℝ f x v3 * G 3 x)) := by
    rw [← integral_indicator hOV_open.measurableSet, hind_eq]
    have hsplit : (fun x => (fderiv ℝ (G 0) x v0 + fderiv ℝ (G 2) x v2 + fderiv ℝ (G 3) x v3) * f x) =
        fun x => (fderiv ℝ (G 0) x v0 * f x + fderiv ℝ (G 2) x v2 * f x) +
          fderiv ℝ (G 3) x v3 * f x := by ext x; ring
    have h12 := integral_add (hterm_int 0 v0) (hterm_int 2 v2)
    have h123 := integral_add ((hterm_int 0 v0).add (hterm_int 2 v2)) (hterm_int 3 v3)
    dsimp only [Pi.add_apply] at h12 h123
    rw [hsplit, h123, h12, hibp_one 0 v0, hibp_one 2 v2, hibp_one 3 v3]
    ring
  have hld_int : ∀ (α : Fin 4) (v : ℝ × (ℝ × ℝ)),
      Integrable (fun x => lineDeriv ℝ f x v * G α x) volume := by
    intro α v
    have hG_i : Integrable (G α) volume :=
      ((hG_cd α).continuous).integrable_of_hasCompactSupport (hG_comp α)
    have hld_meas : AEStronglyMeasurable (fun x => lineDeriv ℝ f x v)
        (volume : Measure (ℝ × (ℝ × ℝ))) :=
      (hf_lip.locallyIntegrable_lineDeriv
        (μ := (volume : Measure (ℝ × (ℝ × ℝ)))) v).aestronglyMeasurable
    refine ((hG_i.norm).const_mul ((C_f : ℝ) * ‖v‖)).mono'
      (hld_meas.mul ((hG_cd α).continuous.aestronglyMeasurable)) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_lineDeriv_le_of_lipschitz ℝ hf_lip) (norm_nonneg _)
  have hld12 := integral_add (hld_int 0 v0) (hld_int 2 v2)
  have hld123 := integral_add ((hld_int 0 v0).add (hld_int 2 v2)) (hld_int 3 v3)
  dsimp only [Pi.add_apply] at hld12 hld123
  rw [hint_lhs, ← hld12, ← hld123, abs_neg]
  -- Pointwise a.e. cancellation of the (1, b_shift) component via Rademacher differentiability
  let rhs_dom : (ℝ × (ℝ × ℝ)) → ℝ :=
    O_V.indicator fun x =>
      (C_f : ℝ) * (|W_fn (ι_V x)| *
        (|dnCoeffXi4 H Φ Φ_inv (ι_V x) 0| + |dnCoeffXi4 H Φ Φ_inv (ι_V x) 1|))
  have hae_bound : ∀ᵐ x ∂(volume : Measure (ℝ × (ℝ × ℝ))),
      ‖(lineDeriv ℝ f x v0 * G 0 x + lineDeriv ℝ f x v2 * G 2 x) +
        lineDeriv ℝ f x v3 * G 3 x‖ ≤ rhs_dom x := by
    filter_upwards [hf_lip.ae_differentiableAt (μ := (volume : Measure (ℝ × (ℝ × ℝ))))] with x hfx_d
    rw [Real.norm_eq_abs]
    by_cases hxK : x ∈ K_supp
    · have hxO : x ∈ O_V := hK_sub hxK
      dsimp [G, rhs_dom]
      rw [Set.indicator_of_mem hxO]
      simp only [hxO, ↓reduceIte]
      let z := ι_V x
      have hld_eq : ∀ v : ℝ × (ℝ × ℝ), lineDeriv ℝ f x v = fderiv ℝ f x v :=
        fun v => hfx_d.lineDeriv_eq_fderiv
      have hP0 : fderiv ℝ f x (1, (H.b_shift z 0, H.b_shift z 1)) = 0 := by
        rw [← hld_eq]; exact hP_inv x hxK
      have hv_decomp : ((1 : ℝ), (H.b_shift z 0, H.b_shift z 1)) =
          v0 + H.b_shift z 0 • v2 + H.b_shift z 1 • v3 := by
        ext <;> simp [v0, v2, v3]
      have hlin0 : fderiv ℝ f x v0 + H.b_shift z 0 * fderiv ℝ f x v2 +
          H.b_shift z 1 * fderiv ℝ f x v3 = 0 := by
        rw [hv_decomp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hP0
        exact hP0
      have halg : (lineDeriv ℝ f x v0 * (W_fn z * dnCurrentU4 H Φ Φ_inv z 0) +
            lineDeriv ℝ f x v2 * (W_fn z * dnCurrentU4 H Φ Φ_inv z 2)) +
          lineDeriv ℝ f x v3 * (W_fn z * dnCurrentU4 H Φ Φ_inv z 3) =
          W_fn z * ((dnCoeffXi4 H Φ Φ_inv z 0 * dnBoostZ4 H Φ Φ_inv z 0 +
              dnCoeffXi4 H Φ Φ_inv z 1 * dnBoostZ4 H Φ Φ_inv z 1) *
              (fderiv ℝ f x v0 + H.b_shift z 0 * fderiv ℝ f x v2 +
                H.b_shift z 1 * fderiv ℝ f x v3) +
            (dnCoeffXi4 H Φ Φ_inv z 0 * lineDeriv ℝ f x v2 +
              dnCoeffXi4 H Φ Φ_inv z 1 * lineDeriv ℝ f x v3)) := by
        rw [hld_eq v0, hld_eq v2, hld_eq v3]
        unfold dnCurrentU4 dnScreenLift4 dnNullP4
        simp only [Fin.sum_univ_two]
        dsimp; ring
      rw [halg, hlin0, mul_zero, zero_add]
      have hv2_norm : ‖v2‖ = 1 := by
        dsimp [v2]; simp
      have hv3_norm : ‖v3‖ = 1 := by
        dsimp [v3]; simp
      have hb2 : |lineDeriv ℝ f x v2| ≤ (C_f : ℝ) := by
        have h := (norm_lineDeriv_le_of_lipschitz ℝ hf_lip :
          ‖lineDeriv ℝ f x v2‖ ≤ (C_f : ℝ) * ‖v2‖)
        rwa [Real.norm_eq_abs, hv2_norm, mul_one] at h
      have hb3 : |lineDeriv ℝ f x v3| ≤ (C_f : ℝ) := by
        have h := (norm_lineDeriv_le_of_lipschitz ℝ hf_lip :
          ‖lineDeriv ℝ f x v3‖ ≤ (C_f : ℝ) * ‖v3‖)
        rwa [Real.norm_eq_abs, hv3_norm, mul_one] at h
      rw [abs_mul]
      have hinner : |dnCoeffXi4 H Φ Φ_inv z 0 * lineDeriv ℝ f x v2 +
          dnCoeffXi4 H Φ Φ_inv z 1 * lineDeriv ℝ f x v3| ≤
          (C_f : ℝ) * (|dnCoeffXi4 H Φ Φ_inv z 0| + |dnCoeffXi4 H Φ Φ_inv z 1|) := by
        have m0 : |dnCoeffXi4 H Φ Φ_inv z 0 * lineDeriv ℝ f x v2| ≤
            |dnCoeffXi4 H Φ Φ_inv z 0| * (C_f : ℝ) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)
        have m1 : |dnCoeffXi4 H Φ Φ_inv z 1 * lineDeriv ℝ f x v3| ≤
            |dnCoeffXi4 H Φ Φ_inv z 1| * (C_f : ℝ) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb3 (abs_nonneg _)
        have htri := (abs_add_le _ _).trans (add_le_add m0 m1)
        linarith only [htri]
      calc |W_fn z| * |dnCoeffXi4 H Φ Φ_inv z 0 * lineDeriv ℝ f x v2 +
              dnCoeffXi4 H Φ Φ_inv z 1 * lineDeriv ℝ f x v3|
          ≤ |W_fn z| * ((C_f : ℝ) *
              (|dnCoeffXi4 H Φ Φ_inv z 0| + |dnCoeffXi4 H Φ Φ_inv z 1|)) :=
            mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
        _ = (C_f : ℝ) * (|W_fn z| *
              (|dnCoeffXi4 H Φ Φ_inv z 0| + |dnCoeffXi4 H Φ Φ_inv z 1|)) := by ring
    · rw [hG_out 0 x hxK, hG_out 2 x hxK, hG_out 3 x hxK,
        mul_zero, mul_zero, mul_zero, add_zero, add_zero, abs_zero]
      dsimp [rhs_dom]
      by_cases hxO : x ∈ O_V
      · rw [Set.indicator_of_mem hxO, hW_zero_out x hxO hxK, abs_zero, zero_mul, mul_zero]
      · rw [Set.indicator_of_notMem hxO]
  have hrhs_int : Integrable rhs_dom volume := by
    have hrhs_eq : rhs_dom = K_supp.indicator fun x =>
        (C_f : ℝ) * (|W_fn (ι_V x)| *
          (|dnCoeffXi4 H Φ Φ_inv (ι_V x) 0| + |dnCoeffXi4 H Φ Φ_inv (ι_V x) 1|)) := by
      ext x; dsimp [rhs_dom]
      by_cases hxK : x ∈ K_supp
      · rw [Set.indicator_of_mem (hK_sub hxK), Set.indicator_of_mem hxK]
      · rw [Set.indicator_of_notMem hxK]
        by_cases hxO : x ∈ O_V
        · rw [Set.indicator_of_mem hxO, hW_zero_out x hxO hxK, abs_zero, zero_mul, mul_zero]
        · rw [Set.indicator_of_notMem hxO]
    rw [hrhs_eq, integrable_indicator_iff hK_comp.measurableSet]
    refine ContinuousOn.integrableOn_compact hK_comp ?_
    exact continuousOn_const.mul ((hW_cont.mono hK_sub).abs.mul
      (((hXi_cont 0).mono hK_sub).abs.add ((hXi_cont 1).mono hK_sub).abs))
  have hnorm_int := (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (((hld_int 0 v0).add (hld_int 2 v2)).add (hld_int 3 v3)).norm
      hrhs_int hae_bound)
  rw [Real.norm_eq_abs] at hnorm_int
  have hrhs_val : ∫ x, rhs_dom x =
      (C_f : ℝ) * ∫ x in O_V,
        |W_fn (ι_V x)| *
          (|dnCoeffXi4 H Φ Φ_inv (ι_V x) 0| + |dnCoeffXi4 H Φ Φ_inv (ι_V x) 1|) := by
    dsimp [rhs_dom]
    rw [integral_indicator hOV_open.measurableSet, integral_const_mul]
  rwa [hrhs_val] at hnorm_int

@[simp] lemma mkNullVec4_0 (u V : ℝ) (θ : ℝ × ℝ) : mkNullVec4 u V θ 0 = u :=
  (mkNullVec4_apply u V θ).1
@[simp] lemma mkNullVec4_1 (u V : ℝ) (θ : ℝ × ℝ) : mkNullVec4 u V θ 1 = V :=
  (mkNullVec4_apply u V θ).2.1
@[simp] lemma mkNullVec4_2 (u V : ℝ) (θ : ℝ × ℝ) : mkNullVec4 u V θ 2 = θ.1 :=
  (mkNullVec4_apply u V θ).2.2.1
@[simp] lemma mkNullVec4_3 (u V : ℝ) (θ : ℝ × ℝ) : mkNullVec4 u V θ 3 = θ.2 :=
  (mkNullVec4_apply u V θ).2.2.2
@[simp] lemma mkNullVec4_ofLp_0 (u V : ℝ) (θ : ℝ × ℝ) : (mkNullVec4 u V θ).ofLp 0 = u :=
  mkNullVec4_0 u V θ
@[simp] lemma mkNullVec4_ofLp_1 (u V : ℝ) (θ : ℝ × ℝ) : (mkNullVec4 u V θ).ofLp 1 = V :=
  mkNullVec4_1 u V θ
@[simp] lemma mkNullVec4_ofLp_2 (u V : ℝ) (θ : ℝ × ℝ) : (mkNullVec4 u V θ).ofLp 2 = θ.1 :=
  mkNullVec4_2 u V θ
@[simp] lemma mkNullVec4_ofLp_3 (u V : ℝ) (θ : ℝ × ℝ) : (mkNullVec4 u V θ).ofLp 3 = θ.2 :=
  mkNullVec4_3 u V θ

/-- Uniform upper bound `|(fderiv ℝ Φ y).det| ≤ (Ω_lo² γ_lo)⁻¹` on the transition Jacobian
determinant from `g_chart = (DΦ)ᵀ G_DN(Φ) (DΦ)` and `(nearlyMinkowski_det_bounds4).1`. -/
lemma transition_fderiv_det_upper_bound4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ : Vec4 → Vec4}
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    {g_chart : Sym2Field4}
    (hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hpull_metric : ∀ q ∈ U_sub, ∀ a b : Fin 4,
      g_chart q a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) q *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ q)) (H.γ_ch (Φ q)) (H.b_shift (Φ q)) α β *
          pderiv4 b (fun w => Φ w β) q)
    {Ω_lo γ_lo γ_hi : ℝ} (hΩ_lo_pos : 0 < Ω_lo) (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi)
    {y : Vec4} (hyU : y ∈ U_sub)
    (hΩ_lo : Ω_lo ≤ H.Ω_ch (Φ y))
    (hγ_b : ∀ v : Fin 2 → ℝ,
      γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * v a * v b ∧
      ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) :
    |(fderiv ℝ Φ y).det| ≤ (Ω_lo ^ 2 * γ_lo)⁻¹ := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hz_t : Φ y ∈ H.c_ch.target := hΦ_targ ⟨y, hyU, rfl⟩
  have hΦ_d : DifferentiableAt ℝ Φ y :=
    ((hΦ_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds hyU)).differentiableAt one_ne_zero
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let J_mat : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix b4 b4 (fderiv ℝ Φ y).toLinearMap
  have hJ_det : J_mat.det = (fderiv ℝ Φ y).det :=
    LinearMap.det_toMatrix b4 (fderiv ℝ Φ y).toLinearMap
  have hb4_eq : ∀ a : Fin 4, b4 a = basisVec4 a := by
    intro a; ext i
    fin_cases a <;> fin_cases i <;>
      simp [b4, basisVec4, EuclideanSpace.basisFun_apply]
  have hJ_entry : ∀ α a : Fin 4, J_mat α a = pderiv4 a (fun w => Φ w α) y := by
    intro α a
    dsimp [J_mat]
    rw [LinearMap.toMatrix_apply, hb4_eq a]
    have hrepr : b4.repr ((fderiv ℝ Φ y) (basisVec4 a)) α = ((fderiv ℝ Φ y) (basisVec4 a)) α := by
      simp [b4, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [ContinuousLinearMap.coe_coe, hrepr]
    have hp := ((coordCLM4 α).hasFDerivAt.comp y hΦ_d.hasFDerivAt).fderiv
    change (coordCLM4 α) ((fderiv ℝ Φ y) (basisVec4 a)) =
      fderiv ℝ ((coordCLM4 α) ∘ Φ) y (basisVec4 a)
    rw [hp, ContinuousLinearMap.comp_apply]
  let G_mat := oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ y)) (H.γ_ch (Φ y)) (H.b_shift (Φ y))
  have hmat_eq : g_chart y = J_mat.transpose * G_mat * J_mat := by
    ext a b
    rw [hpull_metric y hyU a b]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hJ_entry, G_mat, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdet_g_ge : (-3 / 2 : ℝ) ≤ (g_chart y).det :=
    (nearlyMinkowski_det_bounds4 (fun a b => hM_near a b y hyU)).1
  have hdet_eq : (g_chart y).det =
      -4 * (H.Ω_ch (Φ y)) ^ 4 * (H.γ_ch (Φ y)).det * ((fderiv ℝ Φ y).det) ^ 2 := by
    rw [hmat_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hJ_det,
      oneSidedDoubleNullMetricMat4_det]
    ring
  obtain ⟨_, _, _, hγ_det_ge, _⟩ :=
    mat2Inv_properties (H.hγ_symm (Φ y) hz_t) hγ_lo_pos hγ_lh hγ_b
  have hΩ4_ge : Ω_lo ^ 4 ≤ (H.Ω_ch (Φ y)) ^ 4 :=
    pow_le_pow_left₀ hΩ_lo_pos.le hΩ_lo 4
  have hprod_ge : 4 * Ω_lo ^ 4 * γ_lo ^ 2 ≤ 4 * (H.Ω_ch (Φ y)) ^ 4 * (H.γ_ch (Φ y)).det :=
    mul_le_mul (mul_le_mul_of_nonneg_left hΩ4_ge (by norm_num))
      hγ_det_ge (sq_nonneg γ_lo) (by positivity)
  have h4_le : 4 * (H.Ω_ch (Φ y)) ^ 4 * (H.γ_ch (Φ y)).det * |(fderiv ℝ Φ y).det| ^ 2 ≤ 4 := by
    rw [sq_abs]
    linarith only [hdet_g_ge, hdet_eq]
  have hsq_le : (Ω_lo ^ 2 * γ_lo) ^ 2 * |(fderiv ℝ Φ y).det| ^ 2 ≤ 1 := by
    have h1 : 4 * ((Ω_lo ^ 2 * γ_lo) ^ 2 * |(fderiv ℝ Φ y).det| ^ 2) =
        (4 * Ω_lo ^ 4 * γ_lo ^ 2) * |(fderiv ℝ Φ y).det| ^ 2 := by ring
    have h2 : (4 * Ω_lo ^ 4 * γ_lo ^ 2) * |(fderiv ℝ Φ y).det| ^ 2 ≤
        (4 * (H.Ω_ch (Φ y)) ^ 4 * (H.γ_ch (Φ y)).det) * |(fderiv ℝ Φ y).det| ^ 2 :=
      mul_le_mul_of_nonneg_right hprod_ge (sq_nonneg _)
    linarith only [h1, h2, h4_le]
  have hden_pos : 0 < Ω_lo ^ 2 * γ_lo := by positivity
  have habs_sq : |(fderiv ℝ Φ y).det| ^ 2 ≤ ((Ω_lo ^ 2 * γ_lo)⁻¹) ^ 2 := by
    rw [inv_pow, inv_eq_one_div, le_div_iff₀ (sq_pos_of_pos hden_pos), mul_comm]
    exact hsq_le
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (inv_nonneg.mpr hden_pos.le)]
  exact Real.sqrt_le_sqrt habs_sq

open scoped Classical in
/-- Vertical-ray Fubini integrability of `(1_{[u_0 - 3 δ_u, u_0 + 3 δ_u]}(Φ y 0)) * ∂_0 Φ⁰(y)` on
`U_sub = underGraphCollar4 f r_sub (2 * τ_sub)` (`∫ ≤ 6 δ_u * volume (ball 0 r_sub)`). -/
lemma integrableOn_pderiv0_u_box_collar4
    {f : Vec3 → ℝ} (hf_lip : LipschitzWith 2 f)
    {r_sub τ_sub : ℝ} (_hr_pos : 0 < r_sub) (_hτ_pos : 0 < τ_sub)
    {Φ : Vec4 → Vec4}
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ (underGraphCollar4 f r_sub (2 * τ_sub)))
    (hpos_u : ∀ q ∈ underGraphCollar4 f r_sub (2 * τ_sub), 0 < pderiv4 0 (fun w => Φ w 0) q)
    (u_0 : ℝ) {δ_u : ℝ} (_hδ_u_pos : 0 < δ_u) :
    Integrable
      (fun y : Vec4 =>
        if Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) then
          pderiv4 0 (fun w => Φ w 0) y
        else 0)
      (volume.restrict (underGraphCollar4 f r_sub (2 * τ_sub))) := by
  let U_sub := underGraphCollar4 f r_sub (2 * τ_sub)
  have hU_open : IsOpen U_sub := isOpen_underGraphCollar4 hf_lip.continuous r_sub (2 * τ_sub)
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let I_box : Set ℝ := Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u)
  let g_u : Vec4 → ℝ := fun y =>
    if Φ y 0 ∈ I_box then pderiv4 0 (fun w => Φ w 0) y else 0
  have hΦ0_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Φ w 0) U_sub :=
    (coordCLM4 0).contDiff.comp_contDiffOn hΦ_smooth
  have hpd_cont : ContinuousOn (pderiv4 0 (fun w => Φ w 0)) U_sub :=
    (contDiffOn_pderiv4_top 0 hU_open hΦ0_smooth).continuousOn
  have hΦ0_cont : ContinuousOn (fun w => Φ w 0) U_sub := hΦ0_smooth.continuousOn
  let S_box : Set Vec4 := {y ∈ U_sub | Φ y 0 ∈ I_box}
  have hS_meas : MeasurableSet S_box := by
    obtain ⟨F_closed, hF_cl, hF_eq⟩ :=
      continuousOn_iff_isClosed.mp hΦ0_cont I_box isClosed_Icc
    have hsub_eq : S_box = F_closed ∩ U_sub := by
      ext y; constructor
      · intro hy
        have hm : y ∈ (fun w => Φ w 0) ⁻¹' I_box ∩ U_sub := ⟨hy.2, hy.1⟩
        rw [hF_eq] at hm
        exact hm
      · intro hy
        rw [← hF_eq] at hy
        exact ⟨hy.2, hy.1⟩
    rw [hsub_eq]
    exact hF_cl.measurableSet.inter hU_open.measurableSet
  have hg_aemeas : AEStronglyMeasurable g_u (volume.restrict U_sub) := by
    have heq_ind : Set.EqOn g_u (S_box.indicator (pderiv4 0 (fun w => Φ w 0))) U_sub := by
      intro y hy
      by_cases hb : Φ y 0 ∈ I_box
      · have hm : y ∈ S_box := ⟨hy, hb⟩
        change (if Φ y 0 ∈ I_box then pderiv4 0 (fun w => Φ w 0) y else 0) =
          S_box.indicator (pderiv4 0 (fun w => Φ w 0)) y
        rw [Set.indicator_of_mem hm]; simp only [hb, ↓reduceIte]
      · have hm : y ∉ S_box := fun h => hb h.2
        change (if Φ y 0 ∈ I_box then pderiv4 0 (fun w => Φ w 0) y else 0) =
          S_box.indicator (pderiv4 0 (fun w => Φ w 0)) y
        rw [Set.indicator_of_notMem hm]; simp only [hb, ↓reduceIte]
    have hind_meas : AEStronglyMeasurable
        (S_box.indicator (pderiv4 0 (fun w => Φ w 0))) (volume.restrict U_sub) :=
      (hpd_cont.aestronglyMeasurable hU_open.measurableSet).indicator hS_meas
    exact hind_meas.congr ((ae_restrict_iff' hU_open.measurableSet).mpr
      (Eventually.of_forall fun y hy => (heq_ind hy).symm))
  refine ⟨hg_aemeas, ?_⟩
  change (∫⁻ y in U_sub, ‖g_u y‖ₑ) < ⊤
  have hf_meas : Measurable f := hf_lip.continuous.measurable
  let e_sh := graphShearEquiv4 f hf_meas
  let S_prod : Set (ℝ × Vec3) := Set.Ioo (0 : ℝ) (2 * τ_sub) ×ˢ Metric.ball (0 : Vec3) r_sub
  have hS_prod_open : IsOpen S_prod := isOpen_Ioo.prod Metric.isOpen_ball
  have himg : e_sh '' S_prod = U_sub :=
    image_graphShearEquiv4_eq_underGraphCollar4 hf_meas r_sub (2 * τ_sub)
  have hmp := measurePreserving_graphShearEquiv4 f hf_meas
  have hpull : (∫⁻ y in U_sub, ‖g_u y‖ₑ) = ∫⁻ p in S_prod, ‖g_u (e_sh p)‖ₑ := by
    rw [← himg]
    exact (hmp.setLIntegral_comp_emb e_sh.measurableEmbedding (fun y => ‖g_u y‖ₑ) S_prod).symm
  rw [hpull]
  have hprod_eq : (volume : Measure (ℝ × Vec3)).restrict S_prod =
      (volume.restrict (Set.Ioo (0 : ℝ) (2 * τ_sub))).prod
        (volume.restrict (Metric.ball (0 : Vec3) r_sub)) :=
    (Measure.prod_restrict (Set.Ioo (0 : ℝ) (2 * τ_sub)) (Metric.ball (0 : Vec3) r_sub)).symm
  have he_cont : Continuous e_sh := by
    have heq : (e_sh : ℝ × Vec3 → Vec4) =
        fun p : ℝ × Vec3 => joinTimeSpatial4 (f p.2 - p.1) p.2 := by
      funext p
      exact graphShearEquiv4_apply f hf_meas p
    rw [heq]
    exact continuous_joinTimeSpatial4.comp
      (((hf_lip.continuous.comp continuous_snd).sub continuous_fst).prodMk continuous_snd)
  have hcomp_meas : AEMeasurable (fun p : ℝ × Vec3 => ‖g_u (e_sh p)‖ₑ)
      ((volume.restrict (Set.Ioo (0 : ℝ) (2 * τ_sub))).prod
        (volume.restrict (Metric.ball (0 : Vec3) r_sub))) := by
    rw [← hprod_eq]
    have hmap_S : S_prod.MapsTo e_sh U_sub := by
      intro p hp; rw [← himg]; exact ⟨p, hp, rfl⟩
    have hpd_S : ContinuousOn (fun p => pderiv4 0 (fun w => Φ w 0) (e_sh p)) S_prod :=
      hpd_cont.comp he_cont.continuousOn hmap_S
    let T_box : Set (ℝ × Vec3) := e_sh ⁻¹' S_box
    have hT_meas : MeasurableSet T_box := e_sh.measurable hS_meas
    have heq_S : Set.EqOn (fun p => g_u (e_sh p))
        (T_box.indicator fun p => pderiv4 0 (fun w => Φ w 0) (e_sh p)) S_prod := by
      intro p hp
      have hy : e_sh p ∈ U_sub := hmap_S hp
      by_cases hb : Φ (e_sh p) 0 ∈ I_box
      · have hm : p ∈ T_box := ⟨hy, hb⟩
        change (if Φ (e_sh p) 0 ∈ I_box then pderiv4 0 (fun w => Φ w 0) (e_sh p) else 0) =
          T_box.indicator (fun q => pderiv4 0 (fun w => Φ w 0) (e_sh q)) p
        rw [Set.indicator_of_mem hm]; simp only [hb, ↓reduceIte]
      · have hm : p ∉ T_box := fun h => hb h.2
        change (if Φ (e_sh p) 0 ∈ I_box then pderiv4 0 (fun w => Φ w 0) (e_sh p) else 0) =
          T_box.indicator (fun q => pderiv4 0 (fun w => Φ w 0) (e_sh q)) p
        rw [Set.indicator_of_notMem hm]; simp only [hb, ↓reduceIte]
    have haes : AEStronglyMeasurable (fun p => g_u (e_sh p)) (volume.restrict S_prod) :=
      ((hpd_S.aestronglyMeasurable hS_prod_open.measurableSet).indicator hT_meas).congr
        ((ae_restrict_iff' hS_prod_open.measurableSet).mpr
          (Eventually.of_forall fun p hp => (heq_S hp).symm))
    exact haes.enorm
  change (∫⁻ p, ‖g_u (e_sh p)‖ₑ ∂(volume.restrict S_prod)) < ⊤
  rw [hprod_eq, lintegral_prod_symm _ hcomp_meas]
  have hray_le : ∀ y' ∈ Metric.ball (0 : Vec3) r_sub,
      (∫⁻ s in Set.Ioo (0 : ℝ) (2 * τ_sub), ‖g_u (e_sh (s, y'))‖ₑ) ≤ ENNReal.ofReal (6 * δ_u) := by
    intro y' hy'
    let φ : ℝ → ℝ := fun s => Φ (joinTimeSpatial4 (f y' - s) y') 0
    have hmem_U : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * τ_sub), joinTimeSpatial4 (f y' - s) y' ∈ U_sub := by
      intro s hs
      rw [← himg]
      exact ⟨(s, y'), ⟨hs, hy'⟩, by simp [e_sh, graphShearEquiv4_apply]⟩
    have hφ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * τ_sub),
        HasDerivAt φ (-pderiv4 0 (fun w => Φ w 0) (joinTimeSpatial4 (f y' - s) y')) s := by
      intro s hs
      have hd : DifferentiableAt ℝ (fun w => Φ w 0) (joinTimeSpatial4 (f y' - s) y') :=
        ((hΦ0_smooth.of_le hle1).contDiffAt (hU_open.mem_nhds (hmem_U s hs))).differentiableAt
          one_ne_zero
      exact hasDerivAt_shifted_time hd
    have hφ_anti : StrictAntiOn φ (Set.Ioo (0 : ℝ) (2 * τ_sub)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (2 * τ_sub)) ?_ ?_
      · exact fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ioo] at hs
        rw [(hφ_deriv s hs).deriv]
        linarith [hpos_u _ (hmem_U s hs)]
    let ind_box : ℝ → ℝ≥0∞ := I_box.indicator fun _ => 1
    have hpt : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * τ_sub),
        ‖g_u (e_sh (s, y'))‖ₑ =
          ENNReal.ofReal |-pderiv4 0 (fun w => Φ w 0) (joinTimeSpatial4 (f y' - s) y')| *
            ind_box (φ s) := by
      intro s hs
      have hpos := hpos_u _ (hmem_U s hs)
      dsimp [g_u, e_sh, φ, ind_box]
      rw [graphShearEquiv4_apply, abs_neg, abs_of_pos hpos]
      by_cases hb : Φ (joinTimeSpatial4 (f y' - s) y') 0 ∈ I_box
      · rw [Set.indicator_of_mem hb]
        simp only [hb, ↓reduceIte, mul_one, Real.enorm_eq_ofReal hpos.le]
      · rw [Set.indicator_of_notMem hb]
        simp only [hb, ↓reduceIte, mul_zero, enorm_zero]
    calc (∫⁻ s in Set.Ioo (0 : ℝ) (2 * τ_sub), ‖g_u (e_sh (s, y'))‖ₑ)
        = ∫⁻ s in Set.Ioo (0 : ℝ) (2 * τ_sub),
            ENNReal.ofReal |-pderiv4 0 (fun w => Φ w 0) (joinTimeSpatial4 (f y' - s) y')| *
              ind_box (φ s) :=
          setLIntegral_congr_fun measurableSet_Ioo hpt
      _ = ∫⁻ u in φ '' Set.Ioo (0 : ℝ) (2 * τ_sub), ind_box u := by
          rw [← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
            (fun s hs => (hφ_deriv s hs).hasDerivWithinAt) hφ_anti.injOn ind_box]
      _ ≤ ∫⁻ u : ℝ, ind_box u := setLIntegral_le_lintegral _ _
      _ = volume I_box := lintegral_indicator_one isClosed_Icc.measurableSet
      _ = ENNReal.ofReal (6 * δ_u) := by
          dsimp [I_box]; rw [Real.volume_Icc]; ring_nf
  calc (∫⁻ y' in Metric.ball (0 : Vec3) r_sub,
          ∫⁻ s in Set.Ioo (0 : ℝ) (2 * τ_sub), ‖g_u (e_sh (s, y'))‖ₑ)
      ≤ ∫⁻ _ in Metric.ball (0 : Vec3) r_sub, ENNReal.ofReal (6 * δ_u) :=
        setLIntegral_mono' Metric.isOpen_ball.measurableSet hray_le
    _ = ENNReal.ofReal (6 * δ_u) * volume (Metric.ball (0 : Vec3) r_sub) := by
        rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
          (isCompact_closedBall (0 : Vec3) r_sub).measure_lt_top)

/-- Co-Lipschitz 3D-to-2D slice pushforward domination: if `Y : ℝ × (ℝ × ℝ) → ℝ × ℝ` is
`(1 / 2)`-co-Lipschitz in `θ` for each `u ∈ [u_0 - 3 δ_u, u_0 + 3 δ_u]`, then the pushforward of
`volume.restrict ([u_0 - 3 δ_u, u_0 + 3 δ_u] ×ˢ closedBall θ_0 (2 * δ_θ))` under `Y` is dominated by
`ENNReal.ofReal (9600 * δ_u) • volume`. -/
lemma slice_pushforward_Y_ext_measure_le_volume2
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ : ℝ}
    (hδ_u_pos : 0 < δ_u) (_hδ_θ_pos : 0 < δ_θ)
    {Y : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ)} (hY_meas : Measurable Y)
    (hY_colip : ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ θ₁ θ₂ : ℝ × ℝ, (1 / 2 : ℝ) * dist θ₁ θ₂ ≤ dist (Y (u, θ₁)) (Y (u, θ₂))) :
    let B_slice : Set (ℝ × (ℝ × ℝ)) :=
      Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ×ˢ Metric.closedBall θ_0 (2 * δ_θ)
    ((volume : Measure (ℝ × (ℝ × ℝ))).restrict B_slice).map Y ≤
      ENNReal.ofReal (9600 * δ_u) • (volume : Measure (ℝ × ℝ)) := by
  intro B_slice
  have h9600 : (9600 * δ_u : ℝ) = 25 * (384 * δ_u) := by ring
  rw [h9600]
  refine measure_le_smul_volume_of_closedBall_plane _ (by positivity) ?_
  intro x₀ r hr_pos _hr_le1
  have hB_meas : MeasurableSet B_slice :=
    isClosed_Icc.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  rw [Measure.map_apply hY_meas Metric.isClosed_closedBall.measurableSet,
    Measure.restrict_apply (hY_meas Metric.isClosed_closedBall.measurableSet)]
  let I_u3 := Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u)
  let K_θ2 := Metric.closedBall θ_0 (2 * δ_θ)
  let E_pre := Y ⁻¹' Metric.closedBall x₀ r ∩ B_slice
  have hE_meas : MeasurableSet E_pre :=
    (hY_meas Metric.isClosed_closedBall.measurableSet).inter hB_meas
  change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) E_pre ≤ _
  rw [Measure.prod_apply hE_meas]
  have hslice : ∀ u : ℝ,
      volume (Prod.mk u ⁻¹' E_pre) ≤
        I_u3.indicator (fun _ => ENNReal.ofReal (64 * r ^ 2)) u := by
    intro u
    by_cases hu : u ∈ I_u3
    · rw [Set.indicator_of_mem hu]
      let S_u : Set (ℝ × ℝ) := {θ ∈ K_θ2 | Y (u, θ) ∈ Metric.closedBall x₀ r}
      have hpre_eq : Prod.mk u ⁻¹' E_pre = S_u := by
        ext θ
        exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hu, h.1⟩⟩
      rw [hpre_eq]
      by_cases hne : S_u.Nonempty
      · obtain ⟨θ_star, hθ_star⟩ := hne
        have hsub_ball : S_u ⊆ Metric.closedBall θ_star (4 * r) := by
          intro θ hθ
          rw [Metric.mem_closedBall]
          have hc := hY_colip u hu θ θ_star
          have hd1 : dist (Y (u, θ)) x₀ ≤ r := Metric.mem_closedBall.mp hθ.2
          have hd2 : dist (Y (u, θ_star)) x₀ ≤ r := Metric.mem_closedBall.mp hθ_star.2
          have htri := dist_triangle_right (Y (u, θ)) (Y (u, θ_star)) x₀
          linarith only [hc, hd1, hd2, htri]
        calc volume S_u
            ≤ volume (Metric.closedBall θ_star (4 * r)) := measure_mono hsub_ball
          _ = ENNReal.ofReal (64 * r ^ 2) := by
              rw [volume_closedBall_plane θ_star (by positivity)]; ring_nf
      · have hemp : S_u = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp [hemp]
    · rw [Set.indicator_of_notMem hu]
      have hemp : Prod.mk u ⁻¹' E_pre = ∅ := by
        ext θ
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro h; exact hu h.2.1
      simp [hemp]
  calc (∫⁻ u : ℝ, volume (Prod.mk u ⁻¹' E_pre))
      ≤ ∫⁻ u : ℝ, I_u3.indicator (fun _ => ENNReal.ofReal (64 * r ^ 2)) u :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (64 * r ^ 2) * volume I_u3 := by
        rw [lintegral_indicator isClosed_Icc.measurableSet, setLIntegral_const]
    _ = ENNReal.ofReal ((384 * δ_u) * r ^ 2) := by
        dsimp [I_u3]
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- Weighted Young inequality `a * b ≤ δ ^ (-(p - 1)) * a ^ p + δ * b ^ (p / (p - 1))` for
`a, b ≥ 0`, `1 < p`, and `δ > 0`. -/
lemma young_ineq_conjugate_p {p δ a b : ℝ}
    (hp1 : 1 < p) (hδ_pos : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ δ ^ (-(p - 1)) * a ^ p + δ * b ^ (p / (p - 1)) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  let q : ℝ := p / (p - 1)
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hq_pos : 0 < q := div_pos hp_pos hpm1_pos
  have h1p_nn : 0 ≤ 1 / p := div_nonneg zero_le_one hp_pos.le
  have h1q_nn : 0 ≤ 1 / q := div_nonneg zero_le_one hq_pos.le
  have hsum1 : 1 / p + 1 / q = 1 := by
    dsimp [q]; field_simp [hp_pos.ne', hpm1_pos.ne']; ring
  let A : ℝ := δ ^ (-(p - 1)) * a ^ p
  let B : ℝ := δ * b ^ q
  have hA_nn : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hδ_pos.le _) (Real.rpow_nonneg ha _)
  have hB_nn : 0 ≤ B := mul_nonneg hδ_pos.le (Real.rpow_nonneg hb _)
  have hgm := Real.geom_mean_le_arith_mean2_weighted h1p_nn h1q_nn hA_nn hB_nn hsum1
  have hAp : A ^ (1 / p) = δ ^ (-(p - 1) / p) * a := by
    dsimp [A]
    rw [Real.mul_rpow (Real.rpow_nonneg hδ_pos.le _) (Real.rpow_nonneg ha _),
      ← Real.rpow_mul hδ_pos.le, ← Real.rpow_mul ha]
    have h1 : -(p - 1) * (1 / p) = -(p - 1) / p := by ring
    have h2 : p * (1 / p) = 1 := mul_one_div_cancel hp_pos.ne'
    rw [h1, h2, Real.rpow_one]
  have hBq : B ^ (1 / q) = δ ^ (1 / q) * b := by
    dsimp [B]
    rw [Real.mul_rpow hδ_pos.le (Real.rpow_nonneg hb _), ← Real.rpow_mul hb]
    have h2 : q * (1 / q) = 1 := mul_one_div_cancel hq_pos.ne'
    rw [h2, Real.rpow_one]
  have hδ_cancel : δ ^ (-(p - 1) / p) * δ ^ (1 / q) = 1 := by
    rw [← Real.rpow_add hδ_pos]
    have hexp : -(p - 1) / p + 1 / q = 0 := by
      dsimp [q]; field_simp [hp_pos.ne', hpm1_pos.ne']; ring
    rw [hexp, Real.rpow_zero]
  have hlhs : A ^ (1 / p) * B ^ (1 / q) = a * b := by
    rw [hAp, hBq]
    calc (δ ^ (-(p - 1) / p) * a) * (δ ^ (1 / q) * b)
        = (δ ^ (-(p - 1) / p) * δ ^ (1 / q)) * (a * b) := by ring
      _ = 1 * (a * b) := by rw [hδ_cancel]
      _ = a * b := one_mul _
  rw [hlhs] at hgm
  have h1p_le1 : 1 / p ≤ 1 := by rw [div_le_one hp_pos]; exact hp1.le
  have h1q_le1 : 1 / q ≤ 1 := by linarith only [h1p_nn, hsum1]
  calc a * b ≤ (1 / p) * A + (1 / q) * B := hgm
    _ ≤ 1 * A + 1 * B :=
        add_le_add (mul_le_mul_of_nonneg_right h1p_le1 hA_nn)
          (mul_le_mul_of_nonneg_right h1q_le1 hB_nn)
    _ = A + B := by ring

/-- Pointwise domination `t ^ p ≤ 2 * (1 + screenWeightGp p t)` for `1 < p ≤ 2` and `t ≥ 0`. -/
lemma rpow_le_two_mul_one_add_screenWeightGp {p t : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (ht : 0 ≤ t) :
    t ^ p ≤ 2 * (1 + screenWeightGp p t) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  have hGp_nn := screenWeightGp_nonneg p t
  by_cases ht1 : t ≤ 1
  · have hle1 : t ^ p ≤ 1 := Real.rpow_le_one ht ht1 hp_pos.le
    linarith only [hle1, hGp_nn]
  · have hgt1 : 1 < t := lt_of_not_ge ht1
    have ht_pos : 0 < t := lt_trans zero_lt_one hgt1
    have hGp_eq : screenWeightGp p t = t ^ 2 / (1 + t) ^ (2 - p) := by
      unfold screenWeightGp screenWeightAp
      simp only [ht, ↓reduceIte]
      ring
    have hden_le : (1 + t) ^ (2 - p) ≤ 2 * t ^ (2 - p) := by
      have h1t : 1 + t ≤ 2 * t := by linarith only [hgt1]
      calc (1 + t) ^ (2 - p)
          ≤ (2 * t) ^ (2 - p) :=
            Real.rpow_le_rpow (by positivity) h1t (by linarith only [hp2])
        _ = 2 ^ (2 - p) * t ^ (2 - p) :=
            Real.mul_rpow zero_le_two ht_pos.le
        _ ≤ 2 ^ (1 : ℝ) * t ^ (2 - p) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hp1]))
              (Real.rpow_nonneg ht_pos.le _)
        _ = 2 * t ^ (2 - p) := by rw [Real.rpow_one]
    have htp_eq : t ^ 2 = t ^ p * t ^ (2 - p) := by
      rw [← Real.rpow_add ht_pos, show p + (2 - p) = (2 : ℝ) by ring,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have htp_le : t ^ p ≤ 2 * screenWeightGp p t := by
      rw [hGp_eq, mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
      calc t ^ p * (1 + t) ^ (2 - p)
          ≤ t ^ p * (2 * t ^ (2 - p)) :=
            mul_le_mul_of_nonneg_left hden_le (Real.rpow_nonneg ht_pos.le _)
        _ = 2 * (t ^ p * t ^ (2 - p)) := by ring
        _ = 2 * t ^ 2 := by rw [← htp_eq]
    linarith only [htp_le]

set_option maxHeartbeats 400000 in
/-- Compact slice support set `K_supp ⊆ O_V` on a constant-`V` slice `V ∈ (-H.V_0, 0)` when
`r_sub ≤ τ_sub / 16` and `χ_y = yCollarCutoff4 τ_sub r_sub`: `K_supp` is compact, lies inside
`O_V ∩ (Ioo (u_0 - 3 δ_u) (u_0 + 3 δ_u) ×ˢ closedBall θ_0 (2 * δ_θ))`, and `dnBoxedWeightW4`
vanishes on `O_V \ K_supp`. -/
lemma slice_compact_support_in_OV4
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (fc : FirstExitGraphChart4 g T g_ext ι p_ext)
    {r_sub τ_sub : ℝ} (hr_pos : 0 < r_sub) (hr_le : r_sub ≤ fc.r)
    (hτ_pos : 0 < τ_sub) (hτ_le : τ_sub ≤ fc.τ₀) (hr_small : r_sub ≤ τ_sub / 16)
    (hU_in_H : ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub),
      (pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def).symm y ∈ H.c_ch.source)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ bT_lo bT_hi : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ)
    (hu4_sub : Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ⊆ H.I_u)
    (hθ4_sub : Metric.closedBall θ_0 (4 * δ_θ) ⊆ H.W_ang)
    {V : ℝ} (hV : V ∈ Set.Ioo (-H.V_0) 0) :
    let cp := pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def
    let Φ : Vec4 → Vec4 := H.c_ch ∘ cp.symm
    let Φ_inv : Vec4 → Vec4 := cp ∘ H.c_ch.symm
    let U_sub := underGraphCollar4 fc.f r_sub (2 * τ_sub)
    let χ_y := yCollarCutoff4 τ_sub r_sub
    let Wb := dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi
    let O_V : Set (ℝ × (ℝ × ℝ)) := {x | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub}
    IsOpen O_V ∧
    ∃ K_supp : Set (ℝ × (ℝ × ℝ)),
      IsCompact K_supp ∧
      K_supp ⊆ O_V ∧
      K_supp ⊆ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ×ˢ
        Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ) ∧
      (∀ x ∈ O_V, x ∉ K_supp → Wb (mkNullVec4 x.1 V x.2) = 0) := by
  intro cp Φ Φ_inv U_sub χ_y Wb O_V
  have hU_open : IsOpen U_sub := isOpen_underGraphCollar4 fc.hf_lip.continuous r_sub (2 * τ_sub)
  have hU_sub_col : U_sub ⊆ underGraphCollar4 fc.f fc.r (2 * fc.τ₀) := by
    rintro y ⟨h1, h2, h3⟩
    exact ⟨lt_of_lt_of_le h1 hr_le, by linarith only [h2, hτ_le], h3⟩
  obtain ⟨hΦ_open, hΦ_targ, _, hΦ_left, _, hΦ_smooth, _, _, _⟩ :=
    transition_metric_pullback4 H hc0 fc hU_open hU_sub_col hU_in_H
  have hι_cont : Continuous (fun x : ℝ × (ℝ × ℝ) => mkNullVec4 x.1 V x.2) :=
    continuous_mkNullVec4.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hOV_open : IsOpen O_V := hΦ_open.preimage hι_cont
  obtain ⟨_, _, _, hχ_supp, _⟩ := yCollarCutoff4_properties hτ_pos hr_pos
  obtain ⟨_, _, _, hbox_supp, _⟩ := dnBoxCutoffUTheta4_properties hδ_u_pos hδ_θ_pos
  let B_box : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ×ˢ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ)
  have hB_comp : IsCompact B_box := isCompact_Icc.prod (isCompact_closedBall _ _)
  let K_y : Set Vec4 :=
    closedUnderGraphCollar4 fc.f r_sub (2 * τ_sub) ∩
      {y : Vec4 | -5 * τ_sub / 4 ≤ y 0 ∧ spatialProj4 y ∈ Metric.closedBall (0 : Vec3) (3 * r_sub / 4)}
  have hKy_comp : IsCompact K_y := by
    refine (isCompact_closedUnderGraphCollar4 fc.hf_lip.continuous r_sub (2 * τ_sub)).inter_right ?_
    exact (isClosed_le continuous_const (coordCLM4 0).continuous).inter
      (Metric.isClosed_closedBall.preimage continuous_spatialProj4)
  -- Every y ∈ K_y whose fc.c.symm y lies in Set.range ι actually lies in U_sub!
  have hKy_in_U : ∀ y ∈ K_y, fc.c.symm y ∈ Set.range ι → y ∈ U_sub := by
    intro y ⟨hy_col, hy0_ge, hy'_34⟩ hy_rng
    have hy'_norm : ‖spatialProj4 y‖ ≤ 3 * r_sub / 4 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy'_34
    have hy'_lt : dist (spatialProj4 y) 0 < r_sub := by
      rw [dist_zero_right]; linarith only [hy'_norm, hr_pos]
    have hf_abs : |fc.f (spatialProj4 y)| ≤ τ_sub / 8 := by
      have hlip := fc.hf_lip.dist_le_mul (spatialProj4 y) 0
      rw [fc.hf_zero, Real.dist_eq, sub_zero, dist_zero_right, NNReal.coe_two] at hlip
      linarith only [hlip, hy'_norm, hr_small, hr_pos]
    have hf_le : fc.f (spatialProj4 y) ≤ τ_sub / 8 := (abs_le.mp hf_abs).2
    have hy_bot : fc.f (spatialProj4 y) - 2 * τ_sub < y 0 := by
      linarith only [hf_le, hy0_ge, hτ_pos]
    have hy_top : y 0 < fc.f (spatialProj4 y) := by
      refine lt_of_le_of_ne hy_col.2.2 fun heq => ?_
      have hy_eq : y = joinTimeSpatial4 (fc.f (spatialProj4 y)) (spatialProj4 y) := by
        rw [← heq]; exact (joinTimeSpatial4_spatialProj4 y).symm
      have hy'_fc : spatialProj4 y ∈ Metric.closedBall (0 : Vec3) fc.r :=
        Metric.closedBall_subset_closedBall hr_le hy_col.1
      have hexit := (fc.hgraph_exit (spatialProj4 y) hy'_fc).2
      rw [← hy_eq] at hexit
      exact hexit hy_rng
    exact ⟨hy'_lt, hy_bot, hy_top⟩
  let K_supp : Set (ℝ × (ℝ × ℝ)) :=
    {x ∈ B_box | ∃ y ∈ K_y ∩ U_sub, Φ y = mkNullVec4 x.1 V x.2}
  have hK_sub_B : K_supp ⊆ B_box := fun _ hx => hx.1
  have hK_sub_O : K_supp ⊆ O_V := by
    rintro x ⟨_, y, ⟨_, hyU⟩, hy_eq⟩
    exact ⟨y, hyU, hy_eq⟩
  have hK_closed : IsClosed K_supp := by
    rw [← isSeqClosed_iff_isClosed]
    intro x_seq x_lim hx_mem hx_tend
    have hx_B : x_lim ∈ B_box := hB_comp.isClosed.mem_of_tendsto hx_tend (Eventually.of_forall fun n => hK_sub_B (hx_mem n))
    choose y_seq hy_mem hy_Φ using fun n => (hx_mem n).2
    obtain ⟨y_lim, hy_lim_K, φ_sub, hφ_mono, hy_tend⟩ :=
      hKy_comp.tendsto_subseq fun n => (hy_mem n).1
    let z_lim := mkNullVec4 x_lim.1 V x_lim.2
    have hz_tend : Tendsto (fun n => mkNullVec4 (x_seq (φ_sub n)).1 V (x_seq (φ_sub n)).2)
        atTop (𝓝 z_lim) :=
      (hι_cont.tendsto x_lim).comp (hx_tend.comp hφ_mono.tendsto_atTop)
    have hz_lim_t : z_lim ∈ H.c_ch.target := by
      rw [H.htarget_eq, Set.mem_ofPred]
      have hu_mem : x_lim.1 ∈ H.I_u :=
        hu4_sub ⟨by linarith only [hx_B.1.1, hδ_u_pos], by linarith only [hx_B.1.2, hδ_u_pos]⟩
      have hθ_mem : x_lim.2 ∈ H.W_ang :=
        hθ4_sub (Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) hx_B.2)
      obtain ⟨hm0, hm1, hm2, hm3⟩ := mkNullVec4_apply x_lim.1 V x_lim.2
      dsimp only [z_lim]
      rw [hm0, hm1, hm2, hm3]
      exact ⟨hu_mem, hV, by simpa only [Prod.mk.eta] using hθ_mem⟩
    -- Compare fc.c.symm (y_seq (φ_sub n)) = ι (H.c_ch.symm (z_seq (φ_sub n))) in T2Space M_ext
    have hKy_ball : K_y ⊆ Metric.ball (0 : Vec4) fc.R₀ := by
      intro y hy
      refine fc.hK_ball ?_
      exact ⟨Metric.closedBall_subset_closedBall hr_le hy.1.1,
        by linarith only [hy.1.2.1, hτ_le], hy.1.2.2⟩
    have hy_lim_targ : y_lim ∈ fc.c.target := fc.hball_target (hKy_ball hy_lim_K)
    have hcsymm_tend : Tendsto (fun n => fc.c.symm (y_seq (φ_sub n))) atTop (𝓝 (fc.c.symm y_lim)) :=
      (fc.c.continuousOn_symm.continuousAt (fc.c.open_target.mem_nhds hy_lim_targ)).tendsto.comp hy_tend
    have hι_tend : Tendsto
        (fun n => ι (H.c_ch.symm (mkNullVec4 (x_seq (φ_sub n)).1 V (x_seq (φ_sub n)).2)))
        atTop (𝓝 (ι (H.c_ch.symm z_lim))) :=
      (hc0.smooth_emb.continuous.tendsto _).comp
        ((H.c_ch.continuousOn_symm.continuousAt (H.c_ch.open_target.mem_nhds hz_lim_t)).tendsto.comp
          hz_tend)
    have hseq_eq : ∀ n,
        fc.c.symm (y_seq (φ_sub n)) =
          ι (H.c_ch.symm (mkNullVec4 (x_seq (φ_sub n)).1 V (x_seq (φ_sub n)).2)) := by
      intro n
      let yn := y_seq (φ_sub n)
      have hyn_U : yn ∈ U_sub := (hy_mem (φ_sub n)).2
      have hyn_src : cp.symm yn ∈ H.c_ch.source := hU_in_H yn hyn_U
      have hzn_eq : H.c_ch (cp.symm yn) =
          mkNullVec4 (x_seq (φ_sub n)).1 V (x_seq (φ_sub n)).2 := hy_Φ (φ_sub n)
      rw [← hzn_eq, H.c_ch.left_inv hyn_src]
      have hyn_cp : yn ∈ (pullbackChart4 hc0 fc.c fc.hc_atlas fc.x_def).target :=
        ⟨fc.hball_target (hKy_ball (hy_mem (φ_sub n)).1), fc.hU_range (hU_sub_col hyn_U)⟩
      exact (pullbackChart4_symm_ι hc0 fc.c fc.hc_atlas fc.x_def hyn_cp).symm
    have hlim_eq : fc.c.symm y_lim = ι (H.c_ch.symm z_lim) :=
      tendsto_nhds_unique hcsymm_tend (hι_tend.congr fun n => (hseq_eq n).symm)
    have hy_lim_U : y_lim ∈ U_sub := hKy_in_U y_lim hy_lim_K ⟨H.c_ch.symm z_lim, hlim_eq.symm⟩
    have hΦ_tend : Tendsto (fun n => Φ (y_seq (φ_sub n))) atTop (𝓝 (Φ y_lim)) :=
      (hΦ_smooth.continuousOn.continuousAt (hU_open.mem_nhds hy_lim_U)).tendsto.comp hy_tend
    have hΦ_lim : Φ y_lim = z_lim :=
      tendsto_nhds_unique hΦ_tend (hz_tend.congr fun n => (hy_Φ (φ_sub n)).symm)
    exact ⟨hx_B, y_lim, ⟨hy_lim_K, hy_lim_U⟩, hΦ_lim⟩
  refine ⟨hOV_open, K_supp, hB_comp.of_isClosed_subset hK_closed hK_sub_B,
    hK_sub_O, hK_sub_B, ?_⟩
  intro x hxO hx_notK
  by_contra hWb_ne
  let z := mkNullVec4 x.1 V x.2
  obtain ⟨y, hyU, hy_eq⟩ := hxO
  have hy_inv : Φ_inv z = y := by
    have h1 : Φ_inv (Φ y) = y := hΦ_left y hyU
    rwa [hy_eq] at h1
  have hWb_def : Wb z =
      dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z *
        (χ_y (Φ_inv z) *
          boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv z) *
          dnDensity4 H z) := rfl
  have hbox_ne : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z ≠ 0 := by
    intro h0; apply hWb_ne; rw [hWb_def, h0, zero_mul]
  have hχ_ne : χ_y y ≠ 0 := by
    intro h0; apply hWb_ne; rw [hWb_def, hy_inv, h0]; ring
  obtain ⟨hz0_2, hz23_15⟩ := hbox_supp z hbox_ne
  obtain ⟨hy0_54, hy'_34⟩ := hχ_supp y hχ_ne
  have hx_B : x ∈ B_box := by
    obtain ⟨hm0, _, hm2, hm3⟩ := mkNullVec4_apply x.1 V x.2
    dsimp only [z] at hz0_2 hz23_15
    rw [hm0] at hz0_2
    rw [hm2, hm3] at hz23_15
    exact ⟨hz0_2, by simpa only [Prod.mk.eta] using hz23_15⟩
  have hy_col : y ∈ closedUnderGraphCollar4 fc.f r_sub (2 * τ_sub) :=
    underGraphCollar4_subset_closed fc.f r_sub (2 * τ_sub) hyU
  have hy_K : y ∈ K_y := ⟨hy_col, le_of_lt hy0_54, hy'_34⟩
  exact hx_notK ⟨hx_B, y, ⟨hy_K, hyU⟩, hy_eq⟩


set_option maxHeartbeats 400000 in
open scoped Classical in
/-- Tightened `2 * δ_θ`-window version of `dnCurrentU4_boxed_div_lower_bound4`: outside
`(z 2, z 3) ∈ closedBall θ_0 (2 * δ_θ)`, `dnBoxCutoffUTheta4` vanishes on an open neighborhood so
both `Wb z` and `pderiv4 α (Wb * U^α) z` vanish identically. -/
lemma dnCurrentU4_boxed_div_lower_bound_2theta4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    {g_chart : Sym2Field4}
    (hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hpull_metric : ∀ q ∈ U_sub, ∀ a b : Fin 4,
      g_chart q a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) q *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ q)) (H.γ_ch (Φ q)) (H.b_shift (Φ q)) α β *
          pderiv4 b (fun w => Φ w β) q)
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ Ω_lo Ω_hi γ_lo γ_hi C_K bT_lo bT_hi : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ)
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hbT_lo_pos : 0 < bT_lo) (hbT_lh : bT_lo ≤ bT_hi)
    (hstrip_full : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi ∧
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) ∧
        (|pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K) ∧
        (screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) ∧
        ((∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) z| +
            |pderiv4 2 (fun w => H.b_shift w a) z| +
            |pderiv4 3 (fun w => H.b_shift w a) z|)) ≤ C_K) ∧
        (|pderiv4 1 H.Ω_ch z| +
          screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z) +
          screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
            C_K * H.M_V (z 1)) ∧
        (screenMatAbsSum2
          (pderivScreenMat4 0 (pderivScreenMat4 1 H.γ_ch) z +
            H.b_shift z 0 • pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z +
            H.b_shift z 1 • pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
          C_K * (1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z)))) :
    ∃ C_bdiv : ℝ, 0 < C_bdiv ∧
      ∀ (χ_y : Vec4 → ℝ) (y : Vec4),
        ContDiff ℝ (⊤ : ℕ∞) χ_y →
        y ∈ U_sub →
        0 ≤ χ_y y → χ_y y ≤ 1 →
        let z := Φ y
        let Wb := dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi
        let inWin2 : Prop :=
          z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
          (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) ∧
          dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)
        0 ≤ Wb z ∧ Wb z ≤ 4 * Ω_hi ^ 2 * γ_hi ∧
        (Wb z ≠ 0 →
          z 0 ∈ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ∧
          (z 2, z 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ) ∧
          0 ≤ dnBoostQ4 H Φ Φ_inv z ∧
          0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z) ∧
          1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
            C_bdiv * Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) ∧
          (∀ A : Fin 2, |dnCoeffXi4 H Φ Φ_inv z A| ≤ C_bdiv)) ∧
        (χ_y y = 1 →
          z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) →
          (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ →
          dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc bT_lo bT_hi →
          2 * Ω_lo ^ 2 * γ_lo ≤ Wb z) ∧
        (inWin2 → 0 ≤ dnBoostQ4 H Φ Φ_inv z ∧
          dnBoostQ4 H Φ Φ_inv z ≤ C_bdiv * pderiv4 0 (fun w => Φ w 0) y) ∧
        (Wb z *
            (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) -
          C_bdiv *
            (if inWin2 then
              (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
                (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
              H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))
            else 0) ≤
        pderiv4 0 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 0) z +
          pderiv4 2 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 2) z +
          pderiv4 3 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 3) z) := by
  obtain ⟨C_bdiv, hC_pos, hbd⟩ := dnCurrentU4_boxed_div_lower_bound4 H hU_open hΦ_open hΦ_targ
    hΦ_left hΦ_smooth hΦ_inv_smooth hM_near hpull_metric hpos_time hδ_u_pos hδ_θ_pos
    hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn hbT_lo_pos hbT_lh hstrip_full
  obtain ⟨_, _, _, hbox_supp, _⟩ := dnBoxCutoffUTheta4_properties hδ_u_pos hδ_θ_pos
  refine ⟨C_bdiv, hC_pos, ?_⟩
  intro χ_y y hχ_cd hyU hχ_nn hχ_le1 z Wb inWin2
  obtain ⟨hWb_nn, hWb_hi, hWb_supp, hWb_lo, hwin3, hdiv3⟩ :=
    hbd χ_y y hχ_cd hyU hχ_nn hχ_le1
  have hin2_to_3 : inWin2 →
      z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
      (z 2, z 3) ∈ Metric.closedBall θ_0 (3 * δ_θ) ∧
      dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) :=
    fun ⟨h0, h2, h3⟩ => ⟨h0, Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) h2, h3⟩
  refine ⟨hWb_nn, hWb_hi, hWb_supp, hWb_lo, fun hw => hwin3 (hin2_to_3 hw), ?_⟩
  by_cases hθ2 : (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_θ)
  · have hiff : (z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 (3 * δ_θ) ∧
        dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)) ↔ inWin2 :=
      ⟨fun ⟨h0, _, h3⟩ => ⟨h0, hθ2, h3⟩, hin2_to_3⟩
    by_cases hw2 : inWin2
    · have hw3 := hin2_to_3 hw2
      simp only [hw2, ↓reduceIte]
      have hd : Wb z * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) -
          C_bdiv *
            (if (z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
                (z 2, z 3) ∈ Metric.closedBall θ_0 (3 * δ_θ) ∧
                dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)) then
              (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
                (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
              H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))
            else 0) ≤
          pderiv4 0 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 0) z +
            pderiv4 2 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 2) z +
            pderiv4 3 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 3) z := hdiv3
      simpa only [hw3, and_self, ↓reduceIte] using hd
    · have hw3 : ¬(z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
          (z 2, z 3) ∈ Metric.closedBall θ_0 (3 * δ_θ) ∧
          dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)) :=
        fun h => hw2 (hiff.mp h)
      simp only [hw2, ↓reduceIte]
      have hd : Wb z * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) -
          C_bdiv *
            (if (z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
                (z 2, z 3) ∈ Metric.closedBall θ_0 (3 * δ_θ) ∧
                dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)) then
              (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
                (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
              H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))
            else 0) ≤
          pderiv4 0 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 0) z +
            pderiv4 2 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 2) z +
            pderiv4 3 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 3) z := hdiv3
      simpa only [hw3, and_self, ↓reduceIte] using hd
  · have hnot2 : ¬ inWin2 := fun h => hθ2 h.2.1
    simp only [hnot2, ↓reduceIte]
    have hop : IsOpen ({w : Vec4 | (w 2, w 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ)}ᶜ) :=
      isOpen_compl_iff.mpr (Metric.isClosed_closedBall.preimage
        ((coordCLM4 2).continuous.prodMk (coordCLM4 3).continuous))
    have hz_out : z ∈ ({w : Vec4 | (w 2, w 3) ∈ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ)}ᶜ) := by
      intro hm
      exact hθ2 (Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) hm)
    have hWb_ev0 : ∀ α : Fin 4,
        (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w α) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      intro α
      filter_upwards [hop.mem_nhds hz_out] with w hw
      have hb0 : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w = 0 := by
        by_contra hne; exact hw (hbox_supp w hne).2
      change (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ w * _) * _ = 0
      rw [hb0, zero_mul, zero_mul]
    have hWb0 : Wb z = 0 := by
      have hb0 : dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z = 0 := by
        by_contra hne; exact hz_out (hbox_supp z hne).2
      change dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ z * _ = 0
      rw [hb0, zero_mul]
    rw [pderiv4_eq_of_eventuallyEq (hWb_ev0 0) 0,
      pderiv4_eq_of_eventuallyEq (hWb_ev0 2) 2,
      pderiv4_eq_of_eventuallyEq (hWb_ev0 3) 3,
      pderiv4_const, pderiv4_const, pderiv4_const, hWb0]
    simp

set_option maxHeartbeats 400000 in
/-- Clamped base-generator (`u = u_0`) screen shear profile `F₀(V, y)` on `(-H.V_0, 0) × ℝ²`,
globally bounded and Lipschitz in `y` with constant `2 (C_K + 1) M_V(V)` for Vitali cone
regularization `angularCone2_vitali_transfer_le`. -/
lemma clampedBaseShearF0_properties4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ C_K : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ) (hC_K_nn : 0 ≤ C_K)
    (hu4_sub : Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ⊆ H.I_u)
    (hθ4_sub : Metric.closedBall θ_0 (4 * δ_θ) ⊆ H.W_ang)
    (hd1_strip : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z) +
          screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
            C_K * H.M_V (z 1)) :
    let c₀ : ℝ := 2 * (C_K + 1)
    ∃ F₀ : ℝ → (ℝ × ℝ) → ℝ,
      0 < c₀ ∧
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) => F₀ p.1 p.2)
        (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0, Measurable (F₀ V)) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y : ℝ × ℝ, 0 ≤ F₀ V y) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y : ℝ × ℝ, F₀ V y ≤ c₀ * H.M_V V) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y₁ y₂ : ℝ × ℝ,
        |F₀ V y₁ - F₀ V y₂| ≤ c₀ * H.M_V V * dist y₁ y₂) ∧
      (∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y ∈ Metric.closedBall θ_0 (3 * δ_θ),
        F₀ V y = screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkNullVec4 u_0 V y))) := by
  intro c₀
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let cl1 : ℝ → ℝ → ℝ → ℝ := fun c r x => max (c - r) (min (c + r) x)
  let cl2 : (ℝ × ℝ) → (ℝ × ℝ) := fun y =>
    (cl1 θ_0.1 (3 * δ_θ) y.1, cl1 θ_0.2 (3 * δ_θ) y.2)
  have hcl2_cont : Continuous cl2 :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hcl1_dist : ∀ (c r a b : ℝ), |cl1 c r a - cl1 c r b| ≤ |a - b| := by
    intro c r a b
    dsimp [cl1]
    have hmin : |min (c + r) a - min (c + r) b| ≤ |a - b| := by
      rcases le_total (c + r) a with ha | ha <;> rcases le_total (c + r) b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right ha, min_eq_right hb]
    let ma := min (c + r) a
    let mb := min (c + r) b
    change |max (c - r) ma - max (c - r) mb| ≤ |a - b|
    refine le_trans ?_ hmin
    rcases le_total (c - r) ma with ha | ha <;> rcases le_total (c - r) mb with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left ha, max_eq_left hb]
  have hcl2_dist : ∀ y₁ y₂ : ℝ × ℝ, dist (cl2 y₁) (cl2 y₂) ≤ dist y₁ y₂ := by
    intro y₁ y₂
    simp only [Prod.dist_eq, Real.dist_eq, cl2]
    exact max_le ((hcl1_dist _ _ _ _).trans (le_max_left _ _))
      ((hcl1_dist _ _ _ _).trans (le_max_right _ _))
  have hcl2_mem : ∀ y : ℝ × ℝ, cl2 y ∈ Metric.closedBall θ_0 (3 * δ_θ) := by
    intro y
    rw [Metric.mem_closedBall, Prod.dist_eq]
    have h1 : ∀ c x : ℝ, |cl1 c (3 * δ_θ) x - c| ≤ 3 * δ_θ := by
      intro c x; dsimp [cl1]
      rw [abs_le]
      refine ⟨by linarith [le_max_left (c - 3 * δ_θ) (min (c + 3 * δ_θ) x)], ?_⟩
      have hm : max (c - 3 * δ_θ) (min (c + 3 * δ_θ) x) ≤ c + 3 * δ_θ :=
        max_le (by linarith only [hδ_θ_pos]) (min_le_left _ _)
      linarith only [hm]
    exact max_le (by simpa [Real.dist_eq] using h1 θ_0.1 y.1)
      (by simpa [Real.dist_eq] using h1 θ_0.2 y.2)
  have hcl2_id : ∀ y ∈ Metric.closedBall θ_0 (3 * δ_θ), cl2 y = y := by
    intro y hy
    rw [Metric.mem_closedBall, Prod.dist_eq] at hy
    have hy1 := abs_le.mp
      (show |y.1 - θ_0.1| ≤ 3 * δ_θ by simpa [Real.dist_eq] using le_trans (le_max_left _ _) hy)
    have hy2 := abs_le.mp
      (show |y.2 - θ_0.2| ≤ 3 * δ_θ by simpa [Real.dist_eq] using le_trans (le_max_right _ _) hy)
    ext
    · dsimp [cl2, cl1]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · dsimp [cl2, cl1]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  let F₀ : ℝ → (ℝ × ℝ) → ℝ := fun V y =>
    screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkNullVec4 u_0 V (cl2 y)))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hu0_4 : u_0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
    ⟨by linarith only [hδ_u_pos], by linarith only [hδ_u_pos]⟩
  have hmk_targ : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ q ∈ Metric.closedBall θ_0 (4 * δ_θ),
      mkNullVec4 u_0 V q ∈ H.c_ch.target := by
    intro V hV q hq
    obtain ⟨hm0, hm1, hm2, hm3⟩ := mkNullVec4_apply u_0 V q
    rw [H.htarget_eq, Set.mem_ofPred, hm0, hm1, hm2, hm3]
    exact ⟨hu4_sub hu0_4, hV, by simpa only [Prod.mk.eta] using hθ4_sub hq⟩
  have hF_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => F₀ p.1 p.2)
      (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ) := by
    have hmap : (Set.Ioo (-H.V_0) 0 ×ˢ (Set.univ : Set (ℝ × ℝ))).MapsTo
        (fun p : ℝ × (ℝ × ℝ) => mkNullVec4 u_0 p.1 (cl2 p.2)) H.c_ch.target := by
      rintro ⟨V, y⟩ ⟨hV, _⟩
      exact hmk_targ V hV (cl2 y)
        (Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) (hcl2_mem y))
    have hmk_c : Continuous (fun p : ℝ × (ℝ × ℝ) => mkNullVec4 u_0 p.1 (cl2 p.2)) :=
      continuous_mkNullVec4.comp
        (continuous_const.prodMk (continuous_fst.prodMk (hcl2_cont.comp continuous_snd)))
    refine continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ => ?_
    have hp_sm := contDiffOn_pderiv4_top 1 H.c_ch.open_target (H.hγ_smooth a b)
    exact (hp_sm.continuousOn.comp hmk_c.continuousOn hmap).abs
  have hF_meas : ∀ V ∈ Set.Ioo (-H.V_0) 0, Measurable (F₀ V) := by
    intro V hV
    have hc : Continuous (F₀ V) := by
      have heq_FV : F₀ V =
          (fun p : ℝ × (ℝ × ℝ) => F₀ p.1 p.2) ∘ (fun y : ℝ × ℝ => (V, y)) := rfl
      rw [heq_FV, ← continuousOn_univ]
      exact hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y _ => ⟨hV, Set.mem_univ y⟩)
    exact hc.measurable
  have hF_nn : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y : ℝ × ℝ, 0 ≤ F₀ V y := fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF_bdd : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y : ℝ × ℝ, F₀ V y ≤ c₀ * H.M_V V := by
    intro V hV y
    let z := mkNullVec4 u_0 V (cl2 y)
    obtain ⟨hm0, hm1, hm2, hm3⟩ := mkNullVec4_apply u_0 V (cl2 y)
    have hz0 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) := by dsimp [z]; rwa [hm0]
    have hz1 : z 1 ∈ Set.Ioo (-H.V_0) 0 := by dsimp [z]; rwa [hm1]
    have hz23 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) := by
      dsimp [z]; rw [hm2, hm3, Prod.mk.eta]
      exact Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) (hcl2_mem y)
    have hst := hd1_strip z hz0 hz1 hz23
    have hs2 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hs3 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hM_nn : 0 ≤ H.M_V V := by linarith [H.hM_V_ge_one V hV]
    have hz1_eq : z 1 = V := hm1
    rw [hz1_eq] at hst
    dsimp [F₀, z, c₀] at hst ⊢
    nlinarith only [hst, hs2, hs3, hM_nn, hC_K_nn]
  have hF_lip : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y₁ y₂ : ℝ × ℝ,
      |F₀ V y₁ - F₀ V y₂| ≤ c₀ * H.M_V V * dist y₁ y₂ := by
    intro V hV y₁ y₂
    let q₁ := cl2 y₁
    let q₂ := cl2 y₂
    have hq₁_3 : q₁ ∈ Metric.closedBall θ_0 (3 * δ_θ) := hcl2_mem y₁
    have hq₂_3 : q₂ ∈ Metric.closedBall θ_0 (3 * δ_θ) := hcl2_mem y₂
    let v_seg : Vec4 := (q₂.1 - q₁.1) • basisVec4 2 + (q₂.2 - q₁.2) • basisVec4 3
    let seg : ℝ → Vec4 := fun t => mkNullVec4 u_0 V q₁ + t • v_seg
    have hseg_eq : ∀ t : ℝ, seg t = mkNullVec4 u_0 V (q₁ + t • (q₂ - q₁)) := by
      intro t; ext i
      fin_cases i <;> simp [seg, v_seg, mkNullVec4_0, mkNullVec4_1, mkNullVec4_2, mkNullVec4_3, basisVec4_apply]
    have hseg_0 : seg 0 = mkNullVec4 u_0 V q₁ := by simp [seg]
    have hseg_1 : seg 1 = mkNullVec4 u_0 V q₂ := by
      rw [hseg_eq 1]; congr 1; ext <;> simp
    have hseg_mem4 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (seg t 2, seg t 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) := by
      intro t ht
      have hconv := convex_closedBall θ_0 (3 * δ_θ) hq₁_3 hq₂_3
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hpt : (1 - t) • q₁ + t • q₂ = q₁ + t • (q₂ - q₁) := by
        ext <;> simp <;> ring
      rw [hpt] at hconv
      obtain ⟨_, _, hm2, hm3⟩ := mkNullVec4_apply u_0 V (q₁ + t • (q₂ - q₁))
      rw [hseg_eq t, hm2, hm3, Prod.mk.eta]
      exact Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) hconv
    have hseg_targ : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ H.c_ch.target := by
      intro t ht
      obtain ⟨_, _, hm2, hm3⟩ := mkNullVec4_apply u_0 V (q₁ + t • (q₂ - q₁))
      have h := hseg_mem4 t ht
      rw [hseg_eq t, hm2, hm3, Prod.mk.eta] at h
      rw [hseg_eq t]
      exact hmk_targ V hV _ h
    have hseg_deriv : ∀ t : ℝ, HasDerivAt seg v_seg t := by
      intro t
      simpa [seg] using ((hasDerivAt_id t).smul_const v_seg).const_add (mkNullVec4 u_0 V q₁)
    -- FTC along seg for each matrix entry (a, b)
    let g_ab : Fin 2 → Fin 2 → ℝ → ℝ := fun a b t =>
      pderiv4 1 (fun r => H.γ_ch r a b) (seg t)
    let dg_ab : Fin 2 → Fin 2 → ℝ → ℝ := fun a b t =>
      (q₂.1 - q₁.1) * pderiv4 2 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t) +
      (q₂.2 - q₁.2) * pderiv4 3 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)
    have hg_deriv : ∀ (a b : Fin 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (g_ab a b) (dg_ab a b t) t := by
      intro a b t ht
      have hp_sm := contDiffOn_pderiv4_top 1 H.c_ch.open_target (H.hγ_smooth a b)
      have hd_z : DifferentiableAt ℝ (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t) :=
        ((hp_sm.of_le hle1).contDiffAt
          (H.c_ch.open_target.mem_nhds (hseg_targ t ht))).differentiableAt one_ne_zero
      have hcomp := hd_z.hasFDerivAt.comp_hasDerivAt t (hseg_deriv t)
      have hval : (fderiv ℝ (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)) v_seg = dg_ab a b t := by
        dsimp [v_seg, dg_ab]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
      rwa [hval] at hcomp
    have hdg_cont : ∀ a b : Fin 2, ContinuousOn (dg_ab a b) (Set.Icc 0 1) := by
      intro a b
      have hp1 := contDiffOn_pderiv4_top 1 H.c_ch.open_target (H.hγ_smooth a b)
      have hp21 := contDiffOn_pderiv4_top 2 H.c_ch.open_target hp1
      have hp31 := contDiffOn_pderiv4_top 3 H.c_ch.open_target hp1
      have hseg_c : Continuous seg :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (continuousOn_const.mul (hp21.continuousOn.comp hseg_c.continuousOn hseg_targ)).add
        (continuousOn_const.mul (hp31.continuousOn.comp hseg_c.continuousOn hseg_targ))
    have hftc_ab : ∀ a b : Fin 2,
        |(|g_ab a b 1| - |g_ab a b 0|)| ≤ ∫ t in (0 : ℝ)..1, |dg_ab a b t| := by
      intro a b
      have hi : IntervalIntegrable (dg_ab a b) volume 0 1 :=
        (hdg_cont a b).intervalIntegrable_of_Icc zero_le_one
      have hsub : ∫ t in (0 : ℝ)..1, dg_ab a b t = g_ab a b 1 - g_ab a b 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hg_deriv a b t (by rwa [Set.uIcc_of_le zero_le_one] at ht)) hi
      calc |(|g_ab a b 1| - |g_ab a b 0|)|
          ≤ |g_ab a b 1 - g_ab a b 0| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |∫ t in (0 : ℝ)..1, dg_ab a b t| := by rw [hsub]
        _ ≤ ∫ t in (0 : ℝ)..1, |dg_ab a b t| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
    have hdiff_F : |F₀ V y₂ - F₀ V y₁| ≤
        ∫ t in (0 : ℝ)..1, (∑ a : Fin 2, ∑ b : Fin 2, |dg_ab a b t|) := by
      have hF_eq : F₀ V y₂ - F₀ V y₁ =
          ∑ a : Fin 2, ∑ b : Fin 2, (|g_ab a b 1| - |g_ab a b 0|) := by
        dsimp [F₀, screenMatAbsSum2, pderivScreenMat4, g_ab, q₁, q₂]
        rw [hseg_0, hseg_1]
        simp only [Fin.sum_univ_two]; ring
      rw [hF_eq]
      have hsum_le : |∑ a : Fin 2, ∑ b : Fin 2, (|g_ab a b 1| - |g_ab a b 0|)| ≤
          ∑ a : Fin 2, ∑ b : Fin 2, ∫ t in (0 : ℝ)..1, |dg_ab a b t| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hftc_ab a b))
      have hint_ab : ∀ a b : Fin 2, IntervalIntegrable (fun t => |dg_ab a b t|) volume 0 1 :=
        fun a b => (hdg_cont a b).abs.intervalIntegrable_of_Icc zero_le_one
      have hsum_int : (∑ a : Fin 2, ∑ b : Fin 2, ∫ t in (0 : ℝ)..1, |dg_ab a b t|) =
          ∫ t in (0 : ℝ)..1, (∑ a : Fin 2, ∑ b : Fin 2, |dg_ab a b t|) := by
        simp only [Fin.sum_univ_two]
        have i0 := intervalIntegral.integral_add (hint_ab 0 0) (hint_ab 0 1)
        have i1 := intervalIntegral.integral_add (hint_ab 1 0) (hint_ab 1 1)
        have i01 := intervalIntegral.integral_add
          ((hint_ab 0 0).add (hint_ab 0 1)) ((hint_ab 1 0).add (hint_ab 1 1))
        linarith only [i0, i1, i01]
      rwa [hsum_int] at hsum_le
    have hpt_dg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∑ a : Fin 2, ∑ b : Fin 2, |dg_ab a b t|) ≤ c₀ * H.M_V V * dist y₁ y₂ := by
      intro t ht
      have hd1 : |q₂.1 - q₁.1| ≤ dist q₁ q₂ := by
        rw [dist_comm, Prod.dist_eq]; exact le_trans (by simp [Real.dist_eq]) (le_max_left _ _)
      have hd2 : |q₂.2 - q₁.2| ≤ dist q₁ q₂ := by
        rw [dist_comm, Prod.dist_eq]; exact le_trans (by simp [Real.dist_eq]) (le_max_right _ _)
      have heach : ∀ a b : Fin 2,
          |dg_ab a b t| ≤ dist q₁ q₂ *
            (|pderiv4 2 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)| +
              |pderiv4 3 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)|) := by
        intro a b
        dsimp [dg_ab]
        have m1 : |(q₂.1 - q₁.1) * pderiv4 2 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)| ≤
            dist q₁ q₂ * |pderiv4 2 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)
        have m2 : |(q₂.2 - q₁.2) * pderiv4 3 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)| ≤
            dist q₁ q₂ * |pderiv4 3 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd2 (abs_nonneg _)
        have htri := (abs_add_le _ _).trans (add_le_add m1 m2)
        linarith only [htri]
      obtain ⟨hm0, hm1, _, _⟩ := mkNullVec4_apply u_0 V (q₁ + t • (q₂ - q₁))
      have hz0 : seg t 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) := by
        rw [hseg_eq t, hm0]; exact hu0_4
      have hz1_eq : seg t 1 = V := by rw [hseg_eq t, hm1]
      have hz1 : seg t 1 ∈ Set.Ioo (-H.V_0) 0 := hz1_eq ▸ hV
      have hst := hd1_strip (seg t) hz0 hz1 (hseg_mem4 t ht)
      rw [hz1_eq] at hst
      have hs1 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (seg t)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsum23 : (∑ a : Fin 2, ∑ b : Fin 2,
          (|pderiv4 2 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)| +
            |pderiv4 3 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)|)) ≤ C_K * H.M_V V := by
        have heq23 : (∑ a : Fin 2, ∑ b : Fin 2,
            (|pderiv4 2 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)| +
              |pderiv4 3 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)|)) =
            screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) (seg t)) +
              screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) (seg t)) := by
          dsimp [screenMatAbsSum2, pderivScreenMat4]
          simp only [Fin.sum_univ_two]; ring
        rw [heq23]; linarith only [hst, hs1]
      have hM_nn : 0 ≤ H.M_V V := by linarith [H.hM_V_ge_one V hV]
      calc (∑ a : Fin 2, ∑ b : Fin 2, |dg_ab a b t|)
          ≤ ∑ a : Fin 2, ∑ b : Fin 2, dist q₁ q₂ *
              (|pderiv4 2 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)| +
                |pderiv4 3 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)|) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => heach a b
        _ = dist q₁ q₂ * (∑ a : Fin 2, ∑ b : Fin 2,
              (|pderiv4 2 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)| +
                |pderiv4 3 (pderiv4 1 (fun r => H.γ_ch r a b)) (seg t)|)) := by
            simp only [Fin.sum_univ_two]; ring
        _ ≤ dist y₁ y₂ * (C_K * H.M_V V) :=
            mul_le_mul (hcl2_dist y₁ y₂) hsum23
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              dist_nonneg
        _ ≤ c₀ * H.M_V V * dist y₁ y₂ := by
            have hdiff_c : 0 ≤ (c₀ - C_K) * H.M_V V * dist y₁ y₂ :=
              mul_nonneg (mul_nonneg (by dsimp [c₀]; linarith only [hC_K_nn]) hM_nn) dist_nonneg
            linarith only [hdiff_c]
    rw [abs_sub_comm]
    refine hdiff_F.trans ?_
    have hint_sum : IntervalIntegrable
        (fun t => ∑ a : Fin 2, ∑ b : Fin 2, |dg_ab a b t|) volume 0 1 := by
      refine (continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ => (hdg_cont a b).abs).intervalIntegrable_of_Icc
        zero_le_one
    calc (∫ t in (0 : ℝ)..1, (∑ a : Fin 2, ∑ b : Fin 2, |dg_ab a b t|))
        ≤ ∫ _ in (0 : ℝ)..1, (c₀ * H.M_V V * dist y₁ y₂) :=
          intervalIntegral.integral_mono_on zero_le_one hint_sum intervalIntegrable_const hpt_dg
      _ = c₀ * H.M_V V * dist y₁ y₂ := by simp
  exact ⟨F₀, hc₀_pos, hF_cont, hF_meas, hF_nn, hF_bdd, hF_lip,
    fun V _ y hy => by dsimp [F₀]; rw [hcl2_id y hy]⟩

end TruthMines.StrongCosmicCensorship
