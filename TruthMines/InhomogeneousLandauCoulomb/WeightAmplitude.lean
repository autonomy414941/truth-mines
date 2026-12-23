import TruthMines.InhomogeneousLandauCoulomb.AmplitudeWeight
import TruthMines.InhomogeneousLandauCoulomb.WeightProduction

/-!
# The convex weight as a function of the amplitude

`beta`, `gam` are the functions of `AmplitudeWeight` rescaled to the amplitude `s = scale * x`. They
satisfy the hypotheses of `integral_collision_weight_le` for amplitudes at most `401/400`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

namespace Weight

/-- The convex functional at amplitude `s`. -/
def beta (s : ℝ) : ℝ := (s / scale * K1 (s / scale) - K2 (s / scale)) / scale

/-- `beta'`. -/
def beta1 (s : ℝ) : ℝ := K1 (s / scale) / scale ^ 2

/-- The function whose gradient controls the dissipation. -/
def gam (s : ℝ) : ℝ := G (s / scale)

/-- `gam'`. -/
def gam1 (s : ℝ) : ℝ := H (s / scale) / scale

/-- `gam''`. -/
def gam2 (s : ℝ) : ℝ :=
  (s / scale) ^ 2 * (12 - 16 * (s / scale) + 6 * (s / scale) ^ 2) / (1 - s / scale) ^ 3 / scale ^ 2

lemma scale_pos : 0 < scale := by norm_num [scale]

lemma div_scale_lt {s : ℝ} (hs : s < scale) : s / scale < 1 := (div_lt_one scale_pos).mpr hs

lemma hasDerivAt_div_scale (s : ℝ) : HasDerivAt (fun s => s / scale) scale⁻¹ s := by
  simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const scale⁻¹

lemma smooth_aux : ContDiffOn ℝ 2 beta (Ioi 0 ∩ {s | s < scale}) ∧
    ContDiffOn ℝ 2 gam (Ioi 0 ∩ {s | s < scale}) := by
  have hc := scale_pos.ne'
  constructor <;> intro s hs <;> refine ContDiffAt.contDiffWithinAt ?_ <;>
    have h0 : 1 - s / scale ≠ 0 := by linarith [div_scale_lt hs.2]
  · unfold beta K1 K2
    fun_prop (disch := first | assumption | positivity)
  · unfold gam G
    fun_prop (disch := first | assumption | positivity)

lemma flat_beta : Flat scale beta beta1 fun s => gam1 s ^ 2 / s := by
  have hc := scale_pos.ne'
  refine ⟨smooth_aux.1, fun s h0 hs => ?_, fun s h0 hs => ?_⟩
  · have hx := div_scale_lt hs
    have d := hasDerivAt_div_scale s
    have h1 : 1 - s / scale ≠ 0 := by linarith
    refine (((d.mul ((hasDerivAt_K1 hx).comp s d)).sub ((hasDerivAt_K2 hx).comp s d)).div_const
      scale).congr_deriv ?_
    simp only [beta1, L, H, Function.comp]
    generalize K1 (s / scale) = κ
    set x := s / scale
    field_simp
    ring
  · have hx := div_scale_lt hs
    have h1 : 1 - s / scale ≠ 0 := by linarith
    refine (((hasDerivAt_K1 hx).comp s (hasDerivAt_div_scale s)).div_const
      (scale ^ 2)).congr_deriv ?_
    have e : s = s / scale * scale := by field_simp
    have hx0 : s / scale ≠ 0 := by positivity
    simp only [gam1, L, H]
    set x := s / scale
    rw [e]
    field_simp

lemma flat_gam : Flat scale gam gam1 gam2 := by
  refine ⟨smooth_aux.2, fun s h0 hs => ?_, fun s h0 hs => ?_⟩
  · refine ((hasDerivAt_G (div_scale_lt hs)).comp s (hasDerivAt_div_scale s)).congr_deriv ?_
    simp [gam1, div_eq_mul_inv]
  · refine (((hasDerivAt_H (div_scale_lt hs)).comp s
      (hasDerivAt_div_scale s)).div_const scale).congr_deriv ?_
    simp only [gam2]; ring

/-! ### Bounds -/

/-- A comparison principle for functions vanishing at `0`. -/
lemma le_of_deriv_le {f f' φ φ' : ℝ → ℝ} {x : ℝ} (hx0 : 0 ≤ x) (hf : ∀ y ≤ x, HasDerivAt f (f' y) y)
    (hφ : ∀ y, HasDerivAt φ (φ' y) y) (h0 : f 0 ≤ φ 0) (hle : ∀ y, 0 < y → y < x → f' y ≤ φ' y) :
    f x ≤ φ x := by
  have h : MonotoneOn (fun y => φ y - f y) (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun y hy => ((hφ y).sub (hf y hy.2)).continuousAt.continuousWithinAt)
      (fun y hy => ?_) (fun y hy => ?_) <;> rw [interior_Icc] at hy
    · exact ((hφ y).sub (hf y hy.2.le)).differentiableAt.differentiableWithinAt
    · have hd : HasDerivAt (fun y => φ y - f y) (φ' y - f' y) y := (hφ y).sub (hf y hy.2.le)
      rw [hd.deriv]; linarith [hle y hy.1 hy.2]
  have := h ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only at this
  linarith

/-- The constant in the crude bounds. -/
def big : ℝ := 16 * 64 ^ 4

lemma inv_bound {x : ℝ} (hx : x ≤ 63 / 64) : (1 - x)⁻¹ ≤ 64 := by
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

lemma H_sq_le {x : ℝ} (h0 : 0 < x) (hx : x ≤ 63 / 64) : L x ≤ big * x ^ 5 := by
  have hi := inv_bound hx
  have hi0 : 0 < (1 - x)⁻¹ := inv_pos.mpr (by linarith)
  have h1 : (4 - 3 * x) ^ 2 ≤ 16 := by nlinarith
  have h2 : ((1 - x)⁻¹) ^ 4 ≤ 64 ^ 4 := by gcongr
  calc L x = x ^ 5 * ((4 - 3 * x) ^ 2 * ((1 - x)⁻¹) ^ 4) := by
        simp only [L, div_eq_mul_inv, inv_pow]; ring
    _ ≤ x ^ 5 * (16 * 64 ^ 4) := by gcongr
    _ = _ := by simp only [big]; ring

lemma K1_le {x : ℝ} (h0 : 0 < x) (hx : x ≤ 63 / 64) : K1 x ≤ big * x ^ 6 := by
  refine le_of_deriv_le (φ := fun x => big * x ^ 6) h0.le
    (fun y hy => hasDerivAt_K1 (by linarith)) (fun y => (hasDerivAt_pow 6 y).const_mul big)
    (by simp) (fun y h1 h2 => (H_sq_le h1 (by linarith)).trans ?_)
  have : 0 ≤ big * y ^ 5 := by simp only [big]; positivity
  norm_num; linarith

lemma K1_pos {x : ℝ} (h0 : 0 < x) (hx : x < 1) : 0 < K1 x := by
  have h : StrictMonoOn K1 (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun y hy => (hasDerivAt_K1 (hy.2.trans_lt hx)).continuousAt.continuousWithinAt)
      (fun y hy => ?_)
    rw [interior_Icc] at hy
    rw [(hasDerivAt_K1 (hy.2.trans hx)).deriv]
    have h1 : 0 < y := hy.1
    have h2 : 0 < 1 - y := by linarith [hy.2]
    have h3 : 0 < 4 - 3 * y := by linarith
    simp only [L]; positivity
  simpa using h ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0

lemma beta_aux_pos {x : ℝ} (h0 : 0 < x) (hx : x < 1) : 0 < x * K1 x - K2 x := by
  have hd : ∀ y < 1, HasDerivAt (fun x => x * K1 x - K2 x) (K1 y) y := fun y hy => by
    refine (((hasDerivAt_id y).mul (hasDerivAt_K1 hy)).sub (hasDerivAt_K2 hy)).congr_deriv ?_
    simp only [L, H, id, div_pow]
    ring
  have h : StrictMonoOn (fun x => x * K1 x - K2 x) (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun y hy => (hd y (hy.2.trans_lt hx)).continuousAt.continuousWithinAt) (fun y hy => ?_)
    rw [interior_Icc] at hy
    rw [(hd y (hy.2.trans hx)).deriv]
    exact K1_pos hy.1 (hy.2.trans hx)
  simpa using h ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0

variable {s : ℝ}

lemma div_scale_le (hs : s ≤ 401 / 400) : s / scale ≤ 63 / 64 := by
  rw [div_le_iff₀ scale_pos]; norm_num [scale]; linarith

lemma beta_pos (h0 : 0 < s) (hs : s ≤ 401 / 400) : 0 < beta s := by
  have hx := div_scale_le hs
  exact div_pos (beta_aux_pos (div_pos h0 scale_pos) (by linarith)) scale_pos

lemma beta1_pos (h0 : 0 < s) (hs : s ≤ 401 / 400) : 0 < beta1 s := by
  have hx := div_scale_le hs
  exact div_pos (K1_pos (div_pos h0 scale_pos) (by linarith)) (pow_pos scale_pos 2)

lemma div_scale_le_self (h0 : 0 < s) : s / scale ≤ s :=
  div_le_self h0.le (by norm_num [scale])

lemma beta1_le (h0 : 0 < s) (hs : s ≤ 401 / 400) : beta1 s ≤ big * s ^ 6 := by
  have hx0 := div_pos h0 scale_pos
  have hb : 0 ≤ big := by norm_num [big]
  calc beta1 s ≤ K1 (s / scale) := div_le_self (K1_pos hx0 (by linarith [div_scale_le hs])).le
        (by norm_num [scale])
    _ ≤ big * (s / scale) ^ 6 := K1_le hx0 (div_scale_le hs)
    _ ≤ _ := by gcongr; exact div_scale_le_self h0

lemma beta_le (h0 : 0 < s) (hs : s ≤ 401 / 400) : beta s ≤ big * s ^ 7 := by
  have hx0 := div_pos h0 scale_pos
  have hb : 0 ≤ big := by norm_num [big]
  have hx := div_scale_le hs
  have h1 := H_sq_nonneg_K2 hx0.le (by linarith : s / scale < 1)
  have h2 := K1_pos hx0 (by linarith)
  calc beta s ≤ s / scale * K1 (s / scale) - K2 (s / scale) :=
        div_le_self (beta_aux_pos hx0 (by linarith)).le (by norm_num [scale])
    _ ≤ s / scale * K1 (s / scale) := by linarith
    _ ≤ s * (big * s ^ 6) := by
        refine mul_le_mul (div_scale_le_self h0) ((K1_le hx0 hx).trans ?_) h2.le h0.le
        gcongr; exact div_scale_le_self h0
    _ = _ := by ring

/-- The weight inequality in terms of the amplitude. -/
lemma weight_amplitude (h0 : 0 < s) (hs : s ≤ 401 / 400) :
    0 ≤ s * beta1 s - 6 * beta s - (s ^ 2 * beta1 s - s * beta s - gam s ^ 2) := by
  have hc := scale_pos
  have h1 := weight_nonneg (div_pos h0 hc) (div_scale_le hs)
  have e : s = s / scale * scale := by field_simp
  have h2 : s * beta1 s - 6 * beta s - (s ^ 2 * beta1 s - s * beta s - gam s ^ 2)
      = ((6 - scale * (s / scale)) * K2 (s / scale) - 5 * (s / scale) * K1 (s / scale)
        + scale * G (s / scale) ^ 2) / scale := by
    simp only [beta, beta1, gam]
    generalize K1 (s / scale) = κ₁
    generalize K2 (s / scale) = κ₂
    generalize G (s / scale) = κ₃
    field_simp
    ring
  rw [h2]; positivity

lemma gam_sq_le (h0 : 0 < s) (hs : s ≤ 401 / 400) : gam s ^ 2 ≤ 64 ^ 2 * 2 * s ^ 7 := by
  have hx0 := div_pos h0 scale_pos
  have hx := div_scale_le hs
  have hi := inv_bound hx
  have hi0 : 0 < (1 - s / scale)⁻¹ := inv_pos.mpr (by linarith)
  have h1 : gam s ≤ s ^ 4 * 64 := by
    simp only [gam, G, div_eq_mul_inv _ (1 - s / scale)]
    gcongr
    exact div_scale_le_self h0
  have h2 : 0 ≤ gam s := by
    simp only [gam, G, div_eq_mul_inv _ (1 - s / scale)]; positivity
  calc gam s ^ 2 ≤ (s ^ 4 * 64) ^ 2 := by gcongr
    _ = 64 ^ 2 * s * s ^ 7 := by ring
    _ ≤ _ := by gcongr; linarith

/-- All crude bounds needed for the collision inequality. -/
lemma crude (h0 : 0 < s) (hs : s ≤ 401 / 400) :
    |beta s| ≤ 2 ^ 10 * big * s ^ 2 ∧ |beta1 s| ≤ 2 ^ 10 * big * s ∧
    |gam1 s ^ 2 / s| ≤ 2 ^ 10 * big ∧ |gam s| ≤ 2 ^ 10 * big * s ^ 2 ∧
    |gam1 s| ≤ 2 ^ 10 * big * s ∧ |gam2 s| ≤ 2 ^ 10 * big := by
  have hc := scale_pos
  have hc1 : 1 ≤ scale := by norm_num [scale]
  have hx0 := div_pos h0 hc
  have hx := div_scale_le hs
  have hxs := div_scale_le_self h0
  have hb : 0 < big := by norm_num [big]
  have hs2 : s ≤ 2 := by linarith
  have e : s = s / scale * scale := by field_simp
  have hi := inv_bound hx
  have hi0 : 0 < (1 - s / scale)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos (beta_pos h0 hs)]
    calc _ ≤ big * s ^ 7 := beta_le h0 hs
      _ = big * s ^ 5 * s ^ 2 := by ring
      _ ≤ big * 2 ^ 5 * s ^ 2 := by gcongr
      _ ≤ _ := by gcongr ?_ * s ^ 2; nlinarith
  · rw [abs_of_pos (beta1_pos h0 hs)]
    calc _ ≤ big * s ^ 6 := beta1_le h0 hs
      _ = big * s ^ 5 * s := by ring
      _ ≤ big * 2 ^ 5 * s := by gcongr
      _ ≤ _ := by gcongr ?_ * s; nlinarith
  · have h1 : gam1 s ^ 2 / s = L (s / scale) / scale ^ 3 := by
      have hx0' := hx0.ne'
      have h1 : 1 - s / scale ≠ 0 := by linarith
      simp only [gam1, L, H]
      set x := s / scale
      rw [e]
      field_simp
    have h3 : 0 < 4 - 3 * (s / scale) := by linarith
    have h4 : 0 < 1 - s / scale := by linarith
    have hL : 0 ≤ L (s / scale) := by simp only [L]; positivity
    rw [h1, abs_of_nonneg (by positivity)]
    calc _ ≤ L (s / scale) := div_le_self hL (one_le_pow₀ hc1)
      _ ≤ big * (s / scale) ^ 5 := H_sq_le hx0 hx
      _ ≤ big * 1 := by gcongr; exact pow_le_one₀ hx0.le (by linarith)
      _ ≤ _ := by nlinarith
  · simp only [gam, G, div_eq_mul_inv _ (1 - s / scale)]
    rw [abs_of_pos (by positivity)]
    calc _ ≤ (s / scale) ^ 4 * 64 := by gcongr
      _ ≤ s ^ 4 * 64 := by gcongr
      _ = (s ^ 2 * 64) * s ^ 2 := by ring
      _ ≤ (2 ^ 2 * 64) * s ^ 2 := by gcongr
      _ ≤ _ := by gcongr ?_ * s ^ 2; norm_num [big]
  · have h3 : 0 < 4 - 3 * (s / scale) := by linarith
    have h1 : gam1 s = (s / scale) ^ 3 * (4 - 3 * (s / scale)) * (1 - s / scale)⁻¹ ^ 2 / scale := by
      simp only [gam1, H, div_eq_mul_inv, inv_pow]
    rw [h1, abs_of_pos (by positivity)]
    calc _ ≤ (s / scale) ^ 3 * (4 - 3 * (s / scale)) * (1 - s / scale)⁻¹ ^ 2 :=
          div_le_self (by positivity) hc1
      _ ≤ s ^ 3 * 4 * 64 ^ 2 := by gcongr; linarith
      _ = s ^ 2 * 4 * 64 ^ 2 * s := by ring
      _ ≤ 2 ^ 2 * 4 * 64 ^ 2 * s := by gcongr
      _ ≤ _ := by gcongr ?_ * s; norm_num [big]
  · have h3 : 0 < 12 - 16 * (s / scale) + 6 * (s / scale) ^ 2 := by
      nlinarith [sq_nonneg (s / scale - 4 / 3)]
    have h4 : 12 - 16 * (s / scale) + 6 * (s / scale) ^ 2 ≤ 12 := by nlinarith
    have h1 : gam2 s = (s / scale) ^ 2 * (12 - 16 * (s / scale) + 6 * (s / scale) ^ 2)
        * (1 - s / scale)⁻¹ ^ 3 / scale ^ 2 := by
      simp only [gam2, div_eq_mul_inv, inv_pow]
    rw [h1, abs_of_pos (by positivity)]
    calc _ ≤ (s / scale) ^ 2 * (12 - 16 * (s / scale) + 6 * (s / scale) ^ 2)
          * (1 - s / scale)⁻¹ ^ 3 := div_le_self (by positivity) (one_le_pow₀ hc1)
      _ ≤ 2 ^ 2 * 12 * 64 ^ 3 := by gcongr; linarith
      _ ≤ _ := by norm_num [big]

end Weight

end TruthMines.LandauCoulomb
