module

public import TruthMines.Results.WilsonSlabOverlap.Band

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

def Slope (i : Fin 3) (s : ℝ) (g : G) : Prop :=
  ∃ c : ℝ, 1/2 ≤ c ∧ c ≤ 1 ∧ quat g = (c : ℍ) + (c*s) • axis i

theorem slope_exists (i : Fin 3) {s : ℝ} (hs : |s| ≤ 1/8) : ∃ g, Slope i s g := by
  obtain ⟨g,c,hl,hu,_,hg⟩ := sloped_turn i s hs
  exact ⟨g,c,hl,hu,hg⟩

theorem Slope.inv {i : Fin 3} {s : ℝ} {g : G} (h : Slope i s g) :
    Slope i (-s) g⁻¹ := by
  obtain ⟨c,hl,hu,hg⟩ := h
  have he : star (axis i) = -axis i := by fin_cases i <;> apply Quaternion.ext <;> simp [axis]
  exact ⟨c,hl,hu,by simp [hg,he]⟩

theorem Slope.cost {i : Fin 3} {s : ℝ} {g : G} (h : Slope i s g) :
    1 - (quat g).re ≤ ‖(quat g).im‖ ^ 2 ∧ ‖(quat g).im‖ ≤ |s| := by
  obtain ⟨c,hl,hu,hg⟩ := h
  have hr : (quat g).re = c := by simp [hg]
  have hi : (axis i).im = axis i := by fin_cases i <;> rfl
  have h0 : 0 ≤ c := by linarith
  constructor
  · nlinarith [real_im (quat g), quat_norm g]
  · rw [hg]
    simp only [Quaternion.im_add, Quaternion.im_coe, Quaternion.im_smul, zero_add, hi,
      norm_smul, Real.norm_eq_abs, axis_norm, mul_one,abs_mul,abs_of_nonneg h0]
    exact mul_le_of_le_one_left (abs_nonneg _) hu

theorem slope_band {i : Fin 3} {s w : ℝ} {g : G} {q : ℍ} (hg : Slope i s g)
    (hs : |s| ≤ 1/8) (hq : ‖q‖ = 1) (hn : narrow (quat g * q) w i) :
    |q.re + s * (axis i * q).re| ≤ w / 16 ∧ 1/4 ≤ |(axis i * q).re| := by
  obtain ⟨c,hc,hu,hg'⟩ := hg
  have he : ((quat g) * q).re = c * (q.re + s * (axis i * q).re) := by
    rw [hg',add_mul,Quaternion.coe_mul_eq_smul,smul_mul_assoc]
    simp
    ring
  have hd : (axis i * (quat g * q)).re = c * ((axis i * q).re - s * q.re) := by
    rw [hg',add_mul,Quaternion.coe_mul_eq_smul,smul_mul_assoc,mul_add,mul_smul_comm,
      mul_smul_comm,← mul_assoc (axis i) (axis i),axis_sq]
    simp
    ring
  obtain ⟨hx,hy⟩ := hn
  have hc0 : 0 ≤ c := by linarith
  rw [he,abs_mul,abs_of_nonneg hc0] at hx
  rw [hd,abs_mul,abs_of_nonneg hc0] at hy
  have h := hy.trans (mul_le_of_le_one_left (abs_nonneg _) hu)
  have hy' := h.trans (abs_sub _ _)
  have hz : |s*q.re| ≤ 1/8 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg s) ((abs_re_le q).trans_eq hq)).trans hs
  exact ⟨by nlinarith [abs_nonneg (q.re + s * (axis i * q).re)], by linarith⟩

theorem slope_separated {i : Fin 3} {w s t : ℝ} {g h : G} {q : ℍ}
    (hg : Slope i s g) (hh : Slope i t h) (hs : |s| ≤ 1/8) (ht : |t| ≤ 1/8)
    (hw : 0 < w) (hst : w ≤ |s-t|) (hq : ‖q‖ = 1)
    (hn : narrow (quat g * q) w i) (hn' : narrow (quat h * q) w i) : False := by
  obtain ⟨hx,hy⟩ := slope_band hg hs hq hn
  obtain ⟨hx',_⟩ := slope_band hh ht hq hn'
  have ha := (abs_sub _ _).trans (add_le_add hx hx')
  rw [show q.re + s * (axis i * q).re - (q.re + t * (axis i * q).re) =
      (s-t) * (axis i * q).re by ring, abs_mul] at ha
  nlinarith [mul_le_mul hst hy (by norm_num) (abs_nonneg _)]

end TruthMines.Results.WilsonSlabOverlap
