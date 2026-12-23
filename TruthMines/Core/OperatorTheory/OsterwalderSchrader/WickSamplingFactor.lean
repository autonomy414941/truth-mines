module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeKernel
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Removing positive real zeros without increasing a half-plane bound

The sampling argument for Wilson Euclidean correlations uses the disk Schwarz
lemma after a Cayley change of variable. The divided difference at the removed
zero is its derivative, so the bound is preserved even at that point.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open Metric Set ComplexTime

/-- The elementary right-half-plane Blaschke factor for a positive real zero. -/
def factor (a : ℝ) (z : ℂ) : ℂ := (z - a) / (z + a)

/-- The Cayley inverse from the disk to the right half-plane centered at a positive real. -/
def fromDisk (a : ℝ) (w : ℂ) : ℂ := a * ((1+w)/(1-w))

private theorem denom_ne {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ openHalf) :
    z + (a:ℂ) ≠ 0 := by
  intro he
  have h := congrArg Complex.re he
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h
  change 0 < z.re at hz
  linarith

private theorem one_sub_ne {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) : 1-w ≠ 0 := by
  intro he
  have : w=1 := (sub_eq_zero.mp he).symm
  simp [this] at hw

private theorem factor_ball {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ openHalf) :
    factor a z ∈ ball (0:ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, factor, norm_div, div_lt_one (norm_pos_iff.mpr (denom_ne ha hz))]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,add_zero,sub_zero]
  change 0 < z.re at hz
  nlinarith [mul_pos hz ha]

theorem fromDisk_half {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) :
    fromDisk a w ∈ openHalf := by
  change 0 < (a * ((1+w)/(1-w)) : ℂ).re
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_pos ha
  have hnorm : ‖w‖ < 1 := by simpa using hw
  have hsq : Complex.normSq w < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]
  have hd : 0 < Complex.normSq (1-w) := Complex.normSq_pos.mpr (one_sub_ne hw)
  rw [Complex.div_re]
  simp only [Complex.one_re,Complex.one_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    zero_add,zero_sub]
  simp only [Complex.normSq_apply] at hsq
  field_simp
  nlinarith

theorem differentiableOn_fromDisk (a : ℝ) : DifferentiableOn ℂ (fromDisk a) (ball (0:ℂ) 1) := by
  unfold fromDisk
  fun_prop (disch := exact fun _ hw => one_sub_ne hw)

private theorem fromDisk_factor {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ openHalf) :
    fromDisk a (factor a z) = z := by
  have h1 := one_sub_ne (factor_ball ha hz)
  have h2 := denom_ne ha hz
  unfold fromDisk factor at *
  have haC : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp [haC]; ring

/-- Dividing by one sample zero preserves the very same uniform half-plane bound. -/
theorem remove_zero {a M : ℝ} (ha : 0 < a) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f openHalf) (hM : ∀ z ∈ openHalf, ‖f z‖ ≤ M) (hz : f a = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g openHalf ∧
      (∀ z ∈ openHalf, ‖g z‖ ≤ M) ∧ ∀ z ∈ openHalf, f z = factor a z * g z := by
  let F := f ∘ fromDisk a
  have hFrom := differentiableOn_fromDisk a
  have hTo : DifferentiableOn ℂ (factor a) openHalf := by
    unfold factor
    fun_prop (disch := exact fun _ hw => denom_ne ha hw)
  have hF : DifferentiableOn ℂ F (ball (0:ℂ) 1) :=
    hf.comp hFrom (fun _ hw => fromDisk_half ha hw)
  have hF0 : F 0 = 0 := by simpa [F,fromDisk] using hz
  have hmaps : MapsTo F (ball (0:ℂ) 1) (closedBall (F 0) M) := by
    intro w hw
    rw [Metric.mem_closedBall,hF0, dist_zero_right]
    exact hM _ (fromDisk_half ha hw)
  let g := dslope F 0 ∘ factor a
  refine ⟨g,?_,?_,?_⟩
  · exact ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ zero_lt_one)).mpr hF).comp hTo
      (fun _ h => factor_ball ha h)
  · intro z h
    simpa [g] using Complex.norm_dslope_le_div_of_mapsTo_ball hF hmaps (factor_ball ha h)
  · intro z h
    have he := sub_smul_dslope_of_zero hF0 (factor a z)
    simpa [F,g, fromDisk_factor ha h, smul_eq_mul] using he.symm

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
