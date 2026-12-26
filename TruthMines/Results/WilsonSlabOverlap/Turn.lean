module

public import TruthMines.Results.WilsonSlabOverlap.Rotation

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion Matrix RealInnerProductSpace

theorem quat_onto (q : ℍ) (hq : ‖q‖ = 1) : ∃ g : G, quat g = q := by
  exact ⟨unquat q hq, quat_unquat q hq⟩

/-- Rotation of prescribed imaginary part in the closed positive hemisphere. -/
theorem small_turn (u : ℍ) (hu : ‖u‖ ≤ 1) :
    ∃ g : G, (quat g).im = u.im ∧ 0 ≤ (quat g).re ∧
      1 - (quat g).re ≤ ‖u‖ ^ 2 := by
  let t := Real.sqrt (1 - ‖u.im‖ ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t ^ 2 = 1 - ‖u.im‖ ^ 2 := Real.sq_sqrt
    (by nlinarith [norm_nonneg u.im, (norm_im_le u).trans hu])
  let q : ℍ := (t : ℍ) + u.im
  have hre : q.re = t := by simp [q]
  have him : q.im = u.im := by simp [q]
  have hn : ‖q‖ = 1 := by
    have h := real_im q
    rw [him,hre] at h
    nlinarith [norm_nonneg q]
  obtain ⟨g,hg⟩ := quat_onto q hn
  refine ⟨g, ?_⟩
  rw [hg, him, hre]
  exact ⟨rfl,ht,by nlinarith [sq_nonneg u.re, sq_nonneg ‖u.im‖, real_im u]⟩

theorem inner_im (u v : ℍ) : ⟪u.im,v.im⟫ = ⟪u,v.im⟫ := by
  simp [Quaternion.inner_def]

theorem tilt_one (u : ℍ) (g h : G) (hi : (quat g).im = u.im)
    (hr : 1 - (quat g).re ≤ ‖u‖ ^ 2) :
    ⟪u,(quat h).im⟫ - ‖u‖ ^ 2 ≤ (quat (h * g⁻¹)).re - (quat h).re := by
  have hx : (quat (h * g⁻¹)).re =
      (quat g).re * (quat h).re + ⟪(quat g).im,(quat h).im⟫ := by
    simp [Quaternion.inner_def]
    ring
  rw [hx,hi,inner_im]
  have h1 (k : G) : (quat k).re ≤ 1 :=
    (le_abs_self _).trans ((abs_re_le _).trans (quat_norm k).le)
  nlinarith [mul_nonneg (sub_nonneg.mpr (h1 g)) (sub_nonneg.mpr (h1 h))]

end TruthMines.Results.WilsonSlabOverlap
