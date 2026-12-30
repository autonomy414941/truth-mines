module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.HybridDensity.Residue

/-! # The averaged ratio estimate with both scales free -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (band poly)

open HybridDensity Complex MeasureTheory DirichletCharacter
open TruthMines.Core.NumberTheory.Analytic
open scoped Classical

theorem averaged_ratio {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) {k : ℕ} (hk : 6 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (∀ w : ℂ, 1 / 2 < w.re → poleFreeLFunction χ w ≠ 0) →
      ∀ (h : ℝ) (N : ℕ) (T X Y b : ℝ), 0 < h → 2 ≤ T → (q:ℝ) ≤ T^2 →
        1 ≤ X → X ≤ Y → 0 < b → Y * Real.exp b ≤ N →
      ∀ s : ℂ, 7/8 ≤ s.re → s.re < 1 → |s.im| ≤ 2*T →
        ‖poly (rows χ h) N (averaged k X Y b) s‖ ≤ C *
          (X ^ (-(1/8):ℝ) * T^ε +
            if χ = 1 then h * (Y * Real.exp b)^(1-s.re) / (b * ‖1-s‖^2) else 0) := by
  obtain ⟨A,hA,he⟩ := ratio_error hε hε' hk
  obtain ⟨B,_,hr⟩ := residue_average k
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro q _ χ hne h N T X Y b hh hT hq hX hXY hb hN s hs hs' ht
  have hX0 : 0 < X := by linarith
  have hY := hX0.trans_le hXY
  have ht0 : 0 < T := by linarith
  let f := fun v : ℝ => poly (rows χ h) N (band k (dilate X b v) (dilate Y b v)) s
  let g := fun v : ℝ => ratioNum χ h k (dilate X b v) (dilate Y b v) s (1-s)
  have hf : Continuous f := continuous_band_sum k N hX0 hY b
    (fun n => rows χ h n * (n:ℂ)^(-s))
  have hn : 1 - s ≠ 0 := by
    intro he; have := congrArg Complex.re he; simp at this; linarith
  have hg : Continuous g := continuous_residue χ hX0 hY b h k s hn
  have hdiff : ‖∫ v in (0:ℝ)..1, f v - g v‖ ≤ A * (X ^ (-(1/8):ℝ) * T^ε) := by
    apply norm_average_le
    intro v hv
    have hx := (dilate_range hX0 hb hv).1
    have hy := (dilate_range hY hb hv).2
    refine (he _ χ hne h N T _ _ hh hT hq (hX.trans hx) (dilate_mono hXY b v)
      (hy.trans hN) s hs hs' ht).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hX0 hx (by norm_num)) (by positivity)) (by linarith)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 1)
    (hg.intervalIntegrable 0 1)] at hdiff
  have hres := hr q χ X Y b h hX0 hXY hb hh s hs'
  rw [poly_averaged k N hX0 hY b, mul_add]
  change ‖∫ v in (0:ℝ)..1, f v‖ ≤ _
  have hnrm (z w : ℂ) : ‖z‖ ≤ ‖z-w‖ + ‖w‖ := by simpa using norm_add_le (z-w) w
  refine (hnrm _ (∫ v in (0:ℝ)..1, g v)).trans (add_le_add
    (hdiff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (hres.trans ?_))
  split
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · simp

end TruthMines.Results.HybridDensity.LogFree
