module

public import TruthMines.Results.LatticeSpectralCondition.Separation

/-!
# Quadratic shortening of the slit by a disk automorphism
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open Polynomial

variable {r q : ℝ} {z : ℂ}

/-- The preimage of [0,r²] under this quadratic rational map contains
the entire slit [0,q], since the endpoints map to r and -r before squaring. -/
private theorem land_interval (hr : 0 ≤ r) (hr' : r < 1) (hq' : q < 1)
    (hqr : q*(1+r^2) = 2*r) {x : ℝ} (hx : x ∈ Set.Icc 0 q) :
    ∃ y : ℝ, y ∈ Set.Icc (0 : ℝ) (r^2) ∧ (flipDisk r x)^2 = y := by
  have hd : 0 < 1 - r * x :=
    sub_pos.mpr ((mul_le_of_le_one_right hr (hx.2.trans hq'.le)).trans_lt hr')
  have hu : (r-x)/(1-r*x) ≤ r := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-r^2 by nlinarith)]
  have hl : -r ≤ (r-x)/(1-r*x) := by
    rw [le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right hx.2 (by positivity : 0 ≤ 1+r^2)]
  refine ⟨((r-x)/(1-r*x))^2, ⟨sq_nonneg _, ?_⟩, by simp [flipDisk]⟩
  nlinarith

theorem PolynomialTest.landen (h : PolynomialTest z q)
    (hr : 0 ≤ r) (hr' : r < 1) (hq' : q < 1) (hqr : q*(1+r^2) = 2*r)
    (hz : ‖z‖ ≤ 1) : PolynomialTest ((flipDisk r z)^2) (r^2) := by
  intro P a b ha hb hI hD
  let S := {ε : ℝ | (‖P.eval ((flipDisk r z)^2)‖ - ε)^2 ≤ (a + ε) * (b + ε)}
  by_cases h0 : ‖P.eval ((flipDisk r z)^2)‖ = 0
  · rw [h0, zero_pow (by decide : 2 ≠ 0)]; exact (mul_pos ha hb).le
  have hp := (norm_nonneg _).lt_of_ne (Ne.symm h0)
  have hs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have sub : Set.Ioo 0 ‖P.eval ((flipDisk r z)^2)‖ ⊆ S := by
    intro ε hε
    obtain ⟨Q, hQ⟩ := approx_flip (P.comp (X^2)) hr hr' hε.1
    simp only [eval_comp, eval_pow, eval_X] at hQ
    have he (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖Q.eval w‖ ≤ ‖P.eval ((flipDisk r w)^2)‖ + ε := by
      have d := norm_sub_norm_le (Q.eval w) (P.eval ((flipDisk r w)^2))
      rw [norm_sub_rev] at d
      linarith [hQ w hw]
    have hlow : ‖P.eval ((flipDisk r z)^2)‖ - ε ≤ ‖Q.eval z‖ := by
      linarith [(norm_sub_norm_le _ _).trans (hQ z hz)]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hε.2.le) hlow 2).trans
      (h Q _ _ (add_pos ha hε.1) (add_pos hb hε.1) ?_ ?_)
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := land_interval hr hr' hq' hqr hx
      have hx' : ‖(x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2.trans hq'.le
      refine (he x hx').trans (add_le_add ?_ le_rfl)
      rw [hxy]; exact hI y hy
    · intro w hw
      have hh := pow_le_one₀ (norm_nonneg _) (flip_disk hr hr' hw) (n := 2)
      exact (he w hw).trans (add_le_add (hD _ (by rwa [norm_pow])) le_rfl)
  have hcl : (0 : ℝ) ∈ closure (Set.Ioo 0 ‖P.eval ((flipDisk r z)^2)‖) := by
    rw [closure_Ioo hp.ne]; exact ⟨le_rfl, hp.le⟩
  simpa [S] using (closure_minimal sub hs hcl : (0 : ℝ) ∈ S)

end TruthMines.LatticeSpectralCondition
