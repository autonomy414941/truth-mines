module

public import TruthMines.Results.PositiveTwists.Growth
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The first pair, and its sensitivity to the regular logarithm -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {F G B B' : ι → ℂ → ℂ} {ε : ℝ}


def phase (D : Rows ι) (B : ι → ℂ → ℂ) (t : ℝ) : ℝ :=
  (B D.key (t * I)).im

theorem Driven.phase_deriv (h : D.Driven L A B) (t : ℝ) :
    HasDerivAt (D.phase B) (deriv (B D.key) (t * I)).re t := by
  have ht := (h.diff D.key (t * I) (by norm_num)).hasDerivAt
  have h' : HasDerivAt (fun z : ℂ => B D.key (z*I) * (-I))
      (deriv (B D.key) (t * I)) (t : ℂ) := by
    simpa [mul_assoc] using ((ht.comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).mul_const I)).mul_const (-I))
  unfold phase
  simpa [Function.comp_def] using h'.real_of_complex

theorem Driven.phase_zero (h : D.Driven L A B) : D.phase B 0 = 0 := by
  have he := congrArg Complex.im (h.sym D.key 0 (by norm_num))
  simp only [fixed, map_zero, conj_im] at he
  simp only [phase, ofReal_zero, zero_mul]
  linarith

theorem Driven.phase_slope (h : D.Driven L A B) {x y : ℝ} (hxy : x ≤ y) :
    1000000 * A * L * (y - x) ≤ D.phase B y - D.phase B x := by
  refine mul_sub_le_image_sub_of_le_deriv (fun t => (h.phase_deriv t).differentiableAt) ?_ hxy
  intro t
  rw [(h.phase_deriv t).deriv]
  exact h.rate _ (by norm_num)

/-- The first positive ordinate also works if the central sign is negative. -/
def angle (D : Rows ι) : ℝ := by
  classical
  exact if D.sign D.key = 1 then Real.pi / 2 else Real.pi

theorem angle_pos (D : Rows ι) : 0 < D.angle := by
  unfold angle
  split
  · exact Real.pi_div_two_pos
  · exact Real.pi_pos

theorem angle_le (D : Rows ι) : D.angle ≤ Real.pi := by
  unfold angle
  split <;> linarith [Real.pi_pos]

/-- Only this scalar is needed from the implicit zero equation. -/
def ordinate (D : Rows ι) (B : ι → ℂ → ℂ) : ℝ := by
  classical
  exact if h : ∃ x ∈ Ioc (0 : ℝ) (1/1000), D.phase B x = D.angle then h.choose else 0

theorem Driven.ordinate_spec (h : D.Driven L A B) :
    D.ordinate B ∈ Ioc (0 : ℝ) (1/1000) ∧ D.phase B (D.ordinate B) = D.angle := by
  have htop : D.angle ≤ D.phase B (1/1000) := by
    have h1 := h.phase_slope (by norm_num : (0:ℝ) ≤ 1/1000)
    rw [h.phase_zero] at h1
    nlinarith [D.angle_le, Real.pi_lt_four, one_le_mul_of_one_le_of_one_le h.hA h.hL]
  have hc : Continuous (D.phase B) := continuous_iff_continuousAt.mpr
    fun t => (h.phase_deriv t).continuousAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/1000) hc.continuousOn
    (show D.angle ∈ Icc _ _ from ⟨by rw [h.phase_zero]; exact D.angle_pos.le, htop⟩)
  have hp : 0 < x := by
    refine lt_of_le_of_ne hx.1 ?_
    intro eq
    rw [← eq, h.phase_zero] at he
    exact D.angle_pos.ne he
  have hex : ∃ x ∈ Ioc (0 : ℝ) (1/1000), D.phase B x = D.angle := ⟨x, ⟨hp, hx.2⟩, he⟩
  rw [ordinate, dite_eq_left hex]
  exact hex.choose_spec

theorem Driven.ordinate_pos (h : D.Driven L A B) : 0 < D.ordinate B := h.ordinate_spec.1.1

theorem Driven.ordinate_le (h : D.Driven L A B) : D.ordinate B ≤ 1/1000 := h.ordinate_spec.1.2

private theorem ordinate_move (h : D.Driven L A B) (h' : D.Driven L A B')
    (hε : 0 ≤ ε) (hc : D.Nearby L A ε B B') :
    D.ordinate B' - D.ordinate B ≤ ε / 1000 := by
  by_cases hle : D.ordinate B ≤ D.ordinate B'
  · have hd := h.phase_slope hle
    rw [h.ordinate_spec.2, ← h'.ordinate_spec.2] at hd
    set x := D.ordinate B'
    have hn : |x - 0| ≤ 1 := by
      rw [sub_zero, abs_of_pos h'.ordinate_pos]
      exact h'.ordinate_le.trans (by norm_num)
    have hht := D.height_close h.hL D.key hn
    rw [height_zero] at hht
    have he : D.phase B x - D.phase B' x ≤ A * ε * (2*L) := by
      rw [phase, phase, ← sub_im]
      apply (le_trans (le_abs_self _)) <| le_trans (abs_im_le_norm _) ?_
      refine (hc D.key _ (by norm_num)).trans ?_
      simpa using mul_le_mul_of_nonneg_left hht
        (mul_nonneg (zero_le_one.trans h.hA) hε)
    have hA := h.hA
    have hL := h.hL
    apply le_of_mul_le_mul_left _ (show 0 < 1000000 * A * L by positivity)
    apply (hd.trans he).trans
    nlinarith only [show 0 ≤ A * ε * L by positivity]
  · linarith

theorem Driven.ordinate_close (h : D.Driven L A B) (h' : D.Driven L A B')
    (hε : 0 ≤ ε) (hc : D.Nearby L A ε B B') :
    |D.ordinate B - D.ordinate B'| ≤ ε / 1000 :=
  abs_sub_le_iff.mpr ⟨ordinate_move h' h hε hc.symm, ordinate_move h h' hε hc⟩

end Rows

end TruthMines.Results.PositiveTwists
