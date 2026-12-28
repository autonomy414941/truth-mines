module

public import TruthMines.Results.WilsonSlabOverlap.BandSeparation
public import TruthMines.Results.WilsonSlabOverlap.Tilt

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

variable {n : ℕ}

def atLink (e : Edge n) (g : G) : Field n := Function.update 1 e g

@[simp] theorem atLink_self (e : Edge n) (g : G) : atLink e g e = g := by simp [atLink]

theorem atLink_supported (e : Edge n) (g : G) : Supported (atLink e g) {e} := by
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [atLink,Function.update_of_ne hk]

theorem atLink_inv (e : Edge n) (g : G) : (atLink e g)⁻¹ = atLink e g⁻¹ := by
  funext k
  by_cases h : k = e
  · simp [h]
  · simp [atLink,Function.update_of_ne h]

theorem sparse_single (hn : 2 ≤ n) (e : Edge n) : Sparse {e} := by
  intro p i j hi hj
  exact edge_inj hn p ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)

variable [NeZero n]

theorem turn_cost (hn : 2 ≤ n) (U : Field n) (e : Edge n) {t : ℝ} (ht : 1 ≤ t)
    {i : Fin 3} {s : ℝ} {g : G} (hg : Slope i s g) (hs : t * |s| ≤ 1)
    (h : 0 ≤ ⟪(quat g).im,score U e⟫) :
    boltzmannWeight (t^2) U ≤ Real.exp 6 * boltzmannWeight (t^2) (atLink e g * U) := by
  have h₁ : t * ‖(quat g).im‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hg.cost.2 (by linarith : 0 ≤ t)).trans hs
  have h₂ : t^2 * ‖(quat g).im‖ ^ 2 ≤ 1 := by
    rw [← mul_pow]
    have : 0 ≤ t := by linarith
    nlinarith [show 0 ≤ t * ‖(quat g).im‖ by positivity]
  have hh := action_twist (sparse_single hn e) (atLink_supported e g) U (t^2)
  rw [Finset.sum_singleton,atLink_self] at hh
  have hl := edge_tilt U e (quat g).im g (by simp) hg.cost.1
  rw [boltzmannWeight,boltzmannWeight,← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg t), mul_nonneg (sq_nonneg t) h]

theorem turn_both (hn : 2 ≤ n) (U : Field n) (e : Edge n) {t : ℝ} (ht : 1 ≤ t)
    {i : Fin 3} {s : ℝ} {g : G} (hg : Slope i s g) (hs : t * |s| ≤ 1) :
    boltzmannWeight (t^2) U ≤ Real.exp 6 * (boltzmannWeight (t^2) (atLink e g * U) +
      boltzmannWeight (t^2) (atLink e g⁻¹ * U)) := by
  rw [mul_add]
  rcases le_total 0 ⟪(quat g).im,score U e⟫ with h | h
  · exact (turn_cost hn U e ht hg hs h).trans
      (le_add_of_nonneg_right (mul_pos (Real.exp_pos _) (boltzmannWeight_pos _ _)).le)
  · have he : (quat g⁻¹).im = -(quat g).im := by
      rw [quat_inv]
      apply Quaternion.ext <;> simp
    exact (turn_cost hn U e ht hg.inv (by simpa using hs)
      (by rw [he,inner_neg_left]; exact neg_nonneg.mpr h)).trans
        (le_add_of_nonneg_left (mul_pos (Real.exp_pos _) (boltzmannWeight_pos _ _)).le)

end TruthMines.Results.WilsonSlabOverlap
