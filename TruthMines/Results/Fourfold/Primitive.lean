module

public import TruthMines.Results.Fourfold.Statement
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Bounding the logarithmic derivative on a disk free of zeros -/

noncomputable section

namespace TruthMines.Results.Fourfold

open Metric Set Complex

variable {f : ℂ → ℂ} {L : ℝ}

private lemma primitive (hd : DifferentiableOn ℂ f (ball 1 4))
    (hn : ∀ z ∈ ball (1 : ℂ) 4, f z ≠ 0)
    (hg : ∀ z ∈ ball (1 : ℂ) 4, ‖f z‖ ≤ Real.exp L * ‖f 1‖) :
    ∃ g : ℂ → ℂ, g 1 = 0 ∧ ∀ z ∈ ball (1 : ℂ) 4,
      HasDerivAt g (deriv f z / f z) z ∧ (g z).re ≤ L := by
  have h₁ : (1 : ℂ) ∈ ball (1 : ℂ) 4 := mem_ball_self (by norm_num)
  obtain ⟨g,hg₁,dg⟩ := (((hd.deriv isOpen_ball).div hd hn).isExactOn_ball).with_val_at 1 0
  refine ⟨g,hg₁,fun z hz => ⟨dg z hz,?_⟩⟩
  let p := (fun w => exp (g w)) / f
  have dp : ∀ w ∈ ball (1 : ℂ) 4, HasDerivAt p 0 w := by
    intro w hw
    have hh := (dg w hw).cexp.div (hd.differentiableAt
      (isOpen_ball.mem_nhds hw)).hasDerivAt (hn w hw)
    simp only [Pi.div_apply] at hh
    have H : exp (g w) * (deriv f w / f w) * f w - exp (g w) * deriv f w = 0 := by
      rw [mul_assoc, div_mul_cancel₀ _ (hn w hw), sub_self]
    rw [H,zero_div] at hh
    exact hh
  have he := isOpen_ball.is_const_of_deriv_eq_zero (f := p)
    (convex_ball (1 : ℂ) 4).isPreconnected
    (fun w hw => (dp w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (dp w hw).deriv) hz h₁
  change exp (g z) / f z = exp (g 1) / f 1 at he
  rw [hg₁,exp_zero,div_eq_div_iff (hn z hz) (hn 1 h₁),one_mul] at he
  apply Real.exp_le_exp.mp
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (hn 1 h₁))
  rw [← Complex.norm_exp, ← norm_mul, he]
  exact hg z hz

private lemma inside_bound {g : ℂ → ℂ} (hL : 0 < L)
    (hg : DifferentiableOn ℂ g (ball 1 4))
    (h : ∀ z ∈ ball (1 : ℂ) 4, (g z).re ≤ L)
    (hg₁ : g 1 = 0) {w : ℂ} (hw : dist w 1 ≤ 2) : ‖g w‖ ≤ 2 * L := by
  let p := fun z => g (z + 1)
  have into : MapsTo (fun z : ℂ => z + 1) (ball 0 4) (ball 1 4) := by
    intro z hz
    simpa [mem_ball, dist_eq_norm] using hz
  have hp : DifferentiableOn ℂ p (ball 0 4) :=
    hg.comp (show DifferentiableOn ℂ (fun z : ℂ => z + 1) (ball 0 4) by fun_prop) into
  rw [dist_eq_norm] at hw
  have hh : w - 1 ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr (by linarith)
  have hb := Complex.borelCaratheodory_zero hL hp
    (fun z hz => h _ (into hz)) (by norm_num) hh (by simpa [p] using hg₁)
  simp only [p, sub_add_cancel] at hb
  apply hb.trans
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 - ‖w - 1‖)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Cauchy's derivative bound after extraction of the nearby zeros. -/
public lemma small_log_derivative (hf : Regular L f) (hL : 0 < L)
    (hn : ∀ z ∈ ball (1 : ℂ) 4, f z ≠ 0) {w : ℂ} (hw : dist w 1 ≤ 1) :
    -(10 * L) ≤ (deriv f w / f w).re := by
  have sub : ball (1 : ℂ) 4 ⊆ closedBall 1 12 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  obtain ⟨g,hg₁,hg⟩ := primitive (hf.1.mono sub) hn (fun z hz => hf.2.2 z (sub hz))
  have hd : DifferentiableOn ℂ g (ball 1 4) :=
    fun z hz => (hg z hz).1.differentiableAt.differentiableWithinAt
  have small : closedBall w 1 ⊆ ball (1 : ℂ) 4 := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith [dist_triangle z w 1]
  have hc : DiffContOnCl ℂ g (ball w 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    exact hd.mono small
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hc
    (C := 2 * L) (fun z hz => inside_bound hL hd (fun z hz => (hg z hz).2)
      hg₁ (by rw [mem_sphere] at hz; linarith [dist_triangle z w 1]))
  rw [(hg w (small (mem_closedBall_self zero_le_one))).1.deriv,div_one] at hb
  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1]

end TruthMines.Results.Fourfold
