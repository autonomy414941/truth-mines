module

public import TruthMines.Results.VacuumPastContinuation.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing a smooth exterior time margin -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Travel

variable {O : Optics} {S : Stage O} {G : Guard S} {x y v : Space} {s t r u : ℝ}

structure Margin (G : Guard S) where
  w : ℝ → ℝ
  smooth : ContDiffOn ℝ ∞ w (Ioi 0)
  pos : ∀ u, 0 < u → 0 < w u
  inc : ∀ u, 0 < u → 0 < deriv w u
  speed : ∀ u, 0 < u → deriv w u ≤ 1/4
  room : ∀ u ∈ Ioc (0 : ℝ) (S.T/2), Safe G u (w u) (deriv w u)

theorem exists_margin (G : Guard S) : Nonempty (Margin G) := by
  let R := S.T/2
  have hR : 0 < R := half_pos S.pos
  let a (n : ℕ) := R * ((1/2 : ℝ)^(n+1))
  have ha (n : ℕ) : a n ≤ R := mul_le_of_le_one_right hR.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hp (n : ℕ) : 0 < a n := by unfold a; positivity
  choose c L hc hL h using fun n => safe_strip G (hp n) (ha n)
  obtain ⟨w,h₁,h₂,h₃⟩ := exists_smooth_exterior_collar4 hR hc hL
  refine ⟨⟨w,h₁,fun u hu => (h₂ u hu).1,fun u hu => (h₂ u hu).2.1,
    fun u hu => (h₂ u hu).2.2,?_⟩⟩
  intro u hu
  obtain ⟨n,hn⟩ := exists_dyadic_index_of_mem_Ioc hR hu
  exact h n u ⟨hn.1,hu.2⟩ _ _ (h₂ u hu.1).1 (h₃ n u hn).1 (h₃ n u hn).2

namespace Margin

variable (W : Margin G)

theorem sm (hu : 0 < u) : ContDiffAt ℝ ∞ W.w u :=
  W.smooth.contDiffAt (isOpen_Ioi.mem_nhds hu)

theorem mono (hs : 0 < s) (hu : s ≤ u) : W.w s ≤ W.w u := by
  have hm : MonotoneOn W.w (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi _) W.smooth.continuousOn
      ((W.smooth.differentiableOn (by simp)).mono interior_subset)
      (fun z hz => (W.inc z (interior_subset hz)).le)
  exact hm hs (hs.trans_le hu) hu

theorem reduced (hu : u ∈ Ioc (0 : ℝ) (S.T/2)) : 2 * W.w u ≤ u := by
  have hp := W.pos u hu.1
  have h₁ : 2 ≤ 128*S.K^2 := by nlinarith [S.large]
  exact (mul_le_mul_of_nonneg_right h₁ hp.le).trans
    ((W.room u hu).height.trans (mul_le_of_le_one_left hu.1.le (by linarith [S.gain_le])))

theorem tiny (hu : u ∈ Ioc (0 : ℝ) (S.T/2)) : 16 * S.K * W.w u ≤ 1 := by
  have h₁ : 16*S.K ≤ 128*S.K^2 := by nlinarith [S.large]
  exact (mul_le_mul_of_nonneg_right h₁ (W.pos u hu.1).le).trans
    ((W.room u hu).size.trans (by linarith [S.gain_le]))

end Margin

end Travel

end TruthMines.Results.VacuumPastContinuation
