module

public import TruthMines.Results.WeakStationaryEnd.Divergence
public import TruthMines.Results.WeakStationaryEnd.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # The two ends of the same circle comparison -/

namespace Ray
open Disk

variable {Z : Field} {g : Sym2Field4} {a R q : ℝ}
variable (h : End g R a) (H : Graph g R q Z)

lemma periodic (g : Sym2Field4) (Z : Field) : seam (2*π) (logRad (sidePart g Z)) := by
  intro t
  simp [logRad,sidePart,side,ma,mb,polarM,turnA,turnB,atP,planar_seam]

include H

lemma good (r θ : ℝ) (ht : θ ∈ Icc 0 (2*π)) :
    Good g R q r θ (atP Z (r,θ)) (err g Z (r,θ)) :=
  H.good (planar (r,θ)) r (size_le Z r θ) θ ht _

include h

lemma left : ∃ t, ∀ θ ∈ Icc 0 (2*π), 0 < logRad (mainPart g Z) (t,θ) := by
  have hc : ∀ᶠ r in 𝓝 (0:ℝ), ∀ θ ∈ Icc 0 (2*π), 0 < mainPart g Z (r,θ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ ht
    have hn : 0 < mainPart g Z (0,θ) := by
      have hx := h.sign _ (reg H (0,θ)).mem
      have hm := (good H 0 θ ht).mc
      simpa [mainPart, flux, quadratic, ux, vy, err_zero H] using
        neg_pos.mpr (mul_neg_of_pos_of_neg hm hx)
    exact (main_smooth h H).continuous.continuousAt.eventually (lt_mem_nhds hn)
  exact (tendsto_exp_atBot.eventually hc).exists

omit H in
lemma right (hq : q < a) : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    ∀ θ ∈ Icc 0 (2*π), exp (q*t) * logRad (mainPart g Z) (t,θ) ≤ ε := by
  intro ε he
  filter_upwards [h.upper hq ε he] with t ht θ hθ
  have hh := size_le Z (exp t) θ
  rw [abs_of_pos (exp_pos _)] at hh
  exact ht _ hh θ hθ _

lemma impossible (hq : q < a) : False := by
  refine noFlux (P := 2*π) (a := q) (by positivity)
    (smooth_logRad (main_smooth h H)) (smooth_logRad (side_smooth h H))
    (smooth_logRad (form_smooth h H ey)).continuous (periodic g Z)
    (fun t => mean_twist h H (exp t)) ?_ (left h H) (right h (Z := Z) hq)
  rintro ⟨t,θ⟩ hθ
  rw [logRad_dx (main_smooth h H),logRad_dy (side_smooth h H),smul_eq_mul]
  exact (sub_pos.mp ((divergence h H (exp t) θ).symm ▸
    (good H (exp t) θ hθ).sign)).le

end Ray

theorem End.impossible {g : Sym2Field4} {a R : ℝ} (h : End g R a) : False := by
  let q := min (a/2) (1/2)
  have hq : 0 < q := lt_min (half_pos h.rate) (by norm_num)
  have hr : q < a := (min_le_left _ _).trans_lt (half_lt_self h.rate)
  obtain ⟨Z,H⟩ := h.graph hq (min_le_right _ _)
  exact Ray.impossible h H hr

end TruthMines.Results.WeakStationaryEnd
