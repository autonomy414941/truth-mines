module

public import TruthMines.Results.VacuumPastContinuation.RadialNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A closed cone and its enlarged base in the transformed chart -/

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
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open Travel
namespace Tube

variable {O : Optics} {S : Stage O} {G : Guard S} (W : Margin G) {z : Space} {q y : V}

def reach (S : Stage O) := min (min (S.T/2) (1/2)) (S.base*S.span/4)

theorem reach_pos (S : Stage O) : 0 < reach S := by
  have h₁ := S.pos
  have h₂ := S.base_pos
  have h₃ := S.span_pos
  unfold reach
  positivity

theorem reach_le (S : Stage O) : reach S ≤ S.T :=
  (min_le_of_left_le (min_le_left _ _)).trans (half_le_self S.pos.le)

theorem reach_short (S : Stage O) : reach S < 1 :=
  lt_of_le_of_lt (min_le_of_left_le (min_le_right _ _)) (by norm_num)

theorem reach_base (S : Stage O) : reach S + reach S < S.base*S.span := by
  have h : reach S ≤ S.base*S.span/4 := min_le_right _ _
  linarith [reach_pos S]

theorem inside (z : Space) (hy : y 0 < 0) (hb : ‖space y‖ < S.base*S.span) :
    y ∈ image W z := by
  obtain ⟨x,hx,he⟩ := W.project_cover (neg_pos.mpr hy) hb
  let q := event (y 0) (x+z)
  have hq : q ∈ tube S z := ⟨hy,by simpa only [q,space_event,add_sub_cancel_right] using hx⟩
  have eq : turn W z q = y := by
    have h : label z q = (-y 0,x) := by simp [q,label]
    rw [turn,h,he]
    exact reassemble y
  exact ⟨q,hq,eq⟩

theorem cover (z : Space) : cone (reach S) ⊆ image W z := by
  rintro y ⟨h0,h1,h2⟩
  exact inside W z h1 (by linarith [reach_base S,reach_pos S])

theorem margin (z : Space) : foot (reach S) (reach S) ⊆ image W z := by
  rintro y ⟨h0,h1⟩
  exact inside W z (h0.trans_lt (neg_lt_zero.mpr (reach_pos S))) (h1.trans_lt (reach_base S))

theorem time_range (hy : y ∈ cone (reach S)) : -y 0 ∈ Ioc 0 S.T :=
  ⟨neg_pos.mpr hy.2.1, le_trans (neg_le.mp hy.1) (reach_le S)⟩

theorem placed (z : Space) (hy : y ∈ cone (reach S)) :
    G.good (-y 0) (space (back W z y) - z) := by
  have hi := cover W z hy
  have hq := back_mem W hi
  let p := label z (back W z y)
  have ht : p.1 = -y 0 := by unfold p label; simp only [back_time W hi]
  have hp : 0 < p.1 := ht.symm ▸ (time_range hy).1
  have hr : ‖p.2‖ < S.span := hq.2
  have he : W.project p = space y :=
    (turn_space W z (back W z y)).symm.trans (congrArg space (cancel W hi))
  change G.good (-y 0) p.2
  rw [← ht]
  apply W.guard hp (ht.trans_le (time_range hy).2) hr
  rw [← W.project_norm hp hr,he,ht]
  exact hy.2.2

end Tube

end TruthMines.Results.VacuumPastContinuation
