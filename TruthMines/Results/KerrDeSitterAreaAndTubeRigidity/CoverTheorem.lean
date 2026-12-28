module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.UniformEnclosure
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.CertifiedReplay
import Mathlib.Tactic

/-! # The global two-branch certificate implies coercivity throughout the exterior -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
open Radial

private theorem halves_hold {i : I} {s : ℝ} (h : i.Holds s) :
    (halves i).1.Holds s ∨ (halves i).2.Holds s := by
  rcases le_total (S*s) (((i.lo+i.hi)/2:ℤ):ℝ) with l|r
  · exact Or.inl ⟨h.1,l⟩
  · exact Or.inr ⟨r,h.2⟩

theorem Box.holds_splitAxis (axis : ℕ) {b : Box} {p a z r : ℝ} (h : b.Holds p a z r) :
    (splitAxis axis b).1.Holds p a z r ∨ (splitAxis axis b).2.Holds p a z r := by
  obtain ⟨hp,ha,hz,hr⟩ := h
  unfold splitAxis
  split
  · rcases halves_hold hp with h|h
    · exact Or.inl ⟨h,ha,hz,hr⟩
    · exact Or.inr ⟨h,ha,hz,hr⟩
  split
  · rcases halves_hold ha with h|h
    · exact Or.inl ⟨hp,h,hz,hr⟩
    · exact Or.inr ⟨hp,h,hz,hr⟩
  split
  · rcases halves_hold hz with h|h
    · exact Or.inl ⟨hp,ha,h,hr⟩
    · exact Or.inr ⟨hp,ha,h,hr⟩
  · rcases halves_hold hr with h|h
    · exact Or.inl ⟨hp,ha,hz,h⟩
    · exact Or.inr ⟨hp,ha,hz,h⟩

theorem Verified.accepted_point {p a z r : ℝ} {plus : Bool} {box : Box}
    (ok : Verified plus box) (h : box.Holds p a z r) :
    ∃ box' : Box, box'.Holds p a z r ∧ test plus box' = true := by
  induction ok with
  | leaf htest => exact ⟨_,h,htest⟩
  | bisect axis left right ih₁ ih₂ =>
    rcases Box.holds_splitAxis axis h with hl|hr
    · exact ih₁ hl
    · exact ih₂ hr

theorem chartGoal_of_verified {p a h x t R z : ℝ} (c : Chart p a h x t R)
    (hz0 : 0≤z) (hz1 : z<1)
    (pos : Verified true whole) (neg : Verified false whole) :
    chartGoal x h (a*p) z R := by
  obtain ⟨gb,bb,lb,ep⟩ := field_bounds c hz0 hz1
  by_cases big : 4≤Real.sqrt (en R h (a*p) z)
  · constructor
    · nlinarith only [big,Real.sq_sqrt ep.le, sq_nonneg (Real.sqrt (en R h (a*p) z)-4)]
    · exact exterior_margin big lb gb bb ep
  have lm := lt_of_le_of_lt lb (lt_of_not_ge big)
  have lr := (Complex.abs_re_le_norm (axialLog R h (a*p) z)).trans_lt lm
  have li := (Complex.abs_im_le_norm (axialLog R h (a*p) z)).trans_lt lm
  change |R|<4 at lr
  change |angular h (a*p) z|<4 at li
  have r := abs_lt.mp lr
  have i := abs_lt.mp li
  have inR : (⟨-4*scale,4*scale⟩:I).Holds R := by
    change ((-4*scale:ℤ):ℝ) ≤ S*R ∧ S*R ≤ ((4*scale:ℤ):ℝ)
    norm_num [scale]; constructor <;> linarith [r.1,r.2]
  have w : whole.Holds p a z R :=
    ⟨holds_unit c.p_pos.le c.p_lt.le,holds_unit c.a_nonneg c.a_lt.le,holds_unit hz0 hz1.le,inR⟩
  have eq : lead p a*t^2-2*(2*(denom p a*R))*t+tail p a=0 := by linear_combination c.radial
  obtain ⟨_,plus|minus⟩ := root_cases (bounded_root c r.2.le).1 eq
  · obtain ⟨b,ib,ok⟩ := pos.accepted_point w
    exact test_sound (plus:=true) c hz0 hz1 r.2.le i.2.le ib plus ok
  · obtain ⟨b,ib,ok⟩ := neg.accepted_point w
    exact test_sound (plus:=false) c hz0 hz1 r.2.le i.2.le ib minus ok

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
