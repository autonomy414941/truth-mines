module

public import TruthMines.Results.VacuumLens.JunctionEntries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating the direct matrix at the left junction
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Exterior
open Test
variable {e : Exterior} {j₁ j₂ : ℝ}

theorem Spectral.angular_direct (p : e.Spectral j₁ j₂) :
    -deriv (e.A.form e.h e.B e.A.rowF e.A.rowF) e.A.tip = e.slope11 := by
  let u := e.A.entry e.h e.B e.A.rowF e.A.rowF
  have hl : ∀ i ∈ e.A.sites, e.A.tip=i → u.near i=0 := by
    intro i _ hi
    rw [← hi]
    simp [u,Chain.entry,p.left.angle_row p.separated]
  have hr : ∀ j ∈ e.B.sites, e.A.tip=e.h-j → u.far j=0 := by
    intro j hj he
    exact (p.left.separation p.right p.length (p.left.tip_corner p.separated) j hj he).elim
  have hd := (u.derivative (corner_away p.length p.separated) hl hr).deriv
  have h₁ : (∑ i ∈ e.A.inside, -u.near i/(e.A.tip-i)^2) =
      -(∑ i ∈ e.A.inside, e.baseK i^2) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by simp only [u,Chain.entry,Chain.own,Chain.rowF,baseK,div_pow]; ring
  have h₂ : (∑ j ∈ e.B.corners e.h, -u.far j/(e.A.tip-(e.h-j))^2) =
      -(∑ j ∈ e.B.corners e.h, e.k' j^2) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [u,Chain.entry,Chain.opp,Chain.rowF,(mem_erase.mp hj).1,ite_false,k',baseK',add_zero,div_pow]
    rw [show e.A.tip-(e.h-j)=j+(e.A.tip-e.h) by ring]
    ring
  have h₃ : -u.far e.h/(e.A.tip-(e.h-e.h))^2 = e.baseK' e.h^2 := by
    simp only [u,Chain.entry,Chain.opp,Chain.rowF,baseK',div_pow,ite_true,
      sub_self,sub_zero,show e.h+(e.A.tip-e.h)=e.A.tip by ring]
    ring
  change -deriv (u.eval _ _ _) _ = _
  rw [hd,p.regular_left.split,p.regular_right.corner_split,h₁,h₂,h₃]
  have hs : u.slope = -1 := by simp [u,Chain.entry,Chain.rowF]
  have he : -u.extra*(2*e.A.tip-e.h)/(e.A.tip*(e.A.tip-e.h))^2 =
      -2*(e.baseK e.h-e.baseK' e.h)*e.adjustK := p.central_norm
  rw [hs,he]
  unfold slope11 k
  rw [shift_sq p.regular_left.horizon_inside e.baseK,
    show e.k' e.h = e.baseK' e.h + e.adjustK by simp [k']]
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),div_zero]
  ring

theorem Spectral.angular_matrix (p : e.Spectral j₁ j₂) :
    e.angularJet = !![e.slope11,e.slope12;e.slope12,-(1/(e.A.α*e.A.r))] := by
  unfold angularJet
  rw [p.angular_direct,p.angular_mixed]

end Exterior

end TruthMines.Results.VacuumLens
