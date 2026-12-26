module

public import TruthMines.Results.VacuumLens.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct junction entries and their divided differences at the outermost cut
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Exterior
open Test
variable {e : Exterior} {j₁ j₂ : ℝ}

private theorem evaluated (p : e.Spectral j₁ j₂) (P Q : Test) :
    e.A.form e.h e.B P Q e.A.tip = P.t*Q.t+(e.A.offset-e.A.tip)*(P.f*Q.f) +
    (∑ i ∈ e.A.inside, e.A.own P i*e.A.own Q i/(e.A.tip-i)) +
    (∑ j ∈ e.B.corners e.h, e.B.opp e.h P j*e.B.opp e.h Q j/(j+(e.A.tip-e.h))) -
    e.B.opp e.h P e.h*e.B.opp e.h Q e.h/e.A.tip +
    e.A.puncture P*e.A.puncture Q/(e.A.tip*(e.A.tip-e.h)) := by
  let u := e.A.entry e.h e.B P Q
  change u.eval _ _ _ _ = _
  unfold Entry.eval
  rw [p.regular_left.split,p.regular_right.corner_split]
  have h₀ : (∑ j ∈ e.B.corners e.h, u.far j/(e.A.tip-(e.h-j))) =
      ∑ j ∈ e.B.corners e.h, e.B.opp e.h P j*e.B.opp e.h Q j/(j+(e.A.tip-e.h)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [show e.A.tip-(e.h-j)=j+(e.A.tip-e.h) by ring]
    simp [u,Chain.entry,(mem_erase.mp hj).1]
  rw [h₀]
  simp only [sub_self,div_zero,zero_add,sub_zero,u,Chain.entry,ite_true]
  ring

theorem Spectral.time_expansion (p : e.Spectral j₁ j₂) :
    e.A.r^2 = 1 - (e.B.jump-e.A.p*e.B.oppAxis e.h)^2/e.A.tip +
      (∑ i ∈ e.A.inside, (e.A.time i-e.A.p*e.A.axis i)^2/(e.A.tip-i)) +
      (∑ j ∈ e.B.corners e.h, (e.A.p*e.B.oppAxis j)^2/(j+(e.A.tip-e.h))) +
      (e.A.lead.t-e.A.p*e.A.lead.a)^2/(e.A.tip*(e.A.tip-e.h)) := by
  rw [← p.time_value,evaluated p]
  have h₁ : (∑ i ∈ e.A.inside, e.A.own e.A.rowT i*e.A.own e.A.rowT i/(e.A.tip-i)) =
      ∑ i ∈ e.A.inside, (e.A.time i-e.A.p*e.A.axis i)^2/(e.A.tip-i) :=
    sum_congr rfl fun _ _ => by unfold Chain.own Chain.rowT; dsimp; ring
  have h₂ : (∑ j ∈ e.B.corners e.h, e.B.opp e.h e.A.rowT j*e.B.opp e.h e.A.rowT j/
      (j+(e.A.tip-e.h))) = ∑ j ∈ e.B.corners e.h, (e.A.p*e.B.oppAxis j)^2/(j+(e.A.tip-e.h)) := by
    refine sum_congr rfl fun j hj => ?_
    simp [Chain.opp,Chain.rowT,(mem_erase.mp hj).1,sq]
  rw [h₁,h₂]
  simp only [Chain.opp,Chain.rowT,Chain.puncture,ite_true]
  ring

theorem Spectral.mixed_expansion (p : e.Spectral j₁ j₂) :
    (∑ i ∈ e.A.inside, (e.A.time i-e.A.p*e.A.axis i)*e.k i) -
      (∑ j ∈ e.B.corners e.h, e.A.p*e.B.oppAxis j*e.k' j) =
        (e.B.jump-e.A.p*e.B.oppAxis e.h)*e.k' e.h := by
  have h := p.mixed_value
  rw [evaluated p] at h
  have h₁ : (∑ i ∈ e.A.inside, e.A.own e.A.rowT i*e.A.own e.A.rowF i/(e.A.tip-i)) =
      ∑ i ∈ e.A.inside, (e.A.time i-e.A.p*e.A.axis i)*e.baseK i :=
    sum_congr rfl fun _ _ => by simp only [Chain.own, Chain.rowT, Chain.rowF,baseK]; ring
  have h₂ : (∑ j ∈ e.B.corners e.h, e.B.opp e.h e.A.rowT j*e.B.opp e.h e.A.rowF j/
      (j+(e.A.tip-e.h))) = -(∑ j ∈ e.B.corners e.h, e.A.p*e.B.oppAxis j*e.k' j) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [Chain.opp,Chain.rowT,Chain.rowF,k',baseK',(mem_erase.mp hj).1,ite_false]
    ring
  have h₃ : e.B.opp e.h e.A.rowT e.h*e.B.opp e.h e.A.rowF e.h/e.A.tip =
      (e.B.jump-e.A.p*e.B.oppAxis e.h)*e.baseK' e.h := by
    simp only [Chain.opp,Chain.rowT,Chain.rowF,baseK',ite_true,show e.h+(e.A.tip-e.h)=e.A.tip by ring]
    ring
  rw [h₁,h₂,h₃,p.central_linear] at h
  simp only [Chain.rowT,Chain.rowF,Chain.own,Chain.opp,ite_true] at h
  unfold k
  rw [shift_sum p.regular_left.horizon_inside (fun i => e.A.time i-e.A.p*e.A.axis i),
    show e.k' e.h = e.baseK' e.h + e.adjustK by simp [k']]
  linarith only [h]

theorem Spectral.angular_mixed (p : e.Spectral j₁ j₂) :
    e.A.form e.h e.B e.A.rowF axis e.A.tip = e.slope12 := by
  rw [evaluated p]
  have h₁ : (∑ i ∈ e.A.inside, e.A.own e.A.rowF i*e.A.own axis i/(e.A.tip-i)) =
      -(∑ i ∈ e.A.inside, e.A.axis i*e.baseK i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by simp only [Chain.own,Chain.rowF,axis,baseK]; ring
  have h₂ : (∑ j ∈ e.B.corners e.h, e.B.opp e.h e.A.rowF j*e.B.opp e.h axis j/
      (j+(e.A.tip-e.h))) = -(∑ j ∈ e.B.corners e.h, e.B.oppAxis j*e.k' j) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [Chain.opp,Chain.rowF,axis,k',baseK',(mem_erase.mp hj).1,ite_false]
    ring
  rw [h₁,h₂,mul_comm (e.A.puncture e.A.rowF),p.central_linear]
  unfold slope12 k
  rw [shift_sum p.regular_left.horizon_inside e.A.axis,
    show e.k' e.h = e.baseK' e.h + e.adjustK by simp [k']]
  simp only [Chain.own,Chain.opp,Chain.rowF,axis,baseK',ite_true,
    show e.h+(e.A.tip-e.h)=e.A.tip by ring]
  ring

end Exterior

end TruthMines.Results.VacuumLens
