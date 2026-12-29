module

public import TruthMines.Results.VacuumLens.JunctionSlope
public import TruthMines.Results.VacuumLens.TimeProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extracting the inverse junction identities and assembling both chains
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Exterior
open Test
variable {e : Exterior} {j₁ j₂ : ℝ}

theorem Spectral.inverse_02 (p : e.Spectral j₁ j₂) :
    (∑ j ∈ e.B.sites, e.B.time j*e.z' j) - e.A.jump*e.z e.h = -e.A.p := by
  let u := e.B.entry e.h e.A clock e.A.dual
  have h₁ : (∑ j ∈ e.B.sites, u.near j/(e.h-e.A.tip-j)) =
      -(∑ j ∈ e.B.sites, e.B.time j*e.baseZ' j) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show e.h-e.A.tip-j=-(j+(e.A.tip-e.h)) by ring]
    simp only [u,Chain.entry,Chain.own,clock,Chain.dual,baseZ',div_neg]
    ring
  have h₂ : (∑ i ∈ e.A.corners e.h, u.far i/(e.h-e.A.tip-(e.h-i))) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [u,Chain.entry,Chain.opp,clock,(mem_erase.mp hi).1]
  have h₃ : u.far e.h/(e.h-e.A.tip-(e.h-e.h)) = e.A.jump*e.baseZ e.h := by
    rw [show e.h-e.A.tip-(e.h-e.h)=-(e.A.tip-e.h) by ring]
    simp only [u,Chain.entry,Chain.opp,clock,Chain.dual,baseZ,β,ite_true,div_neg]
    ring
  have he : u.eval e.B.sites e.A.sites e.h (e.h-e.A.tip) = 0 := p.inverse_mixed
  unfold Entry.eval at he
  have hr : u.extra/((e.h-e.A.tip)*(e.h-e.A.tip-e.h)) =
      -(e.B.time e.h-e.A.jump)*e.adjustZ := p.central_inverse
  rw [p.regular_left.corner_split,h₁,h₂,h₃,hr] at he
  simp only [u,Chain.entry,clock,Chain.dual] at he
  unfold z'
  rw [shift_sum p.right.horizon_mem e.B.time, show e.z e.h=e.baseZ e.h+e.adjustZ by simp [z]]
  linarith only [he]

theorem Spectral.inverse_22 (p : e.Spectral j₁ j₂) :
    (∑ j ∈ e.B.sites, e.z' j^2) +
      (∑ i ∈ e.A.inside.erase e.h, e.z i^2) - e.z e.h^2 =
        -1 + (e.A.α^2-(e.n:ℝ)^2)*e.A.r/e.A.α := by
  let u := e.B.entry e.h e.A e.A.dual e.A.dual
  have h₀ : u.far e.A.tip=0 := by
    have h := p.regular_left.opposite_tip
    simp only [u,Chain.entry,Chain.opp,Chain.dual,h,p.separated.ne',ite_false]
    ring
  have hl : ∀ j ∈ e.B.sites, e.h-e.A.tip=j → u.near j=0 := by
    intro j hj he
    exfalso
    linarith only [he,p.separated,p.length,(p.right.bounds _ hj).1]
  have hr : ∀ i ∈ e.A.sites, e.h-e.A.tip=e.h-i → u.far i=0 := by
    intro i _ hi
    rw [show i=e.A.tip by linarith,h₀]
  have h₁ : (∑ j ∈ e.B.sites, -u.near j/(e.h-e.A.tip-j)^2) =
      -(∑ j ∈ e.B.sites, e.baseZ' j^2) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show e.h-e.A.tip-j=-(j+(e.A.tip-e.h)) by ring,neg_sq]
    simp only [u,Chain.entry,Chain.own,Chain.dual,baseZ',div_pow]
    ring
  have h₂ : (∑ i ∈ e.A.inside.erase e.h, -u.far i/(e.h-e.A.tip-(e.h-i))^2) =
      -(∑ i ∈ e.A.inside.erase e.h, e.z i^2) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [show e.h-e.A.tip-(e.h-i)=-(e.A.tip-i) by ring,neg_sq]
    simp only [u,Chain.entry,Chain.opp,Chain.dual,z,baseZ,β,(mem_erase.mp hi).1,ite_false,add_zero,div_pow]
    ring
  have h₃ : -u.far e.h/(e.h-e.A.tip-(e.h-e.h))^2 = e.baseZ e.h^2 := by
    rw [show e.h-e.A.tip-(e.h-e.h)=-(e.A.tip-e.h) by ring,neg_sq]
    simp only [u,Chain.entry,Chain.opp,Chain.dual,baseZ,β,ite_true,div_pow]
    ring
  have ht := (u.derivative (opposite_away p.length p.separated) hl hr).deriv
  have hd : deriv (u.eval e.B.sites e.A.sites e.h) (e.h-e.A.tip) =
      ((e.n:ℝ)^2-e.A.α^2)*e.A.r/e.A.α := p.inverse_angle
  rw [ht,p.regular_left.split,← add_sum_erase e.A.inside _ p.regular_left.horizon_inside,
      h₀,h₁,h₂,h₃,show u.slope = -1 by simp [u,Chain.entry,Chain.dual]] at hd
  have he : -u.extra*(2*(e.h-e.A.tip)-e.h)/((e.h-e.A.tip)*(e.h-e.A.tip-e.h))^2 =
      -2*(e.baseZ' e.h-e.baseZ e.h)*e.adjustZ := p.central_inverse_norm
  rw [he, show ((e.n:ℝ)^2-e.A.α^2)*e.A.r/e.A.α =
    -((e.A.α^2-(e.n:ℝ)^2)*e.A.r/e.A.α) by ring] at hd
  simp only [neg_zero,zero_div] at hd
  unfold z'
  rw [shift_sq p.right.horizon_mem e.baseZ', show e.z e.h=e.baseZ e.h+e.adjustZ by simp [z]]
  linarith only [hd]

theorem Spectral.cut (p : e.Spectral j₁ j₂) : e.Cut := by
  refine ⟨p.length,p.regular_left,p.regular_right,fun _ hi => p.max_lapse hi,?_,
    p.time_product,p.matched_spin⟩
  refine ⟨p.time_expansion,p.mixed_expansion,?_,p.inverse_02,p.inverse_22,
    fun _ hm ht hx hn => p.next_residues hm ht hx hn⟩
  have h := p.jet
  rw [p.angular_matrix] at h
  exact h

theorem Spectral.regular (p : e.Spectral j₁ j₂) (hb : e.h < e.B.tip) : e.Regular :=
  ⟨p.cut,p.right.regular p.left p.length hb,(p.orientation hb).2⟩

end Exterior

end TruthMines.Results.VacuumLens
