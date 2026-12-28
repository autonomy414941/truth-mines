module

public import TruthMines.Results.VacuumLens.TimeColumn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lower and upper spin bounds from the other end
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Chain

variable {A B : Chain} {h : ℝ}

/-- A test functional with a free coefficient at the extreme coordinate. -/
private theorem tilted (p : B.Regular h A) (p' : A.Regular h B) (hh : 0 ≤ h) (t : ℝ) :
    (B.spin+t)^2 ≤ B.energy*(B.energy+B.tip) +
      2*t*B.p*(B.energy+B.tip) + (B.p^2+B.r)*t^2 := by
  let c := t*(B.α*B.r)*B.axis B.tip
  have ha := B.α_pos
  let F := fun j => B.timed h j + if B.tip=j then c else 0
  have hr := p.pos
  have hc : c*B.axis B.tip=t := by
    unfold c
    rw [mul_assoc,← sq,p.outer_residue]
    field_simp
  have hc' : c*B.time B.tip=t*B.p := by rw [p.time_tip]; linarith only [congrArg (B.p * ·) hc]
  have hc₂ : c^2=t^2*(B.α*B.r) := by
    unfold c
    rw [mul_pow, mul_pow, p.outer_residue]
    field_simp
  have ht : 1*(A.jump^2-∑ i ∈ B.sites, B.time i^2)=1 := by
    rw [p.time_coeff]; unfold timeNorm; ring
  obtain ⟨hn,hv⟩ := signedTest B.sites B.time B.axis A.jump (A.oppAxis h)
    1 zero_lt_one ht p.mixed_coeff F B.lead.t
  have h₀ : (∑ i ∈ B.sites, B.axis i^2) - A.oppAxis h ^ 2 ≤ 1 := by
    change B.angleNorm - _ ≤ _
    linarith only [p.angle_coeff,p'.opposite_lower,p'.pos]
  have h₁ : (∑ j ∈ B.sites, F j * B.axis j)-B.lead.t*A.oppAxis h = B.spin + t := by
    simp only [F,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,ite_eq_left p.tip_mem,hc]
    linarith only [p.timed_spin]
  have h₂ : (∑ j ∈ B.sites, F j * B.time j)-B.lead.t*A.jump = B.energy + t*B.p := by
    simp only [F,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,ite_eq_left p.tip_mem,hc']
    have hh₁ := p.timed_time p.horizon_mem
    change _ = B.energy at hh₁
    linarith only [hh₁]
  have h₃ : (∑ j ∈ B.sites, F j^2)-B.lead.t^2 ≤ B.tip*B.energy +
      2*B.tip*(t*B.p)+t^2*B.r := by
    simp only [F,add_sq, sum_add_distrib, ite_pow,zero_pow (by decide : 2 ≠ 0),
      mul_ite,mul_zero,sum_ite_eq,ite_eq_left p.tip_mem,hc₂]
    rw [show B.timed h B.tip = B.tip*B.time B.tip by simp [timed,p.separated.ne']]
    linarith only [p.bounded hh,congrArg (B.tip * ·) hc',
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.le B.α_le) (sq_nonneg t)]
  have hp := hv.trans (mul_le_mul_of_nonneg_right h₀ hn)
  rw [h₁,h₂] at hp
  linarith only [hp,h₃]

theorem Regular.spin_control (p : B.Regular h A) (p' : A.Regular h B) (hh : 0 ≤ h) :
    B.u*B.spin^2 + (B.p*(B.energy+B.tip)-B.spin)^2 ≤ B.u*(B.energy*(B.energy+B.tip)) := by
  let z := B.spin-B.p*(B.energy+B.tip)
  have hu := p.u_pos p'
  have h := tilted p p' hh (z/B.u)
  rw [show B.p^2+B.r=1+B.u by unfold u; ring] at h
  field_simp at h
  dsimp [z] at h
  apply le_of_mul_le_mul_left _ hu
  linarith only [h]

theorem Moments.spin_ceiling (p : B.Moments h A) (p' : A.Regular h B) (hh : 0 ≤ h) :
    B.spin^2 ≤ (1-A.r)*(B.energy*(B.energy+B.tip)) := by
  have ht : 1*(A.jump^2-∑ i ∈ B.sites, B.time i^2)=1 := by
    rw [p.time_coeff]; unfold timeNorm; ring
  obtain ⟨hn,hv⟩ := signedTest B.sites B.time B.axis A.jump (A.oppAxis h)
    1 zero_lt_one ht p.mixed_coeff (B.timed h) B.lead.t
  have h₀ : (∑ i ∈ B.sites, B.axis i^2) - A.oppAxis h ^ 2 ≤ 1-A.r := by
    change B.angleNorm - _ ≤ _
    linarith only [p.angle_coeff,p'.opposite_lower]
  have hp := hv.trans (mul_le_mul_of_nonneg_right h₀ hn)
  rw [p.timed_spin,p.timed_time p.horizon_mem] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (p'.lapse_lt p hh).le))
  change _ + 1*B.energy^2 ≤ _
  linarith only [p.bounded hh]

end Chain

end TruthMines.Results.VacuumLens
