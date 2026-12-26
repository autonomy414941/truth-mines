module

public import TruthMines.Results.VacuumLens.ChainFacts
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
private theorem tilted (p : B.Regular h A) (p' : A.Regular h B) (hh : 0 < h) (t : ℝ) :
    (B.spin+t)^2 ≤ B.energy*(B.energy+B.tip) +
      2*t*B.p*(B.energy+B.tip) + (B.p^2+B.r)*t^2 := by
  let c := t*B.r*B.axis B.tip
  let F := fun j => j*B.time j + if B.tip=j then c else 0
  have hr := p.pos
  have hc : c*B.axis B.tip=t := by
    unfold c
    rw [mul_assoc,← sq,p.unit_period]
    field_simp
  have hc' : c*B.time B.tip=t*B.p := by rw [p.time_tip]; linarith only [congrArg (B.p * ·) hc]
  have hc₂ : c^2=t^2*B.r := by
    unfold c
    rw [mul_pow, mul_pow, p.unit_period]
    field_simp
  have ht : 1*(A.jump^2-∑ i ∈ B.sites, B.time i^2)=1 := by
    rw [p.time_coeff]; unfold timeNorm; ring
  have hv := signedProjection B.sites B.time B.axis A.jump (A.oppAxis h)
    1 zero_lt_one ht p.mixed_coeff F
  have h₀ : (∑ i ∈ B.sites, B.axis i^2) - A.oppAxis h ^ 2 ≤ 1 := by
    change B.angleNorm - _ ≤ _
    linarith only [p.angle_coeff,p'.opposite_lower,p'.pos]
  have h₁ : (∑ j ∈ B.sites, F j * B.axis j) = B.spin + t := by
    simp only [F,spin,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,ite_eq_left p.tip_mem,hc]
  have h₂ : (∑ j ∈ B.sites, F j * B.time j) = B.energy + t*B.p := by
    simp only [F,energy,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,
      ite_eq_left p.tip_mem,hc',sq,mul_assoc]
  have h₃ : (∑ j ∈ B.sites, F j^2) ≤ B.tip*B.energy +
      2*B.tip*(t*B.p)+t^2*B.r := by
    simp only [F,add_sq, sum_add_distrib, ite_pow,zero_pow (by decide : 2 ≠ 0),
      mul_ite,mul_zero,sum_ite_eq,ite_eq_left p.tip_mem,hc₂]
    have hh₁ : (∑ i ∈ B.sites, (i*B.time i)^2) ≤ B.tip*B.energy := by
      unfold energy
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hu := p.bounds _ hi
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu.2 (hh.le.trans hu.1)) (sq_nonneg (B.time i))]
    linarith only [hh₁, congrArg (B.tip * ·) hc']
  rw [h₁,h₂] at hv
  have hp := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (∑ i ∈ B.sites, F i^2) +
      1*(B.energy+t*B.p)^2 from add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  linarith only [hv,hp,h₃]

theorem Regular.spin_control (p : B.Regular h A) (p' : A.Regular h B) (hh : 0 < h) :
    B.u*B.spin^2 + (B.p*(B.energy+B.tip)-B.spin)^2 ≤ B.u*(B.energy*(B.energy+B.tip)) := by
  let z := B.spin-B.p*(B.energy+B.tip)
  have hu := p.u_pos p'
  have h := tilted p p' hh (z/B.u)
  rw [show B.p^2+B.r=1+B.u by unfold u; ring] at h
  field_simp at h
  dsimp [z] at h
  apply le_of_mul_le_mul_left _ hu
  linarith only [h]

theorem Moments.spin_ceiling (p : B.Moments h A) (p' : A.Regular h B) (hh : 0 < h) :
    B.spin^2 ≤ (1-A.r)*(B.energy*(B.energy+B.tip)) := by
  have ht : 1*(A.jump^2-∑ i ∈ B.sites, B.time i^2)=1 := by
    rw [p.time_coeff]; unfold timeNorm; ring
  have hv := signedProjection B.sites B.time B.axis A.jump (A.oppAxis h)
    1 zero_lt_one ht p.mixed_coeff (fun i => i*B.time i)
  have h₀ : (∑ i ∈ B.sites, B.axis i^2) - A.oppAxis h ^ 2 ≤ 1-A.r := by
    change B.angleNorm - _ ≤ _
    linarith only [p.angle_coeff,p'.opposite_lower]
  have h₁ : (∑ i ∈ B.sites, i*B.time i*B.time i)=B.energy := by
    simp only [energy,sq,mul_assoc]
  have h₂ : (∑ i ∈ B.sites, (i*B.time i)^2) ≤ B.tip*B.energy := by
    unfold energy
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hu := p.bounds _ hi
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu.2 (hh.le.trans hu.1)) (sq_nonneg (B.time i))]
  rw [h₁] at hv
  exact hv.trans (mul_le_mul h₀ (by linarith only [h₂])
    (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    (sub_nonneg.mpr (p'.lapse_lt p hh).le))

end Chain

end TruthMines.Results.VacuumLens
