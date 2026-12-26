module

public import TruthMines.Results.VacuumLens.TimeValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inverse angular moment fixes the adjacent primitive direction
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Exterior
variable {e : Exterior}

private noncomputable def residual (e : Exterior) (j : ℝ) := e.z' j - e.A.p*e.B.time j
private noncomputable def endResidual (e : Exterior) := e.z e.h - e.A.p*e.A.jump
private noncomputable def cost (e : Exterior) := ∑ i ∈ e.A.inside.erase e.h, e.z i^2
private noncomputable def norm (e : Exterior) := (∑ j ∈ e.B.sites, residual e j ^ 2) - endResidual e ^2

private theorem residualOrth (p : e.Cut) :
    ∑ j ∈ e.B.sites, e.B.time j*residual e j = e.A.jump*endResidual e := by
  have h : ∑ j ∈ e.B.sites, e.B.time j*residual e j =
      (∑ j ∈ e.B.sites, e.B.time j*e.z' j)-e.A.p*e.B.timeNorm := by
    unfold Chain.timeNorm residual
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h]
  unfold endResidual
  linarith only [p.junction.inverse_mixed, congrArg (e.A.p * ·) p.far.time_coeff]

private theorem normIdentity (p : e.Cut) :
    norm e + cost e + (e.n:ℝ)^2*e.A.r = e.A.u := by
  have h : (∑ j ∈ e.B.sites, residual e j^2) =
      (∑ j ∈ e.B.sites, e.z' j^2) -
        2*e.A.p*(∑ j ∈ e.B.sites, e.B.time j*e.z' j) + e.A.p^2*e.B.timeNorm := by
    unfold Chain.timeNorm residual
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  unfold norm endResidual cost Chain.u
  rw [h]
  linarith only [p.junction.inverse_angle,congrArg (e.A.p * ·) p.junction.inverse_mixed,
    congrArg (e.A.p^2 * ·) p.far.time_coeff]

private theorem norm_nonneg (p : e.Cut) : 0 ≤ norm e :=
  signedNonneg e.B.sites e.B.time (residual e) e.A.jump (endResidual e) 1
    zero_lt_one (by rw [p.far.time_coeff]; unfold Chain.timeNorm; ring) (residualOrth p)

private theorem cost_nonneg (e : Exterior) : 0 ≤ cost e :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem Cut.direction (p : e.Cut) : e.n = 0 := by
  by_contra hn
  have h : 1 ≤ (e.n:ℝ)^2 := by
    rcases lt_or_gt_of_ne hn with hneg|hpos
    · have hz : e.n ≤ -1 := by omega
      have hr : (e.n:ℝ) ≤ -1 := by exact_mod_cast hz
      nlinarith
    · have hz : 1 ≤ e.n := by omega
      have hr : 1 ≤ (e.n:ℝ) := by exact_mod_cast hz
      nlinarith
  have hh := normIdentity p
  have hp := p.p_small
  unfold Chain.u at hh
  linarith only [hh,hp,norm_nonneg p,cost_nonneg e,
    mul_le_mul_of_nonneg_right h p.left.pos.le]

theorem Cut.next (p : e.Cut) {t : ℝ} (hmem : t ∈ e.A.inside)
    (ht : ∀ i ∈ e.A.inside, i ≤ t) (ht' : e.h < t) :
    e.k t^2 = 1/e.A.lapse t ∧ e.A.lapse t ≤ e.A.u := by
  obtain ⟨h₁,h₂⟩ := p.junction.next_corner t hmem ht ht' p.direction
  refine ⟨h₁, ?_⟩
  have hc : e.z t^2 ≤ cost e :=
    single_le_sum (f := fun i => e.z i ^ 2) (fun _ _ => sq_nonneg _)
      (mem_erase.mpr ⟨ht'.ne',hmem⟩)
  linarith only [hc,h₂, normIdentity p,norm_nonneg p, mul_nonneg (sq_nonneg (e.n:ℝ)) p.left.pos.le]

@[expose] noncomputable def slope (e : Exterior) := (e.A.f-e.B.f)/e.D

theorem Regular.gap (p : e.Regular) :
    e.A.p^2*e.B.p^2 ≤ e.slope^2 * e.D^2 := by
  have hr := p.left.pos
  have hs := p.right.pos
  have hs₁ := p.right.lapse_lt p.left.toMoments p.length
  have hD : 0 < e.D := by
    unfold D
    linarith [p.left.separated,p.right.separated,p.length]
  let Z := e.slope-e.A.p*e.B.p*(1+1/e.D)
  have h₀ : residual e e.B.tip=Z*e.B.axis e.B.tip := by
    simp only [residual,z',baseZ',p.right.separated.ne',ite_false,add_zero]
    rw [p.right.time_tip,p.right.angle_tip]
    change (_-_-_)/e.D-_ = _
    dsimp [Z,slope]
    ring
  have hc := signedCoordinate e.B.sites e.B.time (residual e) e.A.jump (endResidual e)
    1 zero_lt_one (by rw [p.right.time_coeff]; unfold Chain.timeNorm; ring)
    (residualOrth p.toCut) p.right.tip_mem
  rw [h₀,mul_pow,p.right.unit_period,p.right.time_sq] at hc
  change Z^2*(1/e.B.r) ≤ norm e * (1+1*(e.B.p^2/e.B.r)) at hc
  field_simp at hc
  have hn : norm e ≤ e.A.u := by
    linarith only [normIdentity p.toCut, cost_nonneg e,
      mul_nonneg (sq_nonneg (e.n:ℝ)) p.left.pos.le]
  have h₁ : Z^2 ≤ e.A.u*(e.B.p^2+e.B.r) := by
    linarith only [hc, mul_le_mul_of_nonneg_right hn
      (show 0 ≤ e.B.p^2+e.B.r by positivity)]
  have h₂ := p.right.lower p.left
  have h₃ : e.A.u < e.A.r := by unfold Chain.u; linarith [p.p_small]
  have h₄ : Z^2 ≤ (e.A.p*e.B.p)^2 := by
    have h₅ := mul_lt_mul_of_pos_right h₃ hs
    unfold Chain.u at h₁ h₂ h₅
    linarith only [h₁,h₂,h₅,hs₁]
  let t := e.A.p*e.B.p
  have hh : e.slope*e.D=t+e.D*(Z+t) := by
    dsimp [t,Z]
    field_simp
    ring
  have ht : 0 ≤ t*(Z+t) := by
    change Z^2 ≤ t^2 at h₄
    linarith only [h₄,sq_nonneg (Z+t)]
  rw [← mul_pow,← mul_pow,hh]
  change t^2 ≤ _
  linarith only [mul_nonneg hD.le ht,sq_nonneg (e.D*(Z+t))]

end Exterior

end TruthMines.Results.VacuumLens
