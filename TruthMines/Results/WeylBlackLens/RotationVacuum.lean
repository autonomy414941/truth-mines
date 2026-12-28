module

public import TruthMines.Results.WeylBlackLens.MatrixDifferential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full Ricci tensor for the extremal Myers–Perry chart
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace ExtremeMP

variable {p : Plane}

theorem radius_pos (hp : smoothPoint {0} p) : 0 < rad 0 p := by
  rcases hp.1.eq_or_lt with h|h
  · have hu : p.2 ≠ 0 := by simpa using hp.2 h.symm
    rw [rad,sub_zero]
    positivity
  exact rad_open _ h

theorem smooth_currents (hp : smoothPoint {0} p) :
    ContDiffAt ℝ 1 radial p ∧ ContDiffAt ℝ 1 axial p := by
  have h := radius_pos hp
  have hr : ContDiffAt ℝ 1 (rad 0) p := by
    refine ContDiffAt.sqrt (f := fun q : Plane => q.1^2 + (q.2-0)^2) (by fun_prop) ?_
    rw [← rad_sq]
    positivity
  have hs : ContDiffAt ℝ 1 (sn 0) p :=
    (contDiffAt_fst.div hr h.ne')
  have ht : ContDiffAt ℝ 1 (cs 0) p :=
    ((contDiffAt_snd.sub contDiffAt_const).div hr h.ne')
  have hH : ContDiffAt ℝ 1 (fun q => H (rad 0 q)) p :=
    contDiffAt_const.div (hr.add contDiffAt_const) (by dsimp; positivity)
  have hP : ContDiffAt ℝ 1 (fun q => P (rad 0 q) (cs 0 q)) p := by
    unfold P Angular.val Angular.slope
    fun_prop
  have hQ : ContDiffAt ℝ 1 (fun q => Q (rad 0 q) (cs 0 q)) p := by
    unfold Q Angular.val
    fun_prop
  exact ⟨(((hs.pow 2).div hr h.ne').smul hP).sub (ht.smul hQ),
    (((hs.mul ht).div hr h.ne').smul hP).add (hs.smul hQ)⟩

theorem full_jet {f : Plane → Mat} (h : ContDiffAt ℝ 1 f p) :
    HasFDerivAt f (jet (fderiv ℝ f p (dir 0)) (fderiv ℝ f p (dir 1))) p := by
  have he : jet (fderiv ℝ f p (dir 0)) (fderiv ℝ f p (dir 1)) = fderiv ℝ f p := by
    apply ContinuousLinearMap.ext
    intro v
    rw [jet_apply,← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp [dir]
  rw [he]
  exact (h.differentiableAt one_ne_zero).hasFDerivAt

theorem chart : field.Chart {0} where
  symmetry p _ := symmetry _ _
  area _ hp := area hp
  gram _ hp := gram_jet hp
  Ujet _ hp := full_jet (smooth_currents hp).1
  Vjet _ hp := full_jet (smooth_currents hp).2
  regular _ hp := by
    obtain ⟨hu,hv⟩ := smooth_currents hp
    have ha := hu.continuousAt_fderiv one_ne_zero
    have hb := hv.continuousAt_fderiv one_ne_zero
    exact ⟨ha.clm_apply continuousAt_const,ha.clm_apply continuousAt_const,
      hb.clm_apply continuousAt_const,hb.clm_apply continuousAt_const⟩

end ExtremeMP

/-! ## Vacuum divergence and the three invariant contractions -/

namespace ExtremeMP

variable {p : Plane} {r : ℝ}

theorem divergence (hp : 0 < p.1) : field.Uy p + field.Vx p = 0 := by
  have h := rad_open 0 hp
  have hr := rad_diff h.ne'
  obtain ⟨ht,hs⟩ := spherical h.ne'
  have ha := radial_diff hr ht h
  have hb := angular_diff hr ht h
  have hu := (MDiff.smul (hs.square.div hr h.ne') ha).sub (MDiff.smul ht hb)
  have hv := (MDiff.smul ((hs.mul ht).div hr h.ne') ha).add (MDiff.smul hs hb)
  rw [show field.Uy p = _ from hu.deriv.1,show field.Vx p = _ from hv.deriv.2]
  match_scalars <;> field_simp <;> ring

theorem trace_pp (hr : 0 < r) (t : ℝ) :
    (P r t * P r t).trace = 2*r^4/(r+2)^2 := by
  simp [P,D,column,drag,Angular.val,Angular.slope,Matrix.trace,
    Fin.sum_univ_succ,H]
  field_simp
  ring

theorem trace_pq (hr : 0 < r) (t : ℝ) :
    (P r t * Q r t).trace = -2*r^2*t/(r+2) := by
  simp [P,Q,D,E,column,drag,Angular.val,Angular.slope,Matrix.trace,
    Fin.sum_univ_succ,H]
  field_simp
  ring

theorem trace_qq (hr : 0 < r) (t : ℝ) :
    (Q r t * Q r t).trace = 2*(1+t^2)+8*(1-t^2)/(r+2)^2 := by
  simp [Q,D,E,drag,Angular.val,Matrix.trace,
    Fin.sum_univ_succ,H]
  field_simp
  ring

end ExtremeMP

/-! ## Conformal factor of the equal-spin solution -/

namespace ExtremeMP

open Weyl
variable {p : Plane}

theorem conformal (hp : 0 < p.1) : Conformal factor p := by
  have hr := rad_open 0 hp
  have hh := Tangherlini.rad_C2 hp 0
  refine ⟨by unfold factor; positivity,?_⟩
  exact (hh.add contDiffAt_const).div (contDiffAt_const.mul (hh.pow 2)) (by positivity)

def coeff (r : ℝ) := H r/2 - 1/r

theorem gradients (hp : 0 < p.1) :
    α factor 0 p = coeff (rad 0 p) * sn 0 p ∧
    α factor 1 p = coeff (rad 0 p) * cs 0 p := by
  have h := rad_open 0 hp
  have hr := rad_diff h.ne'
  have hc : Diff (fun _ => (4:ℝ)) p 0 0 := by
    simpa [Diff,partials] using hasFDerivAt_const (𝕜 := ℝ) (4:ℝ) p
  have ht : Diff (fun q => rad 0 q + 2) p (sn 0 p) (cs 0 p) := HasFDerivAt.add_const _ hr
  have he := ht.div (hc.mul hr.square) (by positivity)
  unfold α baseRate factor coeff H
  rw [Tangherlini.Diff.y he,Tangherlini.Diff.x he]
  constructor <;> field_simp <;> ring

theorem divergence_factor (hp : 0 < p.1) :
    divα factor p = 1/(rad 0 p * (rad 0 p + 2)^2) := by
  have h := rad_open 0 hp
  have hr := rad_diff h.ne'
  obtain ⟨ht,hs⟩ := spherical h.ne'
  have hc : Diff (fun _ => (1:ℝ)) p 0 0 := by
    simpa [Diff,partials] using hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) p
  have hh := ((diff_H hr h).half).sub (hc.div hr h.ne')
  have hy : α factor 0 =ᶠ[𝓝 p] (fun q => coeff (rad 0 q) * sn 0 q) :=
    (nearby hp).mono fun _ hq => (gradients hq).1
  have hx : α factor 1 =ᶠ[𝓝 p] (fun q => coeff (rad 0 q) * cs 0 q) :=
    (nearby hp).mono fun _ hq => (gradients hq).2
  unfold divα dα
  rw [hy.fderiv_eq,hx.fderiv_eq]
  unfold coeff
  rw [Tangherlini.Diff.y (hh.mul hs),Tangherlini.Diff.x (hh.mul ht)]
  unfold H
  field_simp
  linear_combination 2 * rad 0 p * (trig h.ne')

end ExtremeMP

/-! ## All 25 vacuum components on the extremal Myers–Perry example -/

namespace ExtremeMP

open Weyl

theorem scalar_tests {r s t : ℝ} (hr : 0 < r) (hh : t^2+s^2=1) :
    let A := U r t s
    let B := V r t s
    8*(s*r)^2*(1/(r*(r+2)^2)) = 4 - (A*A).trace - (B*B).trace ∧
    8*(s*r)*(coeff r*s) = -4 + (A*A).trace - (B*B).trace ∧
    4*(s*r)*(coeff r*t) = (A*B).trace := by
  simp only [U,V,coeff,H,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    trace_add,trace_sub,trace_smul,smul_eq_mul,trace_pp hr,trace_pq hr,trace_qq hr,
    trace_mul_comm (Q r t) (P r t)]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> grind only

theorem vacuum : field.Vacuum {0} := by
  refine ⟨chart,factor,fun p hp => ?_⟩
  have ha := conformal hp
  refine ⟨ha.pos,ha.smooth,chart.vanish hp ha (divergence hp) ?_ ?_ ?_⟩
  all_goals
    have hr := rad_open 0 hp
    have h := scalar_tests hr (trig hr.ne')
    rw [show sn 0 p*rad 0 p = p.1 from div_mul_cancel₀ _ hr.ne'] at h
  · rw [divergence_factor hp]
    exact h.1
  · rw [(gradients hp).1]
    exact h.2.1
  rw [(gradients hp).2]
  exact h.2.2

end ExtremeMP

end

end TruthMines.Results.WeylBlackLens
