module

public import TruthMines.Results.WeakNullPatchEnergy.FirstPower
public import TruthMines.Results.WeakNullPatchEnergy.MetricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Continuous metric up to the concentration set -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

namespace Concentration

open ContinuousLinearMap

variable {p : Event}

/-- The pulse tends to zero even at its point of concentration. -/
lemma w_cap_bound (hp : p ∈ capped) : |w p| ≤ |p.2.1.1| := by
  rcases hp.1.2.eq_or_lt with h | h
  · simp [w,h]
  have hs : p ∈ slab := ⟨⟨hp.1.1,h⟩,hp.2⟩
  rw [w,abs_div,abs_of_pos (dpos hs),abs_mul,abs_mul,abs_of_pos κpos,
    abs_of_pos (neg_pos.mpr h),div_le_iff₀ (dpos hs)]
  exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) κle)
    (le_add_of_nonneg_left (by positivity)) (neg_nonneg.mpr h.le) (abs_nonneg _)

lemma w_cap : ContinuousOn w capped := by
  intro p hp
  by_cases hx : p.2.1.1 = 0
  · change Tendsto w (𝓝[capped] p) (𝓝 (w p))
    rw [show w p = 0 by simp [w,hx],tendsto_zero_iff_abs_tendsto_zero]
    have ht : Continuous (fun p : Event => |p.2.1.1|) := by fun_prop
    have hc := ht.continuousWithinAt (x := p) (s := capped)
    change Tendsto _ _ (𝓝 |p.2.1.1|) at hc
    rw [hx,abs_zero] at hc
    exact squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _))
      (by filter_upwards [self_mem_nhdsWithin] with q hq using w_cap_bound hq) hc
  have hd : denom p ≠ 0 := ne_of_gt <| add_pos_of_pos_of_nonneg
    (show 0 < p.2.1.1^4 by positivity) (neg_nonneg.mpr hp.1.2)
  apply ContinuousAt.continuousWithinAt
  unfold w
  unfold denom at *
  fun_prop (disch := assumption)

def long : Event →L[ℝ] ℝ := (snd ℝ Plane ℝ).comp (snd ℝ ℝ _)

/-- The metric on the attached side, including the face. -/
def target (y : Event) : Chart.Form :=
  -(V.smulRight V) + long.smulRight long + I.smulRight I + J.smulRight J +
    w (axes.symm y) • (I.smulRight J + J.smulRight I) +
    w (axes.symm y)^2 • I.smulRight I

lemma target_eq (y X Z : Event) : target y X Z =
    -X.1 * Z.1 + X.2.2 * Z.2.2 + X.2.1.1 * Z.2.1.1 +
    B (axes.symm y) X.2.1 * B (axes.symm y) Z.2.1 := by
  simp [target,B,V,long,I,J,X₁,X₂]
  ring

lemma target_symm (y X Z : Event) : target y X Z = target y Z X := by
  rw [target_eq,target_eq]
  ring

lemma on_image (p : Event) : axes.symm (chart p) = p := axes.symm_apply_apply _

lemma target_cont : ContinuousOn target (chart '' capped) := by
  let _ : IsBoundedSMul ℝ Chart.Form :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Chart.Form)
  have hw : ContinuousOn (fun y => w (axes.symm y)) (chart '' capped) := by
    apply w_cap.comp axes.symm.continuous.continuousOn
    rintro _ ⟨q,hq,rfl⟩
    exact (on_image q).symm ▸ hq
  let f (t : ℝ) : Chart.Form := -(V.smulRight V) + long.smulRight long +
    I.smulRight I + J.smulRight J + t • (I.smulRight J + J.smulRight I) +
      t^2 • I.smulRight I
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.pow 2).smul contDiff_const)
  exact hf.continuous.comp_continuousOn hw

lemma target_smooth (hp : p ∈ slab) : ContDiffAt ℝ ∞ target (chart p) := by
  let _ : IsBoundedSMul ℝ Chart.Form :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Chart.Form)
  have hx : axes.symm (chart p) ∈ slab := by rw [on_image]; exact hp
  have hw := (w_smooth hx).comp (chart p) axes.symm.contDiff.contDiffAt
  exact (contDiffAt_const.add (hw.smul contDiffAt_const)).add
    ((hw.pow 2).smul contDiffAt_const)

lemma target_iso (p X Z : Event) :
    pulse.metric p X Z = target (chart p) (Chart.J chart p X) (Chart.J chart p Z) := by
  rw [jacobian,metric_axes,gamma_eq,target_eq,on_image,coordinates,coordinates]
  dsimp
  ring

lemma target_lower (hp : p ∈ capped) (X : Event) :
    ‖X‖ ≤ factor * ‖target (chart p) X‖ := by
  have h (Z : Event) (hz : ‖Z‖ = 1) :
      |target (chart p) X Z| ≤ ‖target (chart p) X‖ := by
    rw [← Real.norm_eq_abs]
    simpa only [hz,mul_one] using (target (chart p) X).le_opNorm Z
  have hw : |w p| ≤ 1 :=
    (w_cap_bound hp).trans ((proj _).trans (disc_iff.mp hp.2.1))
  let M := ‖target (chart p) X‖
  have hM : 0 ≤ M := norm_nonneg _
  have ht : |X.1| ≤ M := by
    simpa [target_eq,B,M] using h (1,0,0) (by simp [Prod.norm_def])
  have hu : |X.2.2| ≤ M := by
    simpa [target_eq,U,B,M] using h U norm_U
  have hy : |B p X.2.1| ≤ M := by
    simpa [target_eq,on_image,B,M,ang,ey] using h (ang ey) (by simp)
  have hx : |X.2.1.1 + B p X.2.1 * w p| ≤ M := by
    simpa [target_eq,on_image,B,M,ang,ex] using h (ang ex) (by simp)
  have hx' : |X.2.1.1| ≤ 2*M := by
    have he := abs_sub (X.2.1.1 + B p X.2.1 * w p) (B p X.2.1 * w p)
    rw [add_sub_cancel_right,abs_mul] at he
    linarith [mul_le_of_le_one_right (abs_nonneg (B p X.2.1)) hw]
  have hy' : |X.2.1.2| ≤ 3*M := by
    have he := abs_sub (B p X.2.1) (w p * X.2.1.1)
    rw [show B p X.2.1 - w p * X.2.1.1 = X.2.1.2 from add_sub_cancel_right _ _,
      abs_mul] at he
    linarith [mul_le_of_le_one_left (abs_nonneg X.2.1.1) hw]
  change ‖X‖ ≤ factor * M
  have hK := mul_le_mul_of_nonneg_right factor_min hM
  simp only [norm_prod_le_iff,Real.norm_eq_abs]
  exact ⟨by linarith,⟨by linarith,by linarith⟩,by linarith⟩

lemma represents : Chart.Representation pulse chart factor target := by
  refine ⟨target_cont,target_symm,?_,fun _ hp => target_smooth hp,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact target_lower hq
  exact fun _ _ => Eventually.of_forall target_iso

lemma first_power : Chart.finiteMetric pulse chart 1 :=
  Chart.firstMetric_of_connection regular integrable_connection
    (by linarith [factor_min]) (fun _ hp => uniform hp) represents

end Concentration

end TruthMines.Results.WeakNullPatchEnergy
