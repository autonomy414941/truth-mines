/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Sobolev
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Genuine angular cutoffs for weak weighted corner projections

Cut off on a positive-width neighborhood of each angle endpoint.
The sine vanishes linearly there, making the product of the sine
with the cutoff derivative uniformly bounded. Integration against
any actual integrable density on the open angular interval then
makes the two cutoff errors tend to zero. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerAngularScale (n:ℕ):ℝ:=(n:ℝ)+1

theorem cornerAngularScale_pos (n:ℕ):0<cornerAngularScale n:=by unfold cornerAngularScale;positivity

theorem cornerAngularScale_tendsto:Tendsto cornerAngularScale atTop atTop:=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

/-- Actual compactly supported angular cutoff, identically zero in a
neighborhood of each of the two degenerate endpoints. -/
def cornerAngularCutoff (n:ℕ)(θ:ℝ):ℝ:=
  Real.smoothTransition (cornerAngularScale n*θ-1)*
    Real.smoothTransition (cornerAngularScale n*(Real.pi/2-θ)-1)

theorem cornerAngularCutoff_smooth (n:ℕ):ContDiff ℝ ∞ (cornerAngularCutoff n):=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))

theorem cornerAngularCutoff_nonneg (n:ℕ)(θ:ℝ):0≤cornerAngularCutoff n θ:=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem cornerAngularCutoff_le_one (n:ℕ)(θ:ℝ):cornerAngularCutoff n θ≤1:=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

private theorem cornerAngularCutoff_support_small (n:ℕ):
    support (cornerAngularCutoff n)⊆Icc ((cornerAngularScale n)⁻¹) (Real.pi/2-(cornerAngularScale n)⁻¹):=by
  intro θ hθ
  have hk:0<cornerAngularScale n:=cornerAngularScale_pos n
  change cornerAngularCutoff n θ≠0 at hθ
  constructor
  · by_contra! H
    have harg:cornerAngularScale n*θ-1≤0:=by
      have J:=mul_le_mul_of_nonneg_left H.le hk.le
      rw [mul_inv_cancel₀ hk.ne'] at J
      linarith
    exact hθ (by unfold cornerAngularCutoff;rw [Real.smoothTransition.zero_of_nonpos harg,zero_mul])
  · by_contra! H
    have harg:cornerAngularScale n*(Real.pi/2-θ)-1≤0:=by
      have J:=mul_le_mul_of_nonneg_left (show Real.pi/2-θ≤(cornerAngularScale n)⁻¹ by linarith) hk.le
      rw [mul_inv_cancel₀ hk.ne'] at J
      linarith
    exact hθ (by unfold cornerAngularCutoff;rw [Real.smoothTransition.zero_of_nonpos harg,mul_zero])

theorem cornerAngularCutoff_tsupport (n:ℕ):tsupport (cornerAngularCutoff n)⊆Ioo 0 (Real.pi/2):=by
  have H:tsupport (cornerAngularCutoff n)⊆Icc ((cornerAngularScale n)⁻¹) (Real.pi/2-(cornerAngularScale n)⁻¹):=
    closure_minimal (cornerAngularCutoff_support_small n) isClosed_Icc
  have hk:0<(cornerAngularScale n)⁻¹:=inv_pos.mpr (cornerAngularScale_pos n)
  intro θ hθ
  exact ⟨hk.trans_le (H hθ).1,by linarith [(H hθ).2]⟩

theorem cornerAngularCutoff_compact (n:ℕ):HasCompactSupport (cornerAngularCutoff n):=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (cornerAngularCutoff_support_small n)

private theorem smoothTransition_deriv_zero_outside {x:ℝ}(hx:x∉Icc (0:ℝ) 1):deriv Real.smoothTransition x=0:=by
  by_cases h:x<0
  · have E:Real.smoothTransition=ᶠ[𝓝 x] (fun _=>0):=by
      filter_upwards [gt_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [E.deriv_eq,deriv_const]
  · have h':1<x:=by by_contra! hn; exact hx ⟨not_lt.mp h,hn⟩
    have E:Real.smoothTransition=ᶠ[𝓝 x] (fun _=>1):=by
      filter_upwards [lt_mem_nhds h'] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [E.deriv_eq,deriv_const]

theorem cornerAngularCutoff_deriv (n:ℕ)(θ:ℝ):
    deriv (cornerAngularCutoff n) θ=
      cornerAngularScale n*deriv Real.smoothTransition (cornerAngularScale n*θ-1)*
        Real.smoothTransition (cornerAngularScale n*(Real.pi/2-θ)-1)+
      Real.smoothTransition (cornerAngularScale n*θ-1)*
        (-cornerAngularScale n*deriv Real.smoothTransition (cornerAngularScale n*(Real.pi/2-θ)-1)):=by
  let k:=cornerAngularScale n
  have h1:HasDerivAt (fun x:ℝ=>k*x-1) k θ:=by simpa using ((hasDerivAt_id θ).const_mul k).sub_const (1:ℝ)
  have h2:HasDerivAt (fun x:ℝ=>k*(Real.pi/2-x)-1) (-k) θ:=by
    simpa using (((hasDerivAt_const θ (Real.pi/2)).sub (hasDerivAt_id θ)).const_mul k).sub_const (1:ℝ)
  have D1:=((Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) (k*θ-1)).hasDerivAt.comp θ h1
  have D2:=((Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) (k*(Real.pi/2-θ)-1)).hasDerivAt.comp θ h2
  have H:=(D1.mul D2).deriv
  change deriv (cornerAngularCutoff n) θ=_ at H
  rw [H]
  simp only [Function.comp_apply]
  unfold k
  ring

private theorem weighted_transition_deriv_bound {M k x:ℝ}(hM:0≤M)
    (hD:∀t:ℝ,|deriv Real.smoothTransition t|≤M)(hk:0<k)(hx:0≤x):
    |Real.sin (2*x)*k*deriv Real.smoothTransition (k*x-1)|≤4*M:=by
  by_cases H:k*x-1∈Icc (0:ℝ) 1
  · rw [abs_mul,abs_mul,abs_of_pos hk]
    have hsin:|Real.sin (2*x)|≤2*x:=by
      have hs:|Real.sin (2*x)|≤|2*x|:=Real.abs_sin_le_abs
      rwa [abs_of_nonneg (by positivity : 0≤2*x)] at hs
    have hsk:|Real.sin (2*x)| *k≤4:=by
      have h:=mul_le_mul_of_nonneg_right hsin hk.le
      nlinarith [H.2]
    exact mul_le_mul hsk (hD _) (abs_nonneg _) (by norm_num)
  · rw [smoothTransition_deriv_zero_outside H,mul_zero,abs_zero]
    positivity

/-- The vanishing sine weight cancels the large cutoff derivatives.
This is uniform in the cutoff index, including the two thin strips. -/
theorem cornerAngularCutoff_weighted_deriv_bound:
    ∃C≥0,∀n:ℕ,∀θ∈Icc 0 (Real.pi/2),|Real.sin (2*θ)*deriv (cornerAngularCutoff n) θ|≤C:=by
  obtain ⟨M,hM,hD⟩:=exists_bound_deriv_smoothTransition
  refine ⟨8*M,by positivity,?_⟩
  intro n θ hθ
  let k:=cornerAngularScale n
  have hk:0<k:=cornerAngularScale_pos n
  let w:=Real.sin (2*θ)
  let A:=w*k*deriv Real.smoothTransition (k*θ-1)
  let B:=w*k*deriv Real.smoothTransition (k*(Real.pi/2-θ)-1)
  let u:=Real.smoothTransition (k*θ-1)
  let v:=Real.smoothTransition (k*(Real.pi/2-θ)-1)
  have hA:|A|≤4*M:=weighted_transition_deriv_bound hM.le hD hk hθ.1
  have hB:|B|≤4*M:=by
    have J:=weighted_transition_deriv_bound hM.le hD hk (sub_nonneg.mpr hθ.2)
    rw [show 2*(Real.pi/2-θ)=Real.pi-2*θ by ring,Real.sin_pi_sub] at J
    exact J
  have huv:0≤u∧u≤1∧0≤v∧v≤1:=⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _,
    Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  rw [cornerAngularCutoff_deriv]
  have E:Real.sin (2*θ)*(cornerAngularScale n*deriv Real.smoothTransition (cornerAngularScale n*θ-1)*
      Real.smoothTransition (cornerAngularScale n*(Real.pi/2-θ)-1)+Real.smoothTransition (cornerAngularScale n*θ-1)*
      (-cornerAngularScale n*deriv Real.smoothTransition (cornerAngularScale n*(Real.pi/2-θ)-1)))=A*v-u*B:=by
    unfold A B u v k w
    ring
  rw [E]
  calc
    _≤|A*v| +|u*B|:=by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _=|A| *v+u*|B|:=by rw [abs_mul A v,abs_mul u B,abs_of_nonneg huv.2.2.1,abs_of_nonneg huv.1]
    _≤|A| +|B|:=add_le_add (mul_le_of_le_one_right (abs_nonneg _) huv.2.2.2)
      (mul_le_of_le_one_left (abs_nonneg _) huv.2.1)
    _≤_:=by linarith

/-- At each interior angle the cutoffs are eventually identically one
and their derivatives vanish, not merely converge. -/
theorem cornerAngularCutoff_eventually_one {θ:ℝ}(hθ:θ∈Ioo 0 (Real.pi/2)):
    ∀ᶠ n in atTop,cornerAngularCutoff n θ=1∧deriv (cornerAngularCutoff n) θ=0:=by
  have hleft:=cornerAngularScale_tendsto.eventually (eventually_gt_atTop (2/θ))
  have hp:0<Real.pi/2-θ:=sub_pos.mpr hθ.2
  have hright:=cornerAngularScale_tendsto.eventually (eventually_gt_atTop (2/(Real.pi/2-θ)))
  filter_upwards [hleft,hright] with n hL hR
  have h1:1<cornerAngularScale n*θ-1:=by linarith [(div_lt_iff₀ hθ.1).mp hL]
  have h2:1<cornerAngularScale n*(Real.pi/2-θ)-1:=by linarith [(div_lt_iff₀ hp).mp hR]
  refine ⟨by unfold cornerAngularCutoff;rw [Real.smoothTransition.one_of_one_le h1.le,Real.smoothTransition.one_of_one_le h2.le,one_mul],?_⟩
  rw [cornerAngularCutoff_deriv,smoothTransition_deriv_zero_outside (fun H=>not_lt_of_ge H.2 h1),
    smoothTransition_deriv_zero_outside (fun H=>not_lt_of_ge H.2 h2)]
  ring

/-- Genuine ordinary-integral convergence with the angular cutoff.
The angular variable lies in the open strip almost everywhere. -/
theorem cornerAngularCutoff_integral_tendsto {X:Type*}[MeasurableSpace X]
    {μ:Measure X}{v g:X → ℝ}(hv:Measurable v)(hvg:∀ᵐ x ∂μ,v x∈Ioo 0 (Real.pi/2))(hg:Integrable g μ):
    Tendsto (fun n=>∫x,cornerAngularCutoff n (v x)*g x ∂μ) atTop (𝓝 (∫x,g x ∂μ)):=by
  apply tendsto_integral_of_dominated_convergence (fun x=>‖g x‖)
  · intro n
    exact (((cornerAngularCutoff_smooth n).continuous.measurable.comp hv).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · exact hg.norm
  · intro n
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (cornerAngularCutoff_nonneg n _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cornerAngularCutoff_le_one n _)
  · filter_upwards [hvg] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [cornerAngularCutoff_eventually_one hx] with n hn
    rw [hn.1,one_mul]

/-- The derivative error vanishes for every genuinely integrable
input. The uniform weighted derivative bound and convergence in the
open interval make this valid without trace or edge smoothness. -/
theorem cornerAngularCutoff_weighted_error_tendsto {X:Type*}[MeasurableSpace X]
    {μ:Measure X}{v g:X → ℝ}(hv:Measurable v)(hvg:∀ᵐ x ∂μ,v x∈Ioo 0 (Real.pi/2))(hg:Integrable g μ):
    Tendsto (fun n=>∫x,Real.sin (2*v x)*deriv (cornerAngularCutoff n) (v x)*g x ∂μ) atTop (𝓝 0):=by
  obtain ⟨C,hC,HC⟩:=cornerAngularCutoff_weighted_deriv_bound
  rw [←integral_zero (α:=X) (μ:=μ) (G:=ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun x=>C*‖g x‖)
  · intro n
    have hcont:Continuous (fun θ=>Real.sin (2*θ)*deriv (cornerAngularCutoff n) θ):=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        ((cornerAngularCutoff_smooth n).continuous_deriv (by simp))
    exact ((hcont.measurable.comp hv).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · exact hg.norm.const_mul C
  · intro n
    filter_upwards [hvg] with x hx
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (HC n _ (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  · filter_upwards [hvg] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [cornerAngularCutoff_eventually_one hx] with n hn
    rw [hn.2,mul_zero,zero_mul]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
