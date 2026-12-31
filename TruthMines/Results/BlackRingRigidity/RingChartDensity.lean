/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingChartDeterminant
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Density of the actual canonical-coordinate domain in the entire
pole-free Cartesian chart. The coordinate hyperplanes are avoided
first, then the two regular scalar levels are avoided using a
nonzero genuine coordinate derivative. -/

@[expose] public noncomputable section
open Set Filter Topology TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity.RingModel

theorem dense_coord_nonzero (i : I) : Dense {x : E | x i≠0} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro r hr
  by_cases h : x i=0
  · let y := x+(r/2) • e i
    have hy : y i=r/2 := by simp [y,h,e]
    refine ⟨y,by change y i≠0; rw [hy]; positivity,?_⟩
    have hdist : dist x y = r/2 := by
      rw [dist_eq_norm]
      have he : x-y= -((r/2) • e i) := by simp [y,sub_add_eq_sub_sub]
      rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<r/2)]
      simp [e,Pi.norm_single]
    rw [hdist]
    linarith
  · exact ⟨x,h,by simpa using hr⟩

def slitBase : Set E := ringRegular ∩ {x : E | x 1≠0 ∧ x 3≠0}

theorem slitBase_open : IsOpen slitBase :=
  ringRegular_open.inter ((isOpen_ne_fun (continuous_apply 1) continuous_const).inter
    (isOpen_ne_fun (continuous_apply 3) continuous_const))

theorem ringRegular_closure_slitBase : ringRegular⊆closure slitBase := by
  have hd := (dense_coord_nonzero 1).inter_of_isOpen_right (dense_coord_nonzero 3)
    (isOpen_ne_fun (continuous_apply 3) continuous_const)
  have he : slitBase=ringRegular∩({x:E|x 1≠0}∩{x:E|x 3≠0}) := rfl
  rw [he]
  exact hd.open_subset_closure_inter ringRegular_open

theorem D_ringEta_ne_zero {x : E} (hx : x∈slitBase) : D 1 ringEta x≠0 := by
  have hσ : 0<sigma0 x := hx.1
  have h2 : 0<u2 x := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx.2.2) (sq_nonneg _)
  have he : scaledDEta x 1=4*u2 x*x 1*(1/sigma0 x)^2 := by
    simp [scaledDEta,ringDu1,ringDu2,e]
    exact Or.inl (by ring)
  rw [D_ringEta hσ,he]
  exact mul_ne_zero (div_ne_zero (by norm_num) hσ.ne')
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2.ne') hx.2.1)
      (pow_ne_zero _ (one_div_ne_zero hσ.ne')))

/-- A nonzero derivative excludes local constancy on any open test
neighborhood in the base chart. -/
theorem avoid_eta_level {U : Set E} (ho : IsOpen U) (hsub : U⊆slitBase)
    {y : E} (hy : y∈U) (c : ℝ) : ∃ z∈U, ringEta z≠c := by
  by_contra! h
  have he : ringEta =ᶠ[𝓝 y] (fun _ => c) := by
    filter_upwards [ho.mem_nhds hy] with z hz
    exact h z hz
  have hzero : D 1 ringEta y=0 := by
    unfold D
    rw [Coordinate.partialAlong_congr_nhds e he,Coordinate.partialAlong_const]
  exact D_ringEta_ne_zero (hsub hy) hzero

theorem eta_ne_open {U : Set E} (ho : IsOpen U) (hsub : U⊆ringRegular) (c : ℝ) :
    IsOpen (U ∩ {x | ringEta x≠c}) := by
  exact (contDiffOn_ringEta.continuousOn.mono hsub).isOpen_inter_preimage ho isOpen_compl_singleton

theorem slitBase_closure_slit {ν : ℝ} (hν : 0<ν) : slitBase⊆closure (slit ν) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro r hr
  let U := slitBase ∩ Metric.ball x r
  have ho : IsOpen U := slitBase_open.inter Metric.isOpen_ball
  have hxU : x∈U := ⟨hx,Metric.mem_ball_self hr⟩
  obtain ⟨y,hy,hya⟩ := avoid_eta_level ho inter_subset_left hxU (-1/ν)
  let V := U∩{z | ringEta z≠ -1/ν}
  have hV : IsOpen V := eta_ne_open ho (fun _ hy => hy.1.1) _
  obtain ⟨z,hz,hzb⟩ := avoid_eta_level hV (fun _ hz => hz.1.1) (show y∈V from ⟨hy,hya⟩)
    (-(1+ν^2)/(2*ν))
  refine ⟨z,?_,?_⟩
  · refine ⟨hz.1.1.1,hz.1.1.2.1,hz.1.1.2.2,?_,?_⟩
    · intro h
      apply hz.2
      apply (eq_div_iff hν.ne').mpr
      linarith
    · intro h
      apply hzb
      apply (eq_div_iff (by positivity : 2*ν≠0)).mpr
      rw [F_raw] at h
      have hf := (div_eq_zero_iff.mp h).resolve_right (show 1+ν^2≠0 by positivity)
      unfold rawF at hf
      nlinarith only [hf]
  · exact dist_comm z x ▸ hz.1.2

theorem ringRegular_closure_slit {ν : ℝ} (hν : 0<ν) : ringRegular⊆closure (slit ν) :=
  ringRegular_closure_slitBase.trans (closure_minimal (slitBase_closure_slit hν) isClosed_closure)

end TruthMines.Results.BlackRingRigidity.RingModel
