/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonGradient
public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityEstimates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Entire planar Liouville contradictions

The two classical mean-value arguments used in section 5.1 of the
modulus-floor and interior compactness blueprint. The circle mean is
the native Euclidean sphere integral with its actual surface mass.
The first result rules out any nonzero positive Laplacian source of
a nonnegative entire superharmonic function. The second is the
finite-integral Liouville theorem for nonnegative subharmonic energy.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem sphereIntegral_nonneg_of_nonneg {u : Plane→ℝ} (hu : ∀ x,0≤u x) (R : ℝ) :
    0≤sphereIntegral u R := by
  unfold sphereIntegral
  exact integral_nonneg fun w=>hu _

theorem nonnegative_superharmonic_laplacian_zero_origin {u : Plane→ℝ}
    (hu : ContDiff ℝ ∞ u) (hnon : ∀ x,0≤u x)
    (hlap : ∀ x,Laplacian.laplacian u x≤0) : Laplacian.laplacian u 0=0 := by
  by_contra hne
  have hlt : Laplacian.laplacian u 0<0 := lt_of_le_of_ne (hlap 0) hne
  let f : Plane→ℝ := fun x=>-Laplacian.laplacian u x
  have hf : Continuous f := (laplacian_continuous hu).neg
  have hfnon (x : Plane) : 0≤f x := neg_nonneg.mpr (hlap x)
  have hfpos : 0<f 0 := neg_pos.mpr hlt
  have hU : IsOpen {x : Plane | f 0/2<f x} := isOpen_lt continuous_const hf
  have hx : (0:Plane)∈{x : Plane | f 0/2<f x} := by change f 0/2<f 0; linarith
  obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.mp hU 0 hx
  let m := ∫ x in ball (0:Plane) r,f x
  have hm : 0<m := by
    have hc : IntegrableOn (fun _ : Plane=>f 0/2) (ball 0 r) :=
      continuous_integrableOn_ball continuous_const _ _
    have hi := continuous_integrableOn_ball hf 0 r
    have hle := setIntegral_mono_on hc hi measurableSet_ball (fun x hx=>(hrB hx).le)
    rw [integral_const,smul_eq_mul,show (volume.restrict (ball (0:Plane) r)).real univ=
      volume.real (ball (0:Plane) r) by simp [measureReal_def],diskVolume_real _ hr.le] at hle
    have hpos : 0<(surfaceMass/2)*r^2*(f 0/2) :=
      mul_pos (mul_pos (div_pos surfaceMass_pos (by norm_num)) (sq_pos_of_pos hr)) (div_pos hfpos (by norm_num))
    exact lt_of_lt_of_le hpos hle
  have hmass (t : ℝ) (ht : r≤t) :
      (∫ x in ball (0:Plane) t,Laplacian.laplacian u x)≤ -m := by
    have h := setIntegral_mono_set (continuous_integrableOn_ball hf 0 t)
      (Eventually.of_forall hfnon) (Eventually.of_forall (ball_subset_ball ht))
    have he : (∫ x in ball (0:Plane) t,f x)=-(∫ x in ball (0:Plane) t,Laplacian.laplacian u x) := by
      unfold f
      rw [integral_neg]
    rw [he] at h
    linarith
  let g (t : ℝ) := sphereIntegral u t+m*Real.log t
  have hg (t : ℝ) (ht : r≤t) :
      HasDerivAt g ((∫ x in ball (0:Plane) t,Laplacian.laplacian u x)/t+m/t) t := by
    have ht0 := hr.trans_le ht
    have h := (sphereIntegral_hasDerivAt_of_pos hu ht0).add ((Real.hasDerivAt_log ht0.ne').const_mul m)
    convert h using 1
    ring
  have hanti : AntitoneOn g (Ici r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici r)
    · intro t ht
      exact (hg t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : r≤t := interior_subset ht
      rw [(hg t ht').deriv,← add_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hmass t ht']) (hr.trans_le ht').le
  let R := r*Real.exp ((sphereIntegral u r+1)/m)
  have hS := sphereIntegral_nonneg_of_nonneg hnon r
  have hexp : 1<Real.exp ((sphereIntegral u r+1)/m) := by
    exact Real.one_lt_exp_iff.mpr (div_pos (by linarith) hm)
  have hrR : r<R := by
    dsimp [R]
    nlinarith [mul_pos hr (sub_pos.mpr hexp)]
  have hR : 0<R := hr.trans hrR
  have hlog : Real.log R=Real.log r+(sphereIntegral u r+1)/m := by
    unfold R
    rw [Real.log_mul hr.ne' (Real.exp_pos _).ne',Real.log_exp]
  have hcmp := hanti (le_rfl : r∈Ici r) (hrR.le : R∈Ici r) hrR.le
  unfold g at hcmp
  rw [hlog,mul_add,mul_div_cancel₀ _ hm.ne'] at hcmp
  linarith [sphereIntegral_nonneg_of_nonneg hnon R]

/-- A nonnegative entire smooth superharmonic function has identically
vanishing Laplacian. -/
theorem nonnegative_superharmonic_laplacian_zero {u : Plane→ℝ}
    (hu : ContDiff ℝ ∞ u) (hnon : ∀ x,0≤u x)
    (hlap : ∀ x,Laplacian.laplacian u x≤0) (z : Plane) : Laplacian.laplacian u z=0 := by
  let v (x : Plane) := u (x+z)
  have hv : ContDiff ℝ ∞ v := hu.comp (contDiff_id.add contDiff_const)
  have h := nonnegative_superharmonic_laplacian_zero_origin hv (fun x=>hnon (x+z))
      (fun x=>by rw [show Laplacian.laplacian v x=Laplacian.laplacian u (x+z)
        from laplacian_translate u z x]; exact hlap _)
  simpa [v,laplacian_translate] using h

theorem harmonic_sphereIntegral_const {u : Plane→ℝ}
    (hu : ContDiff ℝ ∞ u) (hlap : ∀ x,Laplacian.laplacian u x=0)
    {r : ℝ} (hr : 0<r) : sphereIntegral u r=surfaceMass*u 0 := by
  have h := sphereIntegral_sub_center_eq_log hu hr
  simp [hlap] at h
  linarith

private theorem harmonic_firstMoment_abs_le {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    (hnon : ∀ x,0≤u x) (hlap : ∀ x,Laplacian.laplacian u x=0)
    (j : Fin 2) {r : ℝ} (hr : 0<r) :
    |sphereIntegral (fun y : Plane=>y j*u y) r/r^2|≤surfaceMass*u 0/r := by
  let a (w : UnitSphere 2) := ((r • (w:Plane)) j)*u (r • (w:Plane))
  let b (w : UnitSphere 2) := r*u (r • (w:Plane))
  have ha : Continuous a :=
    (radial_continuous (EuclideanSpace.proj (𝕜:=ℝ) j).continuous r).mul (radial_continuous hu.continuous r)
  have hb : Continuous b := continuous_const.mul (radial_continuous hu.continuous r)
  have hi : Integrable (fun w=>|a w|) (surfaceMeasure 2) :=
    ha.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hib : Integrable b (surfaceMeasure 2) :=
    hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt (w : UnitSphere 2) : |a w|≤b w := by
    have h := PiLp.norm_apply_le (r • (w:Plane)) j
    have hc : |(r • (w:Plane)) j|≤r := by
      simpa [Real.norm_eq_abs,norm_smul,abs_of_pos hr,unitSphere_norm] using h
    unfold a b
    rw [abs_mul,abs_of_nonneg (hnon _)]
    exact mul_le_mul_of_nonneg_right hc (hnon _)
  have h := (norm_integral_le_integral_norm (μ:=surfaceMeasure 2) a).trans
    (show (∫ w,‖a w‖ ∂surfaceMeasure 2)≤∫ w,b w ∂surfaceMeasure 2 by
      simpa only [Real.norm_eq_abs] using integral_mono hi hib hpt)
  rw [Real.norm_eq_abs] at h
  unfold b at h
  rw [integral_const_mul] at h
  change |sphereIntegral (fun y : Plane=>y j*u y) r|≤r*sphereIntegral u r at h
  rw [harmonic_sphereIntegral_const hu hlap hr] at h
  rw [abs_div,abs_of_pos (sq_pos_of_pos hr)]
  apply (div_le_iff₀ (sq_pos_of_pos hr)).2
  convert h using 1
  field_simp

private theorem nonnegative_harmonic_partial_zero_origin {u : Plane→ℝ}
    (hu : ContDiff ℝ ∞ u) (hnon : ∀ x,0≤u x)
    (hlap : ∀ x,Laplacian.laplacian u x=0) (j : Fin 2) :
    partialDeriv j u 0=0 := by
  let F (r : ℝ) := sphereIntegral (fun y : Plane=>y j*u y) r/r^2
  have hF (r : ℝ) (hr : 0<r) : HasDerivAt F 0 r := by
    simpa only [hlap,mul_zero,integral_zero,zero_div] using normalized_firstMoment_hasDerivAt hu j hr
  have hc (r : ℝ) (hr : 0<r) : F r=F 1 := by
    apply isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    · intro t ht
      exact (hF t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      exact (hF t ht).deriv
    · exact hr
    · norm_num
  have he : F=ᶠ[𝓝[>] (0:ℝ)] (fun _=>F 1) := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    exact hc t ht
  have hd : F 1=(surfaceMass/2)*partialDeriv j u 0 :=
    tendsto_nhds_unique ((tendsto_const_nhds : Tendsto (fun _ : ℝ=>F 1) (𝓝[>] 0) (𝓝 (F 1))).congr' he.symm)
      (normalized_firstMoment_tendsto hu j)
  have hz : F 1=0 := by
    by_contra hne
    have hpos : 0 < |F 1| := abs_pos.mpr hne
    let R := surfaceMass*u 0 / |F 1| + 1
    have hR : 0<R := by
      unfold R
      have h0 := hnon 0
      exact add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg surfaceMass_pos.le h0) hpos.le) (by norm_num)
    have h := harmonic_firstMoment_abs_le hu hnon hlap j hR
    change |F R|≤surfaceMass*u 0/R at h
    rw [hc R hR] at h
    have hh := (le_div_iff₀ hR).1 h
    have hcancel : |F 1| * R = surfaceMass*u 0 + |F 1| := by
      unfold R
      field_simp [hpos.ne']
    rw [hcancel] at hh
    linarith
  rw [hz] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left (ne_of_gt (div_pos surfaceMass_pos (by norm_num)))

/-- The full classical Liouville theorem for a nonnegative entire
superharmonic function. -/
theorem nonnegative_superharmonic_constant {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    (hnon : ∀ x,0≤u x) (hlap : ∀ x,Laplacian.laplacian u x≤0) (z : Plane) : u z=u 0 := by
  have hH := nonnegative_superharmonic_laplacian_zero hu hnon hlap
  apply is_const_of_fderiv_eq_zero (hu.differentiable (by simp)) _ z 0
  intro x
  ext v
  rw [directional_eq_sum]
  have h (j : Fin 2) : partialDeriv j u x=0 := by
    let w (y : Plane) := u (y+x)
    have hw : ContDiff ℝ ∞ w := hu.comp (contDiff_id.add contDiff_const)
    have H := nonnegative_harmonic_partial_zero_origin hw (fun y=>hnon (y+x))
      (fun y=>by rw [show Laplacian.laplacian w y=Laplacian.laplacian u (y+x)
        from laplacian_translate u x y]; exact hH _) j
    unfold partialDeriv at H ⊢
    simpa [w,fderiv_comp_add_right] using H
  simp [h]

/-- Mean-value inequality integrated over an actual Euclidean disk for
a smooth entire subharmonic scalar function. -/
theorem subharmonic_disk_mean_lower_origin {e : Plane→ℝ} (he : ContDiff ℝ ∞ e)
    (hlap : ∀ x,0≤Laplacian.laplacian e x) {R : ℝ} (hR : 0<R) :
    (R^2/2)*(surfaceMass*e 0)≤∫ x in ball (0:Plane) R,e x := by
  have hpt (r : ℝ) (hr : r∈Ioo 0 R) : surfaceMass*e 0≤sphereIntegral e r := by
    have h := sphereIntegral_sub_center_eq_log he hr.1
    have hN : 0≤∫ x in ball (0:Plane) r,Laplacian.laplacian e x*diskLog r x :=
      setIntegral_nonneg measurableSet_ball (fun x hx=>mul_nonneg (hlap x) (diskLog_nonneg hr.1 hx))
    linarith
  have hc := continuous_sphereIntegral he.continuous
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hR.le
    ((continuous_id.mul continuous_const).intervalIntegrable 0 R)
    ((continuous_id.mul hc).intervalIntegrable 0 R)
    (fun r hr=>mul_le_mul_of_nonneg_left (hpt r hr) hr.1.le)
  have hball := integral_ball_eq_interval (n:=2) (by decide) he.continuous hR.le
  change (∫ x in ball (0:Plane) R,e x)=∫ r in 0..R,sphereSurfaceIntegral e r at hball
  simp only [sphereSurfaceIntegral,Nat.reduceSubDiff,pow_one] at hball
  change (∫ t in 0..R,t*(surfaceMass*e 0))≤∫ t in 0..R,t*sphereIntegral e t at h
  rw [← hball] at h
  rw [intervalIntegral.integral_mul_const,integral_id] at h
  norm_num at h
  exact h

/-- A nonnegative integrable entire smooth subharmonic density vanishes
identically. -/
theorem integrable_nonnegative_subharmonic_zero {e : Plane→ℝ} (he : ContDiff ℝ ∞ e)
    (hnon : ∀ x,0≤e x) (hlap : ∀ x,0≤Laplacian.laplacian e x)
    (hI : Integrable e volume) (z : Plane) : e z=0 := by
  by_contra hn
  have hpos : 0<e z := lt_of_le_of_ne (hnon z) (Ne.symm hn)
  let M := ∫ x,e x
  have hM : 0≤M := integral_nonneg hnon
  let R := Real.sqrt (2*(M+1)/(surfaceMass*e z))
  have harg : 0<2*(M+1)/(surfaceMass*e z) := div_pos (by linarith) (mul_pos surfaceMass_pos hpos)
  have hR : 0<R := Real.sqrt_pos.2 harg
  have hR2 : R^2=2*(M+1)/(surfaceMass*e z) := Real.sq_sqrt harg.le
  let v (x : Plane) := e (x+z)
  have hv : ContDiff ℝ ∞ v := he.comp (contDiff_id.add contDiff_const)
  have h := subharmonic_disk_mean_lower_origin hv
    (fun x=>by rw [show Laplacian.laplacian v x=Laplacian.laplacian e (x+z)
      from laplacian_translate e z x]; exact hlap _) hR
  change (R^2/2)*(surfaceMass*e (0+z))≤∫ x in ball (0:Plane) R,e (x+z) at h
  rw [zero_add,integral_ball_translate,hR2] at h
  have hMle : (∫ x in ball z R,e x)≤M := by
    calc
      _≤∫ x in (univ:Set Plane),e x := setIntegral_mono_set hI.integrableOn
        (Eventually.of_forall hnon) (Eventually.of_forall (subset_univ _))
      _=M := by simp [M]
  have hh : (2*(M+1)/(surfaceMass*e z)/2)*(surfaceMass*e z)=M+1 := by
    field_simp [surfaceMass_pos.ne',hpos.ne']
  rw [hh] at h
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
