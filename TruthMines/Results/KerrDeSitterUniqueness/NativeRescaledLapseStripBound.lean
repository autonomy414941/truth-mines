/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRescaledLapseStripProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # A true inner-strip lapse integral bound

The scalar comparison is the exact constant-coefficient ODE
comparison with zero left Dirichlet value and prescribed derivative.
The positive cosine on the central half-strip then controls the
actual unweighted lapse integral. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

private theorem strip_antitone {g D:ℝ→ℝ}
    (h:∀x,HasDerivAt g (D x) x)
    (hn:∀x∈Ioo 0 1,D x≤0):AntitoneOn g (Icc 0 1):=by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun x _=>(h x).continuousAt.continuousWithinAt
  · intro x _;exact (h x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(h x).deriv]
    exact hn x hx

private theorem strip_sinh_comparison {g D DD:ℝ→ℝ}{k:ℝ}(hk:0<k)
    (hg:∀x,HasDerivAt g (D x) x)(hD:∀x,HasDerivAt D (DD x) x)
    (h0:g 0=0)(hn:∀x∈Ioo 0 1,DD x-k^2*g x≤0)
    {x:ℝ}(hx:x∈Icc 0 1):g x≤D 0*Real.sinh (k*x)/k:=by
  let H:=fun s=>g s-D 0/k*Real.sinh (k*s)
  let H1:=fun s=>D s-D 0*Real.cosh (k*s)
  let H2:=fun s=>DD s-D 0*k*Real.sinh (k*s)
  have dh(s:ℝ):HasDerivAt H (H1 s) s:=by
    have A:=(hg s).sub ((((hasDerivAt_id s).const_mul k).sinh).const_mul (D 0/k))
    change HasDerivAt H _ s at A
    convert A using 1
    simp only [H1,id_eq,mul_one]
    field_simp [hk.ne']
  have dh1(s:ℝ):HasDerivAt H1 (H2 s) s:=by
    have A:=(hD s).sub ((((hasDerivAt_id s).const_mul k).cosh).const_mul (D 0))
    change HasDerivAt H1 _ s at A
    convert A using 1
    simp [H2]
    ring
  have H0:H 0=0:=by simp [H,h0]
  have H10:H1 0=0:=by simp [H1]
  have ineq(s:ℝ)(hs:s∈Ioo 0 1):H2 s-k^2*H s≤0:=by
    have e:H2 s-k^2*H s=DD s-k^2*g s:=by unfold H H2;field_simp [hk.ne'];ring
    rw [e]
    exact hn s hs
  let Z:=fun s=>(H1 s-k*H s)*Real.exp (k*s)
  let Z1:=fun s=>(H2 s-k^2*H s)*Real.exp (k*s)
  have dz(s:ℝ):HasDerivAt Z (Z1 s) s:=by
    have A:=((dh1 s).sub ((dh s).const_mul k)).mul (((hasDerivAt_id s).const_mul k).exp)
    change HasDerivAt Z _ s at A
    convert A using 1
    simp [Z1,id_eq]
    ring
  have mz:AntitoneOn Z (Icc 0 1):=strip_antitone dz
    (fun s hs=>mul_nonpos_of_nonpos_of_nonneg (ineq s hs) (Real.exp_nonneg _))
  have z0:Z 0=0:=by simp [Z,H0,H10]
  have zn(s:ℝ)(hs:s∈Icc 0 1):H1 s-k*H s≤0:=by
    have h:Z s≤0:=(mz ⟨le_rfl,zero_le_one⟩ hs hs.1).trans_eq z0
    exact nonpos_of_mul_nonpos_left h (Real.exp_pos _)
  let E:=fun s=>H s*Real.exp (-k*s)
  let E1:=fun s=>(H1 s-k*H s)*Real.exp (-k*s)
  have de(s:ℝ):HasDerivAt E (E1 s) s:=by
    have A:=(dh s).mul (((hasDerivAt_id s).const_mul (-k)).exp)
    change HasDerivAt E _ s at A
    convert A using 1
    simp [E1,id_eq]
    ring
  have me:AntitoneOn E (Icc 0 1):=strip_antitone de
    (fun s hs=>mul_nonpos_of_nonpos_of_nonneg (zn s (Ioo_subset_Icc_self hs)) (Real.exp_nonneg _))
  have e0:E 0=0:=by simp [E,H0]
  have en:E x≤0:=(me ⟨le_rfl,zero_le_one⟩ hx hx.1).trans_eq e0
  have hh:H x≤0:=nonpos_of_mul_nonpos_left en (Real.exp_pos _)
  change g x-D 0/k*Real.sinh (k*x)≤0 at hh
  rw [div_mul_eq_mul_div] at hh
  exact sub_nonpos.mp hh

/-- Exact sine-hyperbolic comparison in the true projected lapse. -/
theorem stripCosProjection_sinh_bound {u V:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    (hV:ContDiff ℝ ∞ V){T:ℝ}(hT:0<T)
    (un:∀p∈rescaledStrip T,0≤u p)(vn:∀p∈rescaledStrip T,0≤V p)
    (h0:∀y,u (0,y)=0)
    (hpde:∀p∈rescaledStrip T,conformalLaplacian 1 u p= -V p*u p)
    {x:ℝ}(hx:x∈Icc 0 1):
    0≤stripCosProjection u T x∧stripCosProjection u T x≤
      deriv (stripCosProjection u T) 0*Real.sinh (stripCosFrequency T*x)/stripCosFrequency T:=by
  refine ⟨stripCosProjection_nonneg hT un hx,?_⟩
  rw [stripCosProjection_deriv hu hT]
  refine strip_sinh_comparison (stripCosFrequency_pos hT)
    (stripCosProjection_hasDerivAt hu hT) (stripCosProjection_hasDerivAt (orbD_smooth hu 0) hT)
    (stripCosProjection_zero_left h0) ?_ hx
  intro y hy
  rw [←stripCosProjection_second_deriv hu hT]
  exact stripCosProjection_subsolution hu hV hT un vn hpde (Ioo_subset_Icc_self hy)

private theorem stripCos_inner_lower {T y:ℝ}(hT:0<T)(hy:y∈Icc (-T/2) (T/2)):
    Real.cos (Real.pi/4)≤Real.cos (stripCosFrequency T*y):=by
  have k0:=(stripCosFrequency_pos hT).le
  have h:|y|≤T/2:=abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  have H:=mul_le_mul_of_nonneg_left h k0
  rw [←mul_div_assoc,stripCosFrequency_mul hT] at H
  have H':stripCosFrequency T*|y|≤Real.pi/4:=by linarith
  rw [←Real.cos_abs (stripCosFrequency T*y),abs_mul,abs_of_nonneg k0]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg k0 (abs_nonneg _)) (by linarith [Real.pi_pos]) H'

theorem stripCosProjection_inner_slice {u:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    {T:ℝ}(hT:0<T)(un:∀p∈rescaledStrip T,0≤u p){x:ℝ}(hx:x∈Icc 0 1):
    (∫y in -T/2..T/2,u (x,y))≤stripCosProjection u T x/Real.cos (Real.pi/4):=by
  let U:=fun y=>u (x,y)
  let f:=fun y=>U y*Real.cos (stripCosFrequency T*y)
  let c:=Real.cos (Real.pi/4)
  have c0:0<c:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have uc:Continuous U:=hu.continuous.comp (continuous_const.prodMk continuous_id)
  have fc:Continuous f:=uc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have h1:(-T:ℝ)≤ -T/2:=by linarith
  have h2: -T/2≤T/2:=by linarith
  have h3:T/2≤T:=by linarith
  have A:(∫y in -T/2..T/2,c*U y)≤∫y in -T/2..T/2,f y:=
    intervalIntegral.integral_mono_on h2 ((continuous_const.mul uc).intervalIntegrable _ _)
      (fc.intervalIntegrable _ _) (fun y hy=>by
        have hU:=un (x,y) ⟨hx,⟨h1.trans hy.1,hy.2.trans h3⟩⟩
        exact (mul_le_mul_of_nonneg_left (stripCos_inner_lower hT hy) hU).trans_eq' (mul_comm _ _))
  have B:(∫y in -T/2..T/2,f y)≤stripCosProjection u T x:=by
    have nn:0≤ᵐ[volume.restrict (Ioc (-T) T)] f:=by
      apply (ae_restrict_mem measurableSet_Ioc).mono
      intro y hy
      exact mul_nonneg (un (x,y) ⟨hx,Ioc_subset_Icc_self hy⟩)
        (stripCos_nonneg hT (Ioc_subset_Icc_self hy))
    exact intervalIntegral.integral_mono_interval h1 h2 h3 nn (fc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at A
  apply (le_div_iff₀ c0).2
  rw [mul_comm]
  exact A.trans B

/-- An actual unweighted L¹ bound for each inner meridian slice. -/
theorem rescaledLapse_inner_slice_bound {u V:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    (hV:ContDiff ℝ ∞ V){T M:ℝ}(hT:0<T)
    (un:∀p∈rescaledStrip T,0≤u p)(vn:∀p∈rescaledStrip T,0≤V p)
    (h0:∀y,u (0,y)=0)
    (hpde:∀p∈rescaledStrip T,conformalLaplacian 1 u p= -V p*u p)
    (hM:deriv (stripCosProjection u T) 0≤M)
    {x:ℝ}(hx:x∈Icc 0 1):
      (∫ y in -T/2..T/2,u (x,y))≤
        M*Real.sinh (stripCosFrequency T)/(stripCosFrequency T*Real.cos (Real.pi/4)):=by
  let k:=stripCosFrequency T
  let D:=deriv (stripCosProjection u T) 0
  have k0:0<k:=stripCosFrequency_pos hT
  have c0:0<Real.cos (Real.pi/4):=Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have A:=stripCosProjection_sinh_bound hu hV hT un vn h0 hpde hx
  have B:=stripCosProjection_sinh_bound hu hV hT un vn h0 hpde
    (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have D0:0≤D:=by
    have e:0≤D*Real.sinh k/k:=by simpa using B.1.trans B.2
    exact nonneg_of_mul_nonneg_left (by simpa using (le_div_iff₀ k0).1 e) (Real.sinh_pos_iff.mpr k0)
  have m0:0≤M:=D0.trans hM
  have sk:0≤Real.sinh (k*x):=Real.sinh_nonneg_iff.mpr (mul_nonneg k0.le hx.1)
  have s1:Real.sinh (k*x)≤Real.sinh k:=Real.sinh_le_sinh.mpr (by simpa using mul_le_mul_of_nonneg_left hx.2 k0.le)
  have s2:D*Real.sinh (k*x)≤M*Real.sinh k:=
    (mul_le_mul_of_nonneg_right hM sk).trans (mul_le_mul_of_nonneg_left s1 m0)
  have R:stripCosProjection u T x≤M*Real.sinh k/k:=
    A.2.trans (div_le_div_of_nonneg_right s2 k0.le)
  exact (stripCosProjection_inner_slice hu hT un hx).trans
    ((div_le_div_of_nonneg_right R c0.le).trans_eq (by
      change M*Real.sinh k/k/Real.cos (Real.pi/4)=M*Real.sinh k/(k*Real.cos (Real.pi/4))
      field_simp [k0.ne',c0.ne']))

/-- The actual integral over the inner strip, with real orientation
and no weighting or artificial boundary condition. -/
theorem rescaledLapse_inner_integral_bound {u V:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    (hV:ContDiff ℝ ∞ V){T M:ℝ}(hT:0<T)
    (un:∀p∈rescaledStrip T,0≤u p)(vn:∀p∈rescaledStrip T,0≤V p)
    (h0:∀y,u (0,y)=0)
    (hpde:∀p∈rescaledStrip T,conformalLaplacian 1 u p= -V p*u p)
    (hM:deriv (stripCosProjection u T) 0≤M):
      (∫ x in (0:ℝ)..1,∫ y in -T/2..T/2,u (x,y))≤
        M*Real.sinh (stripCosFrequency T)/(stripCosFrequency T*Real.cos (Real.pi/4)):=by
  let C:=M*Real.sinh (stripCosFrequency T)/(stripCosFrequency T*Real.cos (Real.pi/4))
  have hd:Continuous (fun x=>∫ y in -T/2..T/2,u (x,y)):=by
    have E:Continuous (fun x=>∫y in Icc (-T/2) (T/2),u (x,y)):=
      continuous_parametric_integral_of_continuous (f:=fun x y=>u (x,y)) hu.continuous isCompact_Icc
    convert E using 1
    funext x
    rw [intervalIntegral.integral_of_le (by linarith : -T/2≤T/2),integral_Icc_eq_integral_Ioc]
  have I:=intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ)≤1 by norm_num)
    (hd.intervalIntegrable _ _) (intervalIntegrable_const (c:=C))
    (fun x hx=>rescaledLapse_inner_slice_bound hu hV hT un vn h0 hpde hM hx)
  simpa [C] using I

/-- The same bound in the actual ambient product Lebesgue L¹ norm. -/
theorem rescaledLapse_inner_L1_bound {u V:OrbitPlane→ℝ}(hu:ContDiff ℝ ∞ u)
    (hV:ContDiff ℝ ∞ V){T M:ℝ}(hT:0<T)
    (un:∀p∈rescaledStrip T,0≤u p)(vn:∀p∈rescaledStrip T,0≤V p)
    (h0:∀y,u (0,y)=0)
    (hpde:∀p∈rescaledStrip T,conformalLaplacian 1 u p= -V p*u p)
    (hM:deriv (stripCosProjection u T) 0≤M):
      (∫ p in Icc (0:ℝ) 1×ˢIcc (-T/2) (T/2),|u p|)≤
        M*Real.sinh (stripCosFrequency T)/(stripCosFrequency T*Real.cos (Real.pi/4)):=by
  let D:=Icc (0:ℝ) 1
  let E:=Icc (-T/2) (T/2)
  have J:IntegrableOn u (D×ˢE):=hu.continuous.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  have H:(∫p in D×ˢE,|u p|)=∫p in D×ˢE,u p:=
    setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun p hp=>
      abs_of_nonneg (un p ⟨hp.1,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩))
  have F:(∫p in D×ˢE,u p)=∫x in D,∫y in E,u (x,y):=by
    change (∫p,u p ∂((volume:Measure ℝ).prod volume).restrict (D×ˢE))=_
    rw [←Measure.prod_restrict]
    exact integral_prod _ (by rwa [Measure.prod_restrict])
  have G:(∫x in D,∫y in E,u (x,y))=∫x in (0:ℝ)..1,∫y in -T/2..T/2,u (x,y):=by
    have e:(fun x=>∫y in E,u (x,y))=fun x=>∫y in -T/2..T/2,u (x,y):=by
      funext x
      unfold E
      rw [intervalIntegral.integral_of_le (by linarith : -T/2≤T/2),integral_Icc_eq_integral_Ioc]
    rw [e]
    unfold D
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  exact (H.trans (F.trans G)).trans_le (rescaledLapse_inner_integral_bound hu hV hT un vn h0 hpde hM)

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
