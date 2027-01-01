/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonFundamentalKernel
import Mathlib.Tactic

/-! # Distributional Newton fundamental solution

The compact-test identity is derived from the genuine sphere flux
and radial volume integration. In dimension at least three its
singular radial factor cancels the polar Jacobian, leaving an
ordinary one-variable fundamental theorem of calculus with the
correct positive evaluation at the center.

Reference: J. Viaclovsky, MIT 18.156 Differential Analysis (2004),
Lecture 3, p. 2 (distributional identity for the fundamental solution).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

private theorem pow_radius_cancel {n:ℕ}(hn:0<n){r:ℝ}(hr:0<r)(b:ℝ):
    r^b*r^(n-1)=r^(b+(n:ℝ)-1):=by
  rw [←Real.rpow_natCast,←Real.rpow_add hr,Nat.cast_sub (by omega:1≤n)]
  norm_num only [Nat.cast_one]
  congr 1
  ring

private theorem sphereGamma_mul {n:ℕ}{r:ℝ}(hr:0<r)(f:E n→ℝ):
    sphereIntegral (fun x=>gamma n x*f x) r=
      (r^((2:ℝ)-n)/(((2:ℝ)-n)*euclideanSurfaceMass n))*sphereIntegral f r:=by
  unfold sphereIntegral
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  have hw:‖(w:E n)‖=1:=by simpa only [mem_sphere,dist_zero_right] using w.property
  rw [gamma_eq,norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_pos hr]

private theorem polar_gamma_test {n:ℕ}(hn:3≤n){f:E n→ℝ}(hf:Continuous f)
    {R:ℝ}(hR:0<R)(hvan:∀x,R≤‖x‖→f x=0):
    Integrable (fun x=>gamma n x*f x) ∧
      (∫x,gamma n x*f x)=
        (∫r in 0..R,r*sphereIntegral f r)/(((2:ℝ)-n)*euclideanSurfaceMass n):=by
  obtain ⟨M,hM⟩:=(isCompact_closedBall (0:E n) R).exists_bound_of_continuousOn hf.continuousOn
  have hg:IntegrableOn (gamma n) (closedBall (0:E n) R):=
    (gamma_locallyIntegrable hn).integrableOn_isCompact (isCompact_closedBall _ _)
  have hI:IntegrableOn (fun x=>gamma n x*f x) (ball (0:E n) R):=by
    refine ((hg.mono_set ball_subset_closedBall).norm.const_mul (max M 0)).mono' ?_ ?_
    · exact ((show Measurable (gamma n) by unfold gamma;fun_prop).mul hf.measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ:=(volume:Measure (E n))) measurableSet_ball] with x hx
      rw [norm_mul,mul_comm (max M 0)]
      exact mul_le_mul_of_nonneg_left ((hM x (ball_subset_closedBall hx)).trans (le_max_left _ _)) (norm_nonneg _)
  have hInd:(ball (0:E n) R).indicator (fun x=>gamma n x*f x)=(fun x=>gamma n x*f x):=by
    funext x
    by_cases hx:x∈ball (0:E n) R
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,hvan x (le_of_not_gt (fun h=>hx (mem_ball_zero_iff.mpr h))),mul_zero]
  have hFull:Integrable (fun x=>gamma n x*f x):=by
    rw [←hInd]
    exact (integrable_indicator_iff measurableSet_ball).mpr hI
  refine ⟨hFull,?_⟩
  rw [integral_polar (by omega:0<n) hFull,div_eq_mul_inv,
    intervalIntegral.integral_of_le hR.le,←setIntegral_congr_set Ioo_ae_eq_Ioc,←integral_mul_const,
    ←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr:0<r
  · rw [indicator_of_mem (show r∈Ioi (0:ℝ) from hr),sphereGamma_mul hr]
    have E:r^(n-1)*(r^((2:ℝ)-n)/(((2:ℝ)-n)*euclideanSurfaceMass n)*sphereIntegral f r)=
        r*sphereIntegral f r*(((2:ℝ)-n)*euclideanSurfaceMass n)⁻¹:=by
      calc
        _=(r^((2:ℝ)-n)*r^(n-1))*sphereIntegral f r*(((2:ℝ)-n)*euclideanSurfaceMass n)⁻¹:=by ring
        _=_:=by rw [pow_radius_cancel (by omega) hr,
          show ((2:ℝ)-n)+(n:ℝ)-1=1 by ring,Real.rpow_one]
    rw [E]
    by_cases hlt:r<R
    · exact (indicator_of_mem (show r∈Ioo 0 R from ⟨hr,hlt⟩) _).symm
    · rw [indicator_of_notMem (show r∉Ioo 0 R from fun h=>hlt h.2)]
      have H:sphereIntegral f r=0:=by
        unfold sphereIntegral
        have J:(fun w:UnitSphere n=>f (r•(w:E n)))=fun _=>0:=by
          funext w
          apply hvan
          have hw:‖(w:E n)‖=1:=by simpa only [mem_sphere,dist_zero_right] using w.property
          rw [norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_pos hr]
          exact le_of_not_gt hlt
        simp [J]
      rw [H,mul_zero,zero_mul]
  · rw [indicator_of_notMem (show r∉Ioi (0:ℝ) from hr),
      indicator_of_notMem (show r∉Ioo (0:ℝ) R from fun h=>hr h.1)]

/-- The exact distributional identity at the origin with a genuine
compact smooth test and an ordinary, integrable volume integrand. -/
theorem gamma_distribution_identity {n:ℕ}(hn:3≤n)(φ:E n→ℝ)
    (hφ:ContDiff ℝ ∞ φ)(hφc:HasCompactSupport φ):
    Integrable (fun x=>gamma n x*Δ φ x) ∧
      (∫x,gamma n x*Δ φ x)=φ 0:=by
  obtain ⟨R,hR,hRs⟩:=hφc.isCompact.isBounded.exists_pos_norm_lt
  have hT:IsSmoothTestOn (tsupport φ) φ:=⟨hφ,hφc,Subset.rfl⟩
  have hv(x:E n)(hx:R≤‖x‖):x∉tsupport φ:=fun H=>not_lt.mpr hx (hRs x H)
  have hLap0(x:E n)(hx:R≤‖x‖):Δ φ x=0:=by
    rw [euclidean_laplacian_eq_sum hφ]
    exact Finset.sum_eq_zero fun i _=>((hT.partialDeriv_test i).partialDeriv_test i).eq_zero_of_notMem (hv x hx)
  have hLc:Continuous (Δ φ):=(euclidean_laplacian_smooth hφ).continuous
  let M:=sphereIntegral φ
  let G:=fun r:ℝ=>∫ w:UnitSphere n,fderiv ℝ φ (r•(w:E n)) w ∂surfaceMeasure n
  let P:=fun r:ℝ=>∫ x in ball (0:E n) r,Δ φ x
  let H:=fun r:ℝ=>r*G r+((n:ℝ)-2)*M r
  have hGc:Continuous G:=by
    unfold G
    rw [←continuousOn_univ]
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ
    · exact (((hφ.continuous_fderiv (by simp)).comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).clm_apply
          (continuous_subtype_val.comp continuous_snd)).continuousOn
    · simp
  have hM(r:ℝ):HasDerivAt M (G r) r:=hasDerivAt_sphereIntegral (hφ.of_le (by simp)) r
  have hPM(r:ℝ)(hr:0<r):P r=r^(n-1)*G r:=by
    have eq: G r=P r/r^(n-1):=(hM r).unique (euclidean_sphereIntegral_derivative (by omega) hφ hr)
    exact ((div_eq_iff (pow_ne_zero _ hr.ne')).mp eq.symm).trans (mul_comm _ _)
  have hHc:Continuous H:= (continuous_id.mul hGc).add (continuous_const.mul (continuous_sphereIntegral hφ.continuous))
  have hH(r:ℝ)(hr:0<r):HasDerivAt H (r*sphereIntegral (Δ φ) r) r:=by
    have he:H=ᶠ[𝓝 r](fun s=>s^((2:ℝ)-n)*P s+((n:ℝ)-2)*M s):=by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      change s*G s+((n:ℝ)-2)*M s=s^((2:ℝ)-n)*P s+((n:ℝ)-2)*M s
      rw [hPM s hs,←mul_assoc,pow_radius_cancel (by omega) hs,
        show ((2:ℝ)-n)+(n:ℝ)-1=1 by ring,Real.rpow_one]
    have hP:HasDerivAt P (r^(n-1)*sphereIntegral (Δ φ) r) r:=
      hasDerivAt_ballIntegral (by omega) hLc hr
    have hd:=((Real.hasDerivAt_rpow_const (p:=(2:ℝ)-n) (x:=r) (Or.inl hr.ne')).mul hP).add
      ((hM r).const_mul ((n:ℝ)-2))
    have h1:r^((2:ℝ)-n-1)*r^(n-1)=1:=by
      rw [pow_radius_cancel (by omega) hr,show ((2:ℝ)-n-1)+(n:ℝ)-1=0 by ring,Real.rpow_zero]
    have h2:r^((2:ℝ)-n)*r^(n-1)=r:=by
      rw [pow_radius_cancel (by omega) hr,show ((2:ℝ)-n)+(n:ℝ)-1=1 by ring,Real.rpow_one]
    have hder:((2:ℝ)-n)*r^((2:ℝ)-n-1)*P r+
        r^((2:ℝ)-n)*(r^(n-1)*sphereIntegral (Δ φ) r)+((n:ℝ)-2)*G r=
        r*sphereIntegral (Δ φ) r:=by
      rw [hPM r hr]
      calc
        _=((2:ℝ)-n)*(r^((2:ℝ)-n-1)*r^(n-1))*G r+
            (r^((2:ℝ)-n)*r^(n-1))*sphereIntegral (Δ φ) r+((n:ℝ)-2)*G r:=by ring
        _=_:=by rw [h1,h2];ring
    rw [hder] at hd
    exact hd.congr_of_eventuallyEq he
  have hG0:G R=0:=by
    unfold G
    have J:(fun w:UnitSphere n=>fderiv ℝ φ (R•(w:E n)) w)=fun _=>0:=by
      funext w
      have hw:‖(w:E n)‖=1:=by simpa only [mem_sphere,dist_zero_right] using w.property
      have he:R≤‖R•(w:E n)‖:=by rw [norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_pos hR]
      rw [fderiv_of_notMem_tsupport ℝ (hv _ he),ContinuousLinearMap.zero_apply]
    simp [J]
  have hMR:M R=0:=by
    unfold M sphereIntegral
    have J:(fun w:UnitSphere n=>φ (R•(w:E n)))=fun _=>0:=by
      funext w
      have hw:‖(w:E n)‖=1:=by simpa only [mem_sphere,dist_zero_right] using w.property
      have he:R≤‖R•(w:E n)‖:=by rw [norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_pos hR]
      exact image_eq_zero_of_notMem_tsupport (hv _ he)
    simp [J]
  have hHR:H R=0:=by simp [H,hG0,hMR]
  have hM0:M 0=euclideanSurfaceMass n*φ 0:=by simp [M,sphereIntegral,euclideanSurfaceMass,smul_eq_mul,mul_comm]
  have hH0:H 0=((n:ℝ)-2)*euclideanSurfaceMass n*φ 0:=by simp [H,hM0,mul_assoc]
  have hc:Continuous (fun r:ℝ=>r*sphereIntegral (Δ φ) r):=continuous_id.mul (continuous_sphereIntegral hLc)
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hHc.continuousOn
    (fun r hr=>hH r hr.1) (hc.intervalIntegrable 0 R)
  rw [hHR,hH0,zero_sub] at hFTC
  obtain ⟨hI,hInt⟩:=polar_gamma_test hn hLc hR hLap0
  refine ⟨hI,?_⟩
  rw [hInt,hFTC]
  have hn':(2:ℝ)-(n:ℝ)≠0:=by
    have h:(3:ℝ)≤n:=by exact_mod_cast hn
    linarith
  have hs:euclideanSurfaceMass n≠0:=(euclideanSurfaceMass_pos (by omega:0<n)).ne'
  apply (div_eq_iff (mul_ne_zero hn' hs)).2
  ring

/-- The distributional identity at an arbitrary center, with the
literal Euclidean translation under Haar measure. -/
theorem gamma_distribution_identity_at {n:ℕ}(hn:3≤n)(c:E n)(φ:E n→ℝ)
    (hφ:ContDiff ℝ ∞ φ)(hφc:HasCompactSupport φ):
    Integrable (fun x=>gamma n (x-c)*Δ φ x)∧
      (∫x,gamma n (x-c)*Δ φ x)=φ c:=by
  let ψ:=fun y:E n=>φ (c-y)
  have hψ:ContDiff ℝ ∞ ψ:=hφ.comp (contDiff_const.sub contDiff_id)
  have hψc:HasCompactSupport ψ:=hφc.comp_homeomorph (Homeomorph.subLeft c)
  obtain ⟨hI,hEq⟩:=gamma_distribution_identity hn ψ hψ hψc
  have he:(fun x=>gamma n (x-c)*Δ φ x)∘(Homeomorph.subLeft c)=fun y=>gamma n y*Δ ψ y:=by
    funext y
    change gamma n ((c-y)-c)*Δ φ (c-y)=gamma n y*Δ ψ y
    rw [euclidean_laplacian_reflect_translate hφ c y,show c-y-c= -y by abel]
    simp [gamma]
  have hmp:= (volume:Measure (E n)).measurePreserving_sub_left c
  have hb:MeasurableEmbedding (Homeomorph.subLeft c):=(Homeomorph.subLeft c).measurableEmbedding
  refine ⟨(hmp.integrable_comp_emb hb).mp (he.symm ▸ hI),?_⟩
  rw [← hmp.integral_comp hb]
  change (∫y,((fun x=>gamma n (x-c)*Δ φ x)∘(Homeomorph.subLeft c)) y)=φ c
  rw [he,hEq]
  simp [ψ]

end TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
end
