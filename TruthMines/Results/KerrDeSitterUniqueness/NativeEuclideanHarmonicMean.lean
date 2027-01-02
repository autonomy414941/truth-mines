/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.SphereMeasure.BallFlux
public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityFrequency
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! # Actual Euclidean harmonic means in finite dimension

The sphere derivative is evaluated using the native Euclidean
divergence theorem and true polar measure. A fixed, genuinely radial
smooth kernel of integral one therefore reproduces a smooth harmonic
function, in every positive Euclidean dimension. This chapter is used
in the weak harmonic representative theorem (Weyl's lemma).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal RealInnerProductSpace Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

abbrev Euclidean (n:ℕ):=EuclideanSpace ℝ (Fin n)
variable {n:ℕ}

def euclideanSurfaceMass (n:ℕ):ℝ:=(surfaceMeasure n).real univ

theorem euclideanSurfaceMass_pos (hn:0<n):0<euclideanSurfaceMass n:=by
  let :Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let :Nontrivial (Euclidean n):=inferInstance
  unfold euclideanSurfaceMass
  rw [Measure.toSphere_real_apply_univ,show Module.finrank ℝ (Euclidean n)=n by simp]
  exact mul_pos (by exact_mod_cast hn)
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)

/-- The literal Euclidean Laplacian expressed by the actual coordinate
second derivatives, in any finite dimension. -/
theorem euclidean_laplacian_eq_sum {u:Euclidean n→ℝ}(hu:ContDiff ℝ ∞ u)(z:Euclidean n):
    Δ u z=∑i:Fin n,partialDeriv i (partialDeriv i u) z:=by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin n) ℝ)]
  have hd:DifferentiableAt ℝ (fderiv ℝ u) z:=(hu.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
  unfold partialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const (stdBasis i))]
  simp [ContinuousLinearMap.flip_apply]

theorem euclidean_laplacian_smooth {u:Euclidean n→ℝ}(hu:ContDiff ℝ ∞ u):
    ContDiff ℝ ∞ (Δ u):=by
  rw [show Δ u=fun x=>∑i:Fin n,partialDeriv i (partialDeriv i u) x from
    funext (euclidean_laplacian_eq_sum hu)]
  exact ContDiff.sum fun i _=>partialDeriv_smooth (partialDeriv_smooth hu i) i

/-- The actual Laplacian commutes with reflected translation. -/
theorem euclidean_laplacian_reflect_translate {u:Euclidean n→ℝ}(hu:ContDiff ℝ ∞ u)(c x:Euclidean n):
    Δ (fun y=>u (c-y)) x=Δ u (c-x):=by
  have hs:ContDiff ℝ ∞ (fun y=>u (c-y)):=hu.comp (contDiff_const.sub contDiff_id)
  rw [euclidean_laplacian_eq_sum hs,euclidean_laplacian_eq_sum hu]
  apply Finset.sum_congr rfl
  intro i _
  have E:partialDeriv i (fun y=>u (c-y))=fun y=> -partialDeriv i u (c-y):=
    funext fun y=>partialDeriv_comp_sub_left c y (hu.differentiable (by simp) (c-y))
  rw [E,partialDeriv_neg,partialDeriv_comp_sub_left c x
    ((partialDeriv_smooth hu i).differentiable (by simp) (c-x)),neg_neg]

private def euclideanGradient (u:Euclidean n→ℝ)(x:Euclidean n):Euclidean n:=
  WithLp.toLp 2 (fun i:Fin n=>partialDeriv i u x)

private theorem euclideanGradient_smooth {u:Euclidean n→ℝ}(hu:ContDiff ℝ ∞ u):
    ContDiff ℝ ∞ (euclideanGradient u):=by
  unfold euclideanGradient
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n=>ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i=>partialDeriv_smooth hu i)

/-- General-dimensional radial derivative of the unscaled sphere
integral, given by the true flux of the Euclidean gradient. -/
theorem euclidean_sphereIntegral_derivative (hn:0<n)
    {u:Euclidean n→ℝ}(hu:ContDiff ℝ ∞ u){r:ℝ}(hr:0<r):
    HasDerivAt (sphereIntegral u) ((∫x in ball (0:Euclidean n) r,Δ u x)/r^(n-1)) r:=by
  have hg:=hasDerivAt_sphereIntegral (hu.of_le (by simp)) r
  have hf:=integral_ball_div_eq_flux hn (euclideanGradient_smooth hu) hr
  have he:coordDiv (euclideanGradient u)=Δ u:=by
    funext z
    rw [coordDiv_eq_sum_partial ((euclideanGradient_smooth hu).differentiable (by simp) z),
      euclidean_laplacian_eq_sum hu]
    rfl
  change (∫x in ball (0:Euclidean n) r,coordDiv (euclideanGradient u) x)=_ at hf
  rw [he] at hf
  unfold sphereFlux at hf
  have E:(∫w:UnitSphere n,∑i:Fin n,euclideanGradient u (r•(w:Euclidean n)) i*(w:Euclidean n) i ∂surfaceMeasure n)=
      ∫w:UnitSphere n,fderiv ℝ u (r•(w:Euclidean n)) w ∂surfaceMeasure n:=by
    apply integral_congr_ae
    filter_upwards with w
    rw [directional_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    change partialDeriv i u (r•(w:Euclidean n))*(w:Euclidean n) i=_
    ring
  rw [E] at hf
  convert hg using 1
  apply (div_eq_iff (pow_ne_zero _ hr.ne')).2
  simpa [mul_comm] using hf

/-- The genuine sphere mean-value identity, including radius zero.
The function may be arbitrary outside the stated harmonic ball. -/
theorem euclidean_sphereIntegral_harmonic (hn:0<n)
    {u:Euclidean n→ℝ}(hu:ContDiff ℝ ∞ u){R:ℝ}
    (hLap:∀x∈ball (0:Euclidean n) R,Δ u x=0){r:ℝ}(hr:r∈Icc 0 R):
    sphereIntegral u r=euclideanSurfaceMass n*u 0:=by
  have h0:sphereIntegral u 0=euclideanSurfaceMass n*u 0:=by
    simp [sphereIntegral,euclideanSurfaceMass,smul_eq_mul,mul_comm]
  by_cases hz:r=0
  · rwa [hz]
  have hp:0<r:=lt_of_le_of_ne hr.1 (Ne.symm hz)
  have hzder(t:ℝ)(ht:t∈Ioo 0 r):deriv (sphereIntegral u) t=0:=by
    have E:(∫x in ball (0:Euclidean n) t,Δ u x)=0:=by
      calc
        _=∫x in ball (0:Euclidean n) t,(0:ℝ):=
          setIntegral_congr_fun measurableSet_ball fun x hx=>hLap x
            (ball_subset_ball (ht.2.le.trans hr.2) hx)
        _=0:=by simp
    rw [(euclidean_sphereIntegral_derivative hn hu ht.1).deriv,E,zero_div]
  obtain ⟨t,ht,H⟩:=exists_deriv_eq_slope (f:=sphereIntegral u) hp
    (continuous_sphereIntegral hu.continuous).continuousOn
    (fun x _=>(hasDerivAt_sphereIntegral (hu.of_le (by simp)) x).differentiableAt.differentiableWithinAt)
  rw [hzder t ht] at H
  have Hd:sphereIntegral u r=sphereIntegral u 0:=by
    have H0:(sphereIntegral u r-sphereIntegral u 0)/(r-0)=0:=H.symm
    rw [sub_zero] at H0
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp H0).resolve_right hp.ne')
  exact Hd.trans h0

/-- A real radial smooth compact kernel, not a merely symmetric
unspecified bump. -/
def euclideanRadialRaw (R:ℝ)(x:Euclidean n):ℝ:=
  Real.smoothTransition (1-‖x‖^2/R^2)

def euclideanRadialMass (n:ℕ)(R:ℝ):ℝ:=∫x:Euclidean n,euclideanRadialRaw R x

def euclideanRadialKernel (R:ℝ)(x:Euclidean n):ℝ:=
  euclideanRadialRaw R x/euclideanRadialMass n R

private theorem euclideanRadialRaw_smooth (R:ℝ):ContDiff ℝ ∞ (euclideanRadialRaw (n:=n) R):=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

private theorem euclideanRadialRaw_zero {R:ℝ}(hR:0<R){x:Euclidean n}(hx:x∉ball 0 R):
    euclideanRadialRaw R x=0:=by
  unfold euclideanRadialRaw
  apply Real.smoothTransition.zero_of_nonpos
  have h:=pow_le_pow_left₀ hR.le
    (le_of_not_gt (fun h:‖x‖<R=>hx (mem_ball_zero_iff.mpr h))) 2
  exact sub_nonpos.mpr ((one_le_div (sq_pos_of_pos hR)).2 h)

private theorem euclideanRadialRaw_compact {R:ℝ}(hR:0<R):
    HasCompactSupport (euclideanRadialRaw (n:=n) R):=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Euclidean n) R)
    (fun x hx=>ball_subset_closedBall (by by_contra hn;exact hx (euclideanRadialRaw_zero hR hn)))

private theorem euclideanRadialMass_pos (n:ℕ){R:ℝ}(hR:0<R):0<euclideanRadialMass n R:=by
  unfold euclideanRadialMass
  apply (integral_pos_iff_support_of_nonneg (fun x=>Real.smoothTransition.nonneg _)
    ((euclideanRadialRaw_smooth R).continuous.integrable_of_hasCompactSupport (euclideanRadialRaw_compact hR))).mpr
  have hsub:ball (0:Euclidean n) R⊆Function.support (euclideanRadialRaw R):=by
    intro x hx
    apply ne_of_gt
    unfold euclideanRadialRaw
    apply Real.smoothTransition.pos_of_pos
    have h:‖x‖^2<R^2:=by
      nlinarith [mul_pos (sub_pos.mpr (mem_ball_zero_iff.mp hx)) (add_pos_of_nonneg_of_pos (norm_nonneg x) hR)]
    exact sub_pos.mpr ((div_lt_one (sq_pos_of_pos hR)).2 h)
  exact (measure_ball_pos volume _ hR).trans_le (measure_mono hsub)

theorem euclideanRadialKernel_smooth (R:ℝ):ContDiff ℝ ∞ (euclideanRadialKernel (n:=n) R):=
  (euclideanRadialRaw_smooth R).div_const _

theorem euclideanRadialKernel_support {R:ℝ}(hR:0<R):
    tsupport (euclideanRadialKernel (n:=n) R)⊆closedBall (0:Euclidean n) R:=by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  apply ball_subset_closedBall
  by_contra H
  exact hx (by simp [euclideanRadialKernel,euclideanRadialRaw_zero hR H])

theorem euclideanRadialKernel_compact {R:ℝ}(hR:0<R):
    HasCompactSupport (euclideanRadialKernel (n:=n) R):=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (euclideanRadialKernel_support hR)

theorem euclideanRadialKernel_integrable {R:ℝ}(hR:0<R):
    Integrable (euclideanRadialKernel (n:=n) R):=
  (euclideanRadialKernel_smooth R).continuous.integrable_of_hasCompactSupport (euclideanRadialKernel_compact hR)

theorem euclideanRadialKernel_integral {R:ℝ}(hR:0<R):
    (∫x:Euclidean n,euclideanRadialKernel R x)=1:=by
  unfold euclideanRadialKernel
  rw [integral_div]
  exact div_self (euclideanRadialMass_pos n hR).ne'

private def euclideanRadialProfile (n:ℕ)(R t:ℝ):ℝ:=
  Real.smoothTransition (1-t^2/R^2)/euclideanRadialMass n R

private theorem euclideanRadialKernel_sphere {R t:ℝ}(ht:0≤t)(w:UnitSphere n):
    euclideanRadialKernel R (t•(w:Euclidean n))=euclideanRadialProfile n R t:=by
  have hw:‖(w:Euclidean n)‖=1:=by simpa only [mem_sphere,dist_zero_right] using w.property
  unfold euclideanRadialKernel euclideanRadialRaw euclideanRadialProfile
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hw,mul_one]

/-- The normalized radial compact kernel has the exact mean property
for a smooth harmonic function on its ball, in every positive dimension. -/
theorem euclideanRadialKernel_harmonic_mean (hn:0<n) {R:ℝ}(hR:0<R)
    {u:Euclidean n→ℝ}(hu:ContDiff ℝ ∞ u)
    (hLap:∀x∈ball (0:Euclidean n) R,Δ u x=0):
    (∫x,u x*euclideanRadialKernel R x)=u 0:=by
  let κ:=euclideanRadialKernel (n:=n) R
  let k:=euclideanRadialProfile n R
  have hkI:Integrable κ:=euclideanRadialKernel_integrable hR
  have huI:Integrable (fun x=>u x*κ x):=
    (hu.continuous.mul (euclideanRadialKernel_smooth R).continuous).integrable_of_hasCompactSupport
      ((euclideanRadialKernel_compact hR).mul_left)
  have hs(t:ℝ)(ht:0<t):sphereIntegral (fun x=>u x*κ x) t=sphereIntegral u t*k t:=by
    unfold sphereIntegral
    simp_rw [show ∀w:UnitSphere n,κ (t•(w:Euclidean n))=k t from
      fun w=>euclideanRadialKernel_sphere ht.le w]
    rw [integral_mul_const]
  have hκ(t:ℝ)(ht:0<t):sphereIntegral κ t=euclideanSurfaceMass n*k t:=by
    unfold sphereIntegral euclideanSurfaceMass
    simp_rw [show ∀w:UnitSphere n,κ (t•(w:Euclidean n))=k t from
      fun w=>euclideanRadialKernel_sphere ht.le w]
    rw [integral_const,smul_eq_mul]
  have hE(t:ℝ)(ht:0<t):sphereSurfaceIntegral (fun x=>u x*κ x) t=u 0*sphereSurfaceIntegral κ t:=by
    unfold sphereSurfaceIntegral
    rw [hs t ht,hκ t ht]
    by_cases H:t≤R
    · rw [euclidean_sphereIntegral_harmonic hn hu hLap ⟨ht.le,H⟩]
      ring
    · have hz:k t=0:=by
        unfold k euclideanRadialProfile
        have H2:R^2≤t^2:=pow_le_pow_left₀ hR.le (le_of_not_ge H) 2
        rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
          ((one_le_div (sq_pos_of_pos hR)).2 H2)),zero_div]
      rw [hz];ring
  change (∫x,u x*κ x)=u 0
  rw [integral_polar hn huI]
  change (∫t in Ioi (0:ℝ),sphereSurfaceIntegral (fun x=>u x*κ x) t)=u 0
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht=>hE t ht),integral_const_mul]
  change u 0*(∫t in Ioi (0:ℝ),t^(n-1)*sphereIntegral κ t)=u 0
  rw [←integral_polar hn hkI,euclideanRadialKernel_integral hR,mul_one]

/-- Translated fixed-radius mean identity in actual ambient coordinates. -/
theorem euclideanRadialKernel_harmonic_mean_at (hn:0<n){R:ℝ}(hR:0<R)
    {u:Euclidean n→ℝ}(hu:ContDiff ℝ ∞ u)(c:Euclidean n)
    (hLap:∀x∈ball c R,Δ u x=0):
    (∫x,u (c-x)*euclideanRadialKernel R x)=u c:=by
  let f:=fun x=>u (c-x)
  have hf:ContDiff ℝ ∞ f:=hu.comp (contDiff_const.sub contDiff_id)
  have hlap:∀x∈ball (0:Euclidean n) R,Δ f x=0:=by
    intro x hx
    change Δ (fun y=>u (c-y)) x=0
    rw [euclidean_laplacian_reflect_translate hu]
    apply hLap
    rw [mem_ball,dist_eq_norm,show c-x-c= -x by abel,norm_neg]
    exact mem_ball_zero_iff.mp hx
  simpa [f] using euclideanRadialKernel_harmonic_mean hn hR hf hlap

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
