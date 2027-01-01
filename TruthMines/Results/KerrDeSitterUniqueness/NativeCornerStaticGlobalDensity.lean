/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticUniformDensityC1
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import Mathlib.Tactic

/-! # The actual density coefficient on a fixed signed strip

The original integral defining the coefficient commutes with genuine
time translation. Consequently the uniform recentered C¹,α estimates
are estimates of a single actual signed field, not of unrelated local
extensions. The normal derivative is zero on the original edge.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Interval Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem edgeDensityLast_affine (v:E₂→ℝ)(t:ℝ)(upper:Bool):
    staticEdgeDensityLast v t upper=v∘polarAffine t (cornerNormalOffset upper) upper:=by
  funext z
  have H:=polarAffine_coords t (cornerNormalOffset upper) upper z
  have E:polarAffine t (cornerNormalOffset upper) upper z=
      microscopicEuclidean (t+z 0,if upper then Real.pi/2-z 1 else z 1):=by
    ext i
    fin_cases i
    · exact H.1
    · change (polarAffine t (cornerNormalOffset upper) upper z) 1=(if upper then Real.pi/2-z 1 else z 1)
      rw [H.2]
      cases upper <;> simp [cornerNormalOffset,sub_eq_add_neg]
  simp only [staticEdgeDensityLast,Function.comp_apply,E]

/-- The exact signed coefficient commutes with translation of its
time center, including at the radial origin. This is the literal
integral definition, not division at the vanishing density. -/
theorem staticEdgeCoefficient_time_shift (v:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (t s d:ℝ)(upper:Bool)(hd:|d|≤Real.pi/4):
    staticEdgeCoefficient v t upper (d,s)=staticEdgeCoefficient v 0 upper (d,t+s):=by
  unfold staticEdgeCoefficient edgeDensityQuotient
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hθ
  have hp:|θ*d|≤Real.pi/4:=by
    rw [abs_mul,abs_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (abs_nonneg d) hθ.2).trans hd
  let b:=cornerNormalOffset upper
  let x:=microscopicEuclidean (s,θ*d)
  let y:=microscopicEuclidean (t+s,θ*d)
  have he:polarAffine t b upper x=polarAffine 0 b upper y:=by
    ext i
    fin_cases i
    · change (polarAffine t b upper x) 0=(polarAffine 0 b upper y) 0
      rw [(polarAffine_coords t b upper x).1,(polarAffine_coords 0 b upper y).1]
      change t+s=0+(t+s)
      ring
    · change (polarAffine t b upper x) 1=(polarAffine 0 b upper y) 1
      rw [(polarAffine_coords t b upper x).2,(polarAffine_coords 0 b upper y).2]
      rfl
  have hV:polarAffine t b upper x∈nativeCornerStrip (-(Real.pi/2)) Real.pi:=by
    change -(Real.pi/2)<(polarAffine t b upper x) 1∧(polarAffine t b upper x) 1<Real.pi
    rw [(polarAffine_coords t b upper x).2]
    change -(Real.pi/2)<b+(if upper then -(θ*d) else θ*d)∧b+(if upper then -(θ*d) else θ*d)<Real.pi
    have H:=abs_le.mp hp
    cases upper <;> dsimp [b,cornerNormalOffset] <;> constructor <;> linarith [H.1,H.2,Real.pi_pos]
  have hvx:DifferentiableAt ℝ v (polarAffine t b upper x):=
    (hv.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hV)).differentiableAt one_ne_zero
  have hvy:DifferentiableAt ℝ v (polarAffine 0 b upper y):=he▸hvx
  change partialDeriv 1 (staticEdgeDensityLast v t upper) x=partialDeriv 1 (staticEdgeDensityLast v 0 upper) y
  rw [edgeDensityLast_affine,edgeDensityLast_affine]
  rw [polarAffine_partial t b upper hvx 1,polarAffine_partial 0 b upper hvy 1,he]

/-- Fixed global time-normal field of the actual coefficient. -/
def staticEdgeGlobalCoefficient (v:E₂→ℝ)(upper:Bool)(z:E₂):ℝ:=
  staticEdgeCoefficient v 0 upper (z 1,z 0)

private def densityRecenterLinear:E₂→L[ℝ]E₂:=
  ({toFun:=fun z=>microscopicEuclidean (z 1,z 0)
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro a z;ext i;fin_cases i <;> rfl}:E₂→ₗ[ℝ]E₂).toContinuousLinearMap

private def densityRecenter (t:ℝ)(z:E₂):E₂:=densityRecenterLinear z+microscopicEuclidean (0,-t)

private theorem densityRecenter_coords (t:ℝ)(z:E₂):
    (densityRecenter t z) 0=z 1∧(densityRecenter t z) 1=z 0-t:=by
  constructor
  · change z 1+0=z 1;ring
  · change z 0+(-t)=z 0-t;ring

private theorem densityRecenterLinear_norm (z:E₂):‖densityRecenterLinear z‖=‖z‖:=by
  have h:‖densityRecenterLinear z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    simp [densityRecenterLinear,microscopicEuclidean,Real.norm_eq_abs,sq_abs]
    ring
  nlinarith [norm_nonneg (densityRecenterLinear z),norm_nonneg z]

private theorem densityRecenter_dist (t:ℝ)(x y:E₂):
    dist (densityRecenter t x) (densityRecenter t y)=dist x y:=by
  rw [dist_eq_norm,dist_eq_norm]
  change ‖(densityRecenterLinear x+microscopicEuclidean (0,-t))-
    (densityRecenterLinear y+microscopicEuclidean (0,-t))‖=_
  rw [show (densityRecenterLinear x+microscopicEuclidean (0,-t))-
    (densityRecenterLinear y+microscopicEuclidean (0,-t))=densityRecenterLinear x-densityRecenterLinear y by abel,
    ←map_sub,densityRecenterLinear_norm]

private theorem densityRecenter_zero (t:ℝ):densityRecenter t (microscopicEuclidean (t,0))=0:=by
  ext i
  fin_cases i
  · exact (densityRecenter_coords t _).1
  · change (densityRecenter t (microscopicEuclidean (t,0))) 1=0
    rw [(densityRecenter_coords t _).2]
    change t-t=0
    ring

private theorem densityRecenter_contDiff (t:ℝ):ContDiff ℝ ∞ (densityRecenter t):=
  densityRecenterLinear.contDiff.add contDiff_const

private theorem densityRecenter_deriv (t:ℝ)(z:E₂):
    HasFDerivAt (densityRecenter t) densityRecenterLinear z:=by
  have H:=densityRecenterLinear.hasFDerivAt.add (hasFDerivAt_const (microscopicEuclidean (0,-t)) z)
  have E:(⇑densityRecenterLinear+(fun _:E₂=>microscopicEuclidean (0,-t)))=densityRecenter t:=by funext x;rfl
  rw [E,add_zero] at H
  exact H

private theorem densityRecenter_eq (v:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (t:ℝ)(upper:Bool){z:E₂}(hz:|z 1|≤Real.pi/4):
    staticEdgeGlobalCoefficient v upper z=
      signedRadialDensity (staticEdgeCoefficient v t upper) (densityRecenter t z):=by
  unfold staticEdgeGlobalCoefficient signedRadialDensity
  rw [(densityRecenter_coords t z).1,(densityRecenter_coords t z).2,
    staticEdgeCoefficient_time_shift v hv t (z 0-t) (z 1) upper hz]
  rw [show t+(z 0-t)=z 0 by ring]

/-- Uniform recentered estimates are estimates of a single global
actual coefficient on a true fixed-width signed strip. -/
theorem staticEdgeGlobalCoefficient_C1_of_uniform_local
    (v:E₂→ℝ)(hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    {r c C:ℝ}(hr:0<r)(hrπ:r≤Real.pi/8){K:ℝ≥0}(upper:Bool)
    (hLocal:∀t:ℝ,
      let f:=signedRadialDensity (staticEdgeCoefficient v t upper)
      ContDiffOn ℝ 1 f (ball (0:E₂) (r/8))∧
      (∀z∈closedBall (0:E₂) (r/16),4*c/Real.pi≤f z∧f z≤2*C∧‖fderiv ℝ f z‖≤K)∧
      HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ f) (closedBall (0:E₂) (r/16))∧
      (∀s:ℝ,|s|≤r/16→partialDeriv 0 f (microscopicEuclidean (0,s))=0)):
    let g:=staticEdgeGlobalCoefficient v upper
    ContDiffOn ℝ 1 g (nativeCornerStrip (-r/32) (r/32))∧
    (∀z:E₂,|z 1|≤r/32→4*c/Real.pi≤g z∧g z≤2*C∧‖fderiv ℝ g z‖≤K)∧
    (∀t:ℝ,partialDeriv 1 g (microscopicEuclidean (t,0))=0)∧
    (∀t:ℝ,HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ g) (closedBall (microscopicEuclidean (t,0)) (r/32))):=by
  let g:=staticEdgeGlobalCoefficient v upper
  let f:=fun t=>signedRadialDensity (staticEdgeCoefficient v t upper)
  let o:=fun t=>microscopicEuclidean (t,0)
  let L:=densityRecenterLinear
  have hL:‖L‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z;rw [one_mul,densityRecenterLinear_norm]
  have hMap(t:ℝ)(z:E₂):‖densityRecenter t z‖=dist z (o t):=by
    rw [←dist_zero_right,←densityRecenter_zero t,densityRecenter_dist]
  have hEq(t:ℝ):EqOn g (f t∘densityRecenter t) (ball (o t) (r/8)):=by
    intro z hz
    have hN:‖densityRecenter t z‖<r/8:=by rw [hMap];exact hz
    have hθ:|z 1|≤Real.pi/4:=by
      have J:=microscopic_coordinate_abs_le (densityRecenter t z) 0
      rw [(densityRecenter_coords t z).1] at J
      exact J.trans (by linarith)
    exact densityRecenter_eq v hv t upper hθ
  have hCAt(t:ℝ)(z:E₂)(hz:z∈ball (o t) (r/8)):ContDiffAt ℝ 1 g z:=by
    have H:densityRecenter t z∈ball (0:E₂) (r/8):=by
      change dist (densityRecenter t z) 0<r/8
      rw [dist_zero_right,hMap];exact hz
    have E:g=ᶠ[𝓝 z]f t∘densityRecenter t:=(hEq t).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    exact (((hLocal t).1.contDiffAt (isOpen_ball.mem_nhds H)).comp z
      ((densityRecenter_contDiff t).contDiffAt.of_le (by simp))).congr_of_eventuallyEq E
  have hD(t:ℝ)(z:E₂)(hz:z∈ball (o t) (r/8)):
      fderiv ℝ g z=(fderiv ℝ (f t) (densityRecenter t z)).comp L:=by
    have H:densityRecenter t z∈ball (0:E₂) (r/8):=by
      change dist (densityRecenter t z) 0<r/8
      rw [dist_zero_right,hMap];exact hz
    have E:g=ᶠ[𝓝 z]f t∘densityRecenter t:=(hEq t).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    rw [E.fderiv_eq]
    exact (((hLocal t).1.contDiffAt (isOpen_ball.mem_nhds H)).differentiableAt one_ne_zero).hasFDerivAt.comp z
      (densityRecenter_deriv t z) |>.fderiv
  have hDist(z:E₂):dist z (o (z 0))=|z 1|:=by
    rw [←hMap]
    have E:densityRecenter (z 0) z=microscopicEuclidean (z 1,0):=by
      ext i
      fin_cases i
      · exact (densityRecenter_coords (z 0) z).1
      · change (densityRecenter (z 0) z) 1=0
        rw [(densityRecenter_coords (z 0) z).2,sub_self]
    rw [E]
    have H:‖microscopicEuclidean (z 1,0)‖^2=|z 1|^2:=by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [microscopicEuclidean,Real.norm_eq_abs]
    nlinarith [norm_nonneg (microscopicEuclidean (z 1,0)),abs_nonneg (z 1)]
  have hSmall(t:ℝ)(z:E₂)(hz:z∈closedBall (o t) (r/32)):
      z∈ball (o t) (r/8)∧densityRecenter t z∈closedBall (0:E₂) (r/16):=by
    have H:dist z (o t)≤r/32:=hz
    refine ⟨by change dist z (o t)<r/8;linarith,?_⟩
    change dist (densityRecenter t z) 0≤r/16
    rw [dist_zero_right,hMap];linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    change (-r)/32<z 1∧z 1<r/32 at hz
    have H:|z 1|<r/32:=abs_lt.mpr ⟨by linarith [hz.1],hz.2⟩
    exact (hCAt (z 0) z (by change dist z (o (z 0))<r/8;rw [hDist];linarith)).contDiffWithinAt
  · intro z hz
    have J:z∈closedBall (o (z 0)) (r/32):=by change dist z (o (z 0))≤r/32;rw [hDist];exact hz
    obtain ⟨hV,hP⟩:=hSmall (z 0) z J
    have H:=(hLocal (z 0)).2.1 _ hP
    change 4*c/Real.pi≤g z∧g z≤2*C∧‖fderiv ℝ g z‖≤K
    rw [hEq (z 0) hV,hD (z 0) z hV]
    exact ⟨H.1,H.2.1,(ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hL).trans H.2.2)⟩
  · intro t
    have ht:o t∈ball (o t) (r/8):=mem_ball_self (by positivity)
    have h0:densityRecenter t (o t)=microscopicEuclidean (0,0):=by
      rw [densityRecenter_zero];ext i;fin_cases i <;> rfl
    change fderiv ℝ g (o t) (stdBasis 1)=0
    rw [hD t _ ht,ContinuousLinearMap.comp_apply,h0]
    have E:L (stdBasis 1)=stdBasis 0:=by ext i;fin_cases i <;> simp [L,densityRecenterLinear,stdBasis,microscopicEuclidean]
    rw [E]
    exact (hLocal t).2.2.2 0 (by rw [abs_zero];positivity)
  · intro t
    apply holder_from_dist
    intro x hx y hy
    obtain ⟨hVx,hPx⟩:=hSmall t x hx
    obtain ⟨hVy,hPy⟩:=hSmall t y hy
    have H:=(hLocal t).2.2.1.dist_le hPx hPy
    rw [densityRecenter_dist,dist_eq_norm] at H
    rw [dist_eq_norm,hD t x hVx,hD t y hVy,
      show ((fderiv ℝ (f t) (densityRecenter t x)).comp L)-
        ((fderiv ℝ (f t) (densityRecenter t y)).comp L)=
        (fderiv ℝ (f t) (densityRecenter t x)-fderiv ℝ (f t) (densityRecenter t y)).comp L by ext w;rfl]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hL).trans H)

/-- The true global signed density of the positive-window limit
with uniform local estimates at every time and both actual edges. -/
theorem nativeCornerD0Normalized_positive_limit_global_density_C1_holder
    {Λ r0 δ B d Mmax dstar Dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(hDstar:0<Dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (v p σ:E₂→ℝ)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)))
        (fderiv ℝ v) atTop K)
    (hv1:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hE:∀a b:ℝ,∀upper:Bool,a<b→
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧IntegrableOn (fun z=>‖planarGradient h z‖^2) K)
    (hQmom:∀k:ℝ,0<k→∀a b:ℝ,IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k)
      (cornerPackedRect a b 0 (Real.pi/2)))
    (hQUniform:∀k:ℝ,0<k→∃N≥0,∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k) K∧
      (∫z in K,|cornerStaticPotential Λ Dstar σ z|^k)≤N):
    ∃r>0,r≤Real.pi/8∧∃K:ℝ≥0,∀upper:Bool,
      let g:=staticEdgeGlobalCoefficient v upper
      ContDiffOn ℝ 1 g (nativeCornerStrip (-r/32) (r/32))∧
      (∀z:E₂,|z 1|≤r/32→4*c/Real.pi≤g z∧g z≤2*C∧‖fderiv ℝ g z‖≤K)∧
      (∀t:ℝ,partialDeriv 1 g (microscopicEuclidean (t,0))=0)∧
      (∀t:ℝ,HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ g) (closedBall (microscopicEuclidean (t,0)) (r/32))):=by
  obtain ⟨r,hr',hrπ,K,H⟩:=nativeCornerD0Normalized_positive_limit_uniform_density_C1_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlim hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE hQmom hQUniform
  refine ⟨r,hr',hrπ,K,?_⟩
  intro upper
  exact staticEdgeGlobalCoefficient_C1_of_uniform_local v hv1 hr' hrπ upper
    (fun t0=>(H t0 upper).2.2.2)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
