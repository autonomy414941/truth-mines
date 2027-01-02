/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeDensityUniform
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDensityCurrentNorm
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerReferenceTimeShift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCurrentBounds

/-! # Uniform density and first-jet bounds throughout the true corner window -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The derivative norm changes by the same exact positive matching
factor as the true signed density. -/
theorem logCornerMatchedR_currentNorm_shift (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 m m₀:ℝ)(z:OrbitPlane):
    currentNorm (fun i=>orbD i (logCornerMatchedR S T left north r0 m₀)) z=
      Real.exp (m-m₀)*currentNorm (fun i=>orbD i (logCornerMatchedR S T left north r0 m)) z:=by
  let f:=logCornerMatchedR S T left north r0 m
  let v:=Real.exp (m-m₀)
  have hf:ContDiff ℝ ∞ f:=by
    unfold f logCornerMatchedR
    exact (logCornerR_smooth S T left north r0).div_const _
  have E:logCornerMatchedR S T left north r0 m₀=(fun p=>v*f p):=
    funext (logCornerMatchedR_shift S T left north r0 m m₀)
  have D:(fun i=>orbD i (fun p=>v*f p))=(fun i p=>v*orbD i f p):=by
    funext i p
    exact orbD_scale_local i v (hf.differentiable (by simp) p)
  rw [E,D,currentNorm_scale,abs_of_pos (Real.exp_pos _)]

private theorem cornerMatchedEdge_on_normal_line_uniform {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north upper:Bool):
    ∃tmin≥2,∃a>0,a≤(Real.pi/64)/64∧∃m₀>0,∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀x∈Icc 0 (a/2),
      let m:=nativeCornerRetainedReference S T left north r0 t
      let u:=logCornerMatchedR S T left north r0 m
      let p:OrbitPlane:=(t,cornerNormalOffset upper+cornerNormalSign upper*x)
      m₀*x≤u p∧u p≤C*x∧currentNorm (fun i=>orbD i u) p≤C:=by
  obtain ⟨tmin,htmin,a,ha,haR,m₀,hm₀,C,hC,L,HL⟩:=
    nativeCornerMatchedEdge_density_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax left north upper
  refine ⟨tmin,htmin,a,ha,haR,m₀,hm₀,C,hC,?_⟩
  intro S T t ht hS hrx hb hM x hx m u p
  let w:=microscopicEuclidean (x,t)
  let c:=microscopicEuclidean (0,t)
  have hw:w∈closedBall c (a/2):=by
    have E:w-c=microscopicEuclidean (x,0):=by
      ext i;fin_cases i
      · change x-0=x;ring
      · change t-t=0;ring
    rw [mem_closedBall,dist_eq_norm,E]
    have Hnorm:‖microscopicEuclidean (x,0)‖≤x:=by
      simpa [abs_of_nonneg hx.1] using microscopicEuclidean_norm_le ((x,0):OrbitPlane)
    exact Hnorm.trans hx.2
  have hp:cornerNormalOrbit upper (euclideanPlane w)=p:=by
    rw [show w=microscopicEuclidean (x,t) from rfl,microscopicEuclidean_plane,cornerNormalOrbit_apply]
  have hval:cornerNormalMatchedDensity S T left north upper r0 m w=u p:=by
    unfold cornerNormalMatchedDensity cornerNormalDensity u logCornerMatchedR
    rw [hp]
  have hDer:=cornerNormalMatchedDensity_currentNorm_eq S T left north upper r0 m w
  rw [hp] at hDer
  have H:=HL S T t ht hS hrx hb hM
  have hG:=H.1 w hw
  have hGrad:currentNorm (fun i=>orbD i u) p≤C:=hDer.trans_le hG.2
  refine ⟨?_,?_,hGrad⟩
  · rcases hx.1.eq_or_lt with hx0|hx'
    · subst x
      have E:=cornerNormalDensity_odd S T left north upper r0 0 t
      rw [neg_zero] at E
      have hzero:cornerNormalDensity S T left north upper r0 w=0:=by linarith
      rw [←hval]
      simp [cornerNormalMatchedDensity,hzero]
    · rw [←hval]
      exact (H.2.1 x t hx' hw).1
  · rcases hx.1.eq_or_lt with hx0|hx'
    · subst x
      have E:=cornerNormalDensity_odd S T left north upper r0 0 t
      rw [neg_zero] at E
      have hzero:cornerNormalDensity S T left north upper r0 w=0:=by linarith
      rw [←hval]
      simp [cornerNormalMatchedDensity,hzero]
    · rw [←hval]
      exact (H.2.1 x t hx' hw).2

/-- The ordinary angular distance to either physical edge. -/
def cornerAngularDistance (θ:ℝ):ℝ:=min θ (Real.pi/2-θ)

theorem cornerAngularDistance_nonneg {θ:ℝ}(hθ:θ∈Icc 0 (Real.pi/2)):
    0≤cornerAngularDistance θ:=le_min hθ.1 (sub_nonneg.mpr hθ.2)

/-- The exact sine profile and angular distance are comparable. -/
theorem cornerAngularDistance_sine {θ:ℝ}(hθ:θ∈Icc 0 (Real.pi/2)):
    (4/Real.pi)*cornerAngularDistance θ≤Real.sin (2*θ) ∧
    Real.sin (2*θ)≤2*cornerAngularDistance θ:=by
  let x:=cornerAngularDistance θ
  have hx:0≤x:=cornerAngularDistance_nonneg hθ
  have hxπ:2*x≤Real.pi/2:=by
    have h1:x≤θ:=min_le_left _ _
    have h2:x≤Real.pi/2-θ:=min_le_right _ _
    linarith
  have E:Real.sin (2*θ)=Real.sin (2*x):=by
    by_cases h:θ≤Real.pi/2-θ
    · rw [show x=θ from min_eq_left h]
    · rw [show x=Real.pi/2-θ from min_eq_right (le_of_not_ge h),
        show 2*(Real.pi/2-θ)=Real.pi-2*θ by ring,Real.sin_pi_sub]
  rw [E]
  have h1:=Real.mul_le_sin (show 0≤2*x by positivity) hxπ
  refine ⟨by convert h1 using 1; ring,?_⟩
  exact (le_abs_self _).trans (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity)))

/-- Uniform distance-comparable density and derivative bounds throughout
the actual smaller window, in one common matched reference. -/
theorem nativeCornerMatchedWindow_density_distance_bound {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool):
    ∃tmin≥2,∃m₀>0,∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀s∈Icc (-1/2:ℝ) (1/2),∀θ∈Icc (0:ℝ) (Real.pi/2),
      let m:=nativeCornerRetainedReference S T left north r0 t
      let u:=logCornerMatchedR S T left north r0 m
      let p:OrbitPlane:=(t+s,θ)
      m₀*cornerAngularDistance θ≤u p∧u p≤C*cornerAngularDistance θ∧
      currentNorm (fun i=>orbD i u) p≤C:=by
  obtain ⟨t0,ht0,a0,ha0,ha0R,m0,hm0,C0,hC0,H0⟩:=
    cornerMatchedEdge_on_normal_line_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax left north false
  obtain ⟨t1,ht1,a1,ha1,ha1R,m1,hm1,C1,hC1,H1⟩:=
    cornerMatchedEdge_on_normal_line_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax left north true
  let η:=min (a0/4) (a1/4)
  have hη:0<η:=lt_min (by positivity) (by positivity)
  have hη0:η≤a0/4:=min_le_left _ _
  have hη1:η≤a1/4:=min_le_right _ _
  have hηπ:η<Real.pi/4:=by linarith [Real.pi_pos]
  obtain ⟨tI,htI,R,hR,mI,hmI,CI,hCI,_,_,_,HI⟩:=
    nativeCornerInterior_density_C1_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax hη hηπ
  obtain ⟨K,hK,HK⟩:=nativeCornerRetainedReference_shift_bound (L:=1) (by norm_num)
  let tmin:=max tI (max t0 t1+1)
  let m₀:=min (Real.exp (-K)*min m0 m1) (mI/(Real.pi/2))
  let C:=max (Real.exp K*max C0 C1) (max CI (CI/η))
  have hm₀:0<m₀:=lt_min (mul_pos (Real.exp_pos _) (lt_min hm0 hm1)) (by positivity)
  have hC:0≤C:=by dsimp [C];positivity
  refine ⟨tmin,htI.trans (le_max_left _ _),m₀,hm₀,C,hC,?_⟩
  intro S T t ht hS hrx hb hM s hs θ hθ m u p
  let x:=cornerAngularDistance θ
  have hx:0≤x:=cornerAngularDistance_nonneg hθ
  have hxL:x≤Real.pi/2:=(min_le_left _ _).trans hθ.2
  have ht':max t0 t1+1≤t:=(le_max_right _ _).trans ht
  have ht0':t0≤t+s:=by linarith [le_max_left t0 t1,hs.1]
  have ht1':t1≤t+s:=by linarith [le_max_right t0 t1,hs.1]
  have hrx':r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hry':r0<Real.pi:=by linarith [Real.pi_pos]
  let m':=nativeCornerRetainedReference S T left north r0 (t+s)
  let v:=logCornerMatchedR S T left north r0 m'
  have hshift:=HK S T left north hr hrx' hry' (t+s) t
    (by linarith [ht0.trans ht0',Real.pi_lt_four]) (by linarith [htI.trans ((le_max_left _ _).trans ht),Real.pi_lt_four])
    (by rw [show t+s-t=s by ring];apply abs_le.mpr;constructor <;> linarith [hs.1,hs.2])
  have hdiff:|m'-m|≤K:=hshift.1
  have hν0:Real.exp (-K)≤Real.exp (m'-m):=Real.exp_le_exp.mpr (abs_le.mp hdiff).1
  have hν1:Real.exp (m'-m)≤Real.exp K:=Real.exp_le_exp.mpr (abs_le.mp hdiff).2
  have hval:u p=Real.exp (m'-m)*v p:=logCornerMatchedR_shift S T left north r0 m' m p
  have hder:currentNorm (fun i=>orbD i u) p=
      Real.exp (m'-m)*currentNorm (fun i=>orbD i v) p:=
    logCornerMatchedR_currentNorm_shift S T left north r0 m' m p
  have hEdge {mm CC:ℝ}(hmm:0≤mm)(hCC:0≤CC)(hmmin:min m0 m1≤mm)(hCmax:CC≤max C0 C1)
      (hv1:mm*x≤v p)(hv2:v p≤CC*x)(hg:currentNorm (fun i=>orbD i v) p≤CC):
      m₀*x≤u p∧u p≤C*x∧currentNorm (fun i=>orbD i u) p≤C:=by
    have hm:m₀≤Real.exp (-K)*mm:= (min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left hmmin (Real.exp_nonneg _))
    have hC':Real.exp K*CC≤C:=(mul_le_mul_of_nonneg_left hCmax (Real.exp_nonneg _)).trans (le_max_left _ _)
    rw [hval,hder]
    refine ⟨?_,?_,?_⟩
    · calc
        _≤(Real.exp (-K)*mm)*x:=mul_le_mul_of_nonneg_right hm hx
        _=Real.exp (-K)*(mm*x):=by ring
        _≤Real.exp (m'-m)*v p:=mul_le_mul hν0 hv1 (mul_nonneg hmm hx) (Real.exp_nonneg _)
    · calc
        _≤Real.exp K*(CC*x):=mul_le_mul hν1 hv2 (by linarith only [hv1,mul_nonneg hmm hx]) (Real.exp_nonneg _)
        _=(Real.exp K*CC)*x:=by ring
        _≤_:=mul_le_mul_of_nonneg_right hC' hx
    · exact (mul_le_mul hν1 hg (norm_nonneg _) (Real.exp_nonneg _)).trans hC'
  by_cases hθ0:θ≤η
  · have hpx:x=θ:=min_eq_left (by linarith)
    have H:=H0 S T (t+s) ht0' hS hrx hb hM θ ⟨hθ.1,by linarith⟩
    have E:((t+s,cornerNormalOffset false+cornerNormalSign false*θ):OrbitPlane)=p:=by
      simp [p,cornerNormalOffset,cornerNormalSign]
    rw [E] at H
    change m0*θ≤v p∧v p≤C0*θ∧currentNorm (fun i=>orbD i v) p≤C0 at H
    rw [←hpx] at H
    exact hEdge hm0.le hC0 (min_le_left _ _) (le_max_left _ _) H.1 H.2.1 H.2.2
  · by_cases hθ1:Real.pi/2-θ≤η
    · have hpx:x=Real.pi/2-θ:=min_eq_right (by linarith)
      have H:=H1 S T (t+s) ht1' hS hrx hb hM (Real.pi/2-θ) ⟨sub_nonneg.mpr hθ.2,by linarith⟩
      have E:((t+s,cornerNormalOffset true+cornerNormalSign true*(Real.pi/2-θ)):OrbitPlane)=p:=by
        ext <;> simp [p,cornerNormalOffset,cornerNormalSign]
      rw [E,←hpx] at H
      exact hEdge hm1.le hC1 (min_le_right _ _) (le_max_right _ _) H.1 H.2.1 H.2.2
    · have hxη:η≤x:=le_min (le_of_not_ge hθ0) (le_of_not_ge hθ1)
      let c:=microscopicEuclidean (s,θ)
      have hc:c∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η):=by
        change euclideanPlane c∈Icc (-1/2:ℝ) (1/2)×ˢIcc η (Real.pi/2-η)
        rw [show c=microscopicEuclidean (s,θ) from rfl,microscopicEuclidean_plane]
        exact ⟨hs,⟨le_of_not_ge hθ0,by linarith [le_of_not_ge hθ1]⟩⟩
      have H:=HI S T left north t ((le_max_left _ _).trans ht) hS hrx hb hM c hc (0:E₂)
        (by rw [mem_closedBall,dist_self];positivity)
      have hp:cornerInteriorCenterEquiv t c 0=p:=by rw [cornerInteriorCenterEquiv_apply];ext <;> simp [c,p,microscopicEuclidean]
      have hv:nativeCornerInteriorDensity S T left north r0 t c 0=u p:=by
        unfold nativeCornerInteriorDensity
        rw [Function.comp_apply,hp]
      rw [hv] at H
      have hG:=nativeCornerInteriorDensity_currentNorm_eq S T left north r0 t c (0:E₂)
      rw [hp] at hG
      refine ⟨?_,?_,(hG.trans_le H.2.2).trans ((le_max_left CI (CI/η)).trans (le_max_right _ _))⟩
      · calc
          _≤(mI/(Real.pi/2))*x:=mul_le_mul_of_nonneg_right (min_le_right _ _) hx
          _≤(mI/(Real.pi/2))*(Real.pi/2):=mul_le_mul_of_nonneg_left hxL (by positivity)
          _=mI:=div_mul_cancel₀ _ (by positivity)
          _≤_:=H.1
      · calc
          _≤CI:=H.2.1
          _=(CI/η)*η:=(div_mul_cancel₀ _ hη.ne').symm
          _≤(CI/η)*x:=mul_le_mul_of_nonneg_left hxη (by positivity)
          _≤_:=mul_le_mul_of_nonneg_right ((le_max_right CI (CI/η)).trans (le_max_right _ _)) hx

/-- The same uniform density comparison with the literal sine profile. -/
theorem nativeCornerMatchedWindow_density_sine_bound {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool):
    ∃tmin≥2,∃m₀>0,∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀s∈Icc (-1/2:ℝ) (1/2),∀θ∈Icc (0:ℝ) (Real.pi/2),
      let m:=nativeCornerRetainedReference S T left north r0 t
      let u:=logCornerMatchedR S T left north r0 m
      let p:OrbitPlane:=(t+s,θ)
      m₀*Real.sin (2*θ)≤u p∧u p≤C*Real.sin (2*θ)∧currentNorm (fun i=>orbD i u) p≤C:=by
  obtain ⟨tmin,htmin,c,hc,C,hC,H⟩:=nativeCornerMatchedWindow_density_distance_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  refine ⟨tmin,htmin,c/2,by positivity,max C (C*Real.pi/4),hC.trans (le_max_left _ _),?_⟩
  intro S T t ht hS hrx hb hM s hs θ hθ m u p
  obtain ⟨hlo,hup,hgrad⟩:=H S T t ht hS hrx hb hM s hs θ hθ
  obtain ⟨hSinL,hSinU⟩:=cornerAngularDistance_sine hθ
  have hθsin:0≤Real.sin (2*θ):=(mul_nonneg (by positivity) (cornerAngularDistance_nonneg hθ)).trans hSinL
  refine ⟨?_,?_,hgrad.trans (le_max_left _ _)⟩
  · calc
      _≤(c/2)*(2*cornerAngularDistance θ):=mul_le_mul_of_nonneg_left hSinU (by positivity)
      _=c*cornerAngularDistance θ:=by ring
      _≤_:=hlo
  · calc
      _≤C*cornerAngularDistance θ:=hup
      _≤(C*Real.pi/4)*Real.sin (2*θ):=by
        have J:=mul_le_mul_of_nonneg_left hSinL (show 0≤C*Real.pi/4 by positivity)
        have E:(C*Real.pi/4)*(4/Real.pi*cornerAngularDistance θ)=C*cornerAngularDistance θ:=by
          field_simp [Real.pi_ne_zero]
        rwa [E] at J
      _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) hθsin

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
