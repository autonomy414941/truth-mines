/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDensityMomentDecay
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDensityCurrentNorm
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistUniformDecay
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import Mathlib.Tactic

/-! # Actual first-moment normalized density family

The normalization by the positive first sine moment is equivalent
to the common retained reference normalization on each bounded
translated window. The actual angular edge zeros, first derivatives
and normalized first moment are kept in their native coordinates.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeCornerD0NormalizedDensity (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ):E₂→ℝ:=
  cornerNormalizedPull (nativeCornerDensityMoment S T left north r0 t) t (logCornerR S T left north r0)

theorem nativeCornerD0NormalizedDensity_smooth (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ):
    ContDiff ℝ ∞ (nativeCornerD0NormalizedDensity S T left north r0 t):=by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact cornerNormalizedPull_smoothAt _ _ (logCornerR_smooth S T left north r0).contDiffAt

theorem nativeCornerD0NormalizedDensity_eval (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 t s θ:ℝ):
    nativeCornerD0NormalizedDensity S T left north r0 t (microscopicEuclidean (s,θ))=
      logCornerR S T left north r0 (t+s,θ)/nativeCornerDensityMoment S T left north r0 t:=by
  unfold nativeCornerD0NormalizedDensity cornerNormalizedPull
  rw [cornerShiftEquiv_apply]
  rfl

theorem nativeCornerD0NormalizedDensity_odd_axis (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t s θ:ℝ):
    nativeCornerD0NormalizedDensity S T left north r0 t (microscopicEuclidean (s,-θ))=
      -nativeCornerD0NormalizedDensity S T left north r0 t (microscopicEuclidean (s,θ)):=by
  rw [nativeCornerD0NormalizedDensity_eval,nativeCornerD0NormalizedDensity_eval]
  rw [←neg_div,←logCornerR_reflected_axis S T left north r0 (t+s,θ)]
  simp [cornerThetaReflect]

theorem nativeCornerD0NormalizedDensity_odd_horizon (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t s θ:ℝ):
    nativeCornerD0NormalizedDensity S T left north r0 t (microscopicEuclidean (s,Real.pi-θ))=
      -nativeCornerD0NormalizedDensity S T left north r0 t (microscopicEuclidean (s,θ)):=by
  rw [nativeCornerD0NormalizedDensity_eval,nativeCornerD0NormalizedDensity_eval]
  rw [←neg_div,←logCornerR_reflected_horizon S T left north r0 (t+s,θ)]
  have H:cornerThetaReflect (Real.pi/2) (t+s,θ)=(t+s,Real.pi-θ):=by
    unfold cornerThetaReflect
    congr 1
    ring
  rw [H]

theorem nativeCornerD0NormalizedDensity_edges_zero (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t s:ℝ):
    nativeCornerD0NormalizedDensity S T left north r0 t (microscopicEuclidean (s,0))=0 ∧
      nativeCornerD0NormalizedDensity S T left north r0 t (microscopicEuclidean (s,Real.pi/2))=0:=by
  have H₀:=nativeCornerD0NormalizedDensity_odd_axis S T left north r0 t s 0
  rw [neg_zero] at H₀
  have H₁:=nativeCornerD0NormalizedDensity_odd_horizon S T left north r0 t s (Real.pi/2)
  rw [show Real.pi-Real.pi/2=Real.pi/2 by ring] at H₁
  exact ⟨by linarith,by linarith⟩

/-- On any bounded genuine translated window the actual D0-normalized
density is comparable to the first sine, with actual Euclidean
first derivative bounded uniformly. -/
theorem nativeCornerD0NormalizedDensity_uniform {Λ r0 δ B d Mmax L:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hL:0≤L)(left north:Bool):
    ∃tmin≥2,∃c>0,∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      0<nativeCornerDensityMoment S T left north r0 t∧
      ∀s∈Icc (-L) L,∀θ∈Icc 0 (Real.pi/2),
      let u:=nativeCornerD0NormalizedDensity S T left north r0 t
      let z:=microscopicEuclidean (s,θ)
      c*Real.sin (2*θ)≤u z∧u z≤C*Real.sin (2*θ)∧‖fderiv ℝ u z‖≤C:=by
  obtain ⟨t₀,ht₀,c₀,hc₀,C₀,hC₀,H₀⟩:=nativeCornerMatchedWindow_density_sine_bound
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨t₁,ht₁,c₁,hc₁,C₁,hC₁,_,_,H₁⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨t₂,ht₂,c₂,hc₂,C₂,hC₂,H₂⟩:=nativeCornerDensityMoment_uniform_nearby_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hL left north
  let tₙ:=max t₀ (max t₁ t₂)
  let tmin:=tₙ+L
  let k:=c₂/(C₁+1)
  let K:=C₂/c₁
  have hk:0<k:=by dsimp [k];positivity
  have hK:0<K:=by dsimp [K];positivity
  refine ⟨tmin,by dsimp [tmin,tₙ];linarith [le_max_left t₀ (max t₁ t₂)],
    k*c₀,mul_pos hk hc₀,K*C₀,by positivity,?_⟩
  intro S T t ht hS hrx hb hM
  have ht':tₙ≤t:=by linarith
  have ht1:t₁≤t:=(le_max_left t₁ t₂).trans ((le_max_right _ _).trans ht')
  have ht2:t₂≤t:=(le_max_right t₁ t₂).trans ((le_max_right _ _).trans ht')
  let D:=nativeCornerDensityMoment S T left north r0 t
  have hD:0<D:=(mul_pos hc₁ (Real.exp_pos _)).trans_le (H₁ S T t ht1 hS hrx hb hM).1
  refine ⟨hD,?_⟩
  intro s hs θ hθ q z
  let t':=t+s
  have ht'0:tₙ≤t':=by dsimp [tmin,t'] at *;linarith [hs.1]
  have hta:t₀≤t':=(le_max_left _ _).trans ht'0
  have htb:t₁≤t':=(le_max_left t₁ t₂).trans ((le_max_right _ _).trans ht'0)
  have htc:t₂≤t':=(le_max_right t₁ t₂).trans ((le_max_right _ _).trans ht'0)
  let m:=nativeCornerRetainedReference S T left north r0 t'
  let u:=logCornerMatchedR S T left north r0 m
  let p:OrbitPlane:=(t',θ)
  let D':=nativeCornerDensityMoment S T left north r0 t'
  have hdt:|t'-t|≤L:=by dsimp [t'];rw [show t+s-t=s by ring];exact abs_le.mpr hs
  obtain ⟨hD',_,hlo,hhi⟩:=H₂ S T t' t htc ht2 hdt hS hrx hb hM
  obtain ⟨hDlow,hDhigh,_⟩:=H₁ S T t' htb hS hrx hb hM
  have hlo':c₂*D≤D':=(le_div_iff₀ hD).mp hlo
  have hhi':D'≤C₂*D:=(div_le_iff₀ hD).mp hhi
  let β:=Real.exp m/D
  have hβ:0<β:=div_pos (Real.exp_pos _) hD
  have hβlow:k≤β:=by
    apply (le_div_iff₀ hD).mpr
    dsimp [k]
    rw [show c₂/(C₁+1)*D=(c₂*D)/(C₁+1) by ring]
    apply (div_le_iff₀ (by linarith :0<C₁+1)).mpr
    nlinarith [hlo',hDhigh,Real.exp_nonneg m]
  have hβhigh:β≤K:=by
    apply (div_le_iff₀ hD).mpr
    dsimp [K]
    have hC:c₁*Real.exp m≤C₂*D:=hDlow.trans hhi'
    have H:Real.exp m≤C₂*D/c₁:=(le_div_iff₀ hc₁).mpr (by linarith)
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using H
  obtain ⟨hvlo,hvhi,hgrad⟩:=H₀ S T t' hta hS hrx hb hM 0 (by norm_num) θ hθ
  change c₀*Real.sin (2*θ)≤u (t'+0,θ) at hvlo
  change u (t'+0,θ)≤C₀*Real.sin (2*θ) at hvhi
  change currentNorm (fun i=>orbD i u) (t'+0,θ)≤C₀ at hgrad
  rw [add_zero] at hvlo hvhi hgrad
  have hq:q z=β*u p:=by
    change nativeCornerD0NormalizedDensity S T left north r0 t (microscopicEuclidean (s,θ))=_
    rw [nativeCornerD0NormalizedDensity_eval]
    change logCornerR S T left north r0 p/D=(Real.exp m/D)*(logCornerR S T left north r0 p/Real.exp m)
    field_simp [hD.ne',Real.exp_ne_zero]
  have hsin:0≤Real.sin (2*θ):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hNorm:‖fderiv ℝ q z‖=β*currentNorm (fun i=>orbD i u) p:=by
    let F:=logCornerR S T left north r0
    have hF:ContDiff ℝ ∞ F:=logCornerR_smooth S T left north r0
    change ‖fderiv ℝ (cornerNormalizedPull D t F) z‖=_
    rw [←planarGradient_norm_fderiv,cornerNormalizedPull_planarGradient_norm hD t (hF.differentiable (by simp) _)]
    have hp:cornerShiftEquiv t z=p:=by rw [cornerShiftEquiv_apply];rfl
    rw [hp]
    have H:Real.sqrt (conformalDot 1 F F p)=currentNorm (fun i=>orbD i F) p:=by
      rw [currentNorm_eq,dot_eq_dsum]
      simp only [Fin.sum_univ_two,d0,d1,inv_one,one_mul,show dxConformal=orbD 0 from rfl,
        show dyConformal=orbD 1 from rfl]
      congr 1
      ring
    rw [H]
    have HE:=logCornerMatchedR_currentNorm_shift S T left north r0 m 0 p
    have HE':currentNorm (fun i=>orbD i F) p=Real.exp m*currentNorm (fun i=>orbD i u) p:=by
      have E:logCornerMatchedR S T left north r0 0=F:=by
        funext x;change F x/Real.exp 0=F x;simp
      rw [E] at HE
      simpa [u] using HE
    rw [HE']
    dsimp [β]
    ring
  rw [hq,hNorm]
  exact ⟨by calc
      _≤β*(c₀*Real.sin (2*θ)):=by rw [mul_assoc];exact mul_le_mul_of_nonneg_right hβlow (mul_nonneg hc₀.le hsin)
      _≤_:=mul_le_mul_of_nonneg_left hvlo hβ.le,
    by calc
      _≤β*(C₀*Real.sin (2*θ)):=mul_le_mul_of_nonneg_left hvhi hβ.le
      _≤_:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_right hβhigh (mul_nonneg hC₀ hsin),
    (mul_le_mul_of_nonneg_left hgrad hβ.le).trans (mul_le_mul_of_nonneg_right hβhigh hC₀)⟩

theorem nativeCornerD0NormalizedDensity_first_moment (S:Space)(T:GlobalTwist S)
    (left north:Bool)(r0 t s:ℝ):
    (4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,
      nativeCornerD0NormalizedDensity S T left north r0 t (microscopicEuclidean (s,θ))*Real.sin (2*θ))=
      nativeCornerDensityMoment S T left north r0 (t+s)/nativeCornerDensityMoment S T left north r0 t:=by
  simp_rw [nativeCornerD0NormalizedDensity_eval,div_eq_mul_inv]
  have E:(fun θ=>logCornerR S T left north r0 (t+s,θ)*
      (nativeCornerDensityMoment S T left north r0 t)⁻¹*Real.sin (2*θ))=
      fun θ=>(logCornerR S T left north r0 (t+s,θ)*Real.sin (2*θ))*
        (nativeCornerDensityMoment S T left north r0 t)⁻¹:=by
    funext θ;ring
  rw [E,intervalIntegral.integral_mul_const]
  simp only [nativeCornerDensityMoment,div_eq_mul_inv,mul_assoc]

theorem nativeCornerD0NormalizedDensity_center_moment (S:Space)(T:GlobalTwist S)
    (left north:Bool)(r0 t:ℝ)(hD:0<nativeCornerDensityMoment S T left north r0 t):
    (4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,
      nativeCornerD0NormalizedDensity S T left north r0 t (microscopicEuclidean (0,θ))*Real.sin (2*θ))=1:=by
  rw [nativeCornerD0NormalizedDensity_first_moment,add_zero,div_self hD.ne']

theorem nativeCornerD0NormalizedDensity_center_moment_derivative (S:Space)(T:GlobalTwist S)
    (left north:Bool)(r0 t:ℝ):
    HasDerivAt (fun s=>(4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,
      nativeCornerD0NormalizedDensity S T left north r0 t (microscopicEuclidean (s,θ))*Real.sin (2*θ)))
      (deriv (nativeCornerDensityMoment S T left north r0) t/nativeCornerDensityMoment S T left north r0 t) 0:=by
  have hd:HasDerivAt (nativeCornerDensityMoment S T left north r0)
      (deriv (nativeCornerDensityMoment S T left north r0) t) t:=
    ((nativeCornerDensityMoment_smooth S T left north r0).differentiable (by simp) t).hasDerivAt
  have hp:HasDerivAt (fun s:ℝ=>t+s) 1 0:=(hasDerivAt_id 0).const_add t
  have hd0:HasDerivAt (nativeCornerDensityMoment S T left north r0)
      (deriv (nativeCornerDensityMoment S T left north r0) t) (t+0):=by simpa using hd
  have H:HasDerivAt (fun s:ℝ=>nativeCornerDensityMoment S T left north r0 (t+s)/
      nativeCornerDensityMoment S T left north r0 t)
      (deriv (nativeCornerDensityMoment S T left north r0) t/nativeCornerDensityMoment S T left north r0 t) 0:=by
    simpa [Function.comp] using (hd0.comp 0 hp).div_const (nativeCornerDensityMoment S T left north r0 t)
  simpa only [nativeCornerD0NormalizedDensity_first_moment] using H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
