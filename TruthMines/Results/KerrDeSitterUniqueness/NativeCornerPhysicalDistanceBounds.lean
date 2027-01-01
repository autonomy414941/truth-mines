/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDistancePotential
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerOverlapComparison
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedCoercivity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerOverlapComparison
import Mathlib.Tactic

/-! # Physical flat-coordinate distance estimates in the actual corner map -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function Filter
open scoped ContDiff ENNReal NNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Literal flat physical distance to the four boundary rods of the
orbit rectangle. This is not an optical length or the area metric. -/
def nativePhysicalRodMargin (S:Space)(z:OrbitPlane):ℝ:=
  min (min (S.μ*z.1) (S.μ*(Real.pi-z.1))) (min z.2 (Real.pi-z.2))

theorem nativePhysicalRodMargin_nonneg (S:Space){z:OrbitPlane}(hz:z∈Exterior):
    0≤nativePhysicalRodMargin S z:=by
  unfold nativePhysicalRodMargin
  exact le_min (le_min (mul_nonneg S.μ_pos.le hz.1.1.le)
    (mul_nonneg S.μ_pos.le (sub_nonneg.mpr hz.1.2.le)))
    (le_min hz.2.1.le (sub_nonneg.mpr hz.2.2.le))

/-- The true corner conformal radius times the angular distance
dominates the physical distance to the nearer rod. -/
theorem nativePhysicalRodMargin_le_cornerRadius (S:Space)(left north:Bool)
    {r0 t θ:ℝ}(hr:0<r0)(hθ:θ∈Ioo 0 (Real.pi/2)):
    nativePhysicalRodMargin S (logCornerMap S.μ left north r0 (t,θ))≤
      logCornerRadius r0 (t,θ)*cornerAngularDistance θ:=by
  let z:=logCornerMap S.μ left north r0 (t,θ)
  let D:=nativePhysicalRodMargin S z
  let r:=logCornerRadius r0 (t,θ)
  have hrp:0<r:=logCornerRadius_pos hr _
  have hx:D≤r*Real.cos θ:=by
    have H1:D≤S.μ*z.1:=(min_le_left _ _).trans (min_le_left _ _)
    have H2:D≤S.μ*(Real.pi-z.1):=(min_le_left _ _).trans (min_le_right _ _)
    cases left
    · have E:S.μ*(Real.pi-z.1)=r*Real.cos θ:=by
        dsimp [z,logCornerMap,logCornerSide,logCornerSign,logCornerX,r]
        field_simp [S.μ_pos.ne']
        ring
      exact H2.trans_eq E
    · have E:S.μ*z.1=r*Real.cos θ:=by
        dsimp [z,logCornerMap,logCornerSide,logCornerSign,logCornerX,r]
        field_simp [S.μ_pos.ne']
        ring
      exact H1.trans_eq E
  have hy:D≤r*Real.sin θ:=by
    have H1:D≤z.2:=(min_le_right _ _).trans (min_le_left _ _)
    have H2:D≤Real.pi-z.2:=(min_le_right _ _).trans (min_le_right _ _)
    cases north
    · have E:Real.pi-z.2=r*Real.sin θ:=by dsimp [z,logCornerMap,logCornerSide,logCornerSign,logCornerY,r];ring
      exact H2.trans_eq E
    · have E:z.2=r*Real.sin θ:=by dsimp [z,logCornerMap,logCornerSide,logCornerSign,logCornerY,r];ring
      exact H1.trans_eq E
  change D≤r*min θ (Real.pi/2-θ)
  rw [mul_min_of_nonneg _ _ hrp.le]
  refine le_min (hy.trans (mul_le_mul_of_nonneg_left (Real.sin_le hθ.1.le) hrp.le)) ?_
  rw [←Real.sin_pi_div_two_sub θ] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (Real.sin_le (sub_nonneg.mpr hθ.2.le)) hrp.le)

/-- Exact literal density logarithm derivative scaling in the actual
corner chart. -/
theorem logCorner_currentNorm_logDensity_physical (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0){z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    let q:=logCornerMap S.μ left north r0 z
    let A:=actualTargetBackground S T
    currentNorm (fun i=>orbD i (fun w=>Real.log (logCornerR S T left north r0 w))) z=
      logCornerRadius r0 z*Real.sqrt (∑i:Fin 2,(d S.μ i (fun w=>Real.log (A.ρ w)) q)^2):=by
  let q:=logCornerMap S.μ left north r0 z
  let A:=actualTargetBackground S T
  let f:=fun w=>Real.log (logCornerR S T left north r0 w)
  let F:=fun w=>Real.log (A.ρ w)
  have ha:DifferentiableAt ℝ (nativeAxisLogLapse S) q:=
    ((U_smooth S).contDiffAt.log (U_pos S hz).ne').differentiableAt (by simp)
  have hp:DifferentiableAt ℝ A.p q:=
    ((nativeRegularFields S T).logAxial_smoothOn.contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo:IsOpen Exterior).mem_nhds hz)).differentiableAt (by simp)
  have hD(i:Fin 2):d S.μ i F q=d S.μ i (nativeAxisLogLapse S) q+d S.μ i A.p q:=by
    rw [d_local_eq S.μ i (native_axis_f_germ S T hz),d_sumTwo S.μ i ha hp]
  have hG:=logCorner_logDensity_gradient_sq S T left north hz
  have hF:conformalDot 1 f f z=(logCornerRadius r0 z)^2*(∑i:Fin 2,(d S.μ i F q)^2):=by
    simp_rw [hD]
    exact hG
  have E:(∑i:Fin 2,(orbD i f z)^2)=conformalDot 1 f f z:=by
    change _=(1:ℝ)⁻¹^2*(orbD 0 f z*orbD 0 f z)+orbD 1 f z*orbD 1 f z
    simp only [Fin.sum_univ_two]
    ring
  change currentNorm (fun i=>orbD i f) z=_
  rw [currentNorm_eq,E,hF,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (logCornerRadius_pos hr _).le]

/-- The original physical-coordinate estimate (5.6) on every late
corner chart. This is a corner estimate, not yet a uniform global
statement over all ordinary axis and horizon neighborhoods. -/
theorem nativeCorner_physical_distance_estimate {Λ r0 δ B d₀ Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d₀)(hMmax:0≤Mmax)(left north:Bool):
    ∃tmin≥2,∃K≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d₀≤Mmax →
      ∀θ∈Ioo 0 (Real.pi/2),
      let q:=logCornerMap S.μ left north r0 (t,θ)
      let A:=actualTargetBackground S T
      nativePhysicalRodMargin S q*
        (Real.sqrt (2*targetPotential A q)+
         Real.sqrt (∑i:Fin 2,(d S.μ i A.p q)^2)+
         Real.sqrt (targetTwistEnergy S.μ A q)+
         Real.sqrt (∑i:Fin 2,(d S.μ i (fun w=>Real.log (A.ρ w)) q)^2))≤K:=by
  obtain ⟨t0,ht0,Q,hQ,HQ⟩:=nativeCorner_halfPlane_distance_potential_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨t1,ht1,E,hE,HE⟩:=nativeCorner_halfPlane_distance_energy_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨t2,ht2,F,hF,HF⟩:=nativeCornerMatchedWindow_logDensity_distance_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  refine ⟨max t0 (max t1 t2),ht0.trans (le_max_left _ _),Real.sqrt Q+2*E+F,by positivity,?_⟩
  intro S T t ht hS hrx hb hM θ hθ
  let z:OrbitPlane:=(t,θ)
  let x:=microscopicEuclidean z
  let q:=logCornerMap S.μ left north r0 z
  let A:=actualTargetBackground S T
  let r:=logCornerRadius r0 z
  let D:=cornerAngularDistance θ
  let s:=nativePhysicalRodMargin S q
  let P:=∑i:Fin 2,(d S.μ i A.p q)^2
  let T0:=targetTwistEnergy S.μ A q
  let V:=2*targetPotential A q
  let f:=∑i:Fin 2,(d S.μ i (fun w=>Real.log (A.ρ w)) q)^2
  have ht0':t0≤t:=(le_max_left _ _).trans ht
  have ht1':t1≤t:=(le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht2':t2≤t:=(le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hz:q∈Exterior:=logCornerMap_interior S.μ_pos hr
    (by linarith [mul_pos S.μ_pos Real.pi_pos]) (by linarith [Real.pi_pos])
    left north (by linarith [ht0.trans ht0']) hθ
  have hx:x∈logCornerDifferenceDomain S left north r0:=by
    change logCornerMap S.μ left north r0 (euclideanPlane x)∈Exterior
    rw [microscopicEuclidean_plane];exact hz
  have hrp:0<r:=logCornerRadius_pos hr _
  have hDp:0<D:=lt_min hθ.1 (sub_pos.mpr hθ.2)
  have hs:0≤s:=nativePhysicalRodMargin_nonneg S hz
  have hsD:s≤r*D:=nativePhysicalRodMargin_le_cornerRadius S left north hr hθ
  have hP:0≤P:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hT:0≤T0:=by unfold T0;rw [targetTwistEnergy_eq_sum_B];exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hV:0≤V:=by unfold V targetPotential A;change 0≤2*(S.Λ*Real.exp _);rw [hS];positivity
  have hf:0≤f:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hQeq:logCornerQ S left north r0 z=r^2*V:=logCornerQ_eq S T left north r0 hr
  have Hsys:=nativeLogCorner_halfPlane_system S T left north hr hx
  have hEeq:hyperbolicEnergy (logCornerP S T left north r0∘euclideanPlane)
      (logCornerActualY S T left north r0∘euclideanPlane) x=r^2*(P+T0):=by
    unfold hyperbolicEnergy
    rw [Hsys.2.2.1,Hsys.2.2.2.1,microscopicEuclidean_plane,logCornerP_energy S T left north r0 hz]
    change r^2*P+r^2*T0=_
    ring
  have hQb:=HQ S T t ht0' hS hrx hb hM θ hθ
  change D^2*logCornerQ S left north r0 z≤Q at hQb
  rw [hQeq,←mul_assoc,←mul_pow] at hQb
  have hVB:s*Real.sqrt V≤Real.sqrt Q:=by
    apply (Real.le_sqrt (by positivity) hQ).2
    rw [mul_pow,Real.sq_sqrt hV]
    have H:=pow_le_pow_left₀ hs hsD 2
    exact (mul_le_mul_of_nonneg_right H hV).trans (by simpa [mul_comm r D] using hQb)
  have hEB:=HE S T t ht1' hS hrx hb hM θ hθ
  change D*Real.sqrt (hyperbolicEnergy (logCornerP S T left north r0∘euclideanPlane)
    (logCornerActualY S T left north r0∘euclideanPlane) x)≤E at hEB
  rw [hEeq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hrp.le] at hEB
  have hPB:s*Real.sqrt P≤E:=by
    calc
      _≤s*Real.sqrt (P+T0):=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hs
      _≤(r*D)*Real.sqrt (P+T0):=mul_le_mul_of_nonneg_right hsD (Real.sqrt_nonneg _)
      _≤E:=by linarith only [hEB]
  have hTB:s*Real.sqrt T0≤E:=by
    calc
      _≤s*Real.sqrt (P+T0):=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hs
      _≤(r*D)*Real.sqrt (P+T0):=mul_le_mul_of_nonneg_right hsD (Real.sqrt_nonneg _)
      _≤E:=by linarith only [hEB]
  have hFB:=HF S T t ht2' hS hrx hb hM 0 (by norm_num) θ hθ
  dsimp only at hFB
  rw [add_zero] at hFB
  change D*currentNorm (fun i=>orbD i (fun w=>Real.log (logCornerR S T left north r0 w))) z≤F at hFB
  rw [logCorner_currentNorm_logDensity_physical S T left north hr hz] at hFB
  have hfB:s*Real.sqrt f≤F:=by
    have hh:=mul_le_mul_of_nonneg_right hsD (Real.sqrt_nonneg f)
    change D*(r*Real.sqrt f)≤F at hFB
    linarith only [hh,hFB]
  change s*(Real.sqrt V+Real.sqrt P+Real.sqrt T0+Real.sqrt f)≤_
  linarith [hVB,hPB,hTB,hfB]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
