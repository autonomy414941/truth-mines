/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0NormalizedDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDensityC1Holder
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
import Mathlib.Tactic

/-! # Actual interior D0 density first-jet Hölder control

Center the physical interior window at the true time and angle of
its chosen point. The actual scalar gauge changes by a uniformly
bounded factor, and translation preserves the Euclidean metric. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function Filter
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Exact change of the actual interior center and reference gauge.
The identity is on the full native coordinate plane, before taking
any derivatives or restricting to an interior disk. -/
private theorem d0Interior_gauge_eq (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 t:ℝ)(c:E₂):
    nativeCornerD0NormalizedDensity S T left north r0 t=
      fun z=>(Real.exp (nativeCornerRetainedReference S T left north r0 (t+c 0)) /
        nativeCornerDensityMoment S T left north r0 t)*
        nativeCornerInteriorDensity S T left north r0 (t+c 0)
          (microscopicEuclidean (0,c 1)) (z-c):=by
  funext z
  unfold nativeCornerD0NormalizedDensity cornerNormalizedPull nativeCornerInteriorDensity
  simp only [Function.comp_apply]
  have E:cornerInteriorCenterEquiv (t+c 0) (microscopicEuclidean (0,c 1)) (z-c)=
      cornerShiftEquiv t z:=by
    rw [cornerInteriorCenterEquiv_apply,cornerShiftEquiv_apply]
    ext <;> simp [microscopicEuclidean,PiLp.sub_apply]
  rw [E]
  change logCornerR S T left north r0 (cornerShiftEquiv t z)/nativeCornerDensityMoment S T left north r0 t=
    (Real.exp (nativeCornerRetainedReference S T left north r0 (t+c 0))/nativeCornerDensityMoment S T left north r0 t)*
      (logCornerR S T left north r0 (cornerShiftEquiv t z)/Real.exp (nativeCornerRetainedReference S T left north r0 (t+c 0)))
  field_simp [Real.exp_ne_zero]

/-- Actual values, full first derivatives and first-derivative Hölder
moduli on the closed interior disks of any fixed bounded time window.
All uniform constants precede the admissible fields and centers. -/
theorem nativeCornerD0Normalized_interior_C1_Holder_uniform {Λ r0 δ B d Mmax L η:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hL:0≤L)
    (hη:0<η)(hη':η<Real.pi/4)(left north:Bool):
    ∃tmin≥2,∃r>0,∃M≥0,∃H:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
        tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
        (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
        nativePolarNormalization S T r0 δ B d≤Mmax→
        ∀c∈cornerPackedRect (-L) L η (Real.pi/2-η),
        let q:=nativeCornerD0NormalizedDensity S T left north r0 t
        (∀z∈closedBall c r,|q z|≤M∧‖fderiv ℝ q z‖≤M)∧
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ q) (closedBall c r):=by
  obtain ⟨t0,ht0,r,hr',m,hm,C,hC,H,_,_,_,H0⟩:=nativeCornerInterior_density_C1_Holder_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hη hη'
  obtain ⟨t1,ht1,c1,hc1,C1,hC1,_,_,H1⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨t2,ht2,c2,hc2,C2,hC2,H2⟩:=nativeCornerDensityMoment_uniform_nearby_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hL left north
  let tbase:=max t0 (max t1 t2)
  let tmin:=tbase+L
  let K:=C2/c1
  have hK:0≤K:=div_nonneg hC2.le hc1.le
  let H':ℝ≥0:=⟨K*(H:ℝ),by positivity⟩
  refine ⟨tmin,by dsimp [tmin,tbase];linarith [le_max_left t0 (max t1 t2)],r,hr',K*C,by positivity,H',?_⟩
  intro S T t ht hΛ' hrx hb hM c hc
  let t':=t+c 0
  let c':=microscopicEuclidean (0,c 1)
  let D:=nativeCornerDensityMoment S T left north r0 t
  let m':=nativeCornerRetainedReference S T left north r0 t'
  let k:=Real.exp m'/D
  let u:=nativeCornerInteriorDensity S T left north r0 t' c'
  let q:=nativeCornerD0NormalizedDensity S T left north r0 t
  have hc0:c 0∈Icc (-L) L:=hc.1
  have hc1':c 1∈Icc η (Real.pi/2-η):=hc.2
  have htbase:tbase≤t:=by dsimp [tmin] at ht;linarith
  have htbase':tbase≤t':=by dsimp [tmin,t'] at *;linarith [hc0.1]
  have hlate0:t0≤t':=(le_max_left _ _).trans htbase'
  have hlate1:t1≤t':=(le_max_left t1 t2).trans ((le_max_right _ _).trans htbase')
  have hlate2:t2≤t:=(le_max_right t1 t2).trans ((le_max_right _ _).trans htbase)
  have hlate2':t2≤t':=(le_max_right t1 t2).trans ((le_max_right _ _).trans htbase')
  have hdiff:|t'-t|≤L:=by dsimp [t'];rw [add_sub_cancel_left];exact abs_le.mpr hc0
  obtain ⟨hD',hD,_,hupper⟩:=H2 S T t' t hlate2' hlate2 hdiff hΛ' hrx hb hM
  have hlo:c1*Real.exp m'≤nativeCornerDensityMoment S T left north r0 t':=(H1 S T t' hlate1 hΛ' hrx hb hM).1
  have hD0:0<D:=hD
  have hk:0<k:=div_pos (Real.exp_pos _) hD0
  have hkK:k≤K:=by
    change Real.exp m'/D≤K
    apply (div_le_iff₀ hD0).mpr
    have hDhi:nativeCornerDensityMoment S T left north r0 t'≤C2*D:=(div_le_iff₀ hD0).mp hupper
    have J:Real.exp m'≤C2*D/c1:=(le_div_iff₀ hc1).2 (by linarith [hlo.trans hDhi])
    convert J using 1
    unfold K
    ring
  have hc':c'∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η):=by
    change (microscopicEuclidean (0,c 1)) 0∈Icc (-1/2:ℝ) (1/2)∧
      (microscopicEuclidean (0,c 1)) 1∈Icc η (Real.pi/2-η)
    exact ⟨by norm_num [microscopicEuclidean],by simpa [microscopicEuclidean] using hc1'⟩
  obtain ⟨hval,hhold⟩:=H0 S T left north t' hlate0 hΛ' hrx hb hM c' hc'
  have hEq:q=fun z=>k*u (z-c):=d0Interior_gauge_eq S T left north r0 t c
  have hUs:ContDiff ℝ ∞ u:=by
    unfold u nativeCornerInteriorDensity
    apply (logCornerMatchedR_smooth S T left north r0 _).comp
    have E:(cornerInteriorCenterEquiv t' c':E₂→OrbitPlane)=fun z=>euclideanPlane (horizonAffine t' 0 false c'+z):=
      funext (cornerInteriorCenterEquiv_plane t' c')
    rw [E]
    fun_prop
  have hf(z:E₂):fderiv ℝ q z=k•fderiv ℝ u (z-c):=by
    rw [hEq]
    have H:HasFDerivAt (fun x=>u (x-c)) (fderiv ℝ u (z-c)) z:=
      (hasFDerivAt_comp_sub c).2 ((hUs.differentiable (by simp) (z-c)).hasFDerivAt)
    exact (H.const_mul k).fderiv
  have hball(z:E₂)(hz:z∈closedBall c r):z-c∈closedBall 0 r:=by
    rw [mem_closedBall,dist_zero_right,←dist_eq_norm]
    exact mem_closedBall.mp hz
  have hdist(z y:E₂):dist (z-c) (y-c)=dist z y:=by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    abel
  refine ⟨?_,?_⟩
  · intro z hz
    have J:=hval (z-c) (hball z hz)
    have J0:|u (z-c)|≤C:=(abs_of_pos (hm.trans_le J.1)).trans_le J.2.1
    constructor
    · change |q z|≤K*C
      rw [hEq]
      change |k*u (z-c)|≤K*C
      rw [abs_mul,abs_of_pos hk]
      exact mul_le_mul hkK J0 (abs_nonneg _) hK
    · rw [hf,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
      exact mul_le_mul hkK J.2.2 (norm_nonneg _) hK
  · apply holderOnWith_of_real_bound
    intro z hz y hy
    have J:=hhold.dist_le (hball z hz) (hball y hy)
    change dist (fderiv ℝ u (z-c)) (fderiv ℝ u (y-c))≤(H:ℝ)*(dist (z-c) (y-c))^(1/3:ℝ) at J
    rw [hdist,dist_eq_norm] at J
    change dist (fderiv ℝ q z) (fderiv ℝ q y)≤(K*(H:ℝ))*(dist z y)^(1/3:ℝ)
    rw [dist_eq_norm,hf,hf,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    exact (mul_le_mul hkK J (norm_nonneg _) hK).trans_eq (by ring)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
