/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedWindowAllOrders
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDensityMomentDecay
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteWindowCover
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! # The actual curvature-potential moments at a vanishing density scale

The matched exponential moment and the first sine density scale
give a factor of the actual first density moment to the given
power. Boundedly separated windows have comparable first moments;
a finite cover gives the same estimate on any fixed bounded window.
No convergence of the normalized density fields is used.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.WindowEnergy

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual finite positive power of Q on the true matched unit
window retains the vanishing first-density scale. -/
theorem nativeCorner_fullwindow_potential_moment_le_densityMoment {Λ r0 δ B d Mmax p:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hp:0<p)(left north:Bool):
    ∃tmin≥2,∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→
      let Q:=cornerNormalizedPull 1 t (logCornerQ S left north r0)
      let K:=cornerPackedRect (-1/2) (1/2) 0 (Real.pi/2)
      let D0:=nativeCornerDensityMoment S T left north r0 t
      IntegrableOn (fun z=>|Q z|^p) K∧(∫z in K,|Q z|^p)≤C*D0^p:=by
  obtain ⟨t0,ht0,N,hN,H0⟩:=nativeCornerMatchedWindow_all_orders_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (show 0<2*p by positivity) left north
  obtain ⟨t1,_,c,hc,_,_,_,_,H1⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  refine ⟨max t0 t1,ht0.trans (le_max_left _ _),(2*Λ/c)^p*N,by positivity,?_⟩
  intro S T t ht hS hrx hb hM Q K D0
  let m:=nativeCornerRetainedReference S T left north r0 t
  let σ:=cornerNormalizedPull 1 t (logCornerMatchedSigma S left north r0 m)
  obtain ⟨hI,hE,_,_⟩:=H0 S T t ((le_max_left _ _).trans ht) hS hrx hb hM
  have hD:c*Real.exp m≤D0:=(H1 S T t ((le_max_right _ _).trans ht) hS hrx hb hM).1
  have hD0:0≤D0:= (mul_pos hc (Real.exp_pos _)).le.trans hD
  have hscale(z:E₂):Q z=(2*Λ*Real.exp m)*Real.exp (2*σ z):=by
    change logCornerQ S left north r0 (cornerShiftEquiv t z)/1=
      (2*Λ*Real.exp m)*Real.exp (2*(logCornerMatchedSigma S left north r0 m (cornerShiftEquiv t z)/1))
    rw [div_one,div_one,logCornerMatched_Q_eq S left north r0 m,hS]
  have hpow:(fun z=>|Q z|^p)=fun z=>(2*Λ*Real.exp m)^p*Real.exp (2*p*σ z):=by
    funext z
    rw [hscale,abs_of_nonneg (by positivity),Real.mul_rpow (by positivity) (Real.exp_nonneg _),←Real.exp_mul]
    congr 2
    ring
  have hcoef: (2*Λ*Real.exp m)^p≤(2*Λ/c)^p*D0^p:=by
    have he:Real.exp m≤D0/c:=(le_div_iff₀ hc).2 (by linarith only [hD,show Real.exp m*c=c*Real.exp m by ring])
    have hA:2*Λ*Real.exp m≤(2*Λ/c)*D0:=by
      calc
        _≤(2*Λ)*(D0/c):=mul_le_mul_of_nonneg_left he (by positivity)
        _=_:=by ring
    rw [←Real.mul_rpow (by positivity) hD0]
    exact Real.rpow_le_rpow (by positivity) hA hp.le
  change IntegrableOn (fun z=>Real.exp (2*p*σ z)) K at hI
  change (∫z in K,Real.exp (2*p*σ z))≤N at hE
  rw [hpow]
  refine ⟨hI.const_mul _,?_⟩
  calc
    _=(2*Λ*Real.exp m)^p*(∫z in K,Real.exp (2*p*σ z)):=integral_const_mul _ _
    _≤(2*Λ*Real.exp m)^p*N:=mul_le_mul_of_nonneg_left hE (by positivity)
    _≤((2*Λ/c)^p*D0^p)*N:=mul_le_mul_of_nonneg_right hcoef hN
    _=((2*Λ/c)^p*N)*D0^p:=by ring

/-- Exact volume-preserving relation of the packed window to the
raw product rectangle of the same logarithmic time. -/
private theorem potentialMoment_window_transport (f:OrbitPlane→ℝ)(t a b:ℝ):
    (IntegrableOn (fun z:E₂=>f (cornerShiftEquiv t z)) (cornerPackedRect a b 0 (Real.pi/2)) ↔
      IntegrableOn f (Icc (t+a) (t+b) ×ˢ Icc 0 (Real.pi/2))) ∧
    (∫z in cornerPackedRect a b 0 (Real.pi/2),f (cornerShiftEquiv t z))=
      ∫q in Icc (t+a) (t+b) ×ˢ Icc 0 (Real.pi/2),f q:=by
  let U:=Icc (t+a) (t+b) ×ˢ Icc 0 (Real.pi/2)
  have hpre:cornerShiftEquiv t ⁻¹' U=cornerPackedRect a b 0 (Real.pi/2):=by
    ext z
    change (cornerShiftEquiv t z).1∈Icc (t+a) (t+b)∧
      (cornerShiftEquiv t z).2∈Icc 0 (Real.pi/2)↔
      z 0∈Icc a b∧z 1∈Icc 0 (Real.pi/2)
    rw [cornerShiftEquiv_apply]
    constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,hy⟩
  have hI:=cornerShift_integrableOn t f U
  have hE:=cornerShift_integral t f U
  rw [hpre] at hI hE
  exact ⟨hI,hE⟩

/-- On any fixed bounded window, the true finite source moment
has the same vanishing scale, by nearby-time comparison and the
finite cover of ordinary rectangles by truncated unit windows. -/
theorem nativeCorner_window_potential_moment_le_densityMoment {Λ r0 δ B d Mmax p L:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hp:0<p)(hL:0≤L)(left north:Bool):
    ∃tmin≥2,∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→
      let Q:=cornerNormalizedPull 1 t (logCornerQ S left north r0)
      let K:=cornerPackedRect (-L) L 0 (Real.pi/2)
      let D0:=nativeCornerDensityMoment S T left north r0 t
      IntegrableOn (fun z=>|Q z|^p) K∧(∫z in K,|Q z|^p)≤C*D0^p:=by
  obtain ⟨t0,ht0,N,hN,H0⟩:=nativeCorner_fullwindow_potential_moment_le_densityMoment
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hp left north
  obtain ⟨t1,ht1,_,_,A,hA,H1⟩:=nativeCornerDensityMoment_uniform_nearby_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hL left north
  let tmin:=max t0 t1+L
  let C:=((⌈2*L⌉₊:ℝ)+1)*(N*A^p)
  have hC:0≤C:=by dsimp [C];positivity
  refine ⟨tmin,by dsimp [tmin];linarith [le_max_left t0 t1],C,hC,?_⟩
  intro S T t ht hS hrx hb hM Q K D0
  let F:=fun q:OrbitPlane=>|logCornerQ S left north r0 q|^p
  let V:=Icc (0:ℝ) (Real.pi/2)
  let U:=Icc (t-L) (t+L) ×ˢ V
  have hQ:Continuous (logCornerQ S left north r0):=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (logCornerSigma_smooth_reflected S left north hr).continuous))
  have hF:Continuous F:=by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (Real.continuousAt_rpow_const _ _ (Or.inr hp.le)).comp hQ.continuousAt.abs
  have hI:IntegrableOn F U:=hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have ht0':t0≤t-L:=by dsimp [tmin] at ht;linarith [le_max_left t0 t1]
  have ht1':t1≤t-L:=by dsimp [tmin] at ht;linarith [le_max_right t0 t1]
  have hD0:0<D0:=(H1 S T t t (by linarith) (by linarith) (by simp [hL])
    hS hrx hb hM).1
  have hcover: (∫q in U,F q)≤((⌈2*L⌉₊:ℝ)+1)*(N*A^p*D0^p):=by
    apply rectangle_integral_le_finite_window_cover V F measurableSet_Icc
      (show t-L≤t+L by linarith) (show t+L-(t-L)≤2*L by linarith)
      (by positivity) hI
    intro a b ha hab hb' hlen
    let u:=(a+b)/2
    have huL:t-L≤u:=by dsimp [u];linarith
    have huU:u≤t+L:=by dsimp [u];linarith
    have htt0:t0≤u:=ht0'.trans huL
    have htt1:t1≤u:=ht1'.trans huL
    have hnear:|u-t|≤L:=abs_le.mpr ⟨by linarith,by linarith⟩
    have H:=H0 S T u htt0 hS hrx hb hM
    let Du:=nativeCornerDensityMoment S T left north r0 u
    have hratio:Du/D0≤A:=(H1 S T u t htt1 (by linarith) hnear hS hrx hb hM).2.2.2
    have hupos:0<Du:=(H1 S T u t htt1 (by linarith) hnear hS hrx hb hM).1
    have hdu:Du≤A*D0:=(div_le_iff₀ hD0).mp hratio
    have hpow:Du^p≤A^p*D0^p:=by
      rw [←Real.mul_rpow hA.le hD0.le]
      exact Real.rpow_le_rpow hupos.le hdu hp.le
    have htrans:=potentialMoment_window_transport F u (-1/2) (1/2)
    have hUi:IntegrableOn F (Icc (u+(-1/2)) (u+1/2) ×ˢ V):=htrans.1.mp (by
      simpa [F,cornerNormalizedPull] using H.1)
    have hUb:(∫q in Icc (u+(-1/2)) (u+1/2) ×ˢ V,F q)≤N*Du^p:=by
      rw [←htrans.2]
      simpa [F,cornerNormalizedPull,Du] using H.2
    have hsub:Icc a b ×ˢ V⊆Icc (u+(-1/2)) (u+1/2) ×ˢ V:=by
      intro q hq
      exact ⟨⟨by dsimp [u];linarith [hq.1.1],by dsimp [u];linarith [hq.1.2]⟩,hq.2⟩
    calc
      _≤∫q in Icc (u+(-1/2)) (u+1/2) ×ˢ V,F q:=
        setIntegral_mono_set hUi (Eventually.of_forall fun q=>Real.rpow_nonneg (abs_nonneg _) _) hsub.eventuallySubset
      _≤N*Du^p:=hUb
      _≤N*(A^p*D0^p):=mul_le_mul_of_nonneg_left hpow hN
      _=N*A^p*D0^p:=by ring
  have htrans:=potentialMoment_window_transport F t (-L) L
  change IntegrableOn (fun z=>|(cornerNormalizedPull 1 t (logCornerQ S left north r0)) z|^p) K∧
    (∫z in K,|(cornerNormalizedPull 1 t (logCornerQ S left north r0)) z|^p)≤C*D0^p
  simp only [cornerNormalizedPull,div_one]
  change IntegrableOn (fun z:E₂=>F (cornerShiftEquiv t z)) K∧
    (∫z in K,F (cornerShiftEquiv t z))≤C*D0^p
  refine ⟨htrans.1.mpr (by simpa [sub_eq_add_neg,U,V] using hI),?_⟩
  rw [htrans.2]
  calc
    _≤((⌈2*L⌉₊:ℝ)+1)*(N*A^p*D0^p):=by simpa [U,V,sub_eq_add_neg] using hcover
    _=C*D0^p:=by dsimp [C];ring

/-- In the actual vanishing first-density regime the original
potential has vanishing finite positive power integrals on every
fixed bounded translated window. This implies no density limit by
itself. -/
theorem nativeCorner_window_potential_moment_tendsto_zero {Λ r0 δ B d Mmax p L:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hp:0<p)(hL:0≤L)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B) ∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 0)):
    let K:=cornerPackedRect (-L) L 0 (Real.pi/2)
    let Q:=fun n=>cornerNormalizedPull 1 (t n) (logCornerQ (S n) left north r0)
    (∀ᶠ n in atTop,IntegrableOn (fun z=>|Q n z|^p) K)∧
    Tendsto (fun n=>∫z in K,|Q n z|^p) atTop (𝓝 0):=by
  intro K Q
  obtain ⟨tmin,_,C,_,H⟩:=nativeCorner_window_potential_moment_le_densityMoment
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hp hL left north
  let D:=fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)
  have hE:∀ᶠ n in atTop,IntegrableOn (fun z=>|Q n z|^p) K∧
      (∫z in K,|Q n z|^p)≤C*(D n)^p:=by
    filter_upwards [ht.eventually_ge_atTop tmin,hclass] with n hn hc
    exact H (S n) (T n) (t n) hn hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have Hlim:= (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hD
  rw [Real.zero_rpow hp.ne'] at Hlim
  have hlim:Tendsto (fun n=>C*(D n)^p) atTop (𝓝 0):=by
    simpa [D,Function.comp_def] using Hlim.const_mul C
  refine ⟨hE.mono fun _ h=>h.1,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _=>integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _)
    (hE.mono fun _ h=>h.2)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
