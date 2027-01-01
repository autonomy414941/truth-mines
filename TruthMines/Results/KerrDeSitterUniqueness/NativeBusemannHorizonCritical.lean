/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannBandCriticalData
import Mathlib.Tactic

/-! # The strict limiting weighted logarithmic Laplacian at a positive horizon critical point

All identities used here hold in the true exterior. The actual
orthonormal tensors and the differential rates have continuous
limits in the positive angular band, while the density drift has
the one-sided limit computed separately. Criticality is used only
at the actual horizon point. Passing the interior inequalities to
that point and applying the exact finite-dimensional frame
inequality gives a positive limit. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

private theorem tendsto_sum2 {L:Filter ℝ}{f:ℝ→Fin 2→ℝ}{b:Fin 2→ℝ}
    (h:∀i,Tendsto (fun t=>f t i) L (𝓝 (b i))):
    Tendsto (fun t=>∑ i,f t i) L (𝓝 (∑ i,b i)):=by
  simpa only [Fin.sum_univ_two] using (h 0).add (h 1)

/-- The actual critical horizon point has strictly positive
one-sided limit of the same weighted logarithmic Laplacian used in
the interior. No condition of interior criticality is imposed. -/
theorem nativeBusemannLogLap_horizon_critical_positive (S:Space)(T:GlobalTwist S)
    (hJ:T.J≠0){x y:ℝ}(hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi)
    (hF:0<nativeBusemannF S T (x,y))
    (hcrit:∀i:Fin 2,orbitD i (Real.log∘nativeBusemannF S T) (x,y)=0):
    ∃l>0,Tendsto (fun t:ℝ=>Bochner.lap S.μ (nativeAreaFields S T).k
      (logDensity (nativeAreaFields S T)) (Real.log∘nativeBusemannF S T) (t,y))
      (𝓝[Ioo (0:ℝ) Real.pi] x) (𝓝 l):=by
  let p:OrbitPlane:=(x,y)
  let L:=𝓝[Ioo (0:ℝ) Real.pi] x
  let _ : NeBot L:=horizonInterior_filter_neBot hx
  let F:=nativeAreaFields S T
  let Efun:=ef2ActualEnergy S.μ F
  let Afun:=ef2ActualDiff S.μ F
  let Hfun:=ef2ActualHessian S.μ F
  let Dfun:=ef2ActualDrift S.μ F
  let D0:=ef2HorizonDrift S T p
  let nfun:=ef2NativeN S T
  let lamfun:=fun q:OrbitPlane=>2*S.Λ/(S.V q)^2
  let ufun:=fun q:OrbitPlane=>ef2OrbitUnit S.μ F.k q
  let vfun:=ef2NativePotential S T
  let e:=ef2ActualTensionDirection
  have hs:Tendsto (fun t:ℝ=>(t,y)) L (𝓝 p):=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hv:=ef2Band_V_pos S (p:=p) hy
  have hE:0<Efun p:=ef2Band_Energy_pos_of_F S T hy hF
  have hAE:ef2MatrixNormSq (Afun p)=Efun p:=ef2ActualDiff_norm S.μ F
    ((V_smooth S).differentiable (by simp) p) hv
  have hlam:0<lamfun p:=div_pos (mul_pos (by norm_num) S.Λ_pos) (sq_pos_of_pos hv)
  have Ec:ContDiffAt ℝ 2 Efun p:=ef2Band_Energy_C2 S T hy
  have vc:ContDiffAt ℝ 2 vfun p:=ef2Band_Potential_C2 S T hy
  have Et:Tendsto (fun t=>Efun (t,y)) L (𝓝 (Efun p)):=Ec.continuousAt.tendsto.comp hs
  have At(a i:Fin 2):Tendsto (fun t=>Afun (t,y) a i) L (𝓝 (Afun p a i)):=
    (ef2Band_Diff_C2 S T hy a i).continuousAt.tendsto.comp hs
  have Ht(a i j:Fin 2):Tendsto (fun t=>Hfun (t,y) a i j) L (𝓝 (Hfun p a i j)):=
    (ef2Band_Hessian_continuousAt S T hy a i j).tendsto.comp hs
  have Dt(a:Fin 2):Tendsto (fun t=>Dfun (t,y) a) L (𝓝 (D0 a)):=
    ef2ActualDrift_horizon_tendsto S T hx hy a
  have nt(a:Fin 2):Tendsto (fun t=>nfun (t,y) a) L (𝓝 (nfun p a)):=
    (ef2Band_N_continuousAt S T hy a).tendsto.comp hs
  have ut(i:Fin 2):Tendsto (fun t=>ufun (t,y) i) L (𝓝 (ufun p i)):=
    (ef2Band_OrbitUnit_C2 S T hy i).continuousAt.tendsto.comp hs
  have vt(i:Fin 2):Tendsto (fun t=>orbitD i vfun (t,y)) L (𝓝 (orbitD i vfun p)):=
    (directional_contDiffAt (n:=1) (planarBasis i) vc).continuousAt.tendsto.comp hs
  have dEt(i:Fin 2):Tendsto (fun t=>orbitD i Efun (t,y)) L (𝓝 (orbitD i Efun p)):=
    (directional_contDiffAt (n:=1) (planarBasis i) Ec).continuousAt.tendsto.comp hs
  have lamt:Tendsto (fun t=>lamfun (t,y)) L (𝓝 (lamfun p)):=
    (continuousAt_const.div ((V_smooth S).continuous.continuousAt.pow 2) (pow_ne_zero _ hv.ne')).tendsto.comp hs
  have Ct(i:Fin 2):Tendsto (fun t=>ef2CriticalContraction (Afun (t,y)) (Hfun (t,y)) i) L
      (𝓝 (ef2CriticalContraction (Afun p) (Hfun p) i)):=by
    unfold ef2CriticalContraction
    exact tendsto_sum2 fun a=>tendsto_sum2 fun j=>(At a j).mul (Ht a i j)
  have Nt(i:Fin 2):Tendsto (fun t=>ef2TargetDot (Afun (t,y)) (nfun (t,y)) i) L
      (𝓝 (ef2TargetDot (Afun p) (nfun p) i)):=by
    unfold ef2TargetDot
    exact tendsto_sum2 fun a=>(At a i).mul (nt a)
  have htrace(a:Fin 2):(∑ i,Hfun p a i i)+D0 a= -lamfun p*e a:=by
    have hL: Tendsto (fun t=>(∑ i,Hfun (t,y) a i i)+Dfun (t,y) a) L
      (𝓝 ((∑ i,Hfun p a i i)+D0 a)):=(tendsto_sum2 fun i=>Ht a i i).add (Dt a)
    have hR:Tendsto (fun t=> -lamfun (t,y)*e a) L (𝓝 (-lamfun p*e a)):=
      lamt.neg.mul tendsto_const_nhds
    apply tendsto_nhds_unique hL
    apply hR.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ef2ActualTrace_native S T (show (t,y)∈Exterior from ⟨ht,hy⟩) a).symm
  have hrate(i:Fin 2):ufun p i*orbitD i Efun p/2=ef2CriticalContraction (Afun p) (Hfun p) i:=by
    have hL:Tendsto (fun t=>ufun (t,y) i*orbitD i Efun (t,y)/2) L
      (𝓝 (ufun p i*orbitD i Efun p/2)):=((ut i).mul (dEt i)).div_const 2
    apply tendsto_nhds_unique hL
    apply (Ct i).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ef2NativeEnergy_rate S T (show (t,y)∈Exterior from ⟨ht,hy⟩) i).symm
  have hdot(i:Fin 2):ef2TargetDot (Afun p) (nfun p) i=ufun p i*orbitD i vfun p:=by
    apply tendsto_nhds_unique (Nt i)
    apply ((ut i).mul (vt i)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ef2NativeN_dot S T (show (t,y)∈Exterior from ⟨ht,hy⟩) i).symm
  have hcritRate(i:Fin 2):ufun p i*orbitD i Efun p= -2*Efun p*ef2TargetDot (Afun p) (nfun p) i:=by
    have H:=hcrit i
    change directional (planarBasis i) (Real.log∘nativeBusemannF S T) p=0 at H
    rw [directional_congr _ (ef2Band_LogF_germ S T hy hE)] at H
    change orbitD i (fun q=>2*vfun q+Real.log (Efun q)) p=0 at H
    have Ed:=Ec.differentiableAt (by norm_num)
    have vd:=vc.differentiableAt (by norm_num)
    rw [orbitD_linear 2 vd (Ed.log hE.ne') i] at H
    have LogD:orbitD i (fun q=>Real.log (Efun q)) p=(Efun p)⁻¹*orbitD i Efun p:=
      dir_chain (v:=planarBasis i) Ed (Real.hasDerivAt_log hE.ne')
    rw [LogD] at H
    have C:(Efun p)⁻¹*orbitD i Efun p= -2*orbitD i vfun p:=by linarith only [H]
    calc
      _=(Efun p*ufun p i)*((Efun p)⁻¹*orbitD i Efun p):=by field_simp [hE.ne']
      _=_:=by rw [C,hdot];ring
  have hcritical(i:Fin 2):ef2CriticalContraction (Afun p) (Hfun p) i=
      -ef2MatrixNormSq (Afun p)*ef2TargetDot (Afun p) (nfun p) i:=by
    rw [hAE]
    linarith only [hrate i,hcritRate i]
  have hw:ContDiffAt ℝ 2 (logRadius F) p:=(ef2Band_logRadius_C3 S T hy).of_le (by norm_num)
  have hk:DifferentiableAt ℝ F.k p:=(ef2Band_K_C3 S T hy).differentiableAt (by norm_num)
  have hsym:=ef2ActualHessian_symmetric S.μ_pos.ne' hk hw (T.smooth.contDiffAt.of_le (by simp))
  have hfinite:=ef2_critical_general_positive (Afun p) (Hfun p) D0 e (nfun p) (lamfun p)
    (hAE.symm ▸ hE) hlam hsym ef2ActualTensionDirection_unit
    (ef2Band_N_norm_lt S T hJ hy) htrace hcritical
  have gg(q:OrbitPlane):gradSq S.μ F.k Efun q=∑ i,(ufun q i*orbitD i Efun q)^2:=
    ef2NativeGradSq_sum S T q Efun
  have gradt:Tendsto (fun t=>gradSq S.μ F.k Efun (t,y)) L (𝓝 (gradSq S.μ F.k Efun p)):=by
    simp_rw [gg]
    exact tendsto_sum2 fun i=>((ut i).mul (dEt i)).pow 2
  have hgrad:gradSq S.μ F.k Efun p/(Efun p)^2=
      4*∑ i,(ef2TargetDot (Afun p) (nfun p) i)^2:=by
    rw [gg]
    simp_rw [hcritRate]
    simp only [Fin.sum_univ_two]
    field_simp [hE.ne']
    ring
  have Hnormt:Tendsto (fun t=>ef2HessianTensorNormSq (Hfun (t,y)) (Dfun (t,y))) L
      (𝓝 (ef2HessianTensorNormSq (Hfun p) D0)):=by
    unfold ef2HessianTensorNormSq
    exact (tendsto_sum2 fun a=>tendsto_sum2 fun i=>tendsto_sum2 fun j=>(Ht a i j).pow 2).add
      (tendsto_sum2 fun a=>(Dt a).pow 2)
  have dett:Tendsto (fun t=>(Afun (t,y)).det) L (𝓝 (Afun p).det):=by
    simp only [Matrix.det_fin_two]
    exact ((At 0 0).mul (At 1 1)).sub ((At 0 1).mul (At 1 0))
  have nst:Tendsto (fun t=>∑ i,(ef2TargetDot (Afun (t,y)) (nfun (t,y)) i)^2) L
      (𝓝 (∑ i,(ef2TargetDot (Afun p) (nfun p) i)^2)):=
    tendsto_sum2 fun i=>(Nt i).pow 2
  have net:Tendsto (fun t=>∑ a,nfun (t,y) a*e a) L (𝓝 (∑ a,nfun p a*e a)):=
    tendsto_sum2 fun a=>(nt a).mul tendsto_const_nhds
  let bound:=fun t:ℝ=>2*ef2HessianTensorNormSq (Hfun (t,y)) (Dfun (t,y))/Efun (t,y)+
    2*(Afun (t,y)).det^2/Efun (t,y)+4*lamfun (t,y)-
    gradSq S.μ F.k Efun (t,y)/(Efun (t,y))^2+
    (∑ i,(ef2TargetDot (Afun (t,y)) (nfun (t,y)) i)^2)-
    2*lamfun (t,y)*(∑ a,nfun (t,y) a*e a)
  have bT:Tendsto bound L (𝓝 (ef2CriticalGeneralLower (Afun p) (Hfun p) D0 e (nfun p) (lamfun p))):=by
    have Q:=(((((Hnormt.const_mul 2).div Et hE.ne').add
      (((dett.pow 2).const_mul 2).div Et hE.ne')).add (lamt.const_mul 4)).sub
      (gradt.div (Et.pow 2) (pow_ne_zero _ hE.ne'))).add nst |>.sub ((lamt.const_mul 2).mul net)
    unfold ef2CriticalGeneralLower
    rw [hAE]
    have EQ:2*ef2HessianTensorNormSq (Hfun p) D0/Efun p+
        2*(Afun p).det^2/Efun p+4*lamfun p-gradSq S.μ F.k Efun p/(Efun p)^2+
        (∑ i,(ef2TargetDot (Afun p) (nfun p) i)^2)-2*lamfun p*(∑ a,nfun p a*e a)=
        2*ef2HessianTensorNormSq (Hfun p) D0/Efun p+2*(Afun p).det^2/Efun p+4*lamfun p-
        3*(∑ i,(ef2TargetDot (Afun p) (nfun p) i)^2)-2*lamfun p*(∑ a,nfun p a*e a):=by
      rw [hgrad]
      ring
    change Tendsto bound L (𝓝 _) at Q
    rwa [EQ] at Q
  have hfLog:ContDiffAt ℝ 2 (Real.log∘nativeBusemannF S T) p:=
    ((nativeBusemannF_smoothAt_band S T hy).log hF.ne').of_le (by simp)
  let l:=scale F.k p*(2*S.μ⁻¹^2*orbD 0 (orbD 0 (Real.log∘nativeBusemannF S T)) p+
      orbD 1 (orbD 1 (Real.log∘nativeBusemannF S T)) p)
  have lT:Tendsto (fun t=>Bochner.lap S.μ F.k (logDensity F) (Real.log∘nativeBusemannF S T) (t,y)) L (𝓝 l):=
    nativeWeightedLap_horizon_tendsto S T hx hy hfLog (hcrit 0) (hcrit 1)
  have hbound:∀ᶠ t in L,bound t≤Bochner.lap S.μ F.k (logDensity F) (Real.log∘nativeBusemannF S T) (t,y):=by
    filter_upwards [self_mem_nhdsWithin,Et.eventually (lt_mem_nhds hE)] with t ht he
    have hq:(t,y)∈Exterior:=⟨ht,hy⟩
    have heq:ef2MatrixNormSq (Afun (t,y))=Efun (t,y):=ef2ActualDiff_norm S.μ F
      ((V_smooth S).differentiable (by simp) (t,y)) (V_pos S hq)
    have hl:=ef2NativeLogF_lap S T hq he
    have hpot:=ef2NativePotential_lap_lower S T hq
    have henergy:Bochner.lap S.μ F.k (logDensity F) Efun (t,y)/Efun (t,y)=
        2*ef2HessianTensorNormSq (Hfun (t,y)) (Dfun (t,y))/Efun (t,y)+Efun (t,y)+
        2*(Afun (t,y)).det^2/Efun (t,y)+4*lamfun (t,y):=by
      have H:Bochner.lap S.μ F.k (logDensity F) Efun (t,y)=
          2*ef2HessianTensorNormSq (Hfun (t,y)) (Dfun (t,y))+(Efun (t,y))^2+
          2*(Afun (t,y)).det^2+4*lamfun (t,y)*Efun (t,y):=
        ef2NativeEnergy_lap_frame S T hq
      rw [H]
      field_simp [he.ne']
    change Bochner.lap S.μ F.k (logDensity F) (Real.log∘nativeBusemannF S T) (t,y)=
      2*Bochner.lap S.μ F.k (logDensity F) vfun (t,y)+
      Bochner.lap S.μ F.k (logDensity F) Efun (t,y)/Efun (t,y)-
      gradSq S.μ F.k Efun (t,y)/(Efun (t,y))^2 at hl
    rw [henergy] at hl
    change -(ef2MatrixNormSq (Afun (t,y))-∑ i,(ef2TargetDot (Afun (t,y)) (nfun (t,y)) i)^2)-
      2*lamfun (t,y)*(∑ a,nfun (t,y) a*e a)≤
        2*Bochner.lap S.μ F.k (logDensity F) vfun (t,y) at hpot
    rw [heq] at hpot
    unfold bound
    linarith only [hl,hpot]
  exact ⟨l,hfinite.trans_le (le_of_tendsto_of_tendsto bT lT hbound),lT⟩

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
