/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripLocalLSC
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripCurveLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripLocalLSC
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripLipschitz
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripPolarBounds
import Mathlib.Tactic

/-! The actual limiting interior curve realizes all intrinsic distances
when its total length is bounded below by the global infimum. The
finite geodesics, local convergence of their translated weights and
curves, and that lower bound are genuine explicit inputs. The endpoint
arguments use only collapsed-axis distances, not finite Euclidean pole
coordinates or smoothness of any limiting pole. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric MeasureTheory Filter Function
open scoped ContDiff ENNReal Topology Interval NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

private theorem infiniteStrip_pole_upper {G:Fields}{c C:ℝ}(hc:0<c)(hC:0≤C)
    (hG:ContinuousOn (completionDensity G) infiniteAreaStrip)
    (hlo:∀z∈infiniteAreaStrip,c*Real.sin z.2≤completionDensity G z)
    (hhi:∀z∈infiniteAreaStrip,completionDensity G z≤C*Real.sin z.2)
    {p:OrbitPlane}(hp:p∈infiniteAreaStrip):
    finiteAreaDistance 1 G infiniteAreaStrip (0,0) p≤C*(1-Real.cos p.2)∧
    finiteAreaDistance 1 G infiniteAreaStrip p (0,Real.pi)≤C*(1+Real.cos p.2):=by
  let R:=|p.1|+1
  have hR:0<R:=by dsimp[R];positivity
  have hF:=hG.mono (finiteAreaStrip_subset R)
  have hp':p∈finiteAreaStrip R:=⟨abs_le.mp (by dsimp[R];linarith),hp.2⟩
  have hn:(0,0)∈finiteAreaStrip R:=⟨⟨by linarith,hR.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  have hs:(0,Real.pi)∈finiteAreaStrip R:=⟨⟨by linarith,hR.le⟩,⟨Real.pi_pos.le,le_rfl⟩⟩
  obtain ⟨A,B⟩:=window_pole_upper hc hC hR hF
    (fun z hz=>hlo z (finiteAreaStrip_subset R hz)) (fun z hz=>hhi z (finiteAreaStrip_subset R hz)) hp'
  exact ⟨(ENNReal.toReal_mono (window_distance_finite hF hn hp')
      (areaDistance_domain_anti 1 G (finiteAreaStrip_subset R) _ _)).trans A,
    (ENNReal.toReal_mono (window_distance_finite hF hp' hs)
      (areaDistance_domain_anti 1 G (finiteAreaStrip_subset R) _ _)).trans B⟩

private theorem areaInterior_pair_interval {s t:AreaUnitInterval}
    (hs:0<s.val)(hs':s.val<1)(ht:0<t.val)(ht':t.val<1):
    ∃τ:ℝ,0<τ∧τ<1/2∧s∈areaInteriorInterval τ∧t∈areaInteriorInterval τ:=by
  let τ:=min (min (s.val/2) ((1-s.val)/2)) (min (t.val/2) ((1-t.val)/2))
  have hτ:0<τ:=lt_min (lt_min (by positivity) (by linarith)) (lt_min (by positivity) (by linarith))
  have hs0:τ≤s.val/2:=(min_le_left _ _).trans (min_le_left _ _)
  have hs1:τ≤(1-s.val)/2:=(min_le_left _ _).trans (min_le_right _ _)
  have ht0:τ≤t.val/2:=(min_le_right _ _).trans (min_le_left _ _)
  have ht1:τ≤(1-t.val)/2:=(min_le_right _ _).trans (min_le_right _ _)
  exact ⟨τ,hτ,by linarith,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Finite bisection of a positive interior interval. The small-cost
distance inequality is used only on pairs certified within that same
interval. The triangle inequality is for the true area distance. -/
private theorem areaInterior_distance_subdivision {G:Fields}{v:AreaUnitInterval→OrbitPlane}
    {D δ τ:ℝ}(hG:ContinuousOn (completionDensity G) infiniteAreaStrip)
    (hδ:0<δ)
    (hv:∀s∈areaInteriorInterval τ,v s∈infiniteAreaStrip)
    (hsmall:∀s t,s∈areaInteriorInterval τ→t∈areaInteriorInterval τ→
      D*|s.val-t.val|<δ→finiteAreaDistance 1 G infiniteAreaStrip (v s) (v t)≤D*|s.val-t.val|):
    ∀s t,s∈areaInteriorInterval τ→t∈areaInteriorInterval τ→
      finiteAreaDistance 1 G infiniteAreaStrip (v s) (v t)≤D*|s.val-t.val|:=by
  have A(n:ℕ):∀s t:AreaUnitInterval,s∈areaInteriorInterval τ→t∈areaInteriorInterval τ→
      D*|s.val-t.val|<((n:ℝ)+1)*δ→
      finiteAreaDistance 1 G infiniteAreaStrip (v s) (v t)≤D*|s.val-t.val|:=by
    induction n with
    | zero=>
      intro s t hs ht h
      exact hsmall s t hs ht (by simpa using h)
    | succ n ih=>
      intro s t hs ht h
      let u:AreaUnitInterval:=⟨(s.val+t.val)/2,⟨by linarith [s.property.1,t.property.1],
        by linarith [s.property.2,t.property.2]⟩⟩
      have hu:u∈areaInteriorInterval τ:=by
        exact ⟨by dsimp[u];linarith [hs.1,ht.1],by dsimp[u];linarith [hs.2,ht.2]⟩
      have hsu:|s.val-u.val|=|s.val-t.val|/2:=by
        rw [show s.val-u.val=(s.val-t.val)/2 by dsimp[u];ring,abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
      have hut:|u.val-t.val|=|s.val-t.val|/2:=by
        rw [show u.val-t.val=(s.val-t.val)/2 by dsimp[u];ring,abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
      have hh:D*(|s.val-t.val|/2)<((n:ℝ)+1)*δ:=by
        have hn:0≤(n:ℝ)*δ:=by positivity
        push_cast at h
        nlinarith only [h,hn]
      have A:=ih s u hs hu (by rwa [hsu])
      have B:=ih u t hu ht (by rwa [hut])
      have T:=infiniteAreaStrip_real_triangle hG (hv s hs) (hv u hu) (hv t ht)
      rw [hsu] at A
      rw [hut] at B
      linarith
  intro s t hs ht
  obtain ⟨n,hn⟩:=exists_nat_gt (D*|s.val-t.val|/δ)
  have H: D*|s.val-t.val|<((n:ℝ)+1)*δ:=by
    have N: D*|s.val-t.val|<(n:ℝ)*δ:=(div_lt_iff₀ hδ).mp hn
    nlinarith only [N,hδ]
  exact A n s t hs ht H

/-- Exact intrinsic isometry and axis distances of the supplied actual
recentered limit in the infinite strip. All compact-interior density
and curve limits, finite geodesic isometries, polar time bounds, and
the actual global lower bound remain explicit. -/
theorem finiteAreaStrip_recentered_limit_isometric
    {c C D:ℝ}(hc:0<c)(hC:0≤C)
    (F:ℕ→Fields)(G:Fields)(R d:ℕ→ℝ)(hd:∀n,0≤d n)
    (γ:∀n,Icc (0:ℝ) (d n)→finiteAreaStrip (R n))
    (hF:∀n,ContinuousOn (completionDensity (F n)) (finiteAreaStrip (R n)))
    (hG:ContinuousOn (completionDensity G) infiniteAreaStrip)
    (hlo:∀n p,p∈finiteAreaStrip (R n)→c*Real.sin p.2≤completionDensity (F n) p)
    (hloG:∀z∈infiniteAreaStrip,c*Real.sin z.2≤completionDensity G z)
    (hhiG:∀z∈infiniteAreaStrip,completionDensity G z≤C*Real.sin z.2)
    (hisom:∀n s t,finiteAreaDistance 1 (F n) (finiteAreaStrip (R n))
      (γ n s).val (γ n t).val=|s.val-t.val|)
    (hb:∀n t,c*(1-Real.cos (γ n t).val.2)≤t.val∧
      t.val≤C*(1-Real.cos (γ n t).val.2)∧
      c*(1+Real.cos (γ n t).val.2)≤d n-t.val∧
      d n-t.val≤C*(1+Real.cos (γ n t).val.2))
    (hD:Tendsto d atTop (𝓝 D))
    (v:AreaUnitInterval→OrbitPlane)
    (hlim:∀τ:ℝ,0<τ→τ<1/2→
      TendstoUniformlyOn (fun n=>areaRecenteredPoint (hd n) (γ n)) v atTop (areaInteriorInterval τ))
    (hW:∀K:Set OrbitPlane,IsCompact K→K⊆(univ:Set ℝ)×ˢIoo 0 Real.pi→
      TendstoUniformlyOn (fun n z=>completionDensity (F n)
        (z+((areaScaledPoint (hd n) (γ n) areaParameterMidpoint).1,0)))
        (completionDensity G) atTop K)
    (hLower:D≤finiteAreaDistance 1 G infiniteAreaStrip (0,0) (0,Real.pi)):
    2*c≤D∧D≤2*C∧finiteAreaDistance 1 G infiniteAreaStrip (0,0) (0,Real.pi)=D∧
      (∀s:AreaUnitInterval,0<s.val→s.val<1→
        0<(v s).2∧(v s).2<Real.pi∧
        c*(1-Real.cos (v s).2)≤D*s.val∧D*s.val≤C*(1-Real.cos (v s).2)∧
        c*(1+Real.cos (v s).2)≤D-D*s.val∧D-D*s.val≤C*(1+Real.cos (v s).2)∧
        finiteAreaDistance 1 G infiniteAreaStrip (0,0) (v s)=D*s.val∧
        finiteAreaDistance 1 G infiniteAreaStrip (v s) (0,Real.pi)=D*(1-s.val))∧
      ∀s t:AreaUnitInterval,0<s.val→s.val<1→0<t.val→t.val<1→
        finiteAreaDistance 1 G infiniteAreaStrip (v s) (v t)=D*|s.val-t.val|:=by
  let P:=fun n=>areaScaledPoint (hd n) (γ n)
  let S:=fun n=>(P n areaParameterMidpoint).1
  let W:=fun n=>areaRecenteredPoint (hd n) (γ n)
  obtain ⟨ψ,hψ,v0,hv0,dlo,dhi,b0⟩:=finiteAreaStrip_recentered_subseq hc hC F R d hd γ hF hlo hisom hb hD
  have Dpos:0<D:=(by positivity:0<2*c).trans_le dlo
  have Bv(s:AreaUnitInterval)(hs:0<s.val)(hs':s.val<1):
      0<(v s).2∧(v s).2<Real.pi∧
      c*(1-Real.cos (v s).2)≤D*s.val∧D*s.val≤C*(1-Real.cos (v s).2)∧
      c*(1+Real.cos (v s).2)≤D-D*s.val∧D-D*s.val≤C*(1+Real.cos (v s).2):=by
    obtain ⟨τ,hτ,hτ',hmem,_⟩:=areaInterior_pair_interval hs hs' hs hs'
    have A:Tendsto (fun n=>W (ψ n) s) atTop (𝓝 (v s)):=
      ((hlim τ hτ hτ').tendsto_at hmem).comp hψ.tendsto_atTop
    have B:Tendsto (fun n=>W (ψ n) s) atTop (𝓝 (v0 s)):=(hv0 τ hτ hτ').1.tendsto_at hmem
    rw [tendsto_nhds_unique A B]
    exact b0 s hs hs'
  have vmem(s:AreaUnitInterval)(hs:0<s.val)(hs':s.val<1):v s∈infiniteAreaStrip:=
    ⟨mem_univ _,Ioo_subset_Icc_self ⟨(Bv s hs hs').1,(Bv s hs hs').2.1⟩⟩
  have vmem'(s:AreaUnitInterval)(hs:0<s.val)(hs':s.val<1):v s∈(univ:Set ℝ)×ˢIoo 0 Real.pi:=
    ⟨mem_univ _,(Bv s hs hs').1,(Bv s hs hs').2.1⟩
  have pMem(n:ℕ)(s:AreaUnitInterval):P n s∈finiteAreaStrip (R n):=(γ n (areaScaledParameter (hd n) s)).property
  have pIso(n:ℕ)(s t:AreaUnitInterval):finiteAreaDistance 1 (F n) (finiteAreaStrip (R n)) (P n s) (P n t)=
      d n*|s.val-t.val|:=by
    have H:=hisom n (areaScaledParameter (hd n) s) (areaScaledParameter (hd n) t)
    change finiteAreaDistance 1 (F n) (finiteAreaStrip (R n)) (P n s) (P n t)=|d n*s.val-d n*t.val| at H
    rw [H,←mul_sub,abs_mul,abs_of_nonneg (hd n)]
  have Bn(n:ℕ):2*c≤d n∧d n≤2*C:=duration_of_polar_bounds hc (hd n) (γ n) (hb n)
  have pShift(n:ℕ)(s:AreaUnitInterval):areaStripShift (S n) (P n s)=W n s:=rfl
  have upperτ(τ:ℝ)(hτ:0<τ)(hτ':τ<1/2):
      ∀s t,s∈areaInteriorInterval τ→t∈areaInteriorInterval τ→
        finiteAreaDistance 1 G infiniteAreaStrip (v s) (v t)≤D*|s.val-t.val|:=by
    let κ:=c*τ/(C+1)
    have hκ:0<κ:=by dsimp[κ];positivity
    obtain ⟨δ,hδ,H⟩:=finiteAreaStrip_local_distance_lsc hc hκ
    have inner(s:AreaUnitInterval)(hs:s∈areaInteriorInterval τ):0<s.val∧s.val<1:=
      ⟨hτ.trans_le hs.1,by linarith [hs.2]⟩
    have hBand(n:ℕ)(s:AreaUnitInterval)(hs:s∈areaInteriorInterval τ):
        areaCosineBand (2*κ) (P n s):=by
      obtain ⟨_,A,_,B⟩:=hb n (areaScaledParameter (hd n) s)
      change d n*s.val≤C*(1-Real.cos (P n s).2) at A
      change d n-d n*s.val≤C*(1+Real.cos (P n s).2) at B
      have h1:2*c*τ≤d n*s.val:=by
        nlinarith only [mul_le_mul_of_nonneg_right (Bn n).1 hτ.le,mul_le_mul_of_nonneg_left hs.1 (hd n)]
      have h2:2*c*τ≤d n-d n*s.val:=by
        have htime:τ≤1-s.val:=by linarith [hs.2]
        nlinarith only [mul_le_mul_of_nonneg_right (Bn n).1 hτ.le,mul_le_mul_of_nonneg_left htime (hd n)]
      refine ⟨(pMem n s).2,?_ ,?_⟩
      · change 2*(c*τ/(C+1))≤_
        rw [←mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).2
        nlinarith only [h1,A,Real.cos_le_one (P n s).2]
      · change 2*(c*τ/(C+1))≤_
        rw [←mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).2
        nlinarith only [h2,B,Real.neg_one_le_cos (P n s).2]
    apply areaInterior_distance_subdivision hG (by linarith:0<δ/2)
      (fun s hs=>vmem s (inner s hs).1 (inner s hs).2)
    intro s t hs ht hsmall
    have hpL:Tendsto (fun n=>areaStripShift (S n) (P n s)) atTop (𝓝 (v s)):=by
      simp_rw [pShift]
      exact (hlim τ hτ hτ').tendsto_at hs
    have hqL:Tendsto (fun n=>areaStripShift (S n) (P n t)) atTop (𝓝 (v t)):=by
      simp_rw [pShift]
      exact (hlim τ hτ hτ').tendsto_at ht
    have hdL:Tendsto (fun n=>finiteAreaDistance 1 (F n) (finiteAreaStrip (R n)) (P n s) (P n t))
        atTop (𝓝 (D*|s.val-t.val|)):=by
      simp_rw [pIso]
      exact hD.mul_const _
    exact H F G R S (fun n=>P n s) (fun n=>P n t) (v s) (v t) (D*|s.val-t.val|)
      hF hG hlo (fun n=>pMem n s) (fun n=>pMem n t)
      (Eventually.of_forall fun n=>hBand n s hs)
      (vmem' s (inner s hs).1 (inner s hs).2) (vmem' t (inner t ht).1 (inner t ht).2)
      hpL hqL hW hdL hsmall
  have upper(s t:AreaUnitInterval)(hs:0<s.val)(hs':s.val<1)(ht:0<t.val)(ht':t.val<1):
      finiteAreaDistance 1 G infiniteAreaStrip (v s) (v t)≤D*|s.val-t.val|:=by
    obtain ⟨τ,hτ,hτ',A,B⟩:=areaInterior_pair_interval hs hs' ht ht'
    exact upperτ τ hτ hτ' s t A B
  have hn:(0,0)∈infiniteAreaStrip:=⟨mem_univ _,⟨le_rfl,Real.pi_pos.le⟩⟩
  have hss:(0,Real.pi)∈infiniteAreaStrip:=⟨mem_univ _,⟨Real.pi_pos.le,le_rfl⟩⟩
  let M:ℝ:=C/c*D
  have M0:0≤M:=by dsimp[M];positivity
  have poleSmall(s:AreaUnitInterval)(hs:0<s.val)(hs':s.val<1):
      finiteAreaDistance 1 G infiniteAreaStrip (0,0) (v s)≤M*s.val∧
      finiteAreaDistance 1 G infiniteAreaStrip (v s) (0,Real.pi)≤M*(1-s.val):=by
    have H:=infiniteStrip_pole_upper hc hC hG hloG hhiG (vmem s hs hs')
    have B:=Bv s hs hs'
    have E:1-Real.cos (v s).2≤D*s.val/c:=(le_div_iff₀ hc).2 (by linarith [B.2.2.1])
    have E':1+Real.cos (v s).2≤D*(1-s.val)/c:=(le_div_iff₀ hc).2 (by linarith [B.2.2.2.2.1])
    refine ⟨H.1.trans ?_,H.2.trans ?_⟩
    · calc
        _≤C*(D*s.val/c):=mul_le_mul_of_nonneg_left E hC
        _=M*s.val:=by dsimp[M];ring
    · calc
        _≤C*(D*(1-s.val)/c):=mul_le_mul_of_nonneg_left E' hC
        _=M*(1-s.val):=by dsimp[M];ring
  have northUpper(s:AreaUnitInterval)(hs:0<s.val)(hs':s.val<1):
      finiteAreaDistance 1 G infiniteAreaStrip (0,0) (v s)≤D*s.val:=by
    apply le_of_forall_pos_le_add
    intro e he
    let a:=min (s.val/2) (e/(M+1))
    have ha:0<a:=lt_min (by positivity) (div_pos he (by positivity))
    have ha':a≤s.val/2:=min_le_left _ _
    have aslt:a<s.val:=by linarith
    let u:AreaUnitInterval:=⟨a,ha.le,by linarith⟩
    have hu:0<u.val:=ha
    have hu':u.val<1:=by dsimp[u];linarith
    have E:M*a≤e:=by
      have hA:a*(M+1)≤e:=(le_div_iff₀ (by positivity:0<M+1)).1 (min_le_right _ _)
      linarith
    have N:finiteAreaDistance 1 G infiniteAreaStrip (0,0) (v u)≤M*a:=(poleSmall u hu hu').1
    have T:=upper u s hu hu' hs hs'
    change finiteAreaDistance 1 G infiniteAreaStrip (v u) (v s)≤D*|a-s.val| at T
    rw [abs_of_nonpos (sub_nonpos.mpr aslt.le),neg_sub] at T
    have H:=infiniteAreaStrip_real_triangle hG hn (vmem u hu hu') (vmem s hs hs')
    nlinarith only [N,T,H,E,mul_nonneg Dpos.le ha.le]
  have southUpper(s:AreaUnitInterval)(hs:0<s.val)(hs':s.val<1):
      finiteAreaDistance 1 G infiniteAreaStrip (v s) (0,Real.pi)≤D*(1-s.val):=by
    apply le_of_forall_pos_le_add
    intro e he
    let a:=min ((1-s.val)/2) (e/(M+1))
    have ha:0<a:=lt_min (by linarith) (div_pos he (by positivity))
    have ha':a≤(1-s.val)/2:=min_le_left _ _
    have aslt:s.val<1-a:=by linarith
    let u:AreaUnitInterval:=⟨1-a,by linarith,by linarith⟩
    have hu:0<u.val:=by dsimp[u];linarith
    have hu':u.val<1:=by dsimp[u];linarith
    have E:M*a≤e:=by
      have hA:a*(M+1)≤e:=(le_div_iff₀ (by positivity:0<M+1)).1 (min_le_right _ _)
      linarith
    have N:= (poleSmall u hu hu').2
    change finiteAreaDistance 1 G infiniteAreaStrip (v u) (0,Real.pi)≤M*(1-(1-a)) at N
    rw [show 1-(1-a)=a by ring] at N
    have T:=upper s u hs hs' hu hu'
    change finiteAreaDistance 1 G infiniteAreaStrip (v s) (v u)≤D*|s.val-(1-a)| at T
    rw [abs_of_nonpos (sub_nonpos.mpr aslt.le),neg_sub] at T
    have H:=infiniteAreaStrip_real_triangle hG (vmem s hs hs') (vmem u hu hu') hss
    nlinarith only [N,T,H,E,mul_nonneg Dpos.le ha.le]
  have poleEq(s:AreaUnitInterval)(hs:0<s.val)(hs':s.val<1):
      finiteAreaDistance 1 G infiniteAreaStrip (0,0) (v s)=D*s.val∧
      finiteAreaDistance 1 G infiniteAreaStrip (v s) (0,Real.pi)=D*(1-s.val):=by
    have N:=northUpper s hs hs'
    have S:=southUpper s hs hs'
    have T:=infiniteAreaStrip_real_triangle hG hn (vmem s hs hs') hss
    constructor <;> linarith
  have allPole:finiteAreaDistance 1 G infiniteAreaStrip (0,0) (0,Real.pi)=D:=by
    obtain ⟨A,B⟩:=poleEq areaParameterMidpoint (by norm_num[areaParameterMidpoint]) (by norm_num[areaParameterMidpoint])
    have H:=infiniteAreaStrip_real_triangle hG hn
      (vmem areaParameterMidpoint (by norm_num[areaParameterMidpoint]) (by norm_num[areaParameterMidpoint])) hss
    linarith
  have pairOrdered(s t:AreaUnitInterval)(hs:0<s.val)(hs':s.val<1)(ht:0<t.val)(ht':t.val<1)
      (hst:s.val≤t.val):finiteAreaDistance 1 G infiniteAreaStrip (v s) (v t)=D*|s.val-t.val|:=by
    have H:=upper s t hs hs' ht ht'
    have N:finiteAreaDistance 1 G infiniteAreaStrip (0,0) (v s)=D*s.val:=(poleEq s hs hs').1
    have S:finiteAreaDistance 1 G infiniteAreaStrip (v t) (0,Real.pi)=D*(1-t.val):=(poleEq t ht ht').2
    have A:=infiniteAreaStrip_real_triangle hG hn (vmem s hs hs') hss
    have B:=infiniteAreaStrip_real_triangle hG (vmem s hs hs') (vmem t ht ht') hss
    rw [abs_of_nonpos (sub_nonpos.mpr hst),neg_sub] at H ⊢
    linarith
  refine ⟨dlo,dhi,allPole,?_,?_⟩
  · intro s hs hs'
    obtain ⟨hy0,hyπ,A,B,E,F0⟩:=Bv s hs hs'
    exact ⟨hy0,hyπ,A,B,E,F0,(poleEq s hs hs').1,(poleEq s hs hs').2⟩
  · intro s t hs hs' ht ht'
    rcases le_total s.val t.val with h|h
    · exact pairOrdered s t hs hs' ht ht' h
    · rw [abs_sub_comm]
      have sym:finiteAreaDistance 1 G infiniteAreaStrip (v s) (v t)=
          finiteAreaDistance 1 G infiniteAreaStrip (v t) (v s):=
        congrArg ENNReal.toReal (areaDistance_symm 1 G infiniteAreaStrip (v s) (v t))
      rw [sym]
      exact pairOrdered t s ht ht' hs hs' h

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
end
