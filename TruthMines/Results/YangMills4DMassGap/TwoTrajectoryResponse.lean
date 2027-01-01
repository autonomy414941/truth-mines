/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoTrajectoryWilson
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Intensive response for actual retained Wilson boxes

The action and its parameter derivative are true functions on the
finite gauge configuration spaces with product Haar measure. In
accordance with the source, differentiation under the integral is
an explicit valid-interchange hypothesis; the logarithmic
derivative and its volume cancellation are proved, not assumed.
The volume-uniform comparison between the resulting two intensive
responses remains an independent finite-volume estimate.
-/

@[expose] public noncomputable section
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open TruthMines.Results.YangMills4DMassGap.TwoSeam
namespace TruthMines.Results.YangMills4DMassGap.TwoTrajectory

def pathPartition {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(S:ℝ→Ω→ℝ)(t:ℝ):ℝ:=
  ∫ x, Real.exp (-S t x) ∂μ

def pathScoreIntegral {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(S Sd:ℝ→Ω→ℝ)(t:ℝ):ℝ:=
  ∫ x, Sd t x*Real.exp (-S t x) ∂μ

structure ActionPath {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω) where
  action : ℝ→Ω→ℝ
  actionRate : ℝ→Ω→ℝ
  action_derivative : ∀ t∈Icc (0:ℝ) 1,∀ x,HasDerivAt (fun t=>action t x) (actionRate t x) t
  weight_integrable : ∀ t∈Icc (0:ℝ) 1,Integrable (fun x=>Real.exp (-action t x)) μ
  score_integrable : ∀ t∈Icc (0:ℝ) 1,Integrable (fun x=>actionRate t x*Real.exp (-action t x)) μ
  partition_pos : ∀ t∈Icc (0:ℝ) 1,0<pathPartition μ action t
  derivative_under_integral : ∀ t∈Icc (0:ℝ) 1,HasDerivAt (pathPartition μ action)
    (-pathScoreIntegral μ action actionRate t) t

variable {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}

def ActionPath.Z (P:ActionPath μ):ℝ→ℝ:=pathPartition μ P.action

def ActionPath.intensive (P:ActionPath μ)(V:ℝ)(t:ℝ):ℝ:=
  pathScoreIntegral μ P.action P.actionRate t/(P.Z t*V)

theorem ActionPath.log_hasDerivAt (P:ActionPath μ){V t:ℝ}(hV:0<V)
    (ht:t∈Icc (0:ℝ) 1):
    HasDerivAt (Real.log∘P.Z) (-V*P.intensive V t) t:=by
  have hp:P.Z t≠0:=(P.partition_pos t ht).ne'
  have h:= (Real.hasDerivAt_log hp).comp t (P.derivative_under_integral t ht)
  convert h using 1
  unfold ActionPath.intensive
  field_simp [hV.ne',hp]

def retainedShortLengths (p:ℕ):Fin 4→ℕ:=
  Fin.cons (dyadicSide p) (twoBoxStage (dyadicSide p) 0)

def retainedDoubleLengths (p:ℕ):Fin 4→ℕ:=
  Fin.cons (2*dyadicSide p) (twoBoxStage (dyadicSide p) 0)

instance retainedShortLengths_neZero (p:ℕ)(i:Fin 4):NeZero (retainedShortLengths p i):=by
  refine Fin.cases ?_ (fun j=>?_) i
  · unfold retainedShortLengths;simp only [Fin.cons_zero];infer_instance
  · unfold retainedShortLengths;simp only [Fin.cons_succ];infer_instance

instance retainedDoubleLengths_neZero (p:ℕ)(i:Fin 4):NeZero (retainedDoubleLengths p i):=by
  refine Fin.cases ?_ (fun j=>?_) i
  · unfold retainedDoubleLengths;simp only [Fin.cons_zero];infer_instance
  · unfold retainedDoubleLengths;simp only [Fin.cons_succ];infer_instance

/-- The normalization is by the actual number of torus sites. -/
theorem retainedShort_volume (p:ℕ):
    (Fintype.card (Site4D (retainedShortLengths p)):ℝ)=shortVolume (dyadicSide p):=by
  unfold retainedShortLengths shortVolume
  exact_mod_cast TruthMines.Results.YangMills4DMassGap.CommonLocalGas.card_shortCoarseSites (dyadicSide p)

theorem retainedDouble_volume (p:ℕ):
    (Fintype.card (Site4D (retainedDoubleLengths p)):ℝ)=doubleVolume (dyadicSide p):=by
  unfold retainedDoubleLengths doubleVolume
  exact_mod_cast TruthMines.Results.YangMills4DMassGap.CommonLocalGas.card_doubleCoarseSites (dyadicSide p)

variable {beta:ℕ→ℝ}{hbeta:∀n,0≤beta n}

/-- The original short and doubled retained configurations at
each p, with their own actual local action and intensive response. -/
structure ResponseInterpolation (W:RetainedWilsonTrajectory beta hbeta) where
  shortPath : ∀ _n p:ℕ, ActionPath (configHaar 2 (retainedShortLengths p))
  doublePath : ∀ _n p:ℕ, ActionPath (configHaar 2 (retainedDoubleLengths p))
  short_zero : ∀ n p,(shortPath n p).Z 0=W.short n p
  short_one : ∀ n p,(shortPath n p).Z 1=W.short (n+1) p
  double_zero : ∀ n p,(doublePath n p).Z 0=W.double n p
  double_one : ∀ n p,(doublePath n p).Z 1=W.double (n+1) p

variable {W:RetainedWilsonTrajectory beta hbeta}

def ResponseInterpolation.Ds (P:ResponseInterpolation W)(n p:ℕ)(t:ℝ):ℝ:=
  (P.shortPath n p).intensive (shortVolume (dyadicSide p)) t

def ResponseInterpolation.Dd (P:ResponseInterpolation W)(n p:ℕ)(t:ℝ):ℝ:=
  (P.doublePath n p).intensive (doubleVolume (dyadicSide p)) t

def ResponseInterpolation.F (P:ResponseInterpolation W)(n p:ℕ)(t:ℝ):ℝ:=
  2*Real.log ((P.shortPath n p).Z t)-Real.log ((P.doublePath n p).Z t)

theorem ResponseInterpolation.F_zero (P:ResponseInterpolation W)(n p:ℕ):
    P.F n p 0=W.defect n p:=by unfold F RetainedWilsonTrajectory.defect;rw [P.short_zero,P.double_zero]

theorem ResponseInterpolation.F_one (P:ResponseInterpolation W)(n p:ℕ):
    P.F n p 1=W.defect (n+1) p:=by unfold F RetainedWilsonTrajectory.defect;rw [P.short_one,P.double_one]

theorem ResponseInterpolation.defect_hasDerivAt (P:ResponseInterpolation W)(n p:ℕ)
    {t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    HasDerivAt (P.F n p) (16*(dyadicSide p:ℝ)^4*(P.Dd n p t-P.Ds n p t)) t:=by
  have hz:0<(dyadicSide p:ℝ):=by exact_mod_cast dyadicSide_pos p
  have hs:0<shortVolume (dyadicSide p):=by unfold shortVolume;positivity
  have hd:0<doubleVolume (dyadicSide p):=by unfold doubleVolume;positivity
  have H:=((P.shortPath n p).log_hasDerivAt hs ht).const_mul (2:ℝ)
  have G:=(P.doublePath n p).log_hasDerivAt hd ht
  convert H.sub G using 1
  · rfl
  · unfold Ds Dd shortVolume doubleVolume
    ring

/-- Definition 8.1, the genuine difference of intensive Gibbs
action rates, with the finite-size factor L_p^-4 explicit. -/
def UniformResponse (P:ResponseInterpolation W)(H:ℝ)(eta:ℕ→ℝ):Prop:=
  ∀ n p t,t∈Icc (0:ℝ) 1→|P.Ds n p t-P.Dd n p t|≤H*eta n/(dyadicSide p:ℝ)^4

theorem response_step_bound (P:ResponseInterpolation W)(eta:ℕ→ℝ){H:ℝ}
    (hresponse:UniformResponse P H eta)(n p:ℕ):
    |W.defect (n+1) p-W.defect n p|≤16*H*eta n:=by
  have hb(t:ℝ)(ht:t∈Ico (0:ℝ) 1):‖16*(dyadicSide p:ℝ)^4*(P.Dd n p t-P.Ds n p t)‖≤16*H*eta n:=by
    have hz:0<(dyadicSide p:ℝ):=by exact_mod_cast dyadicSide_pos p
    have hpos:0<(dyadicSide p:ℝ)^4:=by positivity
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤16*(dyadicSide p:ℝ)^4),abs_sub_comm]
    calc
      _≤16*(dyadicSide p:ℝ)^4*(H*eta n/(dyadicSide p:ℝ)^4):=
        mul_le_mul_of_nonneg_left (hresponse n p t ⟨ht.1,ht.2.le⟩) (by positivity)
      _=_:=by field_simp [hz.ne',hpos.ne']
  have h:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=P.F n p) (f':=fun t=>16*(dyadicSide p:ℝ)^4*(P.Dd n p t-P.Ds n p t))
    (fun t ht=>(P.defect_hasDerivAt n p ht).hasDerivWithinAt) hb
  simpa only [Real.norm_eq_abs,P.F_zero,P.F_one] using h

/-- Theorem 8.2 applied to the true action interpolation and exact
bare Wilson identities, rather than postulating a defect bound. -/
theorem response_Wilson_bridge (P:ResponseInterpolation W)(k:ℕ→ℕ)
    (hW:BareWilsonCrossover beta hbeta k)(eta:ℕ→ℝ){H:ℝ}
    (hH:0≤H)(heta:∀ n,0≤eta n)(hs:Summable eta)
    (hresponse:UniformResponse P H eta)(m:ℕ)(hbudget:16*H*(∑' i:ℕ,eta (m+i))≤(47/1000:ℝ)):
    doubleTailSup W.defect m (k m-m)<(59/1000:ℝ) ∧
      (∀ N0,∃ p0,tailSup W.defect N0 p0<(59/1000:ℝ)) ∧
      ∀ N0,Tendsto (fun p=>tailSup W.defect N0 p) atTop (𝓝 0):=by
  have hw:=retained_fixedWilsonCrossover W k hW
  have hstep:=response_step_bound P eta hresponse
  have h:=uniform_response_crossover eta hH heta hs hw hstep m hbudget
  exact ⟨h.1,h.2,response_uniform_vanishing _ _ eta W.defect_nonneg hw hH heta hs hstep⟩

/-- Theorem 9.2, with the matching of the scalar two-loop defect
into the marginal coordinate included explicitly. -/
theorem twoTrajectory_Wilson_bridge (P:ResponseInterpolation W)(k:ℕ→ℕ)
    (hW:BareWilsonCrossover beta hbeta k)(u v:ℕ→ℕ→ℝ)
    {a d D Cbeta Dmatch D1 c b K rho H:ℝ}
    (hD:0≤D)(hCb:0≤Cbeta)(hDm:0≤Dmatch)(hD1:0≤D1)
    (hc:0≤c)(hb:0≤b)(hK:0≤K)(hrho:0<rho)(hrho1:rho<1)(hH:0≤H)
    (hbare:∀ n,|beta (n+1)-(beta n+a+d/beta n)|≤D/((n:ℝ)+1)^2)
    (hmatch:∀ n,u n n≤Cbeta*|beta (n+1)-(beta n+a+d/beta n)|+Dmatch/((n:ℝ)+1)^2)
    (hu:∀ n j,j≤n→0≤u n j)(hv:∀ n j,j≤n→0≤v n j)
    (hv0:∀ n,v n n≤D1)
    (hstepU:∀ n j,j<n→u n j≤(1+c/((j:ℝ)+2)^2)*u n (j+1)+b/((j:ℝ)+2)^2*v n (j+1))
    (hstepV:∀ n j,j<n→v n j≤rho*v n (j+1)+K*u n (j+1))
    (hresponse:UniformResponse P H (fun n=>u n 0+v n 0))
    (m:ℕ)(hm:1≤m)
    (hbudget:16*H*(trajectoryConstant (Cbeta*D+Dmatch) D1 c b K rho/(m:ℝ)+D1*rho^m/(1-rho))≤(47/1000:ℝ)):
    doubleTailSup W.defect m (k m-m)<(59/1000:ℝ) ∧
      (∀ N0,∃ p0,tailSup W.defect N0 p0<(59/1000:ℝ)) ∧
      ∀ N0,Tendsto (fun p=>tailSup W.defect N0 p) atTop (𝓝 0):=by
  have hinit(n:ℕ):u n n≤(Cbeta*D+Dmatch)/((n:ℝ)+1)^2:=by
    calc
      _≤Cbeta*|beta (n+1)-(beta n+a+d/beta n)|+Dmatch/((n:ℝ)+1)^2:=hmatch n
      _≤Cbeta*(D/((n:ℝ)+1)^2)+Dmatch/((n:ℝ)+1)^2:=
        add_le_add (mul_le_mul_of_nonneg_left (hbare n) hCb) le_rfl
      _=_:=by ring
  have h:=twoTrajectory_contraction u v (show 0≤Cbeta*D+Dmatch by positivity) hD1 hc hb hK hrho hrho1 hu hv hinit hv0 hstepU hstepV
  dsimp at h
  apply response_Wilson_bridge P k hW _ hH (fun n=>add_nonneg (hu n 0 (Nat.zero_le _)) (hv n 0 (Nat.zero_le _))) h.2.1 hresponse m
  exact (mul_le_mul_of_nonneg_left (h.2.2 m hm) (by positivity)).trans hbudget

/-- Every limit of genuine positive L¹ density pairs has the
same upper bound as the corresponding uniform tail; precompactness
gives the attained maximum of the original retained defects.
This is the compact-family conclusion (9.11), not an asserted
joint physical continuum limit. -/
theorem terminal_maximum_vanishing (P:ResponseInterpolation W)(k:ℕ→ℕ)
    (hW:BareWilsonCrossover beta hbeta k)(eta:ℕ→ℝ){H:ℝ}
    (hH:0≤H)(heta:∀ n,0≤eta n)(hs:Summable eta)(hresponse:UniformResponse P H eta)
    (bank:∀ p:ℕ,ℕ→DensityPair (configHaar 2 (retainedShortLengths p)) (configHaar 2 (retainedDoubleLengths p)))
    (hbank:∀ p,SimultaneousPrecompact (bank p))
    (hidentity:∀ p n,(bank p n).defect=W.defect n p):
    ∃ M:ℕ→ℝ,(∀ p,IsGreatest {r:ℝ|∃ Q,SimultaneousLimit (bank p) Q ∧ r=Q.defect} (M p)) ∧
      Tendsto M atTop (𝓝 0):=by
  let M:=fun p=>limsup (fun n=>(bank p n).defect) atTop
  have hM(p:ℕ):IsGreatest {r:ℝ|∃ Q,SimultaneousLimit (bank p) Q ∧ r=Q.defect} (M p):=
    simultaneous_limsup_isGreatest (bank p) (hbank p)
  have hstep:=response_step_bound P eta hresponse
  have hlim:=response_uniform_vanishing W.defect (fun n=>k n-n) eta W.defect_nonneg
    (retained_fixedWilsonCrossover W k hW) hH heta hs hstep 0
  have hB(p:ℕ):BddAbove ((fun N=>W.defect N p) '' Ici 0):=by
    refine ⟨W.defect 0 p+16*H*(∑' i:ℕ,eta (0+i)),?_⟩
    rintro x ⟨N,hN,rfl⟩
    have H':=uniform_increment_bound W.defect eta hH heta hs hstep (Nat.zero_le N) p
    linarith [le_abs_self (W.defect N p-W.defect 0 p)]
  have hMb(p:ℕ):0≤M p ∧ M p≤tailSup W.defect 0 p:=by
    obtain ⟨Q,hQ,hEq⟩:=(hM p).1
    obtain ⟨φ,hφ,hL⟩:=hQ
    have hh:=hL.defect_tendsto
    rw [←hEq] at hh
    have hEq'(n:ℕ):(bank p (φ n)).defect=W.defect (φ n) p:=hidentity p _
    have ht:Tendsto (fun n=>W.defect (φ n) p) atTop (𝓝 (M p)):=by simpa only [Function.comp_def,hEq'] using hh
    refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_,?_⟩
    · exact Eventually.of_forall fun n=>W.defect_nonneg (φ n) p
    · apply le_of_tendsto ht
      exact Eventually.of_forall fun n=>le_csSup (hB p)
        (Set.mem_image_of_mem _ (Set.mem_Ici.mpr (Nat.zero_le (φ n))))
  exact ⟨M,hM,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun p=>(hMb p).1) (Eventually.of_forall fun p=>(hMb p).2)⟩


/-- The full conclusion of Theorem 9.2, on the same actual
retained partition families and their simultaneous L¹ accumulation
sets. In particular the fixed-box maxima vanish with the box scale.
-/
theorem twoTrajectory_Wilson_terminal_bridge (P:ResponseInterpolation W)(k:ℕ→ℕ)
    (hW:BareWilsonCrossover beta hbeta k)(u v:ℕ→ℕ→ℝ)
    {a d D Cbeta Dmatch D1 c b K rho H:ℝ}
    (hD:0≤D)(hCb:0≤Cbeta)(hDm:0≤Dmatch)(hD1:0≤D1)
    (hc:0≤c)(hb:0≤b)(hK:0≤K)(hrho:0<rho)(hrho1:rho<1)(hH:0≤H)
    (hbare:∀ n,|beta (n+1)-(beta n+a+d/beta n)|≤D/((n:ℝ)+1)^2)
    (hmatch:∀ n,u n n≤Cbeta*|beta (n+1)-(beta n+a+d/beta n)|+Dmatch/((n:ℝ)+1)^2)
    (hu:∀ n j,j≤n→0≤u n j)(hv:∀ n j,j≤n→0≤v n j)
    (hv0:∀ n,v n n≤D1)
    (hstepU:∀ n j,j<n→u n j≤(1+c/((j:ℝ)+2)^2)*u n (j+1)+b/((j:ℝ)+2)^2*v n (j+1))
    (hstepV:∀ n j,j<n→v n j≤rho*v n (j+1)+K*u n (j+1))
    (hresponse:UniformResponse P H (fun n=>u n 0+v n 0))
    (m:ℕ)(hm:1≤m)
    (hbudget:16*H*(trajectoryConstant (Cbeta*D+Dmatch) D1 c b K rho/(m:ℝ)+D1*rho^m/(1-rho))≤(47/1000:ℝ))
    (bank:∀ p:ℕ,ℕ→DensityPair (configHaar 2 (retainedShortLengths p)) (configHaar 2 (retainedDoubleLengths p)))
    (hbank:∀ p,SimultaneousPrecompact (bank p))
    (hidentity:∀ p n,(bank p n).defect=W.defect n p):
    doubleTailSup W.defect m (k m-m)<(59/1000:ℝ) ∧
      (∀ N0,∃ p0,tailSup W.defect N0 p0<(59/1000:ℝ)) ∧
      ∃ M:ℕ→ℝ,(∀ p,IsGreatest {r:ℝ|∃ Q,SimultaneousLimit (bank p) Q ∧ r=Q.defect} (M p)) ∧
        Tendsto M atTop (𝓝 0):=by
  have h:=twoTrajectory_Wilson_bridge P k hW u v hD hCb hDm hD1 hc hb hK hrho hrho1 hH hbare hmatch hu hv hv0 hstepU hstepV hresponse m hm hbudget
  have hinit(n:ℕ):u n n≤(Cbeta*D+Dmatch)/((n:ℝ)+1)^2:=by
    calc
      _≤Cbeta*|beta (n+1)-(beta n+a+d/beta n)|+Dmatch/((n:ℝ)+1)^2:=hmatch n
      _≤Cbeta*(D/((n:ℝ)+1)^2)+Dmatch/((n:ℝ)+1)^2:=
        add_le_add (mul_le_mul_of_nonneg_left (hbare n) hCb) le_rfl
      _=_:=by ring
  have hs:Summable (fun n=>u n 0+v n 0):=
    (twoTrajectory_contraction u v (show 0≤Cbeta*D+Dmatch by positivity) hD1 hc hb hK hrho hrho1 hu hv hinit hv0 hstepU hstepV).2.1
  exact ⟨h.1,h.2.1,terminal_maximum_vanishing P k hW _ hH
    (fun n=>add_nonneg (hu n 0 (Nat.zero_le _)) (hv n 0 (Nat.zero_le _))) hs hresponse bank hbank hidentity⟩

end TruthMines.Results.YangMills4DMassGap.TwoTrajectory
end
