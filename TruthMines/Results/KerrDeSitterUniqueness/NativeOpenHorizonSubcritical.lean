/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonBounds

/-! # Actual open-horizon subcritical area

For sequences with fixed cosmological constant and nonzero angular
momentum, bounded physical width and horizon area, a common disk away
from the axes satisfies the genuinely reflected target estimates.
The one-dimensional trace excludes a boundary atom of mass at least
2π. The previously proved local threshold then yields a uniform
two-plus exponential area moment. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology BigOperators Laplacian Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem nativeOpenHorizon_trace (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ)
    {R δ A:ℝ}(_hR:0<R)(_hδ:0<δ)(hsmall:R<δ)(hc:c∈Icc δ (Real.pi-δ))
    (hLeft:S.horizonAreaLeft≤A)(hRight:S.horizonAreaRight≤A):
    IntegrableOn (fun t:ℝ=>Real.exp (nativeOpenHorizonQ S T right c (t•stdBasis 1))) (Ioo (-R) R) ∧
    (∫ t in Ioo (-R) R,Real.exp (nativeOpenHorizonQ S T right c (t•stdBasis 1)))≤A/(2*Real.pi):=by
  let x:ℝ:=if right then Real.pi else 0
  let f:ℝ→ℝ:=fun y=>S.V (x,y)*Real.exp (S.a (x,y))
  let I:=Ioo (-R) R
  let J:=Ioo (c-R) (c+R)
  have hp:J⊆Icc 0 Real.pi:=fun y hy=>⟨by linarith [hy.1,hc.1],by linarith [hy.2,hc.2]⟩
  have hfc:Continuous f:=(V_smooth S).continuous.comp (continuous_const.prodMk continuous_id) |>.mul
    (Real.continuous_exp.comp (S.a_smooth.continuous.comp (continuous_const.prodMk continuous_id)))
  have hfn(y:ℝ)(hy:y∈Icc 0 Real.pi):0≤f y:=by
    unfold f
    exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
      (vProfile_pos S _).le) (Real.exp_nonneg _)
  have hfi:IntegrableOn f (Icc 0 Real.pi):=hfc.continuousOn.integrableOn_compact isCompact_Icc
  have hArea:(∫ y in Icc 0 Real.pi,f y)≤A/(2*Real.pi):=by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le]
    apply (le_div_iff₀ (by positivity:0<2*Real.pi)).2
    cases right
    · change (∫ y in 0..Real.pi,S.V (0,y)*Real.exp (S.a (0,y)))*(2*Real.pi)≤A
      rw [mul_comm]
      exact hLeft
    · change (∫ y in 0..Real.pi,S.V (Real.pi,y)*Real.exp (S.a (Real.pi,y)))*(2*Real.pi)≤A
      rw [mul_comm]
      exact hRight
  have hEmb:MeasurableEmbedding (fun t:ℝ=>c+t):=(Homeomorph.addLeft c).measurableEmbedding
  have hmp:MeasurePreserving (fun t:ℝ=>c+t) volume volume:=measurePreserving_add_left volume c
  have hpre:(fun t:ℝ=>c+t)⁻¹' J=I:=by
    ext t
    simp [J,I]
  have hIt:IntegrableOn (fun t=>f (c+t)) I:=by
    rw [←hpre]
    exact (hmp.integrableOn_comp_preimage hEmb).mpr (hfi.mono_set hp)
  have he(t:ℝ)(ht:t∈I):Real.exp (nativeOpenHorizonQ S T right c (t•stdBasis 1))=f (c+t):=by
    have hy:c+t∈Ioo 0 Real.pi:=⟨by linarith [ht.1,hc.1],by linarith [ht.2,hc.2]⟩
    have H:horizonOrbit S right ((t•stdBasis 1:E₂) 0,c+(t•stdBasis 1:E₂) 1)=(x,c+t):=by
      cases right <;> simp [horizonOrbit,x,stdBasis]
    change Real.exp ((actualTargetBackground S T).q
      (horizonOrbit S right ((t•stdBasis 1:E₂) 0,c+(t•stdBasis 1:E₂) 1)))=_
    rw [H,show (actualTargetBackground S T).q=fun z=>S.a z+Real.log (S.V z) from
      nativeRegularFields_conformalLogField S T]
    have hV:0<S.V (x,c+t):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
    rw [Real.exp_add,Real.exp_log hV]
    exact mul_comm _ _
  refine ⟨hIt.congr_fun (fun t ht=>(he t ht).symm) measurableSet_Ioo,?_⟩
  calc
    _ = ∫ t in I,f (c+t):=setIntegral_congr_fun measurableSet_Ioo he
    _ = ∫ y in J,f y:=by
      rw [←hpre]
      exact hmp.setIntegral_preimage_emb hEmb f J
    _ ≤ ∫ y in Icc 0 Real.pi,f y:=setIntegral_mono_set hfi (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact hfn y hy) hp.eventuallySubset
    _ ≤ _ := hArea

/-- Literal sequence form of the away-axis open-horizon estimate,
including the shared disk input for the axial-field exponential
moment. No interior compactness or derivative bound is assumed. -/
theorem nativeOpenHorizon_subcritical_area {Λ J L A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hL:0<L)(hδ:0<δ)(hδ':δ<Real.pi/2)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(right:ℕ→Bool)(c:ℕ→ℝ)
    (hΛS:∀ n,(S n).Λ=Λ)(hJT:∀ n,(T n).J=J)
    (hwidth:∀ n,(S n).μ*Real.pi≤L)
    (hLeft:∀ n,(S n).horizonAreaLeft≤A)(hRight:∀n,(S n).horizonAreaRight≤A)
    (hc:∀n,c n∈Icc δ (Real.pi-δ)):
    ∃R>0,∃M≥0,∃r∈Ioo (0:ℝ) R,∃s>2,∃B:ℝ,
      (∀ n,
        let p:=nativeOpenHorizonP (S n) (T n) (right n) (c n)
        let q:=nativeOpenHorizonQ (S n) (T n) (right n) (c n)
        ContDiffOn ℝ ∞ p (ball 0 (4*R)) ∧ ContDiffOn ℝ ∞ q (ball 0 (4*R)) ∧
        (∀ z∈ball (0:E₂) (3*R),Δ q z≤0) ∧
        IntegrableOn (fun z=>|p z|) (ball 0 (3*R)) ∧
        IntegrableOn (fun z=>|q z|) (ball 0 (3*R)) ∧
        IntegrableOn (gradSq p) (ball 0 (3*R)) ∧
        (∫ z in ball (0:E₂) (3*R),|p z|)≤M ∧
        (∫ z in ball (0:E₂) (3*R),|q z|)≤M ∧
        (∫ z in ball (0:E₂) (3*R),gradSq p z)≤M) ∧
      ∀ᶠ n in atTop,
        IntegrableOn (fun z=>Real.exp (s*nativeOpenHorizonQ (S n) (T n) (right n) (c n) z))
          (ball 0 r) ∧
        (∫ z in ball (0:E₂) r,Real.exp (s*nativeOpenHorizonQ (S n) (T n) (right n) (c n) z))≤B:=by
  obtain ⟨R,hR,M,hM,H⟩:=nativeOpenHorizon_disk_bounds hΛ hJ hL hδ hδ'
  let p:=fun n=>nativeOpenHorizonP (S n) (T n) (right n) (c n)
  let q:=fun n=>nativeOpenHorizonQ (S n) (T n) (right n) (c n)
  have W(n:ℕ):=H (S n) (T n) (right n) (c n) (hΛS n) (hJT n) (hwidth n) (hc n)
  have hRδ:R<δ:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩:=W 0
    linarith
  have hgood:∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball 0 (4*R)) ∧
      (∀ x∈ball (0:E₂) (3*R),Δ (q n) x≤0) ∧
      (∫ x in ball (0:E₂) (3*R),|q n x|)≤M ∧
      IntegrableOn (fun t:ℝ=>Real.exp (q n (t•stdBasis 1))) (Ioo (-R) R) ∧
      (∫ t in Ioo (-R) R,Real.exp (q n (t•stdBasis 1)))≤A/(2*Real.pi):=
    Eventually.of_forall fun n=>by
      obtain ⟨hp,hq,hl,hip,hiq,hig,hmp,hmq,hmg,hr⟩:=W n
      exact ⟨hq,hl,hmq,nativeOpenHorizon_trace (S n) (T n) (right n) (c n)
        hR hδ hRδ (hc n) (hLeft n) (hRight n)⟩
  obtain ⟨r,hr,s,hs,B,hB⟩:=horizon_subcritical_area_uniform q hR (stdBasis 1)
    (norm_stdBasis 1) hgood
  refine ⟨R,hR,M,hM,r,hr,s,hs,B,?_,hB⟩
  intro n
  obtain ⟨hp,hq,hl,hip,hiq,hig,hmp,hmq,hmg,_⟩:=W n
  exact ⟨hp,hq,hl,hip,hiq,hig,hmp,hmq,hmg⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
