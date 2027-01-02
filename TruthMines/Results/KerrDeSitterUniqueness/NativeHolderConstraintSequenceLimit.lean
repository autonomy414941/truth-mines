/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroChartCompactExtraction
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRegularConstraint
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannAxisJets
import Mathlib.Tactic

/-! The actual regularized corner constraint persists under strong
convergence of the native Holder chart and reciprocal modulus.
All derivatives used here are the ordinary bounded linear
directional derivative maps on genuine Holder functions. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open Set Filter
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.TimeScale

/-- Strong convergence in the native Holder norm gives genuine
pointwise orbital derivative convergence through order two. -/
theorem orbitJetLimit_of_holder_tendsto {m:ℕ}{α:ℝ≥0}
    (u:ℕ→EvenPeriodic2 (m+2) α)(v:EvenPeriodic2 (m+2) α)
    (h:Tendsto u atTop (𝓝 v))(p:OrbitPlane):
    OrbitJetLimit (fun n=>(u n:OrbitPlane→ℝ)) v p:=by
  have hV:Tendsto (fun n=>(u n).val) atTop (𝓝 v.val):=
    continuous_subtype_val.continuousAt.tendsto.comp h
  have hc(n:ℕ):ContDiff ℝ 2 (u n:OrbitPlane→ℝ):=
    (u n).contDiff.of_le (by exact_mod_cast (show 2≤m+2 by omega))
  have hv:ContDiff ℝ 2 (v:OrbitPlane→ℝ):=
    v.contDiff.of_le (by exact_mod_cast (show 2≤m+2 by omega))
  refine ⟨hc,hv,?_,?_,?_⟩
  · exact (BoundedHolder.evalCLM p).continuous.continuousAt.tendsto.comp hV
  · intro i
    let L:BoundedHolder OrbitPlane ℝ (m+2) α→L[ℝ]BoundedHolder OrbitPlane ℝ (m+1) α:=
      BoundedHolder.directionalCLM (planarBasis i)
    have H:=((BoundedHolder.evalCLM p).continuous.comp L.continuous).continuousAt.tendsto.comp hV
    simpa only [Function.comp_def,L,BoundedHolder.evalCLM_apply,BoundedHolder.directionalCLM_apply,
      orbD,EvenPeriodic2.coe_val] using H
  · intro i j
    let L:BoundedHolder OrbitPlane ℝ (m+2) α→L[ℝ]BoundedHolder OrbitPlane ℝ (m+1) α:=
      BoundedHolder.directionalCLM (planarBasis j)
    let M:BoundedHolder OrbitPlane ℝ (m+1) α→L[ℝ]BoundedHolder OrbitPlane ℝ m α:=
      BoundedHolder.directionalCLM (planarBasis i)
    have H:=((BoundedHolder.evalCLM p).continuous.comp (M.continuous.comp L.continuous)).continuousAt.tendsto.comp hV
    have he(w:EvenPeriodic2 (m+2) α):
        (BoundedHolder.evalCLM p) (M (L w.val))=orbD i (orbD j w) p:=by
      have e:(L w.val:OrbitPlane→ℝ)=orbD j w:=by
        funext q
        simp only [L,BoundedHolder.directionalCLM_apply,orbD,EvenPeriodic2.coe_val]
      simp only [BoundedHolder.evalCLM_apply,M,BoundedHolder.directionalCLM_apply,e,orbD]
    simpa only [Function.comp_def,he] using H

def chartTrial {m:ℕ}{α:ℝ≥0}(u:Fin 4→EvenPeriodic2 (m+2) α):FiniteRegularTrialFields m α:=
  ⟨u 0,u 1,u 2,u 3⟩

/-- For the literal finite constraint, variable reciprocal modulus
and all four true field jets pass to the limit. -/
theorem chartConstraint_tendsto {m:ℕ}{α:ℝ≥0}
    (u:ℕ→Fin 4→EvenPeriodic2 (m+2) α)(v:Fin 4→EvenPeriodic2 (m+2) α)
    (k:ℕ→ℝ)(k0 J:ℝ)(hu:Tendsto u atTop (𝓝 v))(hk:Tendsto k atTop (𝓝 k0))(p:OrbitPlane):
    Tendsto (fun n=>(chartTrial (u n)).regularConstraint (k n)⁻¹ J p) atTop
      (𝓝 ((chartTrial v).regularConstraint k0⁻¹ J p)):=by
  let A:=fun n=>chartTrial (u n)
  let F:=chartTrial v
  have hj(i:Fin 4):OrbitJetLimit (fun n=>(u n i:OrbitPlane→ℝ)) (v i) p:=
    orbitJetLimit_of_holder_tendsto (fun n=>u n i) (v i)
      ((continuous_apply i).continuousAt.tendsto.comp hu) p
  have r:OrbitJetLimit (fun n=>(A n).r) F.r p:=hj 0
  have a:OrbitJetLimit (fun n=>(A n).a) F.a p:=hj 1
  have b:OrbitJetLimit (fun n=>(A n).b) F.b p:=hj 2
  have W:OrbitJetLimit (fun n=>(A n).W) F.W p:=hj 3
  have H:OrbitJetLimit (fun n=>(A n).H) F.H p:=
    (OrbitJetLimit.fixed (Real.contDiff_sin.comp contDiff_fst)).mul r.exp
  have ρ:OrbitJetLimit (fun n=>(A n).rho) F.rho p:=
    (OrbitJetLimit.fixed (Real.contDiff_sin.comp contDiff_snd)).mul H
  have e:Tendsto (fun n=>Real.exp (-2*(A n).a p)) atTop (𝓝 (Real.exp (-2*F.a p))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (a.value.const_mul (-2))
  have X:Tendsto (fun n=>(A n).Bx p) atTop (𝓝 (F.Bx p)):=
    ((e.const_mul (1/2:ℝ)).mul_const ((Real.sin p.2)^2)).mul (W.first 0)
  have polar:Tendsto (fun n=>twistRegularPolar J (A n).W p) atTop
      (𝓝 (twistRegularPolar J F.W p)):=
    (tendsto_const_nhds.add (W.value.const_mul (4*Real.cos p.2))).add
      ((W.first 1).const_mul (Real.sin p.2))
  have Y:Tendsto (fun n=>(A n).By J p) atTop (𝓝 (F.By J p)):=
    ((e.const_mul (1/2:ℝ)).mul_const (Real.sin p.2)).mul polar
  have k2:=hk.pow 2
  have Re:Tendsto (fun n=>(A n).constraintRe4 (k n)⁻¹ J p) atTop
      (𝓝 (F.constraintRe4 k0⁻¹ J p)):=by
    unfold FiniteRegularTrialFields.constraintRe4
    simp only [inv_inv]
    have H1:=k2.mul (ρ.second 0 0)
    have H2:=ρ.second 1 1
    have H3:=((k2.const_mul 2).mul (ρ.first 0)).mul ((a.first 0).add (b.first 0))
    have H4:=(ρ.first 1).const_mul 2 |>.mul ((a.first 1).add (b.first 1))
    have H5:=(ρ.value.const_mul 2).mul ((k2.mul ((a.first 0).pow 2)).sub ((a.first 1).pow 2))
    have H6:=((H.value.const_mul 2).mul_const (Real.cos p.2)).mul ((r.first 1).sub ((a.first 1).const_mul 2))
    have H7:=(ρ.value.const_mul 2).mul ((k2.mul (X.pow 2)).sub (Y.pow 2))
    exact ((((((H1.sub H2).sub H3).add H4).add H5).add H6).add H7)
  have Im:Tendsto (fun n=>(A n).constraintIm4 (k n)⁻¹ J p) atTop
      (𝓝 (F.constraintIm4 k0⁻¹ J p)):=by
    unfold FiniteRegularTrialFields.constraintIm4
    simp only [inv_inv]
    have H1:=(H.second 0 1).const_mul (Real.sin p.2)
    have H2:=(ρ.first 0).mul ((a.first 1).add (b.first 1))
    have H3:=(ρ.first 1).mul ((a.first 0).add (b.first 0))
    have H4:=(ρ.value.const_mul 2).mul (((a.first 0).mul (a.first 1)).add (X.mul Y))
    have H5:=((H.value.const_mul 2).mul_const (Real.cos p.2)).mul (a.first 0)
    exact (hk.const_mul (-2)).mul ((((H1.sub H2).sub H3).add H4).add H5)
  have hRe:=Complex.continuous_ofReal.continuousAt.tendsto.comp (Re.div_const 4)
  have hIm:=Complex.continuous_ofReal.continuousAt.tendsto.comp (Im.div_const 4)
  exact hRe.add (hIm.const_mul Complex.I)

/-- The literal finite constraint of actual native fields equals
the smooth regular constraint, hence vanishes on the closed chart. -/
theorem nativeChart_constraint_zero {m:ℕ}{α:ℝ≥0}(ha:α≤1)(S:Space)(T:GlobalTwist S)
    (p:OrbitPlane)(hp:p∈closedOrbitRect2):
    (chartTrial (m:=m) (nativeHolderFields ha S T)).regularConstraint S.μ T.J p=0:=by
  let F:=nativeRegularFields S T
  let G:=chartTrial (m:=m) (nativeHolderFields ha S T)
  have hr:(G.r:OrbitPlane→ℝ)=F.r:=funext
    (fun q=>(nativeHolderFields_values (n:=m+2) ha S T q).1)
  have ha':(G.a:OrbitPlane→ℝ)=F.a:=funext
    (fun q=>(nativeHolderFields_values (n:=m+2) ha S T q).2.1)
  have hb:(G.b:OrbitPlane→ℝ)=F.b:=funext
    (fun q=>(nativeHolderFields_values (n:=m+2) ha S T q).2.2.1)
  have hW:(G.W:OrbitPlane→ℝ)=F.W:=funext
    (fun q=>(nativeHolderFields_values (n:=m+2) ha S T q).2.2.2)
  have hH:G.H=F.H:=by funext q;simp only [FiniteRegularTrialFields.H,RegularTrialFields.H,hr]
  have hρ:G.rho=F.rho:=by funext q;simp only [FiniteRegularTrialFields.rho,RegularTrialFields.rho,hH]
  have hEq:G.regularConstraint S.μ T.J p=F.regularConstraint S.μ T.J p:=by
    simp only [FiniteRegularTrialFields.regularConstraint,FiniteRegularTrialFields.constraintRe4,
      FiniteRegularTrialFields.constraintIm4,FiniteRegularTrialFields.H,FiniteRegularTrialFields.rho,
      FiniteRegularTrialFields.Bx,FiniteRegularTrialFields.By,hr,ha',hb,hW,
      RegularTrialFields.regularConstraint,RegularTrialFields.constraintRe4,
      RegularTrialFields.constraintIm4,RegularTrialFields.H,RegularTrialFields.rho,
      RegularTrialFields.Bx,RegularTrialFields.By]
    rw [hρ,hH]
  have h0:EqOn (F.regularConstraint S.μ T.J) (fun _=>0) Exterior:=
    fun q hq=>BusemannTarget.nativeRegularConstraint_exterior_zero S T hq
  have H:=h0.closure (F.regularConstraint_smooth S.μ T.J).continuous continuous_const
  rw [Transition.exterior_closure] at H
  exact hEq.trans (H hp)

end TruthMines.Results.KerrDeSitterUniqueness.TimeScale
end
