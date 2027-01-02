/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayPhysicalTwistC1Holder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUniformHolderPostcomposition
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAwayPhysicalTwistC1Holder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedDensityC1Holder
import Mathlib.Tactic

/-! Away from the rotation axes the regular twist is the actual raw
twist minus the fixed reference, divided by the positive fourth
power of sine. On a fixed away-axis band this is smooth composition
on a fixed compact target range. Unlike a bound on the raw twist
alone, the derivative estimate below controls the actual regular
profile; no extension of this division to a rotation axis is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped NNReal Topology ContDiff
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem fderiv_eq_curry_one {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    (f:F→ℝ)(z:F):
    continuousMultilinearCurryFin1 ℝ F ℝ (iteratedFDeriv ℝ 1 f z)=fderiv ℝ f z:=by
  ext x
  simp [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]

private theorem fderiv_difference_norm_eq {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    (f:F→ℝ)(x y:F):
    ‖fderiv ℝ f x-fderiv ℝ f y‖=
      ‖iteratedFDeriv ℝ 1 f x-iteratedFDeriv ℝ 1 f y‖:=by
  rw [←fderiv_eq_curry_one f x,←fderiv_eq_curry_one f y,←map_sub,LinearIsometryEquiv.norm_map]

/-- Uniform composition of a signed scalar twist and its actual
angular coordinate. The extension in target space is chosen once,
before the chart or the field; this does not require a bounded
extension of either input field on the entire source plane. -/
theorem awayPhysical_regularTwist_C1_of_raw {J δ r:ℝ}
    (_hδ:0<δ)(_hδπ:δ<Real.pi/2)(hr:0<r)(hrδ:r≤δ/2)(C:ℝ≥0):
    ∃D:ℝ≥0,∀(S:Space)(T:GlobalTwist S),T.J=J→∀(i right:Bool)(c d:ℝ),
      d∈Icc δ (Real.pi-δ)→
      let A:=unitPhysicalChart S i false right false c d∘euclideanPlane
      AwayTwistC1Data (T.Y∘A) r C→
      AwayTwistC1Data ((nativeRegularFields S T).W∘A) r D:=by
  let E:=E₂
  let P:=ℝ×ℝ
  let K:Set P:=Icc (δ/2) (Real.pi-δ/2)×ˢIcc (-(C:ℝ)) (C:ℝ)
  let V:Set P:=Ioo 0 Real.pi×ˢuniv
  let F:P→ℝ:=fun t=>(t.2-referenceTwist J (0,t.1))/(Real.sin t.1)^4
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have hV:IsOpen V:=isOpen_Ioo.prod isOpen_univ
  have hKV:K⊆V:=fun t ht=>⟨⟨by linarith [_hδ,ht.1.1],by linarith [_hδ,_hδπ,ht.1.2]⟩,mem_univ _⟩
  have hF:ContDiffOn ℝ ∞ F V:=by
    have hN:ContDiff ℝ ∞ (fun t:P=>t.2-referenceTwist J (0,t.1)):=
      contDiff_snd.sub ((referenceTwist_smooth J).comp (contDiff_const.prodMk contDiff_fst))
    have hD:ContDiff ℝ ∞ (fun t:P=>(Real.sin t.1)^4):=
      (Real.contDiff_sin.comp contDiff_fst).pow 4
    exact hN.contDiffOn.div hD.contDiffOn (fun t ht=>pow_ne_zero _
      (Real.sin_pos_of_pos_of_lt_pi ht.1.1 ht.1.2).ne')
  obtain ⟨Fext,hFt,hFs,hFe⟩:=exists_compact_smooth_extension hK hV hKV
    (fun p hp=>hF.contDiffAt (hV.mem_nhds hp))
  let FB:BoundedHolder P ℝ 1 (1/3):=BoundedHolder.ofFun Fext
    (hasBoundedHolder_of_compactSupport (by rw [←NNReal.coe_le_coe];norm_num) hFt hFs)
  have hFB:(FB:P→ℝ)=Fext:=BoundedHolder.coe_ofFun _ _
  let B:=2*‖FB‖
  have hB:0≤B:=by dsimp[B];positivity
  have HFB:HolderJetBoundsOn 1 (1/3) B Fext univ:=by
    rw [←hFB];exact HolderJetBoundsOn.ofBoundedHolder FB (by rw [←NNReal.coe_le_coe];norm_num)
  have hFd(t:P):‖fderiv ℝ Fext t‖≤B:=by
    rw [←norm_iteratedFDeriv_one];exact HFB.norm_le 1 le_rfl _ (mem_univ _)
  have hFv(t:P):|Fext t|≤B:=by
    have H:=HFB.norm_le 0 (by omega) t (mem_univ _)
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using H
  have hFh(x y:P):‖fderiv ℝ Fext x-fderiv ℝ Fext y‖≤B*dist x y^(1/3:ℝ):=by
    rw [fderiv_difference_norm_eq]
    simpa using HFB.norm_sub_le 1 le_rfl x (mem_univ _) y (mem_univ _)
  let L:ℝ≥0:=1+C
  let D:ℝ≥0:=⟨B+B*(L:ℝ)+B*(C:ℝ)+B*((L:ℝ)^(1/3:ℝ))*(L:ℝ),by positivity⟩
  refine ⟨D,?_⟩
  intro S T hJ i right c d hd A HY
  let u:E→ℝ:=T.Y∘A
  let W:E→ℝ:=(nativeRegularFields S T).W∘A
  let t:E→ℝ:=fun z=>d+z 1
  let X:E→P:=fun z=>(t z,u z)
  let G:=Fext∘X
  have As:ContDiff ℝ ∞ A:=(unitPhysicalChart_smooth S i false right false c d).comp euclideanPlane.contDiff
  have us:ContDiff ℝ ∞ u:=T.smooth.comp As
  let l:E→L[ℝ]ℝ:=EuclideanSpace.proj (1:Fin 2)
  have htD(z:E):HasFDerivAt t l z:=l.hasFDerivAt.const_add d
  have hs(z:E):HasFDerivAt X (l.prod (fderiv ℝ u z)) z:=
    (htD z).prodMk (us.differentiable (by simp) z).hasFDerivAt
  have hDX(z:E):fderiv ℝ X z=l.prod (fderiv ℝ u z):=(hs z).fderiv
  have hDnorm(z:E)(hz:z∈closedBall 0 r):‖fderiv ℝ X z‖≤(L:ℝ):=by
    rw [hDX]
    apply ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg
    intro x
    change max |l x| |fderiv ℝ u z x|≤_
    apply max_le
    · exact (microscopic_coordinate_abs_le x 1).trans
        (by rw [show (L:ℝ)=1+(C:ℝ) by simp[L]];nlinarith [C.coe_nonneg,norm_nonneg x])
    · exact ((fderiv ℝ u z).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right ((HY.value_gradient z hz).2.trans (by simp[L])) (norm_nonneg _))
  have hDh(x:E)(hx:x∈closedBall 0 r)(y:E)(hy:y∈closedBall 0 r):
      ‖fderiv ℝ X x-fderiv ℝ X y‖≤(C:ℝ)*dist x y^(1/3:ℝ):=by
    have H:=HY.derivative_holder.dist_le hx hy
    have HD:‖fderiv ℝ u x-fderiv ℝ u y‖≤(C:ℝ)*dist x y^(1/3:ℝ):=by
      change dist (fderiv ℝ u x) (fderiv ℝ u y)≤(C:ℝ)*dist x y^((1/3:ℝ≥0):ℝ) at H
      rw [dist_eq_norm] at H
      simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using H
    rw [hDX,hDX]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    change max |l z-l z| |fderiv ℝ u x z-fderiv ℝ u y z|≤_
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    exact ((fderiv ℝ u x-fderiv ℝ u y).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right HD (norm_nonneg _))
  have hLip:LipschitzOnWith L X (closedBall 0 r):=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
      (fun z _=>(hs z).differentiableAt)
      (fun z hz=>by rw [←NNReal.coe_le_coe,coe_nnnorm];exact hDnorm z hz)
      (convex_closedBall _ _)
  have hG(z:E):fderiv ℝ G z=(fderiv ℝ Fext (X z)).comp (fderiv ℝ X z):=
    ((hFt.differentiable (by simp) _).hasFDerivAt.comp z (hs z)).fderiv.trans (by rw [hDX])
  have hTarget(z:E)(hz:z∈closedBall 0 r):X z∈K:=by
    have H:=abs_le.mp (coordinate_abs_le_radius hz 1)
    have hv:=abs_le.mp (HY.value_gradient z hz).1
    change (δ/2≤d+z 1 ∧ d+z 1≤Real.pi-δ/2) ∧ (-(C:ℝ)≤u z ∧ u z≤C)
    exact ⟨⟨by linarith [hd.1,H.1],by linarith [hd.2,H.2]⟩,hv⟩
  have hw_eq(z:E)(hz:z∈closedBall 0 r):W=ᶠ[𝓝 z]G:=by
    have htarget:=hTarget z hz
    have hx:ContinuousAt X z:=(hs z).continuousAt
    have hFn:Fext∘X=ᶠ[𝓝 z]F∘X:=hx.tendsto.eventually (hFe (X z) htarget)
    have hDom:∀ᶠ y in 𝓝 z,t y∈Ioo 0 Real.pi:=
      (htD z).continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds (hKV htarget).1)
    filter_upwards [hFn,hDom] with y hy hyt
    have hA:(A y).2=t y:=by
      change (unitPhysicalChart S i false right false c d (euclideanPlane y)).2=_
      rw [unitPhysicalChart_coords];rfl
    have H:=congrFun (nativeRegularFields_twist S T) (A y)
    change referenceTwist T.J (A y)+(Real.sin (A y).2)^4*(nativeRegularFields S T).W (A y)=T.Y (A y) at H
    rw [hJ,hA] at H
    have href:referenceTwist J (A y)=referenceTwist J (0,t y):=by unfold referenceTwist;rw [hA]
    rw [href] at H
    have hsin:0<Real.sin (t y):=Real.sin_pos_of_pos_of_lt_pi hyt.1 hyt.2
    have hW:W y=F (X y):=by
      change (nativeRegularFields S T).W (A y)=(T.Y (A y)-referenceTwist J (0,t y))/(Real.sin (t y))^4
      apply (eq_div_iff (pow_ne_zero _ hsin.ne')).2
      linarith [show (nativeRegularFields S T).W (A y)*(Real.sin (t y))^4=
        (Real.sin (t y))^4*(nativeRegularFields S T).W (A y) by ring]
    exact hW.trans hy.symm
  refine ⟨?_,?_⟩
  · intro z hz
    have e:=hw_eq z hz
    change |W z|≤(D:ℝ) ∧ ‖fderiv ℝ W z‖≤(D:ℝ)
    rw [e.eq_of_nhds,e.fderiv_eq,hG]
    have hA0:0≤B*(L:ℝ):=mul_nonneg hB L.coe_nonneg
    have hA1:0≤B*(C:ℝ):=mul_nonneg hB C.coe_nonneg
    have hA2:0≤B*(L:ℝ)^(1/3:ℝ)*(L:ℝ):=by positivity
    have hBD:B≤(D:ℝ):=by
      change B≤B+B*(L:ℝ)+B*(C:ℝ)+B*(L:ℝ)^(1/3:ℝ)*(L:ℝ)
      linarith
    have hBL:B*(L:ℝ)≤(D:ℝ):=by
      change B*(L:ℝ)≤B+B*(L:ℝ)+B*(C:ℝ)+B*(L:ℝ)^(1/3:ℝ)*(L:ℝ)
      linarith
    exact ⟨(hFv _).trans hBD, (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hFd _) (hDnorm z hz) (norm_nonneg _) hB).trans hBL)⟩
  · apply holder_of_dist
    intro x hx y hy
    have ex:=hw_eq x hx
    have ey:=hw_eq y hy
    rw [dist_eq_norm,ex.fderiv_eq,ey.fderiv_eq,hG,hG,
      show (fderiv ℝ Fext (X x)).comp (fderiv ℝ X x)-
        (fderiv ℝ Fext (X y)).comp (fderiv ℝ X y)=
        (fderiv ℝ Fext (X x)).comp (fderiv ℝ X x-fderiv ℝ X y)+
          (fderiv ℝ Fext (X x)-fderiv ℝ Fext (X y)).comp (fderiv ℝ X y) by ext z;simp]
    have hDist:dist (X x) (X y)^(1/3:ℝ)≤(L:ℝ)^(1/3:ℝ)*dist x y^(1/3:ℝ):=by
      rw [←Real.mul_rpow L.coe_nonneg dist_nonneg]
      exact Real.rpow_le_rpow dist_nonneg (hLip.dist_le_mul x hx y hy) (by norm_num)
    have hFdiff:‖fderiv ℝ Fext (X x)-fderiv ℝ Fext (X y)‖≤
        B*((L:ℝ)^(1/3:ℝ)*dist x y^(1/3:ℝ)):=
      (hFh _ _).trans (mul_le_mul_of_nonneg_left hDist hB)
    have h1:‖(fderiv ℝ Fext (X x)).comp (fderiv ℝ X x-fderiv ℝ X y)‖≤
        B*((C:ℝ)*dist x y^(1/3:ℝ)):=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hFd _) (hDh x hx y hy) (norm_nonneg _) hB)
    have h2:‖(fderiv ℝ Fext (X x)-fderiv ℝ Fext (X y)).comp (fderiv ℝ X y)‖≤
        B*((L:ℝ)^(1/3:ℝ)*dist x y^(1/3:ℝ))*(L:ℝ):=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hFdiff (hDnorm y hy) (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have H:0≤dist x y^(1/3:ℝ):=Real.rpow_nonneg dist_nonneg _
    change _≤(B+B*(L:ℝ)+B*(C:ℝ)+B*(L:ℝ)^(1/3:ℝ)*(L:ℝ))*dist x y^(1/3:ℝ)
    nlinarith only [mul_nonneg hB H,mul_nonneg (mul_nonneg hB L.coe_nonneg) H]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
