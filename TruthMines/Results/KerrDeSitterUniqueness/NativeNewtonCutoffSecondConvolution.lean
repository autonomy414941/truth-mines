/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonHigherKernelBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonPotentialC1
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonHigherKernelBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonPotentialC1
import Mathlib.Tactic

/-! # Genuine differentiated smooth Newton cutoff convolutions

For a fixed positive puncture radius the kernel and its first two
derivatives are bounded. Actual dominated Fréchet differentiation
therefore identifies the derivative of every gradient coordinate
of the cutoff convolution. The uncut gradient is the uniform
limit, with the true compact radial first derivative defect.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

local instance cutoffFirstNorm (n:ℕ):NormedAddCommGroup (E n→L[ℝ]ℝ):=
  ContinuousLinearMap.toNormedAddCommGroup
local instance cutoffFirstSpace (n:ℕ):NormedSpace ℝ (E n→L[ℝ]ℝ):=
  ContinuousLinearMap.toNormedSpace

private theorem cutoff_fixed_hessian_bounded {n:ℕ}(hn:3≤n){ε:ℝ}(hε:0<ε):
    ∃M≥0,∀x:E n,‖fderiv ℝ (fderiv ℝ (cutGamma ε)) x‖≤M:=by
  obtain ⟨C,hC,HC⟩:=cutGamma_hessian_norm_bound hn
  let H:=fderiv ℝ (fderiv ℝ (cutGamma (n:=n) ε))
  have hc:Continuous H:=(((cutGamma_smooth (n:=n) hε).fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuous
  have hOp:Continuous (fun L:E n→L[ℝ]E n→L[ℝ]ℝ=>‖L‖):=@continuous_norm _ inferInstance
  have hNorm:Continuous (fun x:E n=>‖H x‖):=hOp.comp hc
  obtain ⟨M,hM⟩:=(isCompact_closedBall (0:E n) 1).exists_bound_of_continuousOn hNorm.continuousOn
  refine ⟨max C (max M 0),le_trans hC (le_max_left _ _),?_⟩
  intro x
  by_cases hx:x∈closedBall (0:E n) 1
  · have J:=hM x hx
    rw [Real.norm_of_nonneg (norm_nonneg (H x))] at J
    exact J.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hR:1<‖x‖:=by simpa [mem_closedBall,dist_zero_right,not_le] using hx
    have hne:x≠0:=norm_ne_zero_iff.mp ((zero_lt_one.trans hR).ne')
    have hpow:‖x‖^(-(n:ℝ))≤1:=by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hR.le
        (neg_nonpos.mpr (Nat.cast_nonneg n))
    exact (HC ε hε x hne).trans ((mul_le_of_le_one_right hC hpow).trans (le_max_left _ _))

private theorem bounded_smooth_convolution_C1 {n:ℕ}{F:E n→ℝ}(hF:Integrable F)
    (g:E n→ℝ)(hg:ContDiff ℝ ∞ g){M:ℝ}
    (hM:∀z:E n,|g z|≤M∧‖fderiv ℝ g z‖≤M):
    let U:=euclideanConvolution F g
    let V:=euclideanConvolution F (fderiv ℝ g)
    (∀x,Integrable (fun y=>F y • fderiv ℝ g (x-y)))∧
    (∀x,HasFDerivAt U (V x) x)∧Continuous V:=by
  have hd:Continuous (fderiv ℝ g):=hg.continuous_fderiv (by simp)
  have hmeas(x:E n):AEStronglyMeasurable (fun y=>F y • g (x-y)) volume:=
    hF.aestronglyMeasurable.smul ((hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hDmeas(x:E n):AEStronglyMeasurable (fun y=>F y • fderiv ℝ g (x-y)) volume:=
    hF.aestronglyMeasurable.smul ((hd.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hbound:Integrable (fun y:E n=>M*‖F y‖):=hF.norm.const_mul M
  have hI(x:E n):Integrable (fun y=>F y • g (x-y)):=by
    apply hbound.mono' (hmeas x)
    filter_upwards with y
    rw [norm_smul,mul_comm M,Real.norm_eq_abs (g (x-y))]
    exact mul_le_mul_of_nonneg_left (hM (x-y)).1 (norm_nonneg _)
  have hDI(x:E n):Integrable (fun y=>F y • fderiv ℝ g (x-y)):=by
    apply hbound.mono' (hDmeas x)
    filter_upwards with y
    rw [norm_smul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM (x-y)).2 (norm_nonneg _)
  have hDeriv(x y:E n):HasFDerivAt (fun z=>F y • g (z-y)) (F y • fderiv ℝ g (x-y)) x:=by
    have H:=((hg.differentiable (by simp) (x-y)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y)).const_smul (F y)
    change HasFDerivAt (fun z=>F y • g (z-y))
      (F y • ((fderiv ℝ g (x-y)).comp (ContinuousLinearMap.id ℝ (E n)))) x at H
    simpa only [ContinuousLinearMap.comp_id] using H
  refine ⟨hDI,?_,?_⟩
  · intro x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=univ) (univ_mem)
      (Eventually.of_forall hmeas) (hI x) (hDmeas x)
      (Eventually.of_forall fun y z _=>by
        rw [norm_smul,mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM (z-y)).2 (norm_nonneg _))
      hbound (Eventually.of_forall fun y z _=>hDeriv z y)
  · exact continuous_of_dominated hDmeas
      (fun x=>Eventually.of_forall fun y=>by
        rw [norm_smul,mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM (x-y)).2 (norm_nonneg _))
      hbound (Eventually.of_forall fun y=>(hd.comp (continuous_id.sub continuous_const)).const_smul (F y))

/-- The actual first gradient coordinates of the smooth cutoff
convolution have the displayed Fréchet derivative. In particular
its true coordinate Hessian is the ordinary second kernel integral. -/
theorem cutGamma_convolution_coordinate_second {n:ℕ}(hn:3≤n){ε:ℝ}(hε:0<ε)
    {F:E n→ℝ}(hF:Integrable F)(i j:Fin n):
    let U:=euclideanConvolution F (cutGamma ε)
    (∀x,HasFDerivAt (partialDeriv j U)
      (euclideanConvolution F (fderiv ℝ (partialDeriv j (cutGamma ε))) x) x)∧
    Continuous (partialDeriv i (partialDeriv j U))∧
    (∀x,Integrable (fun y=>F y*partialDeriv i (partialDeriv j (cutGamma ε)) (x-y)))∧
    (∀x,partialDeriv i (partialDeriv j U) x=
      ∫y,F y*partialDeriv i (partialDeriv j (cutGamma ε)) (x-y)):=by
  let U:=euclideanConvolution F (cutGamma ε)
  let g:=partialDeriv j (cutGamma (n:=n) ε)
  let V:=euclideanConvolution F (fderiv ℝ g)
  have hs:ContDiff ℝ ∞ (cutGamma (n:=n) ε):=cutGamma_smooth hε
  have hg:ContDiff ℝ ∞ g:=partialDeriv_smooth hs j
  obtain ⟨M,hM,hB⟩:=cutGamma_bounded hn hε
  obtain ⟨P,hP,hBD⟩:=cutoff_fixed_hessian_bounded hn hε
  have hG(z:E n):|g z|≤max M P∧‖fderiv ℝ g z‖≤max M P:=by
    have H0:|g z|≤‖fderiv ℝ (cutGamma ε) z‖:=by
      change ‖fderiv ℝ (cutGamma ε) z (stdBasis j)‖≤_
      exact ((fderiv ℝ (cutGamma ε) z).le_opNorm _).trans_eq (by rw [norm_stdBasis,mul_one])
    refine ⟨H0.trans ((hB z).2.trans (le_max_left _ _)),?_⟩
    apply ContinuousLinearMap.opNorm_le_bound _ (hM.trans (le_max_left _ _))
    intro w
    change ‖fderiv ℝ (fun y:E n=>fderiv ℝ (cutGamma ε) y (stdBasis j)) z w‖≤_
    rw [fderiv_apply_fixed ((hs.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z)]
    calc
      _≤‖fderiv ℝ (fderiv ℝ (cutGamma ε)) z w‖*‖stdBasis j‖:=ContinuousLinearMap.le_opNorm _ _
      _≤(‖fderiv ℝ (fderiv ℝ (cutGamma ε)) z‖*‖w‖)*‖stdBasis j‖:=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _≤_:=by rw [norm_stdBasis,mul_one];gcongr;exact (hBD z).trans (le_max_right _ _)
  have hfirst:partialDeriv j U=euclideanConvolution F g:=by
    funext x
    have J:=cutGamma_convolution hn hε hF
    unfold partialDeriv
    rw [(J.2.2.1 x).fderiv]
    unfold euclideanConvolution
    rw [ContinuousLinearMap.integral_apply (J.2.1 x)]
    simp only [smul_apply,g,partialDeriv]
  obtain ⟨hI,hD,hC⟩:=bounded_smooth_convolution_C1 hF g hg hG
  have hDer(x:E n):HasFDerivAt (partialDeriv j U) (V x) x:=hfirst.symm ▸ hD x
  have hEq(x:E n):partialDeriv i (partialDeriv j U) x=V x (stdBasis i):=by
    change fderiv ℝ (partialDeriv j U) x (stdBasis i)=V x (stdBasis i)
    rw [(hDer x).fderiv]
  refine ⟨hDer,?_,?_,?_⟩
  · rw [funext hEq]
    exact hC.clm_apply continuous_const
  · intro x
    exact (hI x).apply_continuousLinearMap (stdBasis i)
  · intro x
    rw [hEq]
    unfold V euclideanConvolution
    rw [ContinuousLinearMap.integral_apply (hI x)]
    rfl

/-- Uniform first-derivative cutoff error for actual L¹∩Lp data,
p>n, retaining the explicit positive power of ε. -/
theorem gamma_convolution_gradient_cutoff_bound {n:ℕ}(hn:3≤n)
    {p q:ℝ}(hp:(n:ℝ)<p)(hpq:p.HolderConjugate q)
    {F:E n→ℝ}(hF:MemLp F (ENNReal.ofReal p) volume)(hFI:Integrable F):
    ∃C≥0,∀ε>0,∀x:E n,
      ‖fderiv ℝ (euclideanConvolution F (gamma n)) x-
        fderiv ℝ (euclideanConvolution F (cutGamma ε)) x‖≤
          C*(3*ε)^(1-(n:ℝ)/p):=by
  obtain ⟨A,hA,B,hB,hDef⟩:=cutGamma_defect_bounds hn
  have hq:=hpq.symm.pos
  have hα:0<1-(n:ℝ)/p:=sub_pos.mpr ((div_lt_one hpq.pos).2 hp)
  have hInv:(n:ℝ)/q=(n:ℝ)-(n:ℝ)/p:=by
    have H:=hpq.one_div_add_one_div
    norm_num at H
    linear_combination (n:ℝ)*H
  let a:ℝ:=(n:ℝ)+(1-(n:ℝ))*q
  have haQ:a/q=1-(n:ℝ)/p:=by
    unfold a
    rw [add_div,mul_div_cancel_right₀ _ hq.ne',hInv]
    ring
  have ha:0<a:=(div_pos_iff_of_pos_right hq).mp (haQ ▸ hα)
  let C:=B*(∫y,|F y|^p)^(1/p)*(euclideanSurfaceMass n/a)^(1/q)
  refine ⟨C,by dsimp [C];positivity [euclideanSurfaceMass_pos (by omega:0<n)],?_⟩
  intro ε hε x
  have hGm:Measurable (fderiv ℝ (gamma n)):=measurable_fderiv ℝ (gamma n)
  have hD:∀z:E n,z≠0→‖fderiv ℝ (gamma n) z-fderiv ℝ (cutGamma ε) z‖≤
      B*radialPower (Ioo 0 (3*ε)) (1-(n:ℝ)) z:=by
    intro z hz
    by_cases h:‖z‖<3*ε
    · rw [radialPower,indicator_of_mem (show ‖z‖∈Ioo 0 (3*ε) from ⟨norm_pos_iff.mpr hz,h⟩)]
      exact (hDef ε hε z hz).2
    · rw [(cutGamma_outer_germ hε (show 2*ε<‖z‖ by linarith [le_of_not_gt h])).fderiv_eq,sub_self,norm_zero]
      exact mul_nonneg hB (radialPower_nonneg _ _ _)
  obtain ⟨_,H⟩:=radialDefect_bound (by omega:0<n) hpq (by positivity:0<3*ε) ha hB hF
    (hGm.sub ((cutGamma_smooth hε).continuous_fderiv (by simp)).measurable) hD x
  have J:=gamma_convolution_C1 hn hp hpq hF hFI
  have K:=cutGamma_convolution hn hε hFI
  rw [J.2.2.2,(K.2.2.1 x).fderiv]
  unfold euclideanConvolution
  rw [←integral_sub (J.2.1 x) (K.2.1 x)]
  simp_rw [←smul_sub]
  exact H.trans_eq (by rw [haQ])

end TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
end
