/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeWeakHarmonicGradientDecay3
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCampanatoRepresentative
import Mathlib.Tactic

/-! # Genuine L² anchoring of uniformly convergent derivatives

On a closed Euclidean ball, an L²-convergent function sequence and
uniformly convergent derivatives give uniform convergence of the
functions to an a.e. representative. For each pair, its L² distance
supplies an actual point of small value difference; the derivative
bound propagates that difference throughout the ball. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff ENNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.Campanato

local notation "E" => EuclideanSpace ℝ (Fin 3)

theorem uniform_value_limit_of_L2_and_derivatives {R:ℝ}(hR:0<R)(c:E)
    (q:ℕ→E→ℝ)(u:E→ℝ)(D:E→E→L[ℝ]ℝ)
    (hq:∀n,ContDiff ℝ ∞ (q n))
    (hu:MemLp u 2 (volume.restrict (closedBall c R)))
    (hL2:Tendsto (fun n=>∫x in closedBall c R,(q n x-u x)^2) atTop (𝓝 0))
    (hD:TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) D atTop (closedBall c R)):
    ∃v:E→ℝ, TendstoUniformlyOn q v atTop (closedBall c R)∧
      v=ᵐ[volume.restrict (closedBall c R)] u:=by
  classical
  let S:=closedBall c R
  let μ:=volume.restrict S
  let V:=volume.real S
  have hV:0<V:=by rw [show V=ballUnitVolume3*R^3 from ballVolume3_real hR.le];exact mul_pos ballUnitVolume3_pos (pow_pos hR _)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hqL(n:ℕ):MemLp (q n) 2 μ:=
    (memLp_two_iff_integrable_sq (hq n).continuous.aestronglyMeasurable).2
      (show IntegrableOn (fun z=>(q n z)^2) S volume from
        ((hq n).continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hL(n:ℕ):Integrable (fun x=>(q n x-u x)^2) μ:=( (hqL n).sub hu).integrable_sq
  have hUC:UniformCauchySeqOn q atTop S:=by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have ht:0<V*(ε/4)^2/4:=by positivity
    obtain ⟨N₀,hN₀⟩:=eventually_atTop.mp (hL2.eventually (gt_mem_nhds ht))
    have hδ:0<ε/(8*R):=by positivity
    obtain ⟨N₁,hN₁⟩:=eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hD _ hδ)
    refine ⟨max N₀ N₁,?_⟩
    intro m hm n hn x hx
    let d:=fun z=>q m z-q n z
    have hdL:Integrable (fun z=>(d z)^2) μ:=((hqL m).sub (hqL n)).integrable_sq
    have hBd:(∫z,(d z)^2 ∂μ)≤2*(∫z,(q m z-u z)^2 ∂μ)+2*(∫z,(q n z-u z)^2 ∂μ):=by
      rw [←integral_const_mul,←integral_const_mul,←integral_add ((hL m).const_mul _) ((hL n).const_mul _)]
      exact integral_mono hdL (((hL m).const_mul _).add ((hL n).const_mul _)) (fun z=>by
        dsimp [d];nlinarith [sq_nonneg (q m z+q n z-2*u z)])
    have hsmall:(∫z,(d z)^2 ∂μ)<V*(ε/4)^2:=by
      have Hm:=hN₀ m ((le_max_left _ _).trans hm)
      have Hn:=hN₀ n ((le_max_left _ _).trans hn)
      change (∫z,(q m z-u z)^2 ∂μ)<V*(ε/4)^2/4 at Hm
      change (∫z,(q n z-u z)^2 ∂μ)<V*(ε/4)^2/4 at Hn
      linarith
    obtain ⟨y,hy,hyD⟩:∃y∈S,|d y|<ε/4:=by
      by_contra! H
      have hc:IntegrableOn (fun _:E=>(ε/4)^2) S:=integrableOn_const measure_closedBall_lt_top.ne
      have J:=setIntegral_mono_on hc hdL measurableSet_closedBall (fun z hz=>by
          have A:=H z hz
          nlinarith [sq_abs (d z),abs_nonneg (d z)])
      rw [setIntegral_const,smul_eq_mul] at J
      change V*(ε/4)^2≤∫z,(d z)^2 ∂μ at J
      linarith
    have hdDiff:∀z∈S,DifferentiableAt ℝ d z:=fun z _=>
      ((hq m).sub (hq n)).differentiable (by simp) z
    have hdBd(z:E)(hz:z∈S):‖fderiv ℝ d z‖≤ε/(4*R):=by
      have Hm:=hN₁ m ((le_max_right _ _).trans hm) z hz
      have Hn:=hN₁ n ((le_max_right _ _).trans hn) z hz
      rw [dist_eq_norm,norm_sub_rev] at Hm
      rw [dist_eq_norm] at Hn
      change ‖fderiv ℝ d z‖≤_
      have E0:fderiv ℝ d z=fderiv ℝ (q m) z-fderiv ℝ (q n) z:=
        fderiv_sub ((hq m).differentiable (by simp) z) ((hq n).differentiable (by simp) z)
      rw [E0,show fderiv ℝ (q m) z-fderiv ℝ (q n) z=
        (fderiv ℝ (q m) z-D z)+(D z-fderiv ℝ (q n) z) by abel]
      exact (norm_add_le _ _).trans ((add_le_add Hm.le Hn.le).trans_eq (by ring))
    have Hxy:‖d x-d y‖≤(ε/(4*R))*‖x-y‖:=
      (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le hdDiff hdBd hy hx
    have hdist:‖x-y‖≤2*R:=by
      rw [←dist_eq_norm]
      exact (dist_triangle_right x y c).trans (by have A:=mem_closedBall.mp hx;have B:=mem_closedBall.mp hy;linarith)
    have A:‖d x-d y‖≤ε/2:=by
      exact Hxy.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by field_simp [hR.ne'];ring))
    change |d x-d y|≤ε/2 at A
    rw [Real.dist_eq]
    change |d x|<ε
    have J:=abs_sub_le (d x) (d y) (0:ℝ)
    simp only [sub_zero] at J
    linarith
  have hEx(x:E)(hx:x∈S):∃v:ℝ,Tendsto (fun n=>q n x) atTop (𝓝 v):=by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩:=Metric.uniformCauchySeqOn_iff.mp hUC ε hε
    exact ⟨N,fun m hm n hn=>hN m hm n hn x hx⟩
  let v:=fun x:E=>if hx:x∈S then Classical.choose (hEx x hx) else 0
  have hconv:TendstoUniformlyOn q v atTop S:=hUC.tendstoUniformlyOn_of_tendsto
    (fun x hx=>by rw [show v x=Classical.choose (hEx x hx) by simp [v,hx]];exact Classical.choose_spec (hEx x hx))
  have hvC:ContinuousOn v S:=hconv.continuousOn (Eventually.of_forall fun n=>(hq n).continuous.continuousOn).frequently
  have hvL:MemLp v 2 μ:=(memLp_two_iff_integrable_sq (hvC.aestronglyMeasurable measurableSet_closedBall)).2
    (show IntegrableOn (fun z=>(v z)^2) S volume from
      (hvC.pow 2).integrableOn_compact (isCompact_closedBall _ _))
  have hDiffI(n:ℕ):Integrable (fun z=>(q n z-v z)^2) μ:=((hqL n).sub hvL).integrable_sq
  have hlimit:Tendsto (fun n=>∫z,(q n z-v z)^2 ∂μ) atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ:0<Real.sqrt (ε/(V+1)):=Real.sqrt_pos.2 (by positivity)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv _ hδ] with n hn
    have hbd: (∫z,(q n z-v z)^2 ∂μ)≤V*(Real.sqrt (ε/(V+1)))^2:=by
      have hc:IntegrableOn (fun _:E=>(Real.sqrt (ε/(V+1)))^2) S:=integrableOn_const measure_closedBall_lt_top.ne
      have H:=setIntegral_mono_on (hDiffI n) hc
        measurableSet_closedBall (fun z hz=>by
          have J:=hn z hz
          rw [Real.dist_eq,abs_sub_comm] at J
          nlinarith [sq_abs (q n z-v z),abs_nonneg (q n z-v z)])
      rw [setIntegral_const,smul_eq_mul] at H
      exact H
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>sq_nonneg _)]
    exact hbd.trans_lt (by rw [Real.sq_sqrt (by positivity)];field_simp [show 0<V+1 by positivity];linarith)
  have hI:Integrable (fun z=>(v z-u z)^2) μ:=(hvL.sub hu).integrable_sq
  have hzero:(∫z,(v z-u z)^2 ∂μ)=0:=by
    apply le_antisymm _ (integral_nonneg fun _=>sq_nonneg _)
    have H(n:ℕ):(∫z,(v z-u z)^2 ∂μ)≤2*(∫z,(q n z-v z)^2 ∂μ)+2*(∫z,(q n z-u z)^2 ∂μ):=by
      rw [←integral_const_mul,←integral_const_mul,←integral_add ((hDiffI n).const_mul _) ((hL n).const_mul _)]
      exact integral_mono hI (((hDiffI n).const_mul _).add ((hL n).const_mul _)) (fun z=>by
        nlinarith [sq_nonneg (v z-2*q n z+u z)])
    have hlim:=((hlimit.const_mul 2).add (hL2.const_mul 2))
    simpa only [mul_zero,add_zero] using le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall H)
  have he: (fun z=>(v z-u z)^2)=ᵐ[μ] (fun _=>0):=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>sq_nonneg _) hI).mp hzero
  exact ⟨v,hconv,he.mono fun z hz=>by change (v z-u z)^2=0 at hz; nlinarith⟩

end TruthMines.Results.KerrDeSitterUniqueness.Campanato
