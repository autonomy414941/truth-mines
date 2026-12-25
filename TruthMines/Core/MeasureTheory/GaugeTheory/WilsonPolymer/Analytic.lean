module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.LogControl
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Holomorphy of the actual finite-volume cluster logarithm

All coefficients are integrated actual Haar Wilson factors. A single
positive-envelope abstract polymer model majorizes their complex
Ursell expansions on the entire closed disk; the envelope is summable
by the same Kotecký--Preiss criterion. No pointwise-to-uniform
convergence assumption is needed.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Finset SimpleGraph MeasureTheory Metric Filter
open scoped BigOperators Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
open TruthMines.Core.Probability.StatMech

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {L : Fin 4→ℕ} [∀ μ,NeZero (L μ)]

/-- Each occupied coefficient is entire. Compactness of the link
configuration space gives a locally uniform integrable bound for the
derivative of the actual product of active factors. -/
theorem differentiable_occupiedSourceActivity (N : ℕ) (A : Finset (Plaquette4D L))
    {F₀ : GaugeConfig N L→ℂ} (hF₀ : Continuous F₀) :
    Differentiable ℂ (fun β=>occupiedSourceActivity N β A F₀) := by
  classical
  let f (p : Plaquette4D L) (z : ℂ) (U : GaugeConfig N L) :=
    activePlaquette z U p
  let d (p : Plaquette4D L) (z : ℂ) (U : GaugeConfig N L) :=
    -(plaquetteActionDefect U p:ℂ)*Complex.exp (-z*(plaquetteActionDefect U p:ℂ))
  have hf (p : Plaquette4D L) : Continuous (fun s : ℂ × GaugeConfig N L=>f p s.1 s.2) := by
    dsimp [f,activePlaquette]
    exact (Complex.continuous_exp.comp (continuous_fst.neg.mul
      (Complex.continuous_ofReal.comp ((continuous_plaquetteActionDefect p).comp continuous_snd)))).sub
      continuous_const
  have hd (p : Plaquette4D L) : Continuous (fun s : ℂ × GaugeConfig N L=>d p s.1 s.2) := by
    dsimp [d]
    have h : Continuous (fun s : ℂ × GaugeConfig N L=>(plaquetteActionDefect s.2 p:ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_plaquetteActionDefect (N:=N) p).comp continuous_snd)
    exact h.neg.mul (Complex.continuous_exp.comp (continuous_fst.neg.mul h))
  have hderiv (p : Plaquette4D L) (z : ℂ) (U : GaugeConfig N L) :
      HasDerivAt (fun w=>f p w U) (d p z U) z := by
    dsimp [f,d,activePlaquette]
    have hh := ((hasDerivAt_id z).neg.mul_const (plaquetteActionDefect U p:ℂ)).cexp.sub_const 1
    simpa [id,Pi.neg_apply,mul_comm,mul_left_comm,mul_assoc] using hh
  let F (z : ℂ) (U : GaugeConfig N L) := F₀ U*(∏ p∈A,f p z U)
  let D (z : ℂ) (U : GaugeConfig N L) := F₀ U*(∑ p∈A,(∏ q∈A.erase p,f q z U)*d p z U)
  have hF (z : ℂ) : Continuous (F z) := hF₀.mul (continuous_occupiedProduct z A)
  have hD : Continuous (fun s : ℂ × GaugeConfig N L=>D s.1 s.2) :=
    (hF₀.comp continuous_snd).mul (continuous_finsetSum A fun p _=>
      (continuous_finsetProd (A.erase p) fun q _=>hf q).mul (hd p))
  have hDF (z : ℂ) (U : GaugeConfig N L) : HasDerivAt (fun w=>F w U) (D z U) z := by
    simpa [F,D,Pi.single,smul_eq_mul] using
      ((HasDerivAt.fun_finsetProd (u:=A) (fun p _=>hderiv p z U)).const_mul (F₀ U))
  intro z
  have hCpt := (isCompact_closedBall z 1).prod (isCompact_univ : IsCompact (Set.univ : Set (GaugeConfig N L)))
  obtain ⟨C,hC⟩ := hCpt.exists_bound_of_continuousOn hD.continuousOn
  apply HasDerivAt.differentiableAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=configHaar N L) (F:=F) (F':=D) (s:=Metric.ball z 1) (bound:=fun _=>C)
    (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w=>(hF w).aestronglyMeasurable)
    ((hF z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun U w hw=>hC (w,U) ⟨Metric.ball_subset_closedBall hw,mem_univ U⟩)
    (integrable_const C)
    (Eventually.of_forall fun U w _=>hDF w U)).2

/-- Entire ordinary occupied activities are the constant-source
specialization. -/
theorem differentiable_occupiedActivity (N : ℕ) (A : Finset (Plaquette4D L)) :
    Differentiable ℂ (fun β=>occupiedActivity N β A) := by
  simpa only [occupiedSourceActivity_one] using
    differentiable_occupiedSourceActivity N A (F₀:=fun _=>1) continuous_const

theorem differentiable_complexWilsonNumerator (N : ℕ) (A : Finset (Plaquette4D L))
    {f : GaugeConfig N L→ℂ} (hf : Continuous f) :
    Differentiable ℂ (fun β=>complexWilsonNumerator N β A f) := by
  simp_rw [complexWilsonNumerator_eq_sum _ _ hf]
  exact Differentiable.fun_sum (u:=A.powerset)
    (fun B _=>differentiable_occupiedSourceActivity N B hf)

theorem differentiable_complexWilsonPartition (N : ℕ) (A : Finset (Plaquette4D L)) :
    Differentiable ℂ (fun β=>complexWilsonPartition N β A) := by
  simp_rw [complexWilsonPartition_eq_sum]
  exact Differentiable.fun_sum (u:=A.powerset)
    (fun B _=>differentiable_occupiedActivity N B)

/-- The summable positive envelope of the exact finite-volume
coefficients. This is a mathematical majorant, not a replacement
physical measure. -/
private def envelope (P : FacePolymer L) : ℂ :=
  ((4*strongCouplingRadius)^P.val.card:ℝ)

private theorem norm_envelope (P : FacePolymer L) :
    ‖envelope P‖=(4*strongCouplingRadius)^P.val.card := by
  rw [envelope,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (mul_nonneg (by norm_num) strongCouplingRadius_pos.le) _)]

private theorem envelope_majorant (A : Finset (Plaquette4D L)) :
    Summable (fun c : clustersIn (polymersIn (faceGraph L) A : Set (FacePolymer L))=>
      ‖polymerClusterWeight (incompatGraph (faceGraph L)) envelope c.val‖) := by
  classical
  let r : ℂ := strongCouplingRadius
  have hr : ‖r‖=strongCouplingRadius := by
    rw [show r=(strongCouplingRadius:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg strongCouplingRadius_pos.le]
  have h := weighted_kp_condition_of_bound (L:=L) r hr.le envelope (fun P=>by rw [norm_envelope,hr])
  have hk : KoteckyPreissCondition (incompatGraph (faceGraph L)) envelope (fun P=>(P.val.card:ℝ)) :=
    fun P F hF => (Finset.sum_le_sum fun Q _=>by
      change ‖envelope Q‖*Real.exp (Q.val.card:ℝ) ≤
        ‖‖envelope Q‖*Real.exp (Q.val.card:ℝ)‖*Real.exp (Q.val.card:ℝ)
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (Nat.cast_nonneg _)))
        (Real.exp_pos _).le).trans (h P F hF)
  exact hk.dobrushinCondition.summable_norm_polymerClusterWeight _

/-- Holomorphy throughout the common open strong-coupling disk, with
absolute majorant independent of the complex coupling. -/
theorem differentiableOn_wilsonClusterLog {N : ℕ} (hN : 1≤N)
    (A : Finset (Plaquette4D L)) :
    DifferentiableOn ℂ (fun β=>wilsonClusterLog N β A) (ball 0 strongCouplingRadius) := by
  classical
  refine Complex.differentiableOn_tsum_of_summable_norm
    (envelope_majorant A) (fun c=>?_) isOpen_ball (fun c β hβ=>?_)
  · unfold wilsonClusterWeight polymerClusterWeight
    apply Differentiable.differentiableOn
    exact (differentiable_const _).mul (Differentiable.fun_finsetProd
      fun i _=>differentiable_occupiedActivity N (c.val.2 i).val)
  · have hW (P : FacePolymer L) : ‖occupiedActivity N β P.val‖≤1*‖envelope P‖ := by
      rw [one_mul,norm_envelope]
      have hr := (mem_ball_zero_iff.mp hβ).le
      exact (norm_occupiedActivity_le hN β (hr.trans strongCouplingRadius_le_half) P.val).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
    simpa only [wilsonClusterWeight,one_pow,one_mul] using
      (norm_polymerClusterWeight_le (G:=incompatGraph (faceGraph L)) hW c.val)

/-- Uniqueness of the analytic logarithm normalized at zero, on the
common disk. Used to compare exact Haar partition products in
different volumes without a branch cut. -/
theorem normalized_log_eq {f g : ℂ→ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 strongCouplingRadius))
    (hg : DifferentiableOn ℂ g (ball 0 strongCouplingRadius))
    (h0 : f 0=g 0)
    (he : ∀ z∈ball 0 strongCouplingRadius,Complex.exp (f z)=Complex.exp (g z)) :
    Set.EqOn f g (ball 0 strongCouplingRadius) := by
  refine isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) strongCouplingRadius).isPreconnected
    hf hg (fun z hz=>?_) (Metric.mem_ball_self strongCouplingRadius_pos) h0
  have hfd := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hgd := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hEq : (fun z=>Complex.exp (f z)) =ᶠ[𝓝 z] (fun z=>Complex.exp (g z)) :=
    Filter.Eventually.mono (show ∀ᶠ w in 𝓝 z,w∈ball 0 strongCouplingRadius from
      isOpen_ball.mem_nhds hz) (fun w hw=>he w hw)
  have h := (hfd.cexp.congr_of_eventuallyEq hEq.symm).unique hgd.cexp
  rw [he z hz] at h
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) h

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
