/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Exact differentiation of bounded measurable terminal actions

The four real coefficients are the base action, each individual seam
increment and the mixed increment. Integrals are ordinary finite-measure
integrals, not a formal derivative of an abstract partition value. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

abbrev Coeff := ℝ × ℝ × ℝ × ℝ

def action (u v : ℝ) (p : Coeff) : ℝ :=
  p.1 + u*p.2.1 + v*p.2.2.1 + u*v*p.2.2.2

def seamX (v : ℝ) (p : Coeff) : ℝ := p.2.1 + v*p.2.2.2
def seamY (u : ℝ) (p : Coeff) : ℝ := p.2.2.1 + u*p.2.2.2
def weight (uv : ℝ × ℝ) (p : Coeff) : ℝ := Real.exp (-action uv.1 uv.2 p)
def rateU (uv : ℝ × ℝ) (p : Coeff) : ℝ := -seamX uv.2 p * weight uv p
def rateV (uv : ℝ × ℝ) (p : Coeff) : ℝ := -seamY uv.1 p * weight uv p
def rateUV (uv : ℝ × ℝ) (p : Coeff) : ℝ :=
  (seamX uv.2 p * seamY uv.1 p-p.2.2.2)*weight uv p

private theorem weight_continuous : Continuous (fun q : (ℝ × ℝ) × Coeff => weight q.1 q.2) := by
  unfold weight action; fun_prop
private theorem rateU_continuous : Continuous (fun q : (ℝ × ℝ) × Coeff => rateU q.1 q.2) := by
  unfold rateU seamX weight action; fun_prop
private theorem rateV_continuous : Continuous (fun q : (ℝ × ℝ) × Coeff => rateV q.1 q.2) := by
  unfold rateV seamY weight action; fun_prop
private theorem rateUV_continuous : Continuous (fun q : (ℝ × ℝ) × Coeff => rateUV q.1 q.2) := by
  unfold rateUV seamX seamY weight action; fun_prop

private theorem weight_hasDerivAt_u (u v : ℝ) (p : Coeff) :
    HasDerivAt (fun t => weight (t,v) p) (rateU (u,v) p) u := by
  have h : HasDerivAt (fun t => action t v p) (seamX v p) u := by
    convert ((hasDerivAt_id u).mul_const (seamX v p)).const_add (p.1+v*p.2.2.1) using 1
    · funext t; simp only [id_eq]; unfold action seamX; ring
    · ring
  convert h.neg.exp using 1
  · rfl
  · unfold rateU weight; simp only [Pi.neg_apply]; ring

private theorem weight_hasDerivAt_v (u v : ℝ) (p : Coeff) :
    HasDerivAt (fun t => weight (u,t) p) (rateV (u,v) p) v := by
  have h : HasDerivAt (fun t => action u t p) (seamY u p) v := by
    convert ((hasDerivAt_id v).mul_const (seamY u p)).const_add (p.1+u*p.2.1) using 1
    · funext t; simp only [id_eq]; unfold action seamY; ring
    · ring
  convert h.neg.exp using 1
  · rfl
  · unfold rateV weight; simp only [Pi.neg_apply]; ring

private theorem rateU_hasDerivAt_v (u v : ℝ) (p : Coeff) :
    HasDerivAt (fun t => rateU (u,t) p) (rateUV (u,v) p) v := by
  have h0 : HasDerivAt (fun t => p.2.1+t*p.2.2.2) p.2.2.2 v := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id v).mul_const p.2.2.2).const_add p.2.1
  have h : HasDerivAt (fun t => -seamX t p) (-p.2.2.2) v := h0.neg
  convert h.mul (weight_hasDerivAt_v u v p) using 1
  · rfl
  · unfold rateUV rateV; ring

variable {Ω : Type*} [MeasurableSpace Ω]

def paramIntegral {T : Type*} (μ : Measure Ω) (p : Ω → Coeff)
    (F : T → Coeff → ℝ) (t : T) : ℝ :=
  ∫ x, F t (p x) ∂μ

private theorem param_bound {T : Type*} [NormedAddCommGroup T] [ProperSpace T]
    (F : T → Coeff → ℝ) (hF : Continuous (fun q : T × Coeff => F q.1 q.2))
    (t : T) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Metric.closedBall t 1, ∀ q ∈ Metric.closedBall (0 : Coeff) M,
       ‖F s q‖ ≤ C := by
  let K := Metric.closedBall t 1 ×ˢ Metric.closedBall (0 : Coeff) M
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := (hK.image hF).isBounded.exists_norm_le
  exact ⟨max 0 B, le_max_left _ _, fun s hs q hq =>
    (hB _ ⟨(s,q),⟨hs,hq⟩,rfl⟩).trans (le_max_right _ _)⟩

theorem param_integrable {T : Type*} [NormedAddCommGroup T] [ProperSpace T]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p : Ω → Coeff) (hp : Measurable p)
    {M : ℝ} (hb : ∀ᵐ x ∂μ, ‖p x‖≤M)
    (F : T → Coeff → ℝ) (hF : Continuous (fun q : T × Coeff => F q.1 q.2)) (t : T) :
    Integrable (fun x => F t (p x)) μ := by
  obtain ⟨C,_,hC⟩ := param_bound F hF t M
  refine (integrable_const C).mono' ((hF.comp (continuous_const.prodMk continuous_id)).measurable.comp hp).aestronglyMeasurable ?_
  filter_upwards [hb] with x hx
  exact hC t (Metric.mem_closedBall_self (by norm_num)) (p x) (by simpa using hx)

theorem paramIntegral_continuous {T : Type*} [NormedAddCommGroup T] [ProperSpace T]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p : Ω → Coeff) (hp : Measurable p)
    {M : ℝ} (hb : ∀ᵐ x ∂μ, ‖p x‖≤M)
    (F : T → Coeff → ℝ) (hF : Continuous (fun q : T × Coeff => F q.1 q.2)) :
    Continuous (paramIntegral μ p F) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨C,_,hC⟩ := param_bound F hF t M
  refine continuousAt_of_dominated
    (Eventually.of_forall fun s => ((hF.comp (continuous_const.prodMk continuous_id)).measurable.comp hp).aestronglyMeasurable)
    ?_ (integrable_const C) (Eventually.of_forall fun x =>
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds t (by norm_num : 0<(1:ℝ))] with s hs
  filter_upwards [hb] with x hx
  exact hC s hs (p x) (by simpa using hx)

theorem paramIntegral_hasDerivAt
    (μ : Measure Ω) [IsFiniteMeasure μ] (p : Ω → Coeff) (hp : Measurable p)
    {M : ℝ} (hb : ∀ᵐ x ∂μ, ‖p x‖≤M)
    (F D : ℝ → Coeff → ℝ) (hF : Continuous (fun q : ℝ × Coeff => F q.1 q.2))
    (hD : Continuous (fun q : ℝ × Coeff => D q.1 q.2))
    (hd : ∀ t q, HasDerivAt (fun s => F s q) (D t q) t) (t : ℝ) :
    HasDerivAt (paramIntegral μ p F) (paramIntegral μ p D t) t := by
  obtain ⟨C,_,hC⟩ := param_bound D hD t M
  have hme (s : ℝ) : AEStronglyMeasurable (fun x => F s (p x)) μ :=
    ((hF.comp (continuous_const.prodMk continuous_id)).measurable.comp hp).aestronglyMeasurable
  have hmer (s : ℝ) : AEStronglyMeasurable (fun x => D s (p x)) μ :=
    (hD.measurable.comp (measurable_const.prodMk hp)).aestronglyMeasurable
  have hDb : ∀ᵐ x ∂μ, ∀ s ∈ Metric.closedBall t 1, ‖D s (p x)‖≤C := by
    filter_upwards [hb] with x hx
    exact fun s hs => hC s hs (p x) (by simpa using hx)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
      (F:=fun s x=>F s (p x)) (F':=fun s x=>D s (p x))
      (Metric.closedBall_mem_nhds t (by norm_num))
      (Eventually.of_forall hme) (param_integrable μ p hp hb F hF t)
      (hmer t) hDb (integrable_const C)
      (Eventually.of_forall fun x s _=>hd s (p x))).2

def partition (μ : Measure Ω) (p : Ω → Coeff) (u v : ℝ) : ℝ :=
  paramIntegral μ p weight (u,v)

def expectation (μ : Measure Ω) (p : Ω → Coeff) (u v : ℝ) (B : Ω → ℝ) : ℝ :=
  (∫ x, B x * weight (u,v) (p x) ∂μ) / partition μ p u v

def covariance (μ : Measure Ω) (p : Ω → Coeff) (u v : ℝ) (B C : Ω → ℝ) : ℝ :=
  expectation μ p u v (fun x => B x*C x) -
    expectation μ p u v B * expectation μ p u v C

def logRateU (μ : Measure Ω) (p : Ω → Coeff) (u v : ℝ) : ℝ :=
  paramIntegral μ p rateU (u,v) / partition μ p u v

def response (μ : Measure Ω) (p : Ω → Coeff) (u v : ℝ) : ℝ :=
  covariance μ p u v (fun x => seamX v (p x)) (fun x => seamY u (p x)) -
    expectation μ p u v (fun x => (p x).2.2.2)

variable (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
  (p : Ω → Coeff) (hp : Measurable p) {M : ℝ} (hb : ∀ᵐ x ∂μ, ‖p x‖≤M)

include hp hb in
theorem partition_pos (u v : ℝ) : 0 < partition μ p u v := by
  exact integral_exp_pos (param_integrable μ p hp hb weight weight_continuous (u,v))

omit [NeZero μ] in
include hp hb in
theorem partition_hasDerivAt_u (u v : ℝ) :
    HasDerivAt (fun t => partition μ p t v) (paramIntegral μ p rateU (u,v)) u := by
  exact paramIntegral_hasDerivAt μ p hp hb (fun t => weight (t,v))
    (fun t => rateU (t,v))
    (weight_continuous.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
    (rateU_continuous.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
    (fun t q=>weight_hasDerivAt_u t v q) u

omit [NeZero μ] in
include hp hb in
theorem partition_hasDerivAt_v (u v : ℝ) :
    HasDerivAt (fun t => partition μ p u t) (paramIntegral μ p rateV (u,v)) v := by
  exact paramIntegral_hasDerivAt μ p hp hb (fun t => weight (u,t))
    (fun t => rateV (u,t))
    (weight_continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
    (rateV_continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
    (fun t q=>weight_hasDerivAt_v u t q) v

omit [NeZero μ] in
include hp hb in
theorem rateU_hasDerivAt (u v : ℝ) :
    HasDerivAt (fun t => paramIntegral μ p rateU (u,t)) (paramIntegral μ p rateUV (u,v)) v := by
  exact paramIntegral_hasDerivAt μ p hp hb (fun t => rateU (u,t))
    (fun t => rateUV (u,t))
    (rateU_continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
    (rateUV_continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
    (fun t q=>rateU_hasDerivAt_v u t q) v

include hp hb in
theorem logPartition_hasDerivAt_u (u v : ℝ) :
    HasDerivAt (fun t => Real.log (partition μ p t v)) (logRateU μ p u v) u :=
  (partition_hasDerivAt_u μ p hp hb u v).log (partition_pos μ p hp hb u v).ne'

include hp hb in
theorem response_eq_rates (u v : ℝ) :
    response μ p u v =
      (paramIntegral μ p rateUV (u,v)*partition μ p u v -
        paramIntegral μ p rateU (u,v)*paramIntegral μ p rateV (u,v)) /
        (partition μ p u v)^2 := by
  let A := fun q : Coeff => seamX v q * seamY u q * weight (u,v) q
  let B := fun q : Coeff => q.2.2.2 * weight (u,v) q
  have hA : Integrable (fun x=>A (p x)) μ :=
    param_integrable μ p hp hb (fun (_:ℝ) q=>A q) (by unfold A seamX seamY weight action;fun_prop) 0
  have hB : Integrable (fun x=>B (p x)) μ :=
    param_integrable μ p hp hb (fun (_:ℝ) q=>B q) (by unfold B weight action;fun_prop) 0
  have hUV : paramIntegral μ p rateUV (u,v) = (∫ x,A (p x) ∂μ)-(∫ x,B (p x) ∂μ) := by
    rw [← integral_sub hA hB]
    unfold paramIntegral
    congr 1;funext x;unfold rateUV A B;ring
  have hU : paramIntegral μ p rateU (u,v) = -(∫ x,seamX v (p x)*weight (u,v) (p x) ∂μ) := by
    rw [←integral_neg];unfold paramIntegral rateU
    congr 1;funext x;ring
  have hV : paramIntegral μ p rateV (u,v) = -(∫ x,seamY u (p x)*weight (u,v) (p x) ∂μ) := by
    rw [←integral_neg];unfold paramIntegral rateV
    congr 1;funext x;ring
  rw [hUV,hU,hV]
  unfold response covariance expectation
  change ((∫ x,A (p x) ∂μ)/_ - _*_) - (∫ x,B (p x) ∂μ)/_ = _
  field_simp [(partition_pos μ p hp hb u v).ne']
  ring

include hp hb in
theorem logRateU_hasDerivAt_v (u v : ℝ) :
    HasDerivAt (fun t => logRateU μ p u t) (response μ p u v) v := by
  rw [response_eq_rates μ p hp hb u v]
  exact (rateU_hasDerivAt μ p hp hb u v).div
    (partition_hasDerivAt_v μ p hp hb u v) (partition_pos μ p hp hb u v).ne'

include hp hb in
theorem logRateU_continuous : Continuous (fun uv : ℝ×ℝ => logRateU μ p uv.1 uv.2) :=
  (paramIntegral_continuous μ p hp hb rateU rateU_continuous).div
    (paramIntegral_continuous μ p hp hb weight weight_continuous)
    (fun uv => (partition_pos μ p hp hb uv.1 uv.2).ne')

include hp hb in
theorem response_continuous : Continuous (fun uv : ℝ×ℝ => response μ p uv.1 uv.2) := by
  simp_rw [response_eq_rates μ p hp hb]
  exact (((paramIntegral_continuous μ p hp hb rateUV rateUV_continuous).mul
    (paramIntegral_continuous μ p hp hb weight weight_continuous)).sub
    ((paramIntegral_continuous μ p hp hb rateU rateU_continuous).mul
    (paramIntegral_continuous μ p hp hb rateV rateV_continuous))).div
    ((paramIntegral_continuous μ p hp hb weight weight_continuous).pow 2)
    (fun uv => pow_ne_zero 2 (partition_pos μ p hp hb uv.1 uv.2).ne')

include hp hb in
/-- The literal mixed boundary response, integrated over the unit square. -/
theorem integrated_response (Zs Zd : ℝ) (_hs : 0<Zs) (_hd : 0<Zd)
    (h00 : partition μ p 0 0=Zs^2) (h11 : partition μ p 1 1=Zs^2)
    (h10 : partition μ p 1 0=Zd) (h01 : partition μ p 0 1=Zd) :
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, response μ p u v) =
      2*(2*Real.log Zs-Real.log Zd) := by
  have hInner (u : ℝ) :
      (∫ v in (0:ℝ)..1,response μ p u v)=logRateU μ p u 1-logRateU μ p u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _=>logRateU_hasDerivAt_v μ p hp hb u v)
      (((response_continuous μ p hp hb).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hC (v : ℝ) : Continuous (fun u => logRateU μ p u v) :=
    (logRateU_continuous μ p hp hb).comp (continuous_id.prodMk continuous_const)
  have hOuter (v : ℝ) :
      (∫ u in (0:ℝ)..1,logRateU μ p u v)=
        Real.log (partition μ p 1 v)-Real.log (partition μ p 0 v) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _=>logPartition_hasDerivAt_u μ p hp hb u v) ((hC v).intervalIntegrable _ _)
  rw [show (fun u=>∫ v in (0:ℝ)..1,response μ p u v)=
      (fun u=>logRateU μ p u 1-logRateU μ p u 0) from funext hInner,
      intervalIntegral.integral_sub ((hC 1).intervalIntegrable _ _)
        ((hC 0).intervalIntegrable _ _),hOuter,hOuter,h11,h01,h10,h00,
      Real.log_pow]
  ring

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
