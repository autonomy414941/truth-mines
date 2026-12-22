module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyGradientForms
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Symmetric, operator-valued centered time differences for arbitrary Bochner L² fields
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace

/-- Evaluation of a bounded measurable form on two L² fields is genuinely integrable. -/
theorem bounded_time_form_integrable {A : ℝ → Form V} {C : ℝ} {x y : ℝ → V}
    (hm : AEStronglyMeasurable A) (hb : ∀ z, ‖A z‖ ≤ C)
    (hx : MemLp x 2) (hy : MemLp y 2) :
    Integrable (fun z => A z (x z) (y z)) := by
  have first : AEStronglyMeasurable (fun z => A z (x z)) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hm.prodMk hx.aestronglyMeasurable)
  have both : AEStronglyMeasurable (fun z => A z (x z) (y z)) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (first.prodMk hy.aestronglyMeasurable)
  have pr := hx.norm.integrable_mul hy.norm
  apply (pr.const_mul C).mono' both
  filter_upwards with z
  change ‖A z (x z) (y z)‖ ≤ C * (‖x z‖ * ‖y z‖)
  calc
    _ ≤ ‖A z‖ * ‖x z‖ * ‖y z‖ := (A z).le_opNorm₂ (x z) (y z)
    _ ≤ C*(‖x z‖*‖y z‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Exact centered time-difference pairing, for every Bochner L² field. No temporal
smoothness or pointwise derivative of the field is needed. -/
theorem centered_time_pair (A : ℝ → Form V) (hA : Continuous A)
    (C : ℝ) (hb : ∀ z, ‖A z‖ ≤ C) (hs : ∀ z u v, A z u v = A z v u)
    (x : ℝ → V) (hx : MemLp x 2) (h : ℝ) :
    (∫ z, A z (x z) (x (z+h) - x (z-h))) =
      ∫ z, (A z - A (z+h)) (x z) (x (z+h)) := by
  have xp : MemLp (fun z => x (z+h)) 2 := hx.comp_measurePreserving (measurePreserving_add_right volume h)
  have xm : MemLp (fun z => x (z-h)) 2 := by
    simpa [sub_eq_add_neg, Function.comp_def] using hx.comp_measurePreserving (measurePreserving_add_right volume (-h))
  have hp := bounded_time_form_integrable hA.aestronglyMeasurable hb hx xp
  have hm := bounded_time_form_integrable hA.aestronglyMeasurable hb hx xm
  have hc : Continuous (fun z : ℝ => A (z+h)) := hA.comp (continuous_id.add continuous_const)
  have hsft : Integrable (fun z => A (z+h) (x z) (x (z+h))) :=
    bounded_time_form_integrable hc.aestronglyMeasurable (fun z => hb (z+h)) hx xp
  have sw : (∫ z, A z (x z) (x (z-h))) = ∫ z, A (z+h) (x z) (x (z+h)) := by
    calc
      _ = ∫ z, A (z+h) (x (z+h)) (x ((z+h)-h)) :=
        (integral_add_right_eq_self (fun z => A z (x z) (x (z-h))) h).symm
      _ = _ := by congr 1; funext z; rw [add_sub_cancel_right,hs]
  simp only [map_sub, sub_apply]
  rw [integral_sub hp hm, integral_sub hp hsft,sw]

omit [NormedSpace ℝ V] in
/-- Time translations of an actual Bochner L² representative are norm-continuous. -/
theorem continuous_time_shift (x : Lp V 2 (volume : Measure ℝ)) :
    Continuous (fun h : ℝ => Lp.compMeasurePreserving (fun r : ℝ => r+h)
      (measurePreserving_add_right volume h) x) := by
  let a : C(ℝ × ℝ,ℝ) := ⟨fun hz => hz.2+hz.1,continuous_snd.add continuous_fst⟩
  let g : C(ℝ,C(ℝ,ℝ)) := a.curry
  have hp (h : ℝ) : MeasurePreserving (g h) volume volume := measurePreserving_add_right volume h
  exact (continuous_const (y := x)).compMeasurePreservingLp g.continuous hp (by norm_num)

omit [NormedSpace ℝ V] in
/-- Hölder in the physical L² norm, including nonseparable target spaces. -/
theorem integral_norm_product_le (x y : Lp V 2 (volume : Measure ℝ)) :
    (∫ r, ‖x r‖*‖y r‖) ≤ ‖x‖*‖y‖ := by
  let N (z : Lp V 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
    (Lp.memLp z).norm.toLp (fun r => ‖z r‖)
  have nrm (z : Lp V 2 (volume : Measure ℝ)) : ‖N z‖ = ‖z‖ := by
    rw [show N z = (Lp.memLp z).norm.toLp (fun r => ‖z r‖) from rfl,
      Lp.norm_toLp, Lp.norm_def z, eLpNorm_norm _ (Lp.memLp z).aestronglyMeasurable]
  have hn (z : Lp V 2 (volume : Measure ℝ)) : (⇑(N z)) =ᵐ[volume] (fun r => ‖z r‖) :=
    (Lp.memLp z).norm.coeFn_toLp
  have inn : inner ℝ (N x) (N y) = ∫ r, ‖x r‖*‖y r‖ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hn x,hn y] with r hx hy
    rw [hx,hy,Real.inner_apply,mul_comm]
  rw [←inn,← nrm x,← nrm y]
  exact real_inner_le_norm _ _

theorem integral_form_norm_le (A : ℝ → Form V) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z, ‖A z‖ ≤ C) (x y : Lp V 2 (volume : Measure ℝ)) :
    ‖∫ r, A r (x r) (y r)‖ ≤ C*(‖x‖*‖y‖) := by
  have ib : Integrable (fun t : ℝ => C * (‖x t‖*‖y t‖)) :=
    ((Lp.memLp x).norm.integrable_mul (Lp.memLp y).norm).const_mul C
  calc
    _ ≤ ∫ t, C * (‖x t‖*‖y t‖) := by
      apply norm_integral_le_of_norm_le ib
      filter_upwards with t
      exact ((A t).le_opNorm₂ (x t) (y t)).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb t) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_norm_product_le x y) hC


/-- Bounded, pointwise-a.e. strongly convergent form coefficients can be tested against
a fixed L² factor and a strongly convergent L² factor. In particular one exceptional
gluing time is harmless. -/
theorem integral_forms_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (A : ι → ℝ → Form V) (B : ℝ → Form V) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ i, AEStronglyMeasurable (A i)) (hb : ∀ i t, ‖A i t‖ ≤ C)
    (hl : ∀ᵐ t : ℝ, Tendsto (fun i => A i t) l (𝓝 (B t)))
    (x : Lp V 2 (volume : Measure ℝ)) (y : ι → Lp V 2 (volume : Measure ℝ))
    (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => ∫ r, A i r (x r) (y i r)) l (𝓝 (∫ r, B r (x r) (x r))) := by
  have h0 : Tendsto (fun i => ‖y i - x‖) l (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hy.sub (tendsto_const_nhds (x := x))).norm
  have d : Tendsto (fun i => ∫ r, A i r (x r) ((y i - x) r)) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i => integral_form_norm_le (A i) C hC (hb i) x (y i-x))
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := ‖x‖)).mul h0)
  have f : Tendsto (fun i => ∫ r, A i r (x r) (x r)) l (𝓝 (∫ r, B r (x r) (x r))) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun r => C*(‖x r‖*‖x r‖))
    · exact .of_forall (fun i => (bounded_time_form_integrable (hm i) (hb i) (Lp.memLp x) (Lp.memLp x)).aestronglyMeasurable)
    · apply Filter.Eventually.of_forall
      intro i
      filter_upwards with t
      exact ((A i t).le_opNorm₂ (x t) (x t)).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb i t) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    · exact ((Lp.memLp x).norm.integrable_mul (Lp.memLp x).norm).const_mul C
    · filter_upwards [hl] with t ht
      have ev : Continuous (fun Q : Form V => Q (x t) (x t)) :=
        (continuous_id.clm_apply continuous_const).clm_apply continuous_const
      exact (ev.tendsto _).comp ht
  have sum := d.add f
  rw [zero_add] at sum
  apply sum.congr'
  apply Filter.Eventually.of_forall
  intro i
  dsimp only
  rw [← integral_add (bounded_time_form_integrable (hm i) (hb i) (Lp.memLp x) (Lp.memLp (y i-x)))
    (bounded_time_form_integrable (hm i) (hb i) (Lp.memLp x) (Lp.memLp x))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (y i) x] with t ht
  change (y i-x) t = y i t-x t at ht
  rw [ht,map_sub,sub_add_cancel]


/-- The scalar weighted energy pairing against a centered difference has the expected
coefficient-derivative limit for **every** Bochner L² spacetime field. Bounded Lipschitz
coefficients differentiable away from a null set include a frozen extension across an endpoint. -/
theorem centered_time_pair_limit (A B : ℝ → Form V) (C : ℝ) (hb : ∀ z, ‖A z‖ ≤ C)
    (K : ℝ≥0) (hlip : LipschitzWith K A) (hd : ∀ᵐ t : ℝ, HasDerivAt A (B t) t)
    (hs : ∀ z u v, A z u v = A z v u) (x : Lp V 2 (volume : Measure ℝ)) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ z, A z (x z) (x (z+h) - x (z-h))) (𝓝[≠] 0)
      (𝓝 (-(∫ r, B r (x r) (x r)))) := by
  let D (h t : ℝ) : Form V := h⁻¹ • (A (t+h)-A t)
  have dh (h : ℝ) : Continuous (D h) := by
    have tr : Continuous (fun t : ℝ => A (t+h)) := hlip.continuous.comp (continuous_id.add continuous_const)
    change Continuous (fun t : ℝ => h⁻¹ • (A (t+h)-A t))
    exact (continuous_const (y := h⁻¹)).smul (tr.sub hlip.continuous)
  have bd (h t : ℝ) : ‖D h t‖ ≤ (K : ℝ) := by
    by_cases hz : h = 0
    · subst h
      have eqz : D 0 t = 0 := by
        ext v z
        change (0:ℝ)⁻¹ * _ = 0
        rw [inv_zero,zero_mul]
      rw [eqz,norm_zero]
      exact K.coe_nonneg
    have pp := hlip.dist_le_mul (t+h) t
    rw [dist_eq_norm,Real.dist_eq,add_sub_cancel_left] at pp
    rw [show D h t = h⁻¹ • (A (t+h)-A t) from rfl,norm_smul,Real.norm_eq_abs,abs_inv]
    calc
      _ ≤ |h|⁻¹*((K:ℝ)*|h|) := mul_le_mul_of_nonneg_left pp (inv_nonneg.mpr (abs_nonneg h))
      _ = _ := by field_simp [abs_ne_zero.mpr hz]
  let y (h : ℝ) : Lp V 2 (volume : Measure ℝ) :=
    Lp.compMeasurePreserving (fun r : ℝ => r+h) (measurePreserving_add_right volume h) x
  have yzero : y 0 = x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving x (measurePreserving_add_right volume (0:ℝ))] with r hr
    simpa [y,Function.comp_def] using hr
  have hy : Tendsto y (𝓝[≠] 0) (𝓝 x) := by
    rw [← yzero]
    exact (continuous_time_shift x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hl : ∀ᵐ t : ℝ, Tendsto (fun h : ℝ => D h t) (𝓝[≠] 0) (𝓝 (B t)) := by
    filter_upwards [hd] with t ht
    exact ht.tendsto_slope_zero
  have conv := integral_forms_tendsto D B (K:ℝ) K.coe_nonneg (fun h => (dh h).aestronglyMeasurable) bd hl x y hy
  apply conv.neg.congr'
  apply Filter.Eventually.of_forall
  intro h
  dsimp only
  rw [centered_time_pair A hlip.continuous C hb hs _ (Lp.memLp x) h,←integral_const_mul,←integral_neg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving x (measurePreserving_add_right volume h)] with t ht
  change y h t = x (t+h) at ht
  rw [ht]
  simp only [D, smul_apply, smul_eq_mul, sub_apply]
  ring


/-- Averaging translations tends to the original field in the strong Bochner L² norm;
this is the common time-discrete integration-by-parts input for both genuine primitives. -/
theorem average_translated_L2 [CompleteSpace V] (x : Lp V 2 (volume : Measure ℝ)) :
    Tendsto (fun h : ℝ => h⁻¹ • ∫ z in (0:ℝ)..h,
      Lp.compMeasurePreserving (fun r : ℝ => r+z) (measurePreserving_add_right volume z) x)
      (𝓝[≠] 0) (𝓝 x) := by
  let T (z : ℝ) := Lp.compMeasurePreserving (fun r : ℝ => r+z) (measurePreserving_add_right volume z) x
  have hc : Continuous T := continuous_time_shift x
  have hz : T 0 = x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving x (measurePreserving_add_right volume (0:ℝ))] with r hr
    simpa [T,Function.comp_def] using hr
  have hF : HasDerivAt (fun v : ℝ => ∫ z in (0:ℝ)..v, T z) (T 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [zero_add,intervalIntegral.integral_same,sub_zero,hz] using hF.tendsto_slope_zero

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
