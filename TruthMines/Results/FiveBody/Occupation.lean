module

public import TruthMines.Results.FiveBody.CoreMechanics
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.Module

/-!
# Limit Volume and Symplectic Euler Occupation

Partial-limit occupation bounds and symplectic Euler splitting steps, local errors, step bounds, convergence, and volume-preserving flow.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Occupation by a partial limit of volume-preserving maps

A measurable sequence need not converge everywhere. Its limit on the
convergence set sends the restricted volume to a measure dominated by
the target volume. This permits estimates on arbitrary regular pieces of
trajectories without needing a measurable selection of those pieces.
-/

section

namespace LimitVolume

variable {α β : Type*} [TopologicalSpace β] [Zero β]

def domain (f : ℕ → α → β) : Set α :=
  {x | ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y)}

open Classical in
def value (f : ℕ → α → β) (x : α) : β :=
  if x ∈ domain f then atTop.limUnder (fun n => f n x) else 0

def cost (f : ℕ → α → β) (G : β → ENNReal) :=
  (domain f).indicator (fun x => G (value f x))

variable {f : ℕ → α → β} {x : α} {y : β} {G : β → ENNReal}

lemma limit (hx : x ∈ domain f) : Tendsto (fun n => f n x) atTop (𝓝 (value f x)) := by
  simp only [value, hx, ↓reduceIte]
  exact tendsto_nhds_limUnder hx

lemma cost_eq [T2Space β] (G : β → ENNReal) (h : Tendsto (fun n => f n x) atTop (𝓝 y)) :
    cost f G x = G y := by
  have hx : x ∈ domain f := ⟨y,h⟩
  rw [cost,indicator_of_mem hx, tendsto_nhds_unique (limit hx) h]

variable [MeasurableSpace α] [TopologicalSpace.IsCompletelyPseudoMetrizableSpace β]
  [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]

omit [Zero β] in
lemma measurable_domain (hf : ∀ n, Measurable (f n)) : MeasurableSet (domain f) :=
  measurableSet_exists_tendsto hf

lemma measurable_value (hf : ∀ n, Measurable (f n)) : Measurable (value f) := by
  apply measurable_of_restrict_of_restrict_compl (measurable_domain hf)
  · apply measurable_of_tendsto_metrizable' atTop
      (f := fun n => fun z : domain f => f n z)
    · exact fun n => (hf n).comp measurable_subtype_coe
    · exact tendsto_pi_nhds.mpr fun z => limit z.2
  · have he : (domain f)ᶜ.domRestrict (value f) = fun _ => 0 := by
      ext z
      simp only [domRestrict_apply,value,show z.val ∉ domain f from z.2, ↓reduceIte]
    rw [he]
    exact measurable_const

lemma measurable_cost (hf : ∀ n, Measurable (f n)) (hG : Measurable G) :
    Measurable (cost f G) :=
  (hG.comp (measurable_value hf)).indicator (measurable_domain hf)

variable {μ : Measure α} {ν : Measure β}

omit [TopologicalSpace.IsCompletelyPseudoMetrizableSpace β] [SecondCountableTopology β] in
lemma open_bound (hf : ∀ n, MeasurePreserving (f n) μ ν) {U : Set β} (hu : IsOpen U) :
    μ (value f ⁻¹' U ∩ domain f) ≤ ν U := by
  let S (N : ℕ) := {x | ∀ n ≥ N, f n x ∈ U}
  have hs : Monotone S := fun _ _ h _ hx n hn => hx n (h.trans hn)
  have he : value f ⁻¹' U ∩ domain f ⊆ ⋃ n, S n := by
    intro x h
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((limit h.2).eventually (hu.mem_nhds h.1))
    exact mem_iUnion.mpr ⟨N,hN⟩
  refine (measure_mono he).trans ?_
  rw [hs.measure_iUnion]
  exact iSup_le fun n => (measure_mono (show S n ⊆ f n ⁻¹' U from fun _ h => h n le_rfl)).trans_eq
    ((hf n).measure_preimage hu.measurableSet.nullMeasurableSet)

lemma limit_measure_le [ν.OuterRegular] (hf : ∀ n, MeasurePreserving (f n) μ ν) :
    (μ.restrict (domain f)).map (value f) ≤ ν := by
  have hm := measurable_value fun n => (hf n).measurable
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨U,hu,hU,hb⟩ := Measure.OuterRegular.outerRegular hs r hr
  exact (measure_mono (inter_subset_inter (preimage_mono hu) (Subset.refl _))).trans ((open_bound hf hU).trans hb.le)

lemma cost_bound [ν.OuterRegular] (hf : ∀ n, MeasurePreserving (f n) μ ν) (hG : Measurable G) :
    (∫⁻ x, cost f G x ∂μ) ≤ ∫⁻ y, G y ∂ν := by
  have hm := measurable_value fun n => (hf n).measurable
  rw [cost, lintegral_indicator (measurable_domain fun n => (hf n).measurable),
    ← lintegral_map hG hm]
  exact lintegral_mono' (limit_measure_le hf) le_rfl

end LimitVolume

end

/-!
## Occupation bound for arbitrary stopped pieces

An initial point in s may be witnessed by a different stopping time and
a different path segment from every other point. The proof uses Tonelli
on a measurable majorant constructed from the approximants. There is no
measurability hypothesis on s or on the selection of a stopping time.
-/

section

namespace LimitVolume

variable {β : Type*} [TopologicalSpace β] [T2Space β] [Zero β]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasureSpace β] [BorelSpace β] [SFinite (volume : Measure β)]
    [Measure.OuterRegular (volume : Measure β)]

theorem occupation {f : ℕ → β × ℝ → β}
    (hm : ∀ n, Measurable (f n))
    (hf : ∀ n t, MeasurePreserving (fun x => f n (x,t)))
    {G : β → ENNReal} (hG : Measurable G) {T : ℝ} {c : ENNReal} {s : Set β}
    (hs : ∀ x ∈ s, ∃ (τ : ℝ) (Y : ℝ → β), τ ≤ T ∧
      (∀ t ∈ Icc 0 τ, Tendsto (fun n => f n (x,t)) atTop (𝓝 (Y t))) ∧
      c ≤ ∫⁻ t in Icc 0 τ, G (Y t)) :
    c * volume s ≤ (∫⁻ y, G y) * ENNReal.ofReal T := by
  let F := cost f G
  let W (x : β) := ∫⁻ t in Icc 0 T, F (x,t)
  have hF : Measurable F := measurable_cost hm hG
  have hW : Measurable W := hF.lintegral_prod_right'
  have hsub : s ⊆ {x | c ≤ W x} := by
    intro x hx
    obtain ⟨τ,Y,ht,hlim,hc⟩ := hs x hx
    refine hc.trans (le_trans ?_ (lintegral_mono_set (Icc_subset_Icc_right ht)))
    exact le_of_eq (setLIntegral_congr_fun measurableSet_Icc
      (fun t h => (cost_eq G (hlim t h)).symm))
  refine (mul_le_mul_right (measure_mono hsub) c).trans ((mul_meas_ge_le_lintegral hW c).trans ?_)
  unfold W
  rw [lintegral_lintegral_swap (f := fun x t => F (x,t)) hF.aemeasurable]
  have hb (t : ℝ) : (∫⁻ x, F (x,t)) ≤ ∫⁻ y, G y :=
    cost_bound (f := fun n x => f n (x,t)) (fun n => hf n t) hG
  refine (lintegral_mono hb).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Icc,sub_zero]

end LimitVolume

end

/-!
## Symplectic Euler steps as two volume-preserving translations

Each fixed time approximation preserves volume even when the force
is merely measurable and has been assigned arbitrary values at collisions.
-/

section

namespace Splitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def drift (h : ℝ) (x : E × E) := (h • x.2 + x.1,x.2)
def kick (F : E → E) (h : ℝ) (x : E × E) := (x.1,h • F x.1 + x.2)
def step (F : E → E) (h : ℝ) := kick F h ∘ drift h
def approx (F : E → E) (n : ℕ) (x : (E × E) × ℝ) := (step F (x.2/n))^[n] x.1

variable [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
  [SFinite (volume : Measure E)] [Measure.IsAddLeftInvariant (volume : Measure E)]

omit [NormedSpace ℝ E] in
lemma shear {g : E → E} (hg : Measurable g) :
    MeasurePreserving (fun z : E × E => (z.1,g z.1 + z.2)) :=
  (MeasurePreserving.id volume).skew_product (g := fun a b => g a + b)
    ((hg.comp measurable_fst).add measurable_snd)
    (Eventually.of_forall fun x => map_add_left_eq_self volume (g x))

lemma drift_preserving (h : ℝ) : MeasurePreserving (drift (E := E) h) := by
  have he : MeasurePreserving (Prod.swap : E × E → E × E) := Measure.measurePreserving_swap
  exact he.comp ((shear (g := fun x : E => h • x) (measurable_const.smul measurable_id)).comp he)

lemma step_preserving {F : E → E} (hF : Measurable F) (h : ℝ) :
    MeasurePreserving (step F h) :=
  (shear (g := fun x => h • F x) (measurable_const.smul hF)).comp (drift_preserving h)

lemma approx_preserving {F : E → E} (hF : Measurable F) (n : ℕ) (t : ℝ) :
    MeasurePreserving (fun x => approx F n (x,t)) :=
  (step_preserving hF (t/n)).iterate n

omit [SFinite (volume : Measure E)] [Measure.IsAddLeftInvariant (volume : Measure E)] in
lemma approx_measurable {F : E → E} (hF : Measurable F) (n : ℕ) :
    Measurable (approx F n) := by
  suffices ∀ k : ℕ, Measurable (fun x : (E × E) × ℝ => (step F (x.2/n))^[k] x.1) from this n
  intro k
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hh : Measurable (fun x : (E × E) × ℝ => x.2/(n : ℝ)) :=
      measurable_snd.div_const _
    have hq := (hh.smul ih.snd).add ih.fst
    exact hq.prodMk ((hh.smul (hF.comp hq)).add ih.snd)

end Splitting

end

/-!
## Local errors of the drift and kick

The acceleration need only be Lipschitz near the exact position
curve, with a radius which may depend on the regular segment.
-/

section

namespace Splitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x u : ℝ → E} {F : E → E} {a b h T A r : ℝ}

lemma remainder (hab : a ≤ b) {v : E} (hx : ∀ t ∈ Icc a b, HasDerivAt x (u t) t)
    (hu : ∀ t ∈ Icc a b, ‖u t - v‖ ≤ A) :
    ‖(b-a) • v + x a - x b‖ ≤ (b-a)*A := by
  let f (t : ℝ) := x t - t • v
  have he : ‖f b - f a‖ ≤ (b-a)*A := by
    refine change_le_const hab ?_
    intro t ht
    have hh := (hasDerivAt_id' t).smul_const v
    rw [one_smul] at hh
    exact ⟨_,(hx t ht).sub hh,hu t ht⟩
  rw [norm_sub_rev] at he
  rwa [show (b-a) • v + x a - x b = f a - f b by unfold f; module]

lemma drift_remainder (hA : 0 ≤ A) (hh : 0 ≤ h)
    (hx : ∀ t ∈ Icc a (a+h), HasDerivAt x (u t) t)
    (hu : ∀ t ∈ Icc a (a+h), HasDerivAt u (F (x t)) t)
    (hb : ∀ t ∈ Icc a (a+h), ‖F (x t)‖ ≤ A) :
    ‖h • u a + x a - x (a+h)‖ ≤ A*h^2 := by
  have he : ∀ t ∈ Icc a (a+h), ‖u t - u a‖ ≤ h*A := by
    intro t ht
    refine (change_le_const ht.1 (C := A) ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith [ht.2]) hA)
    intro s hs
    have h' := (show s ∈ Icc a (a+h) from Icc_subset_Icc_right ht.2 hs)
    exact ⟨_,hu s h',hb s h'⟩
  have h₁ := remainder (le_add_of_nonneg_right hh) hx he
  rw [add_sub_cancel_left] at h₁
  exact h₁.trans_eq (by ring)

lemma kick_remainder (hA : 0 ≤ A) (hh : 0 ≤ h) (hr : A*h ≤ r)
    (hx : ∀ t ∈ Icc a (a+h), HasDerivAt x (u t) t)
    (hu : ∀ t ∈ Icc a (a+h), HasDerivAt u (F (x t)) t)
    (hb : ∀ t ∈ Icc a (a+h), ‖u t‖ ≤ A)
    (hl : ∀ y, ‖y - x (a+h)‖ ≤ r → ‖F y - F (x (a+h))‖ ≤ A*‖y-x (a+h)‖) :
    ‖h • F (x (a+h)) + u a - u (a+h)‖ ≤ A^2*h^2 := by
  have he : ∀ t ∈ Icc a (a+h), ‖F (x t) - F (x (a+h))‖ ≤ A*(A*h) := by
    intro t ht
    have hd : ‖x t - x (a+h)‖ ≤ A*h := by
      rw [norm_sub_rev,mul_comm A]
      refine (change_le_const ht.2 (C := A) ?_).trans
        (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hA)
      intro s hs
      have h' := (show s ∈ Icc a (a+h) from Icc_subset_Icc_left ht.1 hs)
      exact ⟨_,hx s h',hb s h'⟩
    exact (hl _ (hd.trans hr)).trans (mul_le_mul_of_nonneg_left hd hA)
  have h₁ := remainder (le_add_of_nonneg_right hh) (u := fun t => F (x t)) hu he
  rw [add_sub_cancel_left] at h₁
  exact h₁.trans_eq (by ring)

end Splitting

end

/-!
## Propagating the error through one symplectic Euler step
-/

section

namespace Splitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x u : ℝ → E} {F : E → E} {a h T A r ε : ℝ}

/-- Uniform estimates on one exact regular segment. The force is required
to obey a linear variation bound only relative to the points of this path. -/
structure Segment (F : E → E) (x u : ℝ → E) (T A r : ℝ) : Prop where
  large : 1 ≤ A
  radius : 0 < r
  position : ∀ t ∈ Icc 0 T, HasDerivAt x (u t) t
  velocity : ∀ t ∈ Icc 0 T, HasDerivAt u (F (x t)) t
  speed : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ A
  force : ∀ t ∈ Icc 0 T, ‖F (x t)‖ ≤ A
  variation : ∀ t ∈ Icc 0 T, ∀ y, ‖y - x t‖ ≤ r → ‖F y - F (x t)‖ ≤ A*‖y-x t‖

lemma nearby_step (hh : 0 ≤ h) (p q v w y : E) :
    ‖h • p + v - y‖ ≤ h*‖p-q‖ + ‖v-w‖ + ‖h • q + w - y‖ := by
  rw [show h • p + v - y = (h • (p-q) + (v-w)) + (h • q + w - y) by module]
  apply (norm_add_le _ _).trans
  apply add_le_add_left
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh] using norm_add_le (h • (p-q)) (v-w)

def nextError (A h ε : ℝ) := (1+2*A*h)*ε + 2*A^2*h^2

lemma Segment.step_bound (hs : Segment F x u T A r)
    (ha : 0 ≤ a) (hat : a+h ≤ T) (hh : 0 ≤ h) (hh' : h ≤ 1) (hr : A*h ≤ r)
    (he : nextError A h ε ≤ r) {z : E × E}
    (hz : ‖z.1-x a‖ ≤ ε ∧ ‖z.2-u a‖ ≤ ε) :
    ‖(step F h z).1-x (a+h)‖ ≤ nextError A h ε ∧
    ‖(step F h z).2-u (a+h)‖ ≤ nextError A h ε := by
  have hA := hs.large
  have hA' : 0 ≤ A := le_trans zero_le_one hA
  have hε := (norm_nonneg _).trans hz.1
  have hsub : Icc a (a+h) ⊆ Icc 0 T := Icc_subset_Icc ha hat
  have hx t ht := hs.position t (hsub ht)
  have hu t ht := hs.velocity t (hsub ht)
  have hl := hs.variation (a+h) ⟨add_nonneg ha hh,hat⟩
  have hd := drift_remainder hA' hh hx hu fun t ht => hs.force t (hsub ht)
  have hk := kick_remainder hA' hh hr hx hu (fun t ht => hs.speed t (hsub ht)) hl
  let y := (drift h z).1
  have hy : ‖y-x (a+h)‖ ≤ h*ε + ε + A*h^2 := by
    refine (nearby_step hh z.2 (u a) z.1 (x a) _).trans ?_
    gcongr
    · exact hz.2
    · exact hz.1
  have hq : ‖y-x (a+h)‖ ≤ nextError A h ε := by
    refine hy.trans ?_
    unfold nextError
    have hu' : A ≤ 2*A^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hu' (sq_nonneg h),
      mul_le_mul_of_nonneg_right (show 1 ≤ 2*A by linarith) (mul_nonneg hh hε)]
  refine ⟨hq,?_⟩
  have hf := (hl y (hq.trans he)).trans (mul_le_mul_of_nonneg_left hy hA')
  refine (nearby_step hh (F y) (F (x (a+h))) z.2 (u a) _).trans ?_
  calc
    _ ≤ h * (A * (h*ε + ε + A*h^2)) + ε + A^2*h^2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf hh) hz.2) hk
    _ ≤ nextError A h ε := by
      unfold nextError
      nlinarith only [mul_le_mul_of_nonneg_right hh' (show 0 ≤ A*h*ε by positivity),
        mul_le_mul_of_nonneg_right hh' (show 0 ≤ A^2*h^2 by positivity)]

end Splitting

end

/-!
## Convergence along each regular solution

Use the exact error recurrence only while the approximation remains in
the tube of the local variation estimate. For sufficiently small steps
its explicit solution stays inside this tube up to the endpoint.
-/

section

namespace Splitting

open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x u : ℝ → E} {F : E → E} {h T A r t : ℝ}

def error (A h : ℝ) (k : ℕ) := A*h*((1+2*A*h)^k-1)

lemma error_succ (A h : ℝ) (k : ℕ) :
    error A h (k+1) = nextError A h (error A h k) := by
  unfold error nextError
  rw [pow_succ]
  ring

lemma error_bound (hA : 0 ≤ A) (hh : 0 ≤ h) {k : ℕ} (ht : k*h ≤ T) :
    error A h k ≤ A*h*exp (2*A*T) := by
  unfold error
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sub_le_self _ zero_le_one).trans ?_
  calc
    _ ≤ exp (2*A*h)^k :=
      pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp _) _
    _ = exp (k*(2*A*h)) := (exp_nat_mul _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left ht hA])

lemma Segment.iterate_bound (hs : Segment F x u T A r)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hr : A*h*exp (2*A*T) ≤ r)
    (k : ℕ) (ht : k*h ≤ T) :
    ‖(step F h)^[k] (x 0,u 0) - (x (k*h),u (k*h))‖ ≤ error A h k := by
  have hA := zero_le_one.trans hs.large
  have hT := le_trans (by positivity) ht
  have h₀ : A*h ≤ r := (le_mul_of_one_le_right (by positivity)
    (one_le_exp_iff.mpr (by positivity))).trans hr
  induction k with
  | zero => simp [error]
  | succ k ih =>
    have hk : (k : ℝ)*h ≤ T := le_trans (by gcongr; exact Nat.le_succ k) ht
    have hu := (error_bound hA hh ht).trans hr
    rw [error_succ] at hu
    rw [Function.iterate_succ_apply',error_succ, Nat.cast_succ,add_mul,one_mul]
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    exact norm_prod_le_iff.mpr (hs.step_bound (by positivity) ht hh hh' h₀ hu
      (norm_prod_le_iff.mp (ih hk)))

theorem Segment.converges (hs : Segment F x u T A r) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => approx F n ((x 0,u 0),t)) atTop (𝓝 (x t,u t)) := by
  have hh : Tendsto (fun n : ℕ => t / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hε : Tendsto (fun n : ℕ => A*(t/(n:ℝ))*exp (2*A*T)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (tendsto_const_nhds (x := A) |>.mul hh).mul (tendsto_const_nhds (x := exp (2*A*T)))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hh.eventually_lt_const zero_lt_one,hε.eventually_lt_const hs.radius,
    hε.eventually_lt_const he,eventually_gt_atTop 0] with n hn hr he' hn'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have ht' : (n:ℝ)*(t/n) = t := mul_div_cancel₀ _ hn0
  have hnT := ht'.le.trans ht.2
  have h₁ := div_nonneg ht.1 (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := hs.iterate_bound h₁ hn.le hr.le n hnT
  rw [ht'] at h₂
  rw [dist_eq_norm]
  exact h₂.trans_lt ((error_bound (zero_le_one.trans hs.large) h₁ hnT).trans_lt he')

end Splitting

end

/-!
## Occupation estimate for second-order systems

The force can be singular off the paths. Neither a differentiable flow
nor a common lower bound on each path's radius of regularity is needed.
-/

section

namespace Splitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [SFinite (volume : Measure E)] [Measure.IsAddLeftInvariant (volume : Measure E)]
    [Measure.OuterRegular (volume : Measure (E × E))]

theorem occupation {F : E → E} (hF : Measurable F) {G : E × E → ENNReal}
    (hG : Measurable G) {T : ℝ} {c : ENNReal} {s : Set (E × E)}
    (hs : ∀ z ∈ s, ∃ (τ A r : ℝ) (x u : ℝ → E), τ ≤ T ∧ (x 0,u 0) = z ∧
      Segment F x u τ A r ∧ c ≤ ∫⁻ t in Icc 0 τ, G (x t,u t)) :
    c * volume s ≤ (∫⁻ y, G y) * ENNReal.ofReal T := by
  apply LimitVolume.occupation (approx_measurable hF) (approx_preserving hF) hG
  intro z hz
  obtain ⟨τ,A,r,x,u,ht,rfl,hseg,hc⟩ := hs z hz
  exact ⟨τ,fun t => (x t,u t),ht,fun _ h => hseg.converges h,hc⟩

end Splitting

end

end TruthMines.FiveBody
