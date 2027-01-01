/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TruthMines.Core.Dynamics.Ergodic.MaximalErgodic

/-!
# Birkhoff's Pointwise Ergodic Theorem

This module proves Birkhoff's Pointwise Ergodic Theorem on finite measure spaces using
Mathlib's `T`-invariant `σ`-algebra `MeasurableSpace.invariants T`, together with `L¹` mean
ergodic convergence, the ergodic constant-limit specialization, and the measurable-set
visit-frequency corollary.

## Main theorems

* `birkhoff_pointwise_ergodic`: for a measure-preserving map `T` on a finite measure space
  `(α, μ)` and `f ∈ L¹(μ)`,
  `∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (μ[f | MeasurableSpace.invariants T] x))`.
* `birkhoff_L1_ergodic` / `birkhoff_eLpNorm_one_ergodic`: `L¹` mean ergodic convergence to
  `μ[f | MeasurableSpace.invariants T]`.
* `ae_tendsto_birkhoffAverage_const_of_ergodic`: for an ergodic map on a finite measure space,
  the Birkhoff averages converge a.e. to `(μ Set.univ).toReal⁻¹ * ∫ x, f x ∂μ`.
* `ae_tendsto_birkhoffAverage_integral_of_ergodic`: probability-space specialization with limit
  `∫ x, f x ∂μ`.
* `ae_tendsto_visitFrequency_of_ergodic` / `ae_tendsto_visitFrequency_prob_of_ergodic`:
  asymptotic visit frequency of measurable sets along almost every orbit.

## References

* G. D. Birkhoff, *Proof of the ergodic theorem*, Proc. Natl. Acad. Sci. USA 17 (1931), 656–660.
* P. Walters, *An Introduction to Ergodic Theory*, Springer GTM 79 (1982), Theorem 1.14.
* M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*,
  Springer GTM 259 (2011), Theorem 2.30.
* U. Krengel, *Ergodic Theorems*, de Gruyter (1985), Ch. 1, Theorem 2.3.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TruthMines.Core.Dynamics.Ergodic

section InvariantsHelpers

variable {α : Type*} [MeasurableSpace α]

/-- On a finite measure space, the measure trimmed to `MeasurableSpace.invariants T` is finite. -/
theorem isFiniteMeasure_trim_invariants (μ : Measure α) [IsFiniteMeasure μ]
    (T : α → α) : IsFiniteMeasure (μ.trim (MeasurableSpace.invariants_le T)) :=
  isFiniteMeasure_trim (MeasurableSpace.invariants_le T)

/-- On a finite measure space, the measure trimmed to `MeasurableSpace.invariants T` is
`σ`-finite. -/
theorem sigmaFinite_trim_invariants (μ : Measure α) [IsFiniteMeasure μ]
    (T : α → α) : SigmaFinite (μ.trim (MeasurableSpace.invariants_le T)) := by
  have := isFiniteMeasure_trim_invariants μ T
  infer_instance

/-- Conditional expectation with respect to `MeasurableSpace.invariants T` is strictly
`T`-invariant. -/
theorem condExp_invariants_comp (μ : Measure α) (T : α → α) (f : α → ℝ) :
    μ[f | MeasurableSpace.invariants T] ∘ T = μ[f | MeasurableSpace.invariants T] :=
  MeasurableSpace.comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable

private theorem measurable_invariants_of_comp_eq {β : Type*} [MeasurableSpace β]
    {T : α → α} {g : α → β} (hg : Measurable g) (hcomp : g ∘ T = g) :
    Measurable[MeasurableSpace.invariants T] g :=
  MeasurableSpace.measurable_invariants_dom.mpr ⟨hg, fun _ _ => by rw [hcomp]⟩

end InvariantsHelpers

section ERealLimsupLiminf

private theorem ereal_le_of_forall_gt {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  induction b with
  | top => exact le_top
  | bot =>
    induction a with
    | bot => exact le_rfl
    | top =>
      have h0 := h 0 (EReal.bot_lt_coe 0)
      exact absurd h0 (not_le_of_gt (EReal.coe_lt_top 0))
    | coe x =>
      have hlt := h (x - 1) (EReal.bot_lt_coe (x - 1))
      rw [EReal.coe_le_coe_iff] at hlt
      linarith
  | coe y =>
    induction a with
    | bot => exact bot_le
    | top =>
      have h1 := h (y + 1) (EReal.coe_lt_coe_iff.mpr (by linarith))
      exact absurd h1 (not_le_of_gt (EReal.coe_lt_top (y + 1)))
    | coe x =>
      rw [EReal.coe_le_coe_iff]
      by_contra hnot
      push Not at hnot
      have hmid := h ((y + x) / 2) (EReal.coe_lt_coe_iff.mpr (by linarith))
      rw [EReal.coe_le_coe_iff] at hmid
      linarith

private theorem ereal_le_of_forall_lt {a b : EReal}
    (h : ∀ r : ℝ, (r : EReal) < a → (r : EReal) ≤ b) : a ≤ b := by
  induction a with
  | bot => exact bot_le
  | top =>
    induction b with
    | top => exact le_rfl
    | bot =>
      have h0 := h 0 (EReal.coe_lt_top 0)
      exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe y =>
      have h1 := h (y + 1) (EReal.coe_lt_top (y + 1))
      rw [EReal.coe_le_coe_iff] at h1
      linarith
  | coe x =>
    induction b with
    | top => exact le_top
    | bot =>
      have h1 := h (x - 1) (EReal.coe_lt_coe_iff.mpr (by linarith))
      exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe (x - 1)))
    | coe y =>
      rw [EReal.coe_le_coe_iff]
      by_contra hnot
      push Not at hnot
      have hmid := h ((y + x) / 2) (EReal.coe_lt_coe_iff.mpr (by linarith))
      rw [EReal.coe_le_coe_iff] at hmid
      linarith

private theorem ereal_exists_between_lt_coe {a : EReal} {r : ℝ} (h : a < (r : EReal)) :
    ∃ r' : ℝ, a < (r' : EReal) ∧ r' < r := by
  induction a with
  | top => exact absurd h (not_lt.mpr le_top)
  | bot => exact ⟨r - 1, EReal.bot_lt_coe _, by linarith⟩
  | coe x =>
    rw [EReal.coe_lt_coe_iff] at h
    exact ⟨(x + r) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩

private theorem ereal_exists_between_coe_lt {a : EReal} {r : ℝ} (h : (r : EReal) < a) :
    ∃ r' : ℝ, r < r' ∧ (r' : EReal) < a := by
  induction a with
  | bot => exact absurd h (not_lt.mpr bot_le)
  | top => exact ⟨r + 1, by linarith, EReal.coe_lt_top _⟩
  | coe x =>
    rw [EReal.coe_lt_coe_iff] at h
    exact ⟨(r + x) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private theorem ereal_exists_rat_between {a b : EReal} (h : a < b) :
    ∃ p q : ℚ, p < q ∧ a < ((p : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < b := by
  induction a with
  | top => exact absurd h (not_lt.mpr le_top)
  | bot =>
    induction b with
    | bot => exact absurd h (lt_irrefl _)
    | top => exact ⟨0, 1, by norm_num, EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
    | coe y =>
      obtain ⟨q, hq⟩ := exists_rat_lt y
      exact ⟨q - 1, q, by linarith, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr hq⟩
  | coe x =>
    induction b with
    | bot => exact absurd h (not_lt.mpr bot_le)
    | top =>
      obtain ⟨p, hp⟩ := exists_rat_gt x
      exact ⟨p, p + 1, by linarith, EReal.coe_lt_coe_iff.mpr hp, EReal.coe_lt_top _⟩
    | coe y =>
      rw [EReal.coe_lt_coe_iff] at h
      obtain ⟨p, hxp, hpy⟩ := exists_rat_btwn h
      obtain ⟨q, hpq, hqy⟩ := exists_rat_btwn hpy
      exact ⟨p, q, Rat.cast_lt.mp hpq, EReal.coe_lt_coe_iff.mpr hxp, EReal.coe_lt_coe_iff.mpr hqy⟩

private theorem ereal_limsup_le_of_eventually_add_mul {u v c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 1)) (hd : Tendsto d atTop (𝓝 0))
    (hc_nonneg : ∀ᶠ n in atTop, 0 ≤ c n)
    (hrel : ∀ᶠ n in atTop, v n = c n * u n + d n) :
    limsup (fun n => (v n : EReal)) atTop ≤ limsup (fun n => (u n : EReal)) atTop := by
  refine ereal_le_of_forall_gt fun r hr => ?_
  obtain ⟨r', hr', hr'r⟩ := ereal_exists_between_lt_coe hr
  have hu : ∀ᶠ n in atTop, (u n : EReal) < (r' : EReal) :=
    eventually_lt_of_limsup_lt hr'
  have hlim : Tendsto (fun n => c n * r' + d n) atTop (𝓝 r') := by
    simpa using (hc.mul_const r').add hd
  have hbound : ∀ᶠ n in atTop, c n * r' + d n ≤ r :=
    (hlim.eventually (gt_mem_nhds hr'r)).mono fun _ h => h.le
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hu, hc_nonneg, hrel, hbound] with n hun hcn hvn hbd
  rw [EReal.coe_le_coe_iff]
  rw [EReal.coe_lt_coe_iff] at hun
  have hmul : c n * u n ≤ c n * r' := mul_le_mul_of_nonneg_left hun.le hcn
  linarith

private theorem ereal_liminf_ge_of_eventually_add_mul {u v c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 1)) (hd : Tendsto d atTop (𝓝 0))
    (hc_nonneg : ∀ᶠ n in atTop, 0 ≤ c n)
    (hrel : ∀ᶠ n in atTop, v n = c n * u n + d n) :
    liminf (fun n => (u n : EReal)) atTop ≤ liminf (fun n => (v n : EReal)) atTop := by
  refine ereal_le_of_forall_lt fun r hr => ?_
  obtain ⟨r', hrr', hr'⟩ := ereal_exists_between_coe_lt hr
  have hu : ∀ᶠ n in atTop, (r' : EReal) < (u n : EReal) :=
    eventually_lt_of_lt_liminf hr'
  have hlim : Tendsto (fun n => c n * r' + d n) atTop (𝓝 r') := by
    simpa using (hc.mul_const r').add hd
  have hbound : ∀ᶠ n in atTop, r ≤ c n * r' + d n :=
    (hlim.eventually (lt_mem_nhds hrr')).mono fun _ h => h.le
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hu, hc_nonneg, hrel, hbound] with n hun hcn hvn hbd
  rw [EReal.coe_le_coe_iff]
  rw [EReal.coe_lt_coe_iff] at hun
  have hmul : c n * r' ≤ c n * u n := mul_le_mul_of_nonneg_left hun.le hcn
  linarith

private theorem tendsto_nat_div_add_one :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  refine Tendsto.congr' (h.mono fun _ h => h.symm) ?_
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub h0

private theorem tendsto_add_one_div_nat :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have h : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpos]
  refine Tendsto.congr' (h.mono fun _ h => h.symm) ?_
  have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.add h0

private theorem limsup_shift_one {u : ℕ → EReal} :
    limsup (fun n => u (n + 1)) atTop = limsup u atTop := by
  have hcomp : (fun n => u (n + 1)) = u ∘ (fun n => n + 1) := rfl
  rw [hcomp, Filter.limsup_comp, Filter.map_add_atTop_eq_nat 1]

private theorem liminf_shift_one {u : ℕ → EReal} :
    liminf (fun n => u (n + 1)) atTop = liminf u atTop := by
  have hcomp : (fun n => u (n + 1)) = u ∘ (fun n => n + 1) := rfl
  rw [hcomp, Filter.liminf_comp, Filter.map_add_atTop_eq_nat 1]

private theorem birkhoffAverage_succ_eq {α : Type*} (T : α → α) (f : α → ℝ) (x : α)
    {n : ℕ} (hn : 1 ≤ n) :
    birkhoffAverage ℝ T f (n + 1) x =
      ((n : ℝ) / ((n : ℝ) + 1)) * birkhoffAverage ℝ T f n (T x) +
        f x / ((n : ℝ) + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [birkhoffAverage, birkhoffSum_succ_apply', Nat.cast_add, Nat.cast_one, smul_eq_mul]
  field_simp [hn0, hn1]
  ring

private theorem birkhoffAverage_comp_eq {α : Type*} (T : α → α) (f : α → ℝ) (x : α)
    {n : ℕ} (hn : 1 ≤ n) :
    birkhoffAverage ℝ T f n (T x) =
      (((n : ℝ) + 1) / (n : ℝ)) * birkhoffAverage ℝ T f (n + 1) x +
        (-f x / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [birkhoffAverage, birkhoffSum_succ_apply', Nat.cast_add, Nat.cast_one, smul_eq_mul]
  field_simp [hn0, hn1]
  ring

/-- The extended-real `limsup` of Birkhoff averages is strictly `T`-invariant at every point. -/
theorem limsup_birkhoffAverage_comp {α : Type*} (T : α → α) (f : α → ℝ) (x : α) :
    limsup (fun n => ((birkhoffAverage ℝ T f n (T x) : ℝ) : EReal)) atTop =
      limsup (fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop := by
  have hd1 : Tendsto (fun n : ℕ => f x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hd2 : Tendsto (fun n : ℕ => -f x / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_antisymm
  · rw [← limsup_shift_one (u := fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal))]
    exact ereal_limsup_le_of_eventually_add_mul tendsto_add_one_div_nat hd2
      (Eventually.of_forall fun n => by positivity)
      ((eventually_ge_atTop 1).mono fun n hn => birkhoffAverage_comp_eq T f x hn)
  · rw [← limsup_shift_one (u := fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal))]
    exact ereal_limsup_le_of_eventually_add_mul tendsto_nat_div_add_one hd1
      (Eventually.of_forall fun n => by positivity)
      ((eventually_ge_atTop 1).mono fun n hn => birkhoffAverage_succ_eq T f x hn)

/-- The extended-real `liminf` of Birkhoff averages is strictly `T`-invariant at every point. -/
theorem liminf_birkhoffAverage_comp {α : Type*} (T : α → α) (f : α → ℝ) (x : α) :
    liminf (fun n => ((birkhoffAverage ℝ T f n (T x) : ℝ) : EReal)) atTop =
      liminf (fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop := by
  have hd1 : Tendsto (fun n : ℕ => f x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hd2 : Tendsto (fun n : ℕ => -f x / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_antisymm
  · rw [← liminf_shift_one (u := fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal))]
    exact ereal_liminf_ge_of_eventually_add_mul tendsto_nat_div_add_one hd1
      (Eventually.of_forall fun n => by positivity)
      ((eventually_ge_atTop 1).mono fun n hn => birkhoffAverage_succ_eq T f x hn)
  · rw [← liminf_shift_one (u := fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal))]
    exact ereal_liminf_ge_of_eventually_add_mul tendsto_add_one_div_nat hd2
      (Eventually.of_forall fun n => by positivity)
      ((eventually_ge_atTop 1).mono fun n hn => birkhoffAverage_comp_eq T f x hn)

end ERealLimsupLiminf

section PointwiseExistence

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

private theorem measurable_birkhoffAverage_of_measurable {f : α → ℝ} (hTm : Measurable T)
    (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffAverage ℝ T f n) := by
  have hfun : birkhoffAverage ℝ T f n = fun x => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x) := by
    ext x; simp [birkhoffAverage, birkhoffSum]
  rw [hfun]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ => hf.comp (hTm.iterate k))

omit [MeasurableSpace α] in
private theorem exists_birkhoffAverage_gt_of_lt_limsup {f : α → ℝ} {x : α} {b : ℝ}
    (h : (b : EReal) < limsup (fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop) :
    ∃ n ≥ 1, b < birkhoffAverage ℝ T f n x := by
  by_contra hnot
  push Not at hnot
  have hle : limsup (fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop ≤ (b : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact EReal.coe_le_coe_iff.mpr (hnot n hn)
  exact not_lt.mpr hle h

omit [MeasurableSpace α] in
private theorem exists_birkhoffAverage_lt_of_liminf_lt {f : α → ℝ} {x : α} {a : ℝ}
    (h : liminf (fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop < (a : EReal)) :
    ∃ n ≥ 1, birkhoffAverage ℝ T f n x < a := by
  by_contra hnot
  push Not at hnot
  have hge : (a : EReal) ≤ liminf (fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact EReal.coe_le_coe_iff.mpr (hnot n hn)
  exact not_lt.mpr hge h

/-- For a measurable integrable function on a finite measure space, the Birkhoff averages
converge almost everywhere to an `MeasurableSpace.invariants T`-measurable real function. -/
private theorem exists_ae_tendsto_birkhoffAverage_of_measurable [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : α → ℝ} (hf_meas : Measurable f) (hf : Integrable f μ) :
    ∃ g : α → ℝ, Measurable[MeasurableSpace.invariants T] g ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (g x)) := by
  let fSup : α → EReal :=
    fun x => limsup (fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop
  let fInf : α → EReal :=
    fun x => liminf (fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop
  have hfSup_meas : Measurable fSup :=
    Measurable.limsup fun n =>
      (measurable_birkhoffAverage_of_measurable hT.measurable hf_meas n).coe_real_ereal
  have hfInf_meas : Measurable fInf :=
    Measurable.liminf fun n =>
      (measurable_birkhoffAverage_of_measurable hT.measurable hf_meas n).coe_real_ereal
  have hfSup_inv : fSup ∘ T = fSup := funext (limsup_birkhoffAverage_comp T f)
  have hfInf_inv : fInf ∘ T = fInf := funext (liminf_birkhoffAverage_comp T f)
  have h_gap_zero : ∀ a b : ℝ, a < b →
      μ {x | fInf x < (a : EReal) ∧ (b : EReal) < fSup x} = 0 := by
    intro a b hab
    set A : Set α := {x | fInf x < (a : EReal) ∧ (b : EReal) < fSup x}
    have hA_meas : MeasurableSet A :=
      (measurableSet_lt hfInf_meas measurable_const).inter
        (measurableSet_lt measurable_const hfSup_meas)
    have hA_inv : T ⁻¹' A = A := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, A]
      rw [show fInf (T x) = fInf x from congrFun hfInf_inv x,
        show fSup (T x) = fSup x from congrFun hfSup_inv x]
    have hA_sub_gt : A ∩ {x | ∃ n ≥ 1, b < birkhoffAverage ℝ T f n x} = A :=
      Set.inter_eq_left.mpr fun x hx => exists_birkhoffAverage_gt_of_lt_limsup hx.2
    have hA_sub_lt : A ∩ {x | ∃ n ≥ 1, birkhoffAverage ℝ T f n x < a} = A :=
      Set.inter_eq_left.mpr fun x hx => exists_birkhoffAverage_lt_of_liminf_lt hx.1
    have hgt := hopf_maximal_ergodic_threshold_gt hT hA_meas.nullMeasurableSet
      hA_inv.eventuallyEq (measure_ne_top μ A) hf.integrableOn b
    have hlt := hopf_maximal_ergodic_threshold_lt hT hA_meas.nullMeasurableSet
      hA_inv.eventuallyEq (measure_ne_top μ A) hf.integrableOn a
    rw [hA_sub_gt] at hgt
    rw [hA_sub_lt] at hlt
    have hreal_zero : μ.real A = 0 := by
      have hnn : 0 ≤ μ.real A := ENNReal.toReal_nonneg
      nlinarith
    exact (ENNReal.toReal_eq_zero_iff (μ A)).mp hreal_zero |>.resolve_right (measure_ne_top μ A)
  have h_ae_eq : ∀ᵐ x ∂μ, fInf x = fSup x := by
    rw [ae_iff]
    have hsub : {x | ¬ fInf x = fSup x} ⊆
        ⋃ p : ℚ, ⋃ q : ℚ, ⋃ (_ : p < q),
          {x | fInf x < ((p : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < fSup x} := by
      intro x hx
      have hlt : fInf x < fSup x := lt_of_le_of_ne liminf_le_limsup hx
      obtain ⟨p, q, hpq, hxp, hxq⟩ := ereal_exists_rat_between hlt
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hpq, hxp, hxq⟩⟩⟩
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun p => measure_iUnion_null fun q => measure_iUnion_null fun hpq => ?_
    exact h_gap_zero (p : ℝ) (q : ℝ) (Rat.cast_lt.mpr hpq)
  have h_ae_ne_top : ∀ᵐ x ∂μ, fSup x ≠ ⊤ := by
    rw [ae_iff]
    set B : Set α := {x | ¬ fSup x ≠ ⊤}
    have hB_eq : B = {x | fSup x = ⊤} := by ext x; simp [B]
    have hB_meas : MeasurableSet B := by
      rw [hB_eq]; exact hfSup_meas (measurableSet_singleton ⊤)
    have hB_inv : T ⁻¹' B = B := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, B]
      rw [show fSup (T x) = fSup x from congrFun hfSup_inv x]
    have h_all_M : ∀ M : ℝ, M * μ.real B ≤ ∫ x in B, f x ∂μ := by
      intro M
      have hsub : B ∩ {x | ∃ n ≥ 1, M < birkhoffAverage ℝ T f n x} = B := by
        refine Set.inter_eq_left.mpr fun x hx => ?_
        have htop : fSup x = ⊤ := not_not.mp hx
        exact exists_birkhoffAverage_gt_of_lt_limsup (by dsimp only [fSup] at htop; rw [htop]; exact EReal.coe_lt_top M)
      have h := hopf_maximal_ergodic_threshold_gt hT hB_meas.nullMeasurableSet
        hB_inv.eventuallyEq (measure_ne_top μ B) hf.integrableOn M
      rwa [hsub] at h
    have hreal_zero : μ.real B = 0 := by
      by_contra hne
      have hpos : 0 < μ.real B := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      have hM := h_all_M (((∫ x in B, f x ∂μ) + 1) / μ.real B)
      rw [div_mul_cancel₀ _ hne] at hM
      linarith
    exact (ENNReal.toReal_eq_zero_iff (μ B)).mp hreal_zero |>.resolve_right (measure_ne_top μ B)
  have h_ae_ne_bot : ∀ᵐ x ∂μ, fInf x ≠ ⊥ := by
    rw [ae_iff]
    set C : Set α := {x | ¬ fInf x ≠ ⊥}
    have hC_eq : C = {x | fInf x = ⊥} := by ext x; simp [C]
    have hC_meas : MeasurableSet C := by
      rw [hC_eq]; exact hfInf_meas (measurableSet_singleton ⊥)
    have hC_inv : T ⁻¹' C = C := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, C]
      rw [show fInf (T x) = fInf x from congrFun hfInf_inv x]
    have h_all_M : ∀ M : ℝ, ∫ x in C, f x ∂μ ≤ M * μ.real C := by
      intro M
      have hsub : C ∩ {x | ∃ n ≥ 1, birkhoffAverage ℝ T f n x < M} = C := by
        refine Set.inter_eq_left.mpr fun x hx => ?_
        have hbot : fInf x = ⊥ := not_not.mp hx
        exact exists_birkhoffAverage_lt_of_liminf_lt (by dsimp only [fInf] at hbot; rw [hbot]; exact EReal.bot_lt_coe M)
      have h := hopf_maximal_ergodic_threshold_lt hT hC_meas.nullMeasurableSet
        hC_inv.eventuallyEq (measure_ne_top μ C) hf.integrableOn M
      rwa [hsub] at h
    have hreal_zero : μ.real C = 0 := by
      by_contra hne
      have hpos : 0 < μ.real C := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      have hM := h_all_M (((∫ x in C, f x ∂μ) - 1) / μ.real C)
      rw [div_mul_cancel₀ _ hne] at hM
      linarith
    exact (ENNReal.toReal_eq_zero_iff (μ C)).mp hreal_zero |>.resolve_right (measure_ne_top μ C)
  let g : α → ℝ := fun x => (fSup x).toReal
  have hg_meas : Measurable[MeasurableSpace.invariants T] g :=
    measurable_invariants_of_comp_eq hfSup_meas.ereal_toReal (by
      funext x
      exact congrArg EReal.toReal (congrFun hfSup_inv x))
  refine ⟨g, hg_meas, ?_⟩
  filter_upwards [h_ae_eq, h_ae_ne_top, h_ae_ne_bot] with x hEq hTop hBot
  have hSup_coe : (g x : EReal) = fSup x := EReal.coe_toReal hTop (hEq ▸ hBot)
  have hInf_coe : (g x : EReal) = fInf x := hSup_coe.trans hEq.symm
  have hE : Tendsto (fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop
      (𝓝 ((g x : ℝ) : EReal)) :=
    tendsto_of_le_liminf_of_limsup_le hInf_coe.le hSup_coe.ge
  exact EReal.tendsto_coe.mp hE

private theorem exists_ae_tendsto_birkhoffAverage [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : α → ℝ} (hf : Integrable f μ) :
    ∃ g : α → ℝ, Measurable[MeasurableSpace.invariants T] g ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (g x)) := by
  let f' := hf.aestronglyMeasurable.mk f
  have hf'_meas : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hff' : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  obtain ⟨g, hg_meas, hg_tendsto⟩ :=
    exists_ae_tendsto_birkhoffAverage_of_measurable hT hf'_meas (hf.congr hff')
  refine ⟨g, hg_meas, ?_⟩
  filter_upwards [hg_tendsto, ae_forall_birkhoffAverage_eq_of_ae_eq hT hff'] with x hx heq
  simpa only [heq] using hx

/-- Fatou-type `L¹` contractivity for the pointwise a.e. limit of Birkhoff averages. -/
private theorem integrable_and_integral_abs_le_of_ae_tendsto_birkhoffAverage
    (hT : MeasurePreserving T μ μ) {f g : α → ℝ} (hf : Integrable f μ)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ ∫ x, |g x| ∂μ ≤ ∫ x, |f x| ∂μ := by
  have hg_asm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (integrable_birkhoffAverage hT hf n).aestronglyMeasurable) hg
  have h_lint_le : ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ENNReal.ofReal (∫ x, |f x| ∂μ) := by
    have h_ae_liminf :
        (fun x => ‖g x‖ₑ) =ᵐ[μ]
          fun x => liminf (fun n => ‖birkhoffAverage ℝ T f n x‖ₑ) atTop := by
      filter_upwards [hg] with x hx
      exact (hx.enorm.liminf_eq).symm
    rw [lintegral_congr_ae h_ae_liminf]
    calc
      ∫⁻ x, liminf (fun n => ‖birkhoffAverage ℝ T f n x‖ₑ) atTop ∂μ
          ≤ liminf (fun n => ∫⁻ x, ‖birkhoffAverage ℝ T f n x‖ₑ ∂μ) atTop :=
        lintegral_liminf_le' fun n =>
          (integrable_birkhoffAverage hT hf n).aestronglyMeasurable.enorm
      _ ≤ limsup (fun n => ∫⁻ x, ‖birkhoffAverage ℝ T f n x‖ₑ ∂μ) atTop :=
        liminf_le_limsup
      _ ≤ ENNReal.ofReal (∫ x, |f x| ∂μ) := by
        refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
        rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable_birkhoffAverage hT hf n)]
        exact ENNReal.ofReal_le_ofReal (integral_abs_birkhoffAverage_le hT hf n)
  have hg_int : Integrable g μ :=
    ⟨hg_asm, lt_of_le_of_lt h_lint_le ENNReal.ofReal_lt_top⟩
  refine ⟨hg_int, ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_enorm hg_int] at h_lint_le
  have hnn : 0 ≤ ∫ x, |f x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  simpa [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff hnn).mp h_lint_le

private theorem tendsto_L1_birkhoffAverage_of_bdd [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f g : α → ℝ} (hf : Integrable f μ)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hbdd : ∀ x, |f x| ≤ C)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T f n x - g x| ∂μ) atTop (𝓝 0) := by
  have hg_int : Integrable g μ :=
    (integrable_and_integral_abs_le_of_ae_tendsto_birkhoffAverage hT hf hg).1
  have hA_bdd : ∀ n x, |birkhoffAverage ℝ T f n x| ≤ C := by
    intro n x
    by_cases hn : n = 0
    · subst hn; simpa [birkhoffAverage] using hC_nonneg
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
      calc
        (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, f (T^[k] x)|
            ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |f (T^[k] x)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, C := by
          gcongr; exact hbdd _
        _ = C := by
          simp [inv_mul_cancel_left₀ hn_pos.ne']
  have hg_bdd : ∀ᵐ x ∂μ, |g x| ≤ C := by
    filter_upwards [hg] with x hx
    exact le_of_tendsto hx.abs (Eventually.of_forall fun n => hA_bdd n x)
  have hlim : Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T f n x - g x| ∂μ) atTop
      (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * C)
      (fun n => ((integrable_birkhoffAverage hT hf n).sub hg_int).abs.aestronglyMeasurable)
      (integrable_const (2 * C)) ?_ ?_
    · intro n
      filter_upwards [hg_bdd] with x hgx
      rw [Real.norm_eq_abs, abs_abs]
      calc
        |birkhoffAverage ℝ T f n x - g x|
            ≤ |birkhoffAverage ℝ T f n x| + |g x| := abs_sub _ _
        _ ≤ C + C := add_le_add (hA_bdd n x) hgx
        _ = 2 * C := by ring
    · filter_upwards [hg] with x hx
      simpa using (hx.sub (tendsto_const_nhds (x := g x))).abs
  simpa using hlim

private theorem tendsto_L1_birkhoffAverage_of_ae_tendsto [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f g : α → ℝ} (hf : Integrable f μ)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T f n x - g x| ∂μ) atTop (𝓝 0) := by
  have hg_int : Integrable g μ :=
    (integrable_and_integral_abs_le_of_ae_tendsto_birkhoffAverage hT hf hg).1
  let trunc : ℕ → α → ℝ := fun M x => max (-(M : ℝ)) (min (M : ℝ) (f x))
  have htrunc_bdd : ∀ M x, |trunc M x| ≤ (M : ℝ) := by
    intro M x
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)
  have htrunc_le_abs : ∀ M x, |trunc M x| ≤ |f x| := by
    intro M x
    rw [abs_le]
    constructor
    · refine le_max_of_le_right (le_min ?_ (neg_abs_le (f x)))
      linarith [abs_nonneg (f x), Nat.cast_nonneg (α := ℝ) M]
    · exact max_le (by linarith [abs_nonneg (f x), Nat.cast_nonneg (α := ℝ) M])
        ((min_le_right _ _).trans (le_abs_self (f x)))
  have htrunc_int : ∀ M, Integrable (trunc M) μ := fun M =>
    hf.abs.mono'
      ((aestronglyMeasurable_const).sup (aestronglyMeasurable_const.inf hf.aestronglyMeasurable))
      (ae_of_all μ fun x => by simpa [Real.norm_eq_abs] using htrunc_le_abs M x)
  have htrunc_tendsto_L1 : Tendsto (fun M => ∫ x, |f x - trunc M x| ∂μ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun M => ∫ x, |f x - trunc M x| ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 2 * |f x|)
        (fun M => (hf.sub (htrunc_int M)).abs.aestronglyMeasurable)
        (hf.abs.const_mul 2) ?_ ?_
      · intro M
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_abs]
        calc
          |f x - trunc M x| ≤ |f x| + |trunc M x| := abs_sub _ _
          _ ≤ |f x| + |f x| := by linarith [htrunc_le_abs M x]
          _ = 2 * |f x| := by ring
      · filter_upwards with x
        obtain ⟨N, hN⟩ := exists_nat_gt |f x|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with M hM
        have hfx : |f x| ≤ (M : ℝ) := hN.le.trans (Nat.cast_le.mpr hM)
        rcases abs_le.mp hfx with ⟨hl, hr⟩
        have htr : trunc M x = f x := by
          simp [trunc, min_eq_right hr, max_eq_right hl]
        simp [htr]
    simpa using hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htrunc_tendsto_L1 (ε / 3) (by positivity)
  have hM_lt : ∫ x, |f x - trunc M x| ∂μ < ε / 3 := by
    have := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
    exact this
  obtain ⟨gM, _, hgM_tendsto⟩ := exists_ae_tendsto_birkhoffAverage hT (htrunc_int M)
  have hgM_int : Integrable gM μ :=
    (integrable_and_integral_abs_le_of_ae_tendsto_birkhoffAverage hT (htrunc_int M) hgM_tendsto).1
  have hdiff_tendsto : ∀ᵐ x ∂μ,
      Tendsto (fun n => birkhoffAverage ℝ T (fun y => f y - trunc M y) n x) atTop
        (𝓝 (g x - gM x)) := by
    filter_upwards [hg, hgM_tendsto] with x hgx hgMx
    have : (fun n => birkhoffAverage ℝ T (fun y => f y - trunc M y) n x) =
        fun n => birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (trunc M) n x := by
      ext n; exact birkhoffAverage_sub_apply n x
    rw [this]
    exact hgx.sub hgMx
  have hdiff_L1 : ∫ x, |g x - gM x| ∂μ ≤ ∫ x, |f x - trunc M x| ∂μ :=
    (integrable_and_integral_abs_le_of_ae_tendsto_birkhoffAverage hT (hf.sub (htrunc_int M))
      hdiff_tendsto).2
  have hM_conv := tendsto_L1_birkhoffAverage_of_bdd hT (htrunc_int M)
    (Nat.cast_nonneg M) (htrunc_bdd M) hgM_tendsto
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hM_conv (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hN_lt : ∫ x, |birkhoffAverage ℝ T (trunc M) n x - gM x| ∂μ < ε / 3 := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
    exact this
  have h_tri : ∀ x, |birkhoffAverage ℝ T f n x - g x| ≤
      |birkhoffAverage ℝ T (f - trunc M) n x| +
        |birkhoffAverage ℝ T (trunc M) n x - gM x| + |g x - gM x| := by
    intro x
    rw [birkhoffAverage_sub_apply]
    have h1 : birkhoffAverage ℝ T f n x - g x =
        (birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (trunc M) n x) +
          (birkhoffAverage ℝ T (trunc M) n x - gM x) - (g x - gM x) := by ring
    rw [h1]
    have ha := abs_sub
      ((birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (trunc M) n x) +
        (birkhoffAverage ℝ T (trunc M) n x - gM x))
      (g x - gM x)
    have hb := abs_add_le
      (birkhoffAverage ℝ T f n x - birkhoffAverage ℝ T (trunc M) n x)
      (birkhoffAverage ℝ T (trunc M) n x - gM x)
    linarith
  have h_int1 : Integrable (fun x => |birkhoffAverage ℝ T (f - trunc M) n x|) μ :=
    (integrable_birkhoffAverage hT (hf.sub (htrunc_int M)) n).abs
  have h_int2 : Integrable (fun x => |birkhoffAverage ℝ T (trunc M) n x - gM x|) μ :=
    ((integrable_birkhoffAverage hT (htrunc_int M) n).sub hgM_int).abs
  have h_int3 : Integrable (fun x => |g x - gM x|) μ := (hg_int.sub hgM_int).abs
  have h_int_bound : ∫ x, |birkhoffAverage ℝ T f n x - g x| ∂μ ≤
      (∫ x, |birkhoffAverage ℝ T (f - trunc M) n x| ∂μ) +
        (∫ x, |birkhoffAverage ℝ T (trunc M) n x - gM x| ∂μ) +
        (∫ x, |g x - gM x| ∂μ) := by
    calc
      ∫ x, |birkhoffAverage ℝ T f n x - g x| ∂μ
          ≤ ∫ x, (|birkhoffAverage ℝ T (f - trunc M) n x| +
              |birkhoffAverage ℝ T (trunc M) n x - gM x| + |g x - gM x|) ∂μ :=
        integral_mono ((integrable_birkhoffAverage hT hf n).sub hg_int).abs
          ((h_int1.add h_int2).add h_int3) h_tri
      _ = (∫ x, (|birkhoffAverage ℝ T (f - trunc M) n x| +
            |birkhoffAverage ℝ T (trunc M) n x - gM x|) ∂μ) +
            (∫ x, |g x - gM x| ∂μ) :=
        integral_add (h_int1.add h_int2) h_int3
      _ = (∫ x, |birkhoffAverage ℝ T (f - trunc M) n x| ∂μ) +
            (∫ x, |birkhoffAverage ℝ T (trunc M) n x - gM x| ∂μ) +
            (∫ x, |g x - gM x| ∂μ) := by
        rw [integral_add h_int1 h_int2]
  have hA_diff : ∫ x, |birkhoffAverage ℝ T (f - trunc M) n x| ∂μ ≤ ∫ x, |f x - trunc M x| ∂μ :=
    integral_abs_birkhoffAverage_le hT (hf.sub (htrunc_int M)) n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

end PointwiseExistence

section MainTheorems

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- **Birkhoff's Pointwise Ergodic Theorem (conditional-expectation form).**
For any measure-preserving map `T` on a finite measure space `(α, μ)` and any integrable
function `f : α → ℝ`, the Birkhoff averages `birkhoffAverage ℝ T f n x` converge almost
everywhere to the conditional expectation `μ[f | MeasurableSpace.invariants T] x`. -/
theorem birkhoff_pointwise_ergodic [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : α → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop
      (𝓝 (μ[f | MeasurableSpace.invariants T] x)) := by
  obtain ⟨g, hg_meas, hg_tendsto⟩ := exists_ae_tendsto_birkhoffAverage hT hf
  have hg_int : Integrable g μ :=
    (integrable_and_integral_abs_le_of_ae_tendsto_birkhoffAverage hT hf hg_tendsto).1
  have hL1 : Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T f n x - g x| ∂μ) atTop (𝓝 0) :=
    tendsto_L1_birkhoffAverage_of_ae_tendsto hT hf hg_tendsto
  have hg_eq_condExp : g =ᵐ[μ] μ[f | MeasurableSpace.invariants T] := by
    have : SigmaFinite (μ.trim (MeasurableSpace.invariants_le T)) :=
      sigmaFinite_trim_invariants μ T
    refine ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le T) hf
      (fun _ _ _ => hg_int.integrableOn) (fun A hA _ => ?_)
      hg_meas.stronglyMeasurable.aestronglyMeasurable
    have hTA : MeasurePreserving T (μ.restrict A) (μ.restrict A) :=
      measurePreserving_restrict_of_preimage_ae_eq hT hA.1.nullMeasurableSet hA.2.eventuallyEq
    have h_const : ∀ n : ℕ, n ≠ 0 → ∫ x in A, birkhoffAverage ℝ T f n x ∂μ = ∫ x in A, f x ∂μ :=
      fun n hn => integral_birkhoffAverage hTA hf.integrableOn hn
    have h_tendsto_A : Tendsto (fun n => ∫ x in A, birkhoffAverage ℝ T f n x ∂μ) atTop
        (𝓝 (∫ x in A, g x ∂μ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL1 ε hε
      refine ⟨N, fun n hn => ?_⟩
      have hN' : ∫ x, |birkhoffAverage ℝ T f n x - g x| ∂μ < ε := by
        have := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
        exact this
      rw [Real.dist_eq, ← integral_sub (integrable_birkhoffAverage hT hf n).integrableOn
        hg_int.integrableOn]
      calc
        |∫ x in A, (birkhoffAverage ℝ T f n x - g x) ∂μ|
            ≤ ∫ x in A, |birkhoffAverage ℝ T f n x - g x| ∂μ :=
          abs_integral_le_integral_abs
        _ ≤ ∫ x, |birkhoffAverage ℝ T f n x - g x| ∂μ :=
          setIntegral_le_integral ((integrable_birkhoffAverage hT hf n).sub hg_int).abs
            (ae_of_all μ fun _ => abs_nonneg _)
        _ < ε := hN'
    have h_tendsto_const : Tendsto (fun n => ∫ x in A, birkhoffAverage ℝ T f n x ∂μ) atTop
        (𝓝 (∫ x in A, f x ∂μ)) :=
      tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn => (h_const n hn).symm)
    exact tendsto_nhds_unique h_tendsto_A h_tendsto_const
  filter_upwards [hg_tendsto, hg_eq_condExp] with x hx hgx
  rwa [← hgx]

/-- **`L¹` Mean Ergodic Convergence (integral form).**
For any measure-preserving map `T` on a finite measure space `(α, μ)` and `f ∈ L¹(μ)`,
`∫ x, |birkhoffAverage ℝ T f n x - μ[f | MeasurableSpace.invariants T] x| ∂μ → 0`. -/
theorem birkhoff_L1_ergodic [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : α → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T f n x - μ[f | MeasurableSpace.invariants T] x| ∂μ)
      atTop (𝓝 0) :=
  tendsto_L1_birkhoffAverage_of_ae_tendsto hT hf (birkhoff_pointwise_ergodic hT hf)

/-- **`L¹` Mean Ergodic Convergence (`eLpNorm` form).**
For any measure-preserving map `T` on a finite measure space `(α, μ)` and `f ∈ L¹(μ)`,
`eLpNorm (birkhoffAverage ℝ T f n - μ[f | MeasurableSpace.invariants T]) 1 μ → 0`. -/
theorem birkhoff_eLpNorm_one_ergodic [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {f : α → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n => eLpNorm (birkhoffAverage ℝ T f n - μ[f | MeasurableSpace.invariants T]) 1 μ)
      atTop (𝓝 0) := by
  have hL1 := birkhoff_L1_ergodic hT hf
  have h_eq : ∀ n, eLpNorm (birkhoffAverage ℝ T f n - μ[f | MeasurableSpace.invariants T]) 1 μ =
      ENNReal.ofReal (∫ x, |birkhoffAverage ℝ T f n x - μ[f | MeasurableSpace.invariants T] x| ∂μ) := by
    intro n
    have hdiff : Integrable (birkhoffAverage ℝ T f n - μ[f | MeasurableSpace.invariants T]) μ :=
      (integrable_birkhoffAverage hT hf n).sub integrable_condExp
    rw [eLpNorm_one_eq_lintegral_enorm hdiff.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hdiff]
    simp [Real.norm_eq_abs]
  simp_rw [h_eq]
  simpa using ENNReal.tendsto_ofReal hL1

end MainTheorems

section ErgodicSpecializations

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- For an ergodic map on a finite measure space, the conditional expectation onto the
`T`-invariant `σ`-algebra is a.e. equal to the space average `(μ Set.univ).toReal⁻¹ * ∫ x, f x ∂μ`. -/
theorem condExp_invariants_ae_eq_const_of_ergodic [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {f : α → ℝ} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ => (μ Set.univ).toReal⁻¹ * ∫ x, f x ∂μ := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [ae_zero]
    exact Filter.eventually_bot
  · have hcomp : μ[f | MeasurableSpace.invariants T] ∘ T =ᵐ[μ] μ[f | MeasurableSpace.invariants T] :=
      (condExp_invariants_comp μ T f).eventuallyEq
    obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae
      (stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le T)).aestronglyMeasurable hcomp
    have : SigmaFinite (μ.trim (MeasurableSpace.invariants_le T)) :=
      sigmaFinite_trim_invariants μ T
    have h_int : ∫ x, f x ∂μ = (μ Set.univ).toReal * c := by
      calc
        ∫ x, f x ∂μ = ∫ x, μ[f | MeasurableSpace.invariants T] x ∂μ :=
          (integral_condExp (MeasurableSpace.invariants_le T)).symm
        _ = ∫ _, c ∂μ := integral_congr_ae hc
        _ = (μ Set.univ).toReal * c := by simp [Measure.real]
    have hμ_pos : (μ Set.univ).toReal ≠ 0 := by
      have hne : μ Set.univ ≠ 0 := by
        intro h0
        exact hμ (Measure.measure_univ_eq_zero.mp h0)
      exact ENNReal.toReal_ne_zero.mpr ⟨hne, measure_ne_top μ Set.univ⟩
    have hc_eq : c = (μ Set.univ).toReal⁻¹ * ∫ x, f x ∂μ := by
      rw [h_int, inv_mul_cancel_left₀ hμ_pos]
    filter_upwards [hc] with x hx
    exact hx.trans hc_eq

/-- **Birkhoff's Pointwise Ergodic Theorem (ergodic specialization on a finite measure space).**
If `T` is ergodic with respect to a finite measure `μ` and `f ∈ L¹(μ)`, then for a.e. `x`,
`birkhoffAverage ℝ T f n x → (μ Set.univ).toReal⁻¹ * ∫ y, f y ∂μ`. -/
theorem ae_tendsto_birkhoffAverage_const_of_ergodic [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {f : α → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop
      (𝓝 ((μ Set.univ).toReal⁻¹ * ∫ y, f y ∂μ)) := by
  filter_upwards [birkhoff_pointwise_ergodic hT.toMeasurePreserving hf,
    condExp_invariants_ae_eq_const_of_ergodic hT hf] with x hx hce
  rwa [← hce]

/-- **`L¹` Mean Ergodic Convergence (ergodic specialization on a finite measure space).** -/
theorem tendsto_L1_birkhoffAverage_const_of_ergodic [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {f : α → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T f n x - (μ Set.univ).toReal⁻¹ * ∫ y, f y ∂μ| ∂μ)
      atTop (𝓝 0) := by
  have hce := condExp_invariants_ae_eq_const_of_ergodic hT hf
  refine (birkhoff_L1_ergodic hT.toMeasurePreserving hf).congr fun n => ?_
  refine integral_congr_ae ?_
  filter_upwards [hce] with x hx
  rw [hx]

/-- **Birkhoff's Pointwise Ergodic Theorem (ergodic probability-space specialization).**
If `T` is ergodic with respect to a probability measure `μ` and `f ∈ L¹(μ)`, then for a.e. `x`,
`birkhoffAverage ℝ T f n x → ∫ y, f y ∂μ`. -/
theorem ae_tendsto_birkhoffAverage_integral_of_ergodic [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {f : α → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  simpa using ae_tendsto_birkhoffAverage_const_of_ergodic hT hf

/-- **Visit-frequency corollary (indicator form on a finite measure space).**
For any measurable set `s`, the Birkhoff averages of `s.indicator 1` converge a.e. to
`μ.real s / μ.real Set.univ`. -/
theorem ae_tendsto_birkhoffAverage_indicator_of_ergodic [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {s : Set α} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T (s.indicator (fun _ => (1 : ℝ))) n x) atTop
      (𝓝 (μ.real s / μ.real Set.univ)) := by
  have hint : Integrable (s.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have h := ae_tendsto_birkhoffAverage_const_of_ergodic hT hint
  have hval : (μ Set.univ).toReal⁻¹ * ∫ y, s.indicator (fun _ => (1 : ℝ)) y ∂μ =
      μ.real s / μ.real Set.univ := by
    have h1 : (fun y => s.indicator (fun _ => (1 : ℝ)) y) = s.indicator (1 : α → ℝ) := rfl
    rw [h1, integral_indicator_one hs, Measure.real, Measure.real, div_eq_inv_mul]
  simpa only [hval] using h

/-- **Visit-frequency corollary (cardinality form on a finite measure space).**
For any measurable set `s` and almost every `x`, the proportion of times `k < n` with
`T^[k] x ∈ s` converges to `μ.real s / μ.real Set.univ`. -/
theorem ae_tendsto_visitFrequency_of_ergodic [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {s : Set α} (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    ∀ᵐ x ∂μ, Tendsto
      (fun n => (((Finset.range n).filter (fun k => T^[k] x ∈ s)).card : ℝ) / (n : ℝ))
      atTop (𝓝 (μ.real s / μ.real Set.univ)) := by
  filter_upwards [ae_tendsto_birkhoffAverage_indicator_of_ergodic hT hs] with x hx
  refine hx.congr fun n => ?_
  have hsum : ∑ k ∈ Finset.range n, s.indicator (fun _ => (1 : ℝ)) (T^[k] x) =
      (((Finset.range n).filter (fun k => T^[k] x ∈ s)).card : ℝ) := by
    rw [Finset.sum_indicator_eq_sum_filter]
    simp
  simp only [birkhoffAverage, birkhoffSum, hsum, smul_eq_mul, inv_mul_eq_div]

/-- **Visit-frequency corollary (probability-space specialization).**
For an ergodic probability-preserving map `T` and measurable set `s`, the asymptotic visit
frequency of `s` along almost every orbit equals `μ.real s`. -/
theorem ae_tendsto_visitFrequency_prob_of_ergodic [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {s : Set α} (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    ∀ᵐ x ∂μ, Tendsto
      (fun n => (((Finset.range n).filter (fun k => T^[k] x ∈ s)).card : ℝ) / (n : ℝ))
      atTop (𝓝 (μ.real s)) := by
  simpa using ae_tendsto_visitFrequency_of_ergodic hT hs

end ErgodicSpecializations

end TruthMines.Core.Dynamics.Ergodic
