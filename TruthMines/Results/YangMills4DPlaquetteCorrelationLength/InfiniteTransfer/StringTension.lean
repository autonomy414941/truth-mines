module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.AreaLaw
import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopReflection
import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.ConcaveSequence

/-!
# The static potential and the string tension of 4D `SU(N)` lattice Yang–Mills

Let `P` be a weak limit of periodic Wilson laws along tori with even side lengths, which grow in all
four directions (`IsEvenPeriodicLimit`). Let `W a b` be the mean of `Re tr U / N` over an `a × b`
rectangle in a fixed coordinate plane. For every `N ≥ 1` and every coupling `0 < β`:

* `0 < W a b ≤ 1`, and the plaquette mean `W 1 1` has a lower bound which depends only on `N` and
  `β` (`wilsonLoopMean_pos`, `wilsonLoopMean_plaquette_ge`);
* the static potential `V b = lim -log (W a b) / a` exists and is finite
  (`tendsto_staticPotential`). It is concave, and `W a b ≤ exp (-V b * a)`;
* the string tension `σ = lim -log (W a b) / (a b)` exists as `a, b → ∞` independently, and
  `0 ≤ σ ≤ -log (W 1 1) < ∞` (`tendsto_stringTension`). It is also the limit of `V b / b`, and
  `W a b ≤ exp (-σ a b)` for every rectangle.

This does **not** say that `σ` is positive. Positivity is proved at strong coupling only: for
`N ≥ 2` and `6 tanh β ≤ 1` the area law gives `-log (6 tanh β) ≤ σ`, and with it
`W a b ≤ (6 tanh β) ^ (a b)` for every rank and every rectangle (`wilsonLoopMean_le_pow`).

References: E. Seiler, *Phys. Rev. D* 18 (1978) 482–483; C. Bachas, *Phys. Rev. D* 33 (1986)
2723–2725.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Filter
open scoped Topology

variable {N : ℕ} {β : ℝ} {P : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-! ## Limits along even tori -/

/-- `P` is a weak limit of periodic Wilson laws along tori whose four side lengths are even and
tend to infinity. -/
def IsEvenPeriodicLimit (N : ℕ) (β : ℝ) (P : ProbabilityMeasure (InfiniteGaugeConfig N)) : Prop :=
  ∃ (L : ℕ → Fin 4 → ℕ) (hpos : ∀ k ν, NeZero (L k ν)), (∀ k ν, Even (L k ν)) ∧
    (∀ ν, Tendsto (fun k => L k ν) atTop atTop) ∧
    Tendsto (fun k => @wilsonPeriodicProbMeasure N (L k) (hpos k) β) atTop (𝓝 P)

theorem exists_isEvenPeriodicLimit (N : ℕ) (β : ℝ) :
    ∃ P : ProbabilityMeasure (InfiniteGaugeConfig N), IsEvenPeriodicLimit N β P := by
  have hpos (k : ℕ) (_ : Fin 4) : NeZero (2 * (k + 1)) := ⟨by omega⟩
  have hL : Tendsto (fun k : ℕ => 2 * (k + 1)) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp only [id]; omega) tendsto_id
  obtain ⟨P, φ, hφ, hlim, -⟩ := exists_evenTimePeriodicLimit_of_torusSeq N β
    (fun k _ => 2 * (k + 1)) (fun k => k + 1) hpos (fun _ => rfl) fun _ => hL
  exact ⟨P, _, _, fun k _ => even_two_mul _, fun _ => hL.comp hφ.tendsto_atTop, hlim⟩

/-- The mean of `Re tr U / N` over the `a × b` rectangle based at `x` in the plane `μ, ν`. -/
def wilsonLoopMean (P : ProbabilityMeasure (InfiniteGaugeConfig N)) (x : SiteZ4)
    (μ ν : Fin 4) (a b : ℕ) : ℝ :=
  ∫ ω, (rectangleHolonomyZ4 ω x μ ν a b).1.trace.re / (N : ℝ) ∂(P : Measure (InfiniteGaugeConfig N))

private theorem abs_re_trace_div_le_one (U : SUN N) : |U.1.trace.re / (N : ℝ)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  exact div_le_one_of_le₀ (abs_re_trace_le_dim_of_mem_unitaryGroup
    (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1) (Nat.cast_nonneg N)

private theorem continuous_loop (x : SiteZ4) (μ ν : Fin 4) (a b : ℕ) :
    Continuous fun ω : InfiniteGaugeConfig N =>
      (rectangleHolonomyZ4 ω x μ ν a b).1.trace.re / (N : ℝ) :=
  (Complex.continuous_re.comp (continuous_trace_rectangleHolonomyZ4 x μ ν a b)).div_const _

/-- Exchanging the two sides reverses the loop and does not change its mean. -/
theorem wilsonLoopMean_swap (P : ProbabilityMeasure (InfiniteGaugeConfig N)) (x : SiteZ4)
    (μ ν : Fin 4) (a b : ℕ) : wilsonLoopMean P x μ ν a b = wilsonLoopMean P x ν μ b a := by
  unfold wilsonLoopMean
  congr 1
  funext ω
  have h : rectangleHolonomyZ4 ω x μ ν a b = (rectangleHolonomyZ4 ω x ν μ b a)⁻¹ := by
    simp only [rectangleHolonomyZ4]; group
  rw [h, re_trace_sun_inv]

private theorem wilsonLoopMean_zero_left [NeZero N] (x : SiteZ4) (μ ν : Fin 4) (b : ℕ) :
    wilsonLoopMean P x μ ν 0 b = 1 := by
  simp [wilsonLoopMean, rectangleHolonomyZ4, straightHolonomyZ4]

private theorem wilsonLoopMean_zero_right [NeZero N] (x : SiteZ4) (μ ν : Fin 4) (a : ℕ) :
    wilsonLoopMean P x μ ν a 0 = 1 := by
  rw [wilsonLoopMean_swap, wilsonLoopMean_zero_left]

theorem wilsonLoopMean_le_one (P : ProbabilityMeasure (InfiniteGaugeConfig N))
    (x : SiteZ4) (μ ν : Fin 4) (a b : ℕ) : wilsonLoopMean P x μ ν a b ≤ 1 :=
  (integral_mono ((continuous_loop x μ ν a b).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_const 1) fun _ =>
      (le_abs_self _).trans (abs_re_trace_div_le_one _)).trans (by simp)

private theorem tendsto_loop {L : ℕ → Fin 4 → ℕ} (hpos : ∀ k ν, NeZero (L k ν))
    (hlim : Tendsto (fun k => @wilsonPeriodicProbMeasure N (L k) (hpos k) β) atTop (𝓝 P))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (x : SiteZ4) (μ ν : Fin 4) (a b : ℕ) :
    Tendsto (fun k => @wilsonExpectation N (L k) (hpos k) β fun U =>
        φ (rectangleHolonomy U (periodicLiftSite (L k) x) μ ν a b).1.trace.re) atTop
      (𝓝 (∫ ω, φ (rectangleHolonomyZ4 ω x μ ν a b).1.trace.re
        ∂(P : Measure (InfiniteGaugeConfig N)))) := by
  have hc : Continuous fun ω : InfiniteGaugeConfig N =>
      φ (rectangleHolonomyZ4 ω x μ ν a b).1.trace.re :=
    hφ.comp (Complex.continuous_re.comp (continuous_trace_rectangleHolonomyZ4 x μ ν a b))
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩)).congr fun k => ?_
  have := hpos k
  refine (integral_wilsonPeriodicProbMeasure β hc).trans ?_
  simp only [rectangleHolonomyZ4_periodicLiftConfig]

private theorem tendsto_loopMean {L : ℕ → Fin 4 → ℕ} (hpos : ∀ k ν, NeZero (L k ν))
    (hlim : Tendsto (fun k => @wilsonPeriodicProbMeasure N (L k) (hpos k) β) atTop (𝓝 P))
    (x : SiteZ4) (μ ν : Fin 4) (a b : ℕ) :
    Tendsto (fun k => (@wilsonExpectation N (L k) (hpos k) β fun U =>
        (rectangleHolonomy U (periodicLiftSite (L k) x) μ ν a b).1.trace.re) / (N : ℝ)) atTop
      (𝓝 (wilsonLoopMean P x μ ν a b)) := by
  rw [wilsonLoopMean, integral_div]
  exact (tendsto_loop hpos hlim (φ := fun t => t) continuous_id x μ ν a b).div_const _

/-- The mean of a rectangle does not depend on its position. -/
theorem wilsonLoopMean_base (hP : IsEvenPeriodicLimit N β P) (x y : SiteZ4) (μ ν : Fin 4)
    (a b : ℕ) : wilsonLoopMean P x μ ν a b = wilsonLoopMean P y μ ν a b := by
  obtain ⟨L, hpos, -, -, hlim⟩ := hP
  refine tendsto_nhds_unique (tendsto_loopMean hpos hlim x μ ν a b)
    ((tendsto_loopMean hpos hlim y μ ν a b).congr fun k => ?_)
  have := hpos k
  rw [wilsonExpectation_rectangle_base β (φ := fun t => t) continuous_id]

/-- Rectangular loops have nonnegative mean. -/
theorem wilsonLoopMean_nonneg (hP : IsEvenPeriodicLimit N β P) (hβ : 0 ≤ β) (x : SiteZ4)
    {μ ν : Fin 4} (hμν : μ ≠ ν) (a b : ℕ) : 0 ≤ wilsonLoopMean P x μ ν a b := by
  obtain ⟨L, hpos, heven, hL, hlim⟩ := hP
  refine ge_of_tendsto (tendsto_loopMean hpos hlim x μ ν a b) ?_
  filter_upwards [(hL μ).eventually_ge_atTop (a + 3)] with k hk
  have := hpos k
  exact div_nonneg (wilsonExpectation_rectangle_nonneg hβ hμν (heven k μ) _ b hk)
    (Nat.cast_nonneg N)

/-- Rectangular loops are log-convex in each side. The other side follows from
`wilsonLoopMean_swap`. -/
theorem wilsonLoopMean_sq_le (hP : IsEvenPeriodicLimit N β P) (hβ : 0 ≤ β) (x : SiteZ4)
    {μ ν : Fin 4} (hμν : μ ≠ ν) (a b : ℕ) :
    wilsonLoopMean P x μ ν (a + 1) b ^ 2 ≤
      wilsonLoopMean P x μ ν a b * wilsonLoopMean P x μ ν (a + 2) b := by
  obtain ⟨L, hpos, heven, hL, hlim⟩ := hP
  refine le_of_tendsto_of_tendsto ((tendsto_loopMean hpos hlim x μ ν (a + 1) b).pow 2)
    ((tendsto_loopMean hpos hlim x μ ν a b).mul
      (tendsto_loopMean hpos hlim x μ ν (a + 2) b)) ?_
  filter_upwards [(hL μ).eventually_ge_atTop (a + 3)] with k hk
  have := hpos k
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right
    (wilsonExpectation_rectangle_sq_le hβ hμν (heven k μ) _ b hk) (sq_nonneg _)

/-! ## A lower bound for the plaquette -/

private theorem mul_sq_le_sub_mul_exp (hβ : 0 ≤ β) {t : ℝ} (ht : |t| ≤ 1) :
    β * Real.exp (-β) * t ^ 2 ≤ t - t * Real.exp (-(β * t)) := by
  obtain ⟨-, ht1⟩ := abs_le.mp ht
  have hb := Real.exp_pos (-β)
  rcases le_total 0 t with h | h
  · have h1 : Real.exp (-β) ≤ Real.exp (-(β * t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right hβ ht1))
    have h2 : Real.exp (-(β * t)) * (β * t + 1) ≤ 1 := by
      calc
        _ ≤ Real.exp (-(β * t)) * Real.exp (β * t) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      β * Real.exp (-β) * t ^ 2 = β * t ^ 2 * Real.exp (-β) := by ring
      _ ≤ β * t ^ 2 * Real.exp (-(β * t)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = t * (Real.exp (-(β * t)) * (β * t + 1)) - t * Real.exp (-(β * t)) := by ring
      _ ≤ t * 1 - t * Real.exp (-(β * t)) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left h2 h) _
      _ = _ := by rw [mul_one]
  · have h1 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)
    have h2 := mul_le_mul_of_nonpos_left (Real.add_one_le_exp (-(β * t))) h
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β * t ^ 2)
    linarith

private theorem exp_mul_integral_le_integral_tilted {u F : SUN N → ℝ} {c : ℝ} (hu : Continuous u)
    (hF : Continuous F) (hF0 : ∀ g, 0 ≤ F g) (hlo : ∀ g, -c ≤ u g) (hhi : ∀ g, u g ≤ 0) :
    Real.exp (-c) * ∫ g, F g ∂sunHaar N ≤ ∫ g, F g ∂(sunHaar N).tilted u := by
  have hint {f : SUN N → ℝ} (hf : Continuous f) : Integrable f (sunHaar N) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hexp : Continuous fun g => Real.exp (u g) := Real.continuous_exp.comp hu
  have hZ0 : 0 < ∫ g, Real.exp (u g) ∂sunHaar N := integral_exp_pos (hint hexp)
  have hZ1 : ∫ g, Real.exp (u g) ∂sunHaar N ≤ 1 :=
    (integral_mono (hint hexp) (integrable_const 1) fun g =>
      Real.exp_le_one_iff.mpr (hhi g)).trans (by simp)
  rw [integral_tilted, ← integral_const_mul]
  refine integral_mono (hint (continuous_const.mul hF)) (hint ((hexp.div_const _).smul hF))
    fun g => mul_le_mul_of_nonneg_right ?_ (hF0 g)
  rw [le_div_iff₀ hZ0]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le hZ1).trans (Real.exp_le_exp.mpr (hlo g))

private theorem linkEnergy_mem_Icc (hβ : 0 ≤ β) (l : LinkZ4) (ω : InfiniteGaugeConfig N) :
    linkEnergy β l ω ∈ Set.Icc (-(12 * β)) 0 := by
  have hc (a : Incident.Face l) : 0 ≤ Incident.cost l a ω ∧ Incident.cost l a ω ≤ 2 := by
    have h := abs_le.mp (abs_re_trace_div_le_one (infinitePlaquetteHolonomy ω
      (Incident.anchor l a) (Incident.lo l a) (Incident.hi l a)))
    unfold Incident.cost
    constructor <;> linarith [h.1, h.2]
  have h0 : 0 ≤ ∑ a, Incident.cost l a ω := Finset.sum_nonneg fun a _ => (hc a).1
  have h1 : ∑ a, Incident.cost l a ω ≤ 12 := by
    refine (Finset.sum_le_card_nsmul _ _ 2 fun a _ => (hc a).2).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_subtype_compl]
    norm_num
  unfold linkEnergy
  constructor <;> nlinarith

/-- **A lower bound for the plaquette mean.** It depends on the rank and the coupling only. The
integral is the Haar mean of `(Re tr g / N) ^ 2`, which is positive for `N ≥ 1`. -/
theorem wilsonLoopMean_plaquette_ge (hP : IsEvenPeriodicLimit N β P) (hβ : 0 ≤ β) (x : SiteZ4)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    β * Real.exp (-(13 * β)) * ∫ g : SUN N, (g.1.trace.re / (N : ℝ)) ^ 2 ∂sunHaar N ≤
      wilsonLoopMean P x μ ν 1 1 := by
  obtain ⟨L, hpos, heven, hL, hlim⟩ := hP
  let f : InfiniteGaugeConfig N → ℝ := fun ω =>
    (rectangleHolonomyZ4 ω x μ ν 1 1).1.trace.re / (N : ℝ)
  have hf : Continuous f := continuous_loop x μ ν 1 1
  have hint {g : InfiniteGaugeConfig N → ℝ} (hg : Continuous g) :
      Integrable g (P : Measure (InfiniteGaugeConfig N)) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfe : Continuous fun ω => f ω * Real.exp (-(β * f ω)) := by fun_prop
  -- without its own coupling the plaquette has nonnegative mean
  have h1 : 0 ≤ ∫ ω, f ω * Real.exp (-(β * f ω)) ∂(P : Measure (InfiniteGaugeConfig N)) := by
    have hφ : Continuous fun t : ℝ => t / N * Real.exp (-(β * (t / N))) := by fun_prop
    refine ge_of_tendsto (tendsto_loop hpos hlim hφ x μ ν 1 1) ?_
    filter_upwards [(hL μ).eventually_ge_atTop 4] with k hk
    have := hpos k
    have h := div_nonneg (wilsonExpectation_plaquette_mul_exp_nonneg (N := N) hβ hμν (heven k μ) hk
      (periodicLiftSite (L k) x)) (Nat.cast_nonneg N)
    rw [← integral_wilsonMeasure, ← integral_div] at h
    rw [← integral_wilsonMeasure]
    refine h.trans_eq (integral_congr_ae (.of_forall fun U => ?_))
    dsimp only
    rw [div_mul_comm, mul_div_right_comm, mul_comm (_ / _ : ℝ) (Real.exp _), div_mul_comm]
    ring_nf
  -- the second moment, from the single-link equation at one link of the plaquette
  have h2 : Real.exp (-(12 * β)) * ∫ g : SUN N, (g.1.trace.re / (N : ℝ)) ^ 2 ∂sunHaar N ≤
      ∫ ω, f ω ^ 2 ∂(P : Measure (InfiniteGaugeConfig N)) := by
    have hrect (ω : InfiniteGaugeConfig N) : rectangleHolonomyZ4 ω x μ ν 1 1 =
        ω (x, μ) * (ω (shiftSiteZ4 x μ, ν) * (ω (shiftSiteZ4 x ν, μ))⁻¹ * (ω (x, ν))⁻¹) := by
      simp [rectangleHolonomyZ4, straightHolonomyZ4, shiftSiteZ4, mul_assoc]
    have hG : ∫ ω, siteAverage (sunHaar N) (linkEnergy β) (x, μ) (fun ω => f ω ^ 2) ω
        ∂(P : Measure (InfiniteGaugeConfig N)) =
        ∫ ω, f ω ^ 2 ∂(P : Measure (InfiniteGaugeConfig N)) := by
      refine isSingleSiteGibbs_of_tendsto hpos hL hlim (x, μ) (fun ω => f ω ^ 2) (hf.pow 2)
        ⟨{(x, μ), (shiftSiteZ4 x μ, ν), (shiftSiteZ4 x ν, μ), (x, ν)}, fun ω η h => ?_⟩
      simp only [f, hrect]
      rw [h (x, μ) (by simp), h (shiftSiteZ4 x μ, ν) (by simp), h (shiftSiteZ4 x ν, μ) (by simp),
        h (x, ν) (by simp)]
    have hE : Continuous (linkEnergy (N := N) β (x, μ)) :=
      (finiteRangeInteraction_linkEnergy hβ).continuous (x, μ)
    rw [← hG]
    calc
      _ = ∫ _ω, Real.exp (-(12 * β)) * ∫ g : SUN N, (g.1.trace.re / (N : ℝ)) ^ 2 ∂sunHaar N
          ∂(P : Measure (InfiniteGaugeConfig N)) := by simp
      _ ≤ _ := integral_mono (integrable_const _) (hint (continuous_siteAverage hE (hf.pow 2)))
        fun ω => ?_
    have hup : Continuous fun g : SUN N => Function.update ω (x, μ) g :=
      continuous_const.update _ continuous_id
    let B : SUN N := ω (shiftSiteZ4 x μ, ν) * (ω (shiftSiteZ4 x ν, μ))⁻¹ * (ω (x, ν))⁻¹
    have hs : shiftSiteZ4 x ν ≠ x := fun h => by simpa [shiftSiteZ4] using congrFun h ν
    have hB (g : SUN N) : f (Function.update ω (x, μ) g) = (g * B).1.trace.re / N := by
      simp only [f, hrect, B]
      rw [Function.update_self, Function.update_of_ne (by simp [hμν.symm]),
        Function.update_of_ne (by simp [hs]), Function.update_of_ne (by simp [hμν.symm])]
    dsimp only
    rw [← integral_mul_right_eq_self (fun g : SUN N => (g.1.trace.re / (N : ℝ)) ^ 2) B]
    simp only [← hB]
    exact exp_mul_integral_le_integral_tilted (hE.comp hup) ((hf.comp hup).pow 2)
      (fun _ => sq_nonneg _) (fun _ => (linkEnergy_mem_Icc hβ _ _).1)
      fun _ => (linkEnergy_mem_Icc hβ _ _).2
  calc
    _ = β * Real.exp (-β) *
        (Real.exp (-(12 * β)) * ∫ g : SUN N, (g.1.trace.re / (N : ℝ)) ^ 2 ∂sunHaar N) := by
      rw [show -(13 * β) = -β + -(12 * β) by ring, Real.exp_add]; ring
    _ ≤ β * Real.exp (-β) * ∫ ω, f ω ^ 2 ∂(P : Measure (InfiniteGaugeConfig N)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ∫ ω, β * Real.exp (-β) * f ω ^ 2 ∂(P : Measure (InfiniteGaugeConfig N)) :=
      (integral_const_mul ..).symm
    _ ≤ ∫ ω, (f ω - f ω * Real.exp (-(β * f ω))) ∂(P : Measure (InfiniteGaugeConfig N)) :=
      integral_mono (hint (continuous_const.mul (hf.pow 2))) (hint (hf.sub hfe))
        fun ω => mul_sq_le_sub_mul_exp hβ (abs_re_trace_div_le_one _)
    _ = wilsonLoopMean P x μ ν 1 1 -
        ∫ ω, f ω * Real.exp (-(β * f ω)) ∂(P : Measure (InfiniteGaugeConfig N)) :=
      integral_sub (hint hf) (hint hfe)
    _ ≤ _ := sub_le_self _ h1

private theorem pos_of_sq_le {u : ℕ → ℝ} (h0 : 0 < u 0) (h1 : 0 < u 1) (hu : ∀ n, 0 ≤ u n)
    (hl : ∀ n, u (n + 1) ^ 2 ≤ u n * u (n + 2)) (n : ℕ) : 0 < u n := by
  suffices h : ∀ n, 0 < u n ∧ 0 < u (n + 1) from (h n).1
  intro n
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    refine ⟨ih.2, (hu _).lt_of_ne fun h => ?_⟩
    have := hl n
    rw [← h, mul_zero] at this
    exact absurd (pow_pos ih.2 2) this.not_gt

/-- For `0 < β` every rectangular loop has positive mean. -/
theorem wilsonLoopMean_pos [NeZero N] (hP : IsEvenPeriodicLimit N β P) (hβ : 0 < β) (x : SiteZ4)
    {μ ν : Fin 4} (hμν : μ ≠ ν) (a b : ℕ) : 0 < wilsonLoopMean P x μ ν a b := by
  have h11 : 0 < wilsonLoopMean P x μ ν 1 1 := by
    refine lt_of_lt_of_le ?_ (wilsonLoopMean_plaquette_ge hP hβ.le x hμν)
    have hc : Continuous fun g : SUN N => (g.1.trace.re / (N : ℝ)) ^ 2 := by fun_prop
    refine mul_pos (mul_pos hβ (Real.exp_pos _))
      (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
        (fun _ => sq_nonneg _) (x := 1) ?_)
    simp
  have ha (a : ℕ) : 0 < wilsonLoopMean P x μ ν a 1 := by
    refine pos_of_sq_le (u := fun a => wilsonLoopMean P x μ ν a 1) ?_ h11
      (fun a => wilsonLoopMean_nonneg hP hβ.le x hμν a 1)
      (fun a => wilsonLoopMean_sq_le hP hβ.le x hμν a 1) a
    rw [wilsonLoopMean_zero_left]
    exact one_pos
  refine pos_of_sq_le (u := wilsonLoopMean P x μ ν a) ?_ (ha a)
    (wilsonLoopMean_nonneg hP hβ.le x hμν a) (fun b => ?_) b
  · rw [wilsonLoopMean_zero_right]
    exact one_pos
  · simp only [wilsonLoopMean_swap P x μ ν a]
    exact wilsonLoopMean_sq_le hP hβ.le x hμν.symm b a

/-! ## The static potential and the string tension -/

/-- The static potential at distance `b`, for a pair of static charges separated in direction `ν`
with `μ` as time: the limit of `-log (W a b) / a` as `a → ∞`. For `0 < β` the limit exists by
`tendsto_staticPotential`. -/
def staticPotential (P : ProbabilityMeasure (InfiniteGaugeConfig N)) (μ ν : Fin 4) (b : ℕ) : ℝ :=
  limUnder atTop fun a : ℕ => -Real.log (wilsonLoopMean P 0 μ ν a b) / a

/-- The string tension in the plane `μ, ν`: the limit of `-log (W a b) / (a b)` as `a, b → ∞`
independently. For `0 < β` the limit exists by `tendsto_stringTension`. -/
def stringTension (P : ProbabilityMeasure (InfiniteGaugeConfig N)) (μ ν : Fin 4) : ℝ :=
  limUnder atTop fun p : ℕ × ℕ => -Real.log (wilsonLoopMean P 0 μ ν p.1 p.2) / (p.1 * p.2)

section Positive

variable [NeZero N] (hP : IsEvenPeriodicLimit N β P) (hβ : 0 < β) {μ ν : Fin 4} (hμν : μ ≠ ν)

include hP hβ hμν

omit [NeZero N] in
private theorem neg_log_nonneg (a b : ℕ) : 0 ≤ -Real.log (wilsonLoopMean P 0 μ ν a b) :=
  neg_nonneg.mpr (Real.log_nonpos (wilsonLoopMean_nonneg hP hβ.le 0 hμν a b)
    (wilsonLoopMean_le_one P 0 μ ν a b))

private theorem neg_log_concave (a b : ℕ) :
    -Real.log (wilsonLoopMean P 0 μ ν a b) + -Real.log (wilsonLoopMean P 0 μ ν (a + 2) b) ≤
      2 * -Real.log (wilsonLoopMean P 0 μ ν (a + 1) b) := by
  have hpos := wilsonLoopMean_pos hP hβ 0 hμν
  have h := Real.log_le_log (pow_pos (hpos (a + 1) b) 2) (wilsonLoopMean_sq_le hP hβ.le 0 hμν a b)
  rw [Real.log_pow, Real.log_mul (hpos _ _).ne' (hpos _ _).ne'] at h
  push_cast at h
  linarith

private theorem staticPotential_spec (b : ℕ) :
    (∀ a : ℕ, staticPotential P μ ν b * a ≤ -Real.log (wilsonLoopMean P 0 μ ν a b)) ∧
      Tendsto (fun a : ℕ => -Real.log (wilsonLoopMean P 0 μ ν a b) / a) atTop
        (𝓝 (staticPotential P μ ν b)) := by
  obtain ⟨V, -, hV, ht⟩ := exists_tendsto_div_of_concave
    (f := fun a => -Real.log (wilsonLoopMean P 0 μ ν a b)) (by simp [wilsonLoopMean_zero_left])
    (neg_log_nonneg hP hβ hμν · b) (neg_log_concave hP hβ hμν · b)
  rw [staticPotential, ht.limUnder_eq]
  exact ⟨hV, ht⟩

private theorem stringTension_spec :
    0 ≤ stringTension P μ ν ∧
      (∀ a b : ℕ, stringTension P μ ν * (a * b) ≤ -Real.log (wilsonLoopMean P 0 μ ν a b)) ∧
      Tendsto (fun p : ℕ × ℕ => -Real.log (wilsonLoopMean P 0 μ ν p.1 p.2) / (p.1 * p.2)) atTop
        (𝓝 (stringTension P μ ν)) := by
  obtain ⟨σ, h0, hσ, ht⟩ := exists_tendsto_div_mul_of_concave
    (f := fun a b => -Real.log (wilsonLoopMean P 0 μ ν a b)) (by simp [wilsonLoopMean_zero_left])
    (by simp [wilsonLoopMean_zero_right]) (neg_log_nonneg hP hβ hμν) (neg_log_concave hP hβ hμν)
    fun a b => by
      simp only [wilsonLoopMean_swap P 0 μ ν a]
      exact neg_log_concave hP hβ hμν.symm b a
  rw [stringTension, ht.limUnder_eq]
  exact ⟨h0, hσ, ht⟩

private theorem le_exp_of_le_neg_log {x : SiteZ4} {a b : ℕ} {c : ℝ}
    (h : c ≤ -Real.log (wilsonLoopMean P 0 μ ν a b)) :
    wilsonLoopMean P x μ ν a b ≤ Real.exp (-c) := by
  rw [wilsonLoopMean_base hP x 0, ← Real.log_le_iff_le_exp (wilsonLoopMean_pos hP hβ 0 hμν a b)]
  linarith

/-- **Existence of the static potential** at every coupling `0 < β`, as a finite limit. -/
theorem tendsto_staticPotential (x : SiteZ4) (b : ℕ) :
    Tendsto (fun a : ℕ => -Real.log (wilsonLoopMean P x μ ν a b) / a) atTop
      (𝓝 (staticPotential P μ ν b)) := by
  simpa only [wilsonLoopMean_base hP x 0 μ ν] using (staticPotential_spec hP hβ hμν b).2

/-- The static potential bounds every rectangle, not only long ones. -/
theorem wilsonLoopMean_le_exp_staticPotential (x : SiteZ4) (a b : ℕ) :
    wilsonLoopMean P x μ ν a b ≤ Real.exp (-(staticPotential P μ ν b * a)) :=
  le_exp_of_le_neg_log hP hβ hμν ((staticPotential_spec hP hβ hμν b).1 a)

/-- The static potential is a concave function of the distance. -/
theorem staticPotential_concave (b : ℕ) :
    staticPotential P μ ν b + staticPotential P μ ν (b + 2) ≤
      2 * staticPotential P μ ν (b + 1) := by
  have ht := tendsto_staticPotential hP hβ hμν 0
  refine le_of_tendsto_of_tendsto' ((ht b).add (ht (b + 2))) ((ht (b + 1)).const_mul 2)
    fun a => ?_
  rw [← add_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg a)
  simp only [wilsonLoopMean_swap P 0 μ ν a]
  exact neg_log_concave hP hβ hμν.symm b a

/-- **Existence of the string tension** at every coupling `0 < β`: the rate `-log (W a b) / (a b)`
converges to a finite limit as `a, b → ∞` independently, for rectangles in any position. -/
theorem tendsto_stringTension (x : SiteZ4) :
    Tendsto (fun p : ℕ × ℕ => -Real.log (wilsonLoopMean P x μ ν p.1 p.2) / (p.1 * p.2)) atTop
      (𝓝 (stringTension P μ ν)) := by
  simpa only [wilsonLoopMean_base hP x 0 μ ν] using (stringTension_spec hP hβ hμν).2.2

/-- The string tension lies between zero and the rate of a single plaquette. Zero is not excluded
here. -/
theorem stringTension_mem_Icc :
    stringTension P μ ν ∈ Set.Icc 0 (-Real.log (wilsonLoopMean P 0 μ ν 1 1)) :=
  ⟨(stringTension_spec hP hβ hμν).1, by simpa using (stringTension_spec hP hβ hμν).2.1 1 1⟩

/-- Every rectangle obeys the area bound with the string tension as its rate and constant one. -/
theorem wilsonLoopMean_le_exp_stringTension (x : SiteZ4) (a b : ℕ) :
    wilsonLoopMean P x μ ν a b ≤ Real.exp (-(stringTension P μ ν * (a * b))) :=
  le_exp_of_le_neg_log hP hβ hμν ((stringTension_spec hP hβ hμν).2.1 a b)

omit [NeZero N] hP hβ hμν in
private theorem tendsto_diag : Tendsto (fun n : ℕ => (n, n)) atTop (atTop : Filter (ℕ × ℕ)) := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_id.prodMk tendsto_id

/-- The string tension is the slope of the static potential at large distance. -/
theorem tendsto_staticPotential_div :
    Tendsto (fun b : ℕ => staticPotential P μ ν b / b) atTop (𝓝 (stringTension P μ ν)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_stringTension hP hβ hμν 0).comp tendsto_diag) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with b hb
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
    refine ge_of_tendsto (tendsto_staticPotential hP hβ hμν 0 b |>.div_const (b : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    rw [div_div, le_div_iff₀ (mul_pos ha0 hb0)]
    exact (stringTension_spec hP hβ hμν).2.1 a b
  · filter_upwards [eventually_ge_atTop 1] with b hb
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
    rw [Function.comp_apply, div_le_div_iff₀ hb0 (mul_pos hb0 hb0), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((staticPotential_spec hP hβ hμν b).1 b) hb0.le

end Positive

/-! ## Strong coupling -/

private theorem six_mul_tanh_pos (hβ : 0 < β) : 0 < 6 * Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact mul_pos (by norm_num) (div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β))

section StrongCoupling

variable (hN : 2 ≤ N) (hP : IsEvenPeriodicLimit N β P) (hβ : 0 < β) (hq : 6 * Real.tanh β ≤ 1)
  {μ ν : Fin 4} (hμν : μ ≠ ν)

include hN hP hβ hq hμν

/-- **A lower bound for the string tension** at strong coupling. It is positive for
`6 tanh β < 1`. -/
theorem neg_log_le_stringTension : -Real.log (6 * Real.tanh β) ≤ stringTension P μ ν := by
  have : NeZero N := ⟨by omega⟩
  have hq0 := six_mul_tanh_pos hβ
  have hc0 : (0 : ℝ) < 2 / √3 := by positivity
  have hconst : Tendsto (fun n : ℕ => -Real.log (2 / √3) / (n : ℝ) + -Real.log (6 * Real.tanh β))
      atTop (𝓝 (-Real.log (6 * Real.tanh β))) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (-Real.log (2 / √3))).add_const
      (-Real.log (6 * Real.tanh β))
  refine le_of_tendsto_of_tendsto hconst ((tendsto_stringTension hP hβ hμν 0).comp tendsto_diag) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨L, hpos, -, hL, hlim⟩ := id hP
  have hloop : wilsonLoopMean P 0 μ ν n n ≤ (2 / √3 * (6 * Real.tanh β) ^ n) ^ n := by
    refine le_trans ?_
      (norm_integral_wilsonLoop_le_of_tendsto hN hβ.le hq hpos hL hlim 0 hμν n n)
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm
      (((continuous_trace_rectangleHolonomyZ4 0 μ ν n n).div_const
        _).integrable_of_hasCompactSupport (.of_compactSpace _)))
    simp [wilsonLoopMean]
  have h := Real.log_le_log (wilsonLoopMean_pos hP hβ 0 hμν n n) hloop
  rw [Real.log_pow, Real.log_mul hc0.ne' (pow_pos hq0 n).ne', Real.log_pow] at h
  rw [Function.comp_apply, le_div_iff₀ (mul_pos hn0 hn0)]
  calc
    _ = -(n * (Real.log (2 / √3) + n * Real.log (6 * Real.tanh β))) := by field_simp; ring
    _ ≤ _ := neg_le_neg h

/-- **The area law with constant one**, for the real part. For `N ≥ 2`, `0 < β` and `6 tanh β ≤ 1`,
the mean of `Re tr U / N` over an `R × T` rectangle is at most `(6 tanh β) ^ (R T)`. The bound of
`norm_integral_wilsonLoop_le` has the factor `(2 / √3) ^ R` for odd rank, but it holds for the
modulus of the complex mean and for every solution of the single-link equations. -/
theorem wilsonLoopMean_le_pow (x : SiteZ4) (R T : ℕ) :
    wilsonLoopMean P x μ ν R T ≤ (6 * Real.tanh β) ^ (R * T) := by
  have : NeZero N := ⟨by omega⟩
  have hq0 := six_mul_tanh_pos hβ
  refine (wilsonLoopMean_le_exp_stringTension hP hβ hμν x R T).trans ?_
  rw [← Real.exp_log (pow_pos hq0 _), Real.log_pow, Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_right (neg_log_le_stringTension hN hP hβ hq hμν)
    (by positivity : (0 : ℝ) ≤ R * T)
  exact Real.exp_le_exp.mpr (by linarith)

end StrongCoupling

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
