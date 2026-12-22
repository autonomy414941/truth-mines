module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.IncidentTorus

/-!
# One-link resampling for every even-time periodic Wilson limit

We pass the compensated change of variables to the limit on cylinder tests.
All four periods diverge, so each fixed finite set eventually has no alias
of the selected link. A uniform approximation then admits tests with
arbitrary spatial support.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson
open MeasureTheory Filter
open scoped Matrix Topology

variable {N : ℕ}

namespace Incident

private theorem eventually_wrap {L : ℕ → Fin 4 → ℕ}
    (hL : ∀ i, Tendsto (fun k => L k i) atTop atTop) (a b : LinkZ4) :
    ∀ᶠ k in atTop, wrap (L k) a = wrap (L k) b → a = b := by
  have h : ∀ᶠ k in atTop, ∀ i, (b.1 i - a.1 i).natAbs < L k i :=
    eventually_all.mpr fun i => (hL i).eventually_gt_atTop _
  filter_upwards [h] with k hk he
  refine Prod.ext (funext fun i => ?_) (congrArg (fun p : Link4D (L k) => p.2) he)
  have hi : (a.1 i : ZMod (L k i)) = (b.1 i : ZMod (L k i)) :=
    congrArg (fun p : Link4D (L k) => p.1 i) he
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi)
  rw [Int.natAbs_natCast] at hd
  by_contra hn
  exact (hk i).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))) hd)

variable (e : Edge) {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

private def rotate (r : SUN N) : C(InfiniteGaugeConfig N, InfiniteGaugeConfig N) :=
  ⟨fun ω => Function.update ω e.upper (r * ω e.upper),
    (continuous_update e.upper).comp
      (continuous_id.prodMk (continuous_const.mul (continuous_apply e.upper)))⟩

private theorem cylinder_rotate (hμ : IsEvenTimePeriodicLimit N β μ) (r : SUN N)
    (F : C(InfiniteGaugeConfig N, ℂ)) (T : Finset LinkZ4)
    (hF : ∀ u v, (∀ a ∈ T, u a = v a) → F u = F v) :
    (∫ ω, (weight e β ω)⁻¹ * F (rotate e r ω) ∂(μ : Measure _)) =
      ∫ ω, (weight e β ω)⁻¹ * F ω ∂(μ : Measure _) := by
  obtain ⟨L, M, hp, _, hL, hlim⟩ := hμ
  have hw := (weight (N := N) e β).continuous.inv₀ (weight_ne e β)
  let f : BoundedContinuousFunction (InfiniteGaugeConfig N) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun ω => (weight e β ω)⁻¹ * F (rotate e r ω),
      hw.mul (F.continuous.comp (rotate e r).continuous)⟩
  let g : BoundedContinuousFunction (InfiniteGaugeConfig N) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun ω => (weight e β ω)⁻¹ * F ω,
      hw.mul F.continuous⟩
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim
  have hlen : ∀ᶠ k in atTop, ∀ i, 1 < L k i :=
    eventually_all.mpr fun i => (hL i).eventually_gt_atTop 1
  have halias : ∀ᶠ k in atTop, ∀ a ∈ T, wrap (L k) a = wrap (L k) e.upper → a = e.upper :=
    T.eventually_all.mpr fun a _ => eventually_wrap hL a e.upper
  refine tendsto_nhds_unique ((ht f).congr' ?_) (ht g)
  filter_upwards [hlen, halias] with k hk ha
  let : ∀ i, NeZero (L k i) := hp k
  change (∫ ω, f ω ∂(wilsonPeriodicProbMeasure N (L k) β : Measure _)) =
    ∫ ω, g ω ∂(wilsonPeriodicProbMeasure N (L k) β : Measure _)
  rw [integral_periodic_complex β f.continuous, integral_periodic_complex β g.continuous]
  refine Eq.trans ?_ (finite_rotate e hk β r (fun U => F (periodicLiftConfig U)))
  apply congrArg (wilsonExpectationC N (L k) β)
  funext U
  apply congrArg ((weight e β (periodicLiftConfig U))⁻¹ * ·)
  apply hF
  intro a hat
  change Function.update (periodicLiftConfig U) e.upper (r * U (wrap (L k) e.upper)) a =
    Function.update U (wrap (L k) e.upper) (r * U (wrap (L k) e.upper)) (wrap (L k) a)
  by_cases he : a = e.upper
  · subst a
    simp only [Function.update_self]
  · rw [Function.update_of_ne he, Function.update_of_ne (mt (ha a hat) he)]
    rfl

private theorem continuous_expectation (ν : Measure (InfiniteGaugeConfig N)) [IsFiniteMeasure ν] :
    Continuous (fun F : C(InfiniteGaugeConfig N, ℂ) => ∫ ω, F ω ∂ν) := by
  let J := ContinuousMap.toLp 1 ν ℂ (E := ℂ)
  have hc : Continuous (fun F : C(InfiniteGaugeConfig N, ℂ) => ∫ ω, J F ω ∂ν) :=
    continuous_integral.comp J.continuous
  exact hc.congr (fun F => integral_congr_ae (ContinuousMap.coeFn_toLp ν F (p := 1) (𝕜 := ℂ)))

/-- The limiting law divided by the six incident factors is invariant
under arbitrary left multiplication at the selected link. -/
theorem limit_rotate (hμ : IsEvenTimePeriodicLimit N β μ) (r : SUN N)
    (F : C(InfiniteGaugeConfig N, ℂ)) :
    (∫ ω, (weight e β ω)⁻¹ * F (Function.update ω e.upper (r * ω e.upper)) ∂(μ : Measure _)) =
      ∫ ω, (weight e β ω)⁻¹ * F ω ∂(μ : Measure _) := by
  let W : C(InfiniteGaugeConfig N, ℂ) :=
    ⟨fun ω => (weight e β ω)⁻¹, (weight e β).continuous.inv₀ (weight_ne e β)⟩
  let J := fun B : C(InfiniteGaugeConfig N, ℂ) => ∫ ω, (W * B) ω ∂(μ : Measure _)
  have hJ : Continuous J :=
    (continuous_expectation (μ : Measure (InfiniteGaugeConfig N))).comp
      ((continuous_const (y := W)).mul continuous_id)
  let A := ContinuousMap.compCLM ℂ ℂ (rotate e r)
  have hc : IsClosed {B | J (A B) = J B} := isClosed_eq (hJ.comp A.continuous) hJ
  change F ∈ {B | J (A B) = J B}
  apply hc.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨T, hT⟩ := finite_control F hε
  let cut : C(InfiniteGaugeConfig N, InfiniteGaugeConfig N) :=
    ⟨fun ω a => if a ∈ T then ω a else 1, by
      refine continuous_pi fun a => ?_
      by_cases h : a ∈ T
      · simp only [h, ite_true]
        exact continuous_apply a
      · simp only [h, ite_false]
        exact continuous_const⟩
  refine ⟨F.comp cut, cylinder_rotate e hμ r (F.comp cut) T ?_, ?_⟩
  · intro u v huv
    apply congrArg F
    funext a
    by_cases ha : a ∈ T <;> simp [cut, ha, huv]
  · rw [dist_eq_norm]
    exact (ContinuousMap.norm_lt_iff _ hε).mpr fun ω => hT ω (cut ω) fun a ha => by simp [cut, ha]

end Incident

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
