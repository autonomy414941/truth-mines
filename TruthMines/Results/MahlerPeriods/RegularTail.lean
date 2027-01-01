module

public import TruthMines.Results.MahlerPeriods.FiniteTaylor

/-!
# Entry into a regular neighborhood

The finitely many denominators are simultaneously nonzero on a small
punctured disk. Every nonzero orbit in the open unit disk eventually
lies in that disk, where all derivatives can be evaluated.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.MahlerSystem
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence Filter Topology Polynomial

variable {I : Type} [Fintype I] {f : I → ℂ → ℂ} {q : ℕ} {a : qbar}

theorem regular (h : MahlerSystem q f) :
    ∃ U ∈ 𝓝[≠] (0 : ℂ), IsOpen U ∧ Set.MapsTo (· ^ q) U U ∧ RegularSystem q U f := by
  obtain ⟨P, Q, hQ, he⟩ := h.equation
  have ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i, AnalyticAt ℂ (f i) z :=
    eventually_all.mpr fun i =>
      (algebraicTaylor_iff.mp (h.taylor i)).analytic.eventually_analyticAt.filter_mono
        nhdsWithin_le_nhds
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i j, aeval z (Q i j) ≠ (0 : ℂ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_aeval_ne (hQ i j) _
  obtain ⟨r, hr, hreg⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (ha.and (hn.and (eventually_all.mpr he))))
  let U := Metric.ball (0 : ℂ) (min 1 r) \ {0}
  have hub {z : ℂ} (hz : z ∈ U) : ‖z‖ < 1 ∧ dist z 0 < r := by
    simpa [Metric.mem_ball, lt_min_iff] using hz.1
  refine ⟨U, inter_mem (mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds _ (lt_min one_pos hr))) self_mem_nhdsWithin,
    Metric.isOpen_ball.sdiff isClosed_singleton, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, pow_ne_zero _ (show z ≠ 0 from hz.2)⟩
    rw [Metric.mem_ball, dist_zero_right, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (hub hz).1.le
      (Nat.zero_lt_of_lt h.base).ne').trans_lt (by simpa using hz.1)
  · refine ⟨h.taylor, fun z hz => (hreg (hub hz).2 hz.2).1,
      fun i j z => aeval z (P i j) / aeval z (Q i j), fun i j => ?_,
      fun z hz => (hreg (hub hz).2 hz.2).2.2⟩
    exact ⟨P i j, Q i j, fun z hz => ⟨(hreg (hub hz).2 hz.2).2.1 i j, rfl⟩⟩

theorem regular_tail_over [Sampling] {L : IntermediateField qbar ℂ} (h : MahlerSystem q f)
    (hl : finiteApproximationField ≤ L) (ha : ‖(a : ℂ)‖ < 1) (ha' : (a : ℂ) ≠ 0) :
    ∃ k : ℕ, ∀ i, TaylorOver L.toSubfield ((a : ℂ) ^ (q ^ k)) (f i) := by
  obtain ⟨U, hu, ho, hm, hs⟩ := h.regular
  have ht : Tendsto (fun k : ℕ => (a : ℂ) ^ (q ^ k)) atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).comp
      (tendsto_pow_atTop_atTop_of_one_lt h.base), Eventually.of_forall fun _ => pow_ne_zero _ ha'⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually hu)
  refine ⟨k, ?_⟩
  rw [← IntermediateField.coe_pow]
  have hnorm : ‖((a ^ (q ^ k) : qbar) : ℂ)‖ < 1 := by
    rw [IntermediateField.coe_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ha (pow_ne_zero _ (Nat.zero_lt_of_lt h.base).ne')
  have horbit (n : ℕ) : ((a ^ (q ^ k) : qbar) : ℂ) ^ (q ^ n) ∈ U := by
    rw [IntermediateField.coe_pow, ← pow_mul, ← pow_add]
    exact hk _ (Nat.le_add_right _ _)
  obtain ⟨F, hf, hF⟩ := h.finite_taylor
  intro i
  refine ⟨hs.analytic _ (by simpa using horbit 0) i, fun n => ?_⟩
  obtain ⟨G, hg, hr⟩ := hs.derivative_over hF ho hm h.base hnorm horbit n i
  exact hl (FiniteRep.mem ⟨F ⊔ G, inferInstance, hr⟩)

theorem regular_tail [Sampling] (h : MahlerSystem q f) (ha : ‖(a : ℂ)‖ < 1) (ha' : (a : ℂ) ≠ 0) :
    ∃ k : ℕ, ∀ i, TaylorOver approximationField.toSubfield ((a : ℂ) ^ (q ^ k)) (f i) :=
  regular_tail_over h finiteApproximationField_le ha ha'

end TruthMines.MahlerPeriods.MahlerSystem
