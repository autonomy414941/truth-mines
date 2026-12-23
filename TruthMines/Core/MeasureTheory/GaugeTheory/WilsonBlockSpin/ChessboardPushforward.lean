module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonRectBlockChessboard

/-!
# Aligned block-local pushforwards of Wilson chessboard estimates

Transfer the existing Borel event estimate by the exact preimage of
the placed event. It applies even when the pushed law is not Wilson.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory
open scoped BigOperators

private theorem map_wilsonPlacedEvent {N : ℕ} {Lf Lc M kf kc : Fin 4 → ℕ}
    [∀ i, NeZero (Lc i)] [∀ i, NeZero (M i)]
    (hf : ∀ i, Lf i = 2 * (M i * kf i)) (hc : ∀ i, Lc i = 2 * (M i * kc i))
    (G : GaugeConfig N Lf → GaugeConfig N Lc) (hG : Measurable G)
    (g : WilsonClosedBlockConfig N Lf kf → WilsonClosedBlockConfig N Lc kc)
    (hcompat : ∀ t U, g (wilsonRectBlockPlacedConfig hf t U) =
      wilsonRectBlockPlacedConfig hc t (G U))
    (μ : Measure (GaugeConfig N Lf))
    (S : WilsonBlockIndex M → Prop)
    (A : WilsonBlockIndex M → Set (WilsonClosedBlockConfig N Lc kc))
    (hA : ∀ t, MeasurableSet (A t)) :
    (Measure.map G μ).real {V | ∀ t, S t → wilsonRectBlockPlacedConfig hc t V ∈ A t} =
      μ.real {U | ∀ t, S t → wilsonRectBlockPlacedConfig hf t U ∈ g ⁻¹' A t} := by
  let event : Set (GaugeConfig N Lc) :=
    {V | ∀ t, S t → wilsonRectBlockPlacedConfig hc t V ∈ A t}
  have hevent : MeasurableSet event := by
    rw [show event = ⋂ t, {V | S t → wilsonRectBlockPlacedConfig hc t V ∈ A t} by
      ext V; simp [event]]
    refine MeasurableSet.iInter fun t => ?_
    by_cases ht : S t
    · have ht' : {V | S t → wilsonRectBlockPlacedConfig hc t V ∈ A t} =
          wilsonRectBlockPlacedConfig hc t ⁻¹' A t := by
        ext V
        simp [ht]
      rw [ht']
      exact (hA t).preimage (continuous_wilsonRectBlockPlacedConfig hc t).measurable
    · simp [ht]
  change (Measure.map G μ).real event = _
  rw [Measure.real, Measure.map_apply hG hevent, Measure.real]
  apply congrArg (fun E => (μ E).toReal)
  ext U
  simp only [event, Set.mem_preimage, Set.mem_ofPred_eq, hcompat]

/-- Biskup's Borel inequality for any aligned block-local coarse map, including
pushforward laws that are not themselves Wilson Gibbs laws. -/
theorem pushed_wilson_rectBlock_events_chessboard {N : ℕ} {Lf Lc M kf kc : Fin 4 → ℕ}
    [∀ i, NeZero (Lf i)] [∀ i, NeZero (Lc i)] [∀ i, NeZero (M i)]
    (hf : ∀ i, Lf i = 2 * (M i * kf i)) (hc : ∀ i, Lc i = 2 * (M i * kc i))
    (hk : ∀ i, 0 < kf i) (β : ℝ)
    (G : GaugeConfig N Lf → GaugeConfig N Lc) (hG : Measurable G)
    (g : WilsonClosedBlockConfig N Lf kf → WilsonClosedBlockConfig N Lc kc) (hg : Measurable g)
    (hcompat : ∀ t U, g (wilsonRectBlockPlacedConfig hf t U) =
      wilsonRectBlockPlacedConfig hc t (G U))
    (A : WilsonBlockIndex M → Set (WilsonClosedBlockConfig N Lc kc))
    (hA : ∀ t, MeasurableSet (A t)) :
    let ν := Measure.map G (wilsonMeasure N Lf β)
    (ν.real {V | ∀ t, wilsonRectBlockPlacedConfig hc t V ∈ A t}) ^
      Fintype.card (WilsonBlockIndex M) ≤
      ∏ s : WilsonBlockIndex M, ν.real {V | ∀ t, wilsonRectBlockPlacedConfig hc t V ∈ A s} := by
  let μ := wilsonMeasure N Lf β
  have hleft := map_wilsonPlacedEvent hf hc G hG g hcompat μ (fun _ => True) A hA
  have hright (s : WilsonBlockIndex M) :=
    map_wilsonPlacedEvent hf hc G hG g hcompat μ (fun _ => True) (fun _ => A s) (fun _ => hA s)
  simp only [true_implies] at hleft hright
  dsimp only
  rw [hleft]
  calc
    _ ≤ ∏ s : WilsonBlockIndex M, μ.real
        {U | ∀ t, wilsonRectBlockPlacedConfig hf t U ∈ g ⁻¹' A s} :=
      wilson_rectBlock_events_chessboard N Lf M kf hf hk β _ (fun t => (hA t).preimage hg)
    _ = _ := by
      refine Finset.prod_congr rfl fun s _ => ?_
      exact (hright s).symm

/-- Complete dissemination for an aligned block-local pushforward. This does
not supply a physical-scale bound on the fully disseminated probability. -/
theorem pushed_wilson_rectBlock_event_contour_pow_le {N : ℕ} {Lf Lc M kf kc : Fin 4 → ℕ}
    [∀ i, NeZero (Lf i)] [∀ i, NeZero (Lc i)] [∀ i, NeZero (M i)]
    (hf : ∀ i, Lf i = 2 * (M i * kf i)) (hc : ∀ i, Lc i = 2 * (M i * kc i))
    (hk : ∀ i, 0 < kf i) (β : ℝ)
    (G : GaugeConfig N Lf → GaugeConfig N Lc) (hG : Measurable G)
    (g : WilsonClosedBlockConfig N Lf kf → WilsonClosedBlockConfig N Lc kc) (hg : Measurable g)
    (hcompat : ∀ t U, g (wilsonRectBlockPlacedConfig hf t U) =
      wilsonRectBlockPlacedConfig hc t (G U))
    (A : Set (WilsonClosedBlockConfig N Lc kc)) (hA : MeasurableSet A)
    (S : Finset (WilsonBlockIndex M)) :
    let ν := Measure.map G (wilsonMeasure N Lf β)
    (ν.real {V | ∀ t ∈ S, wilsonRectBlockPlacedConfig hc t V ∈ A}) ^
      Fintype.card (WilsonBlockIndex M) ≤
      (ν.real {V | ∀ t, wilsonRectBlockPlacedConfig hc t V ∈ A}) ^ S.card := by
  let μ := wilsonMeasure N Lf β
  have hleft := map_wilsonPlacedEvent hf hc G hG g hcompat μ (fun t => t ∈ S)
    (fun _ => A) (fun _ => hA)
  have hright := map_wilsonPlacedEvent hf hc G hG g hcompat μ (fun _ => True)
    (fun _ => A) (fun _ => hA)
  simp only [true_implies] at hright
  dsimp only
  rw [hleft, hright]
  exact wilson_rectBlock_event_contour_pow_le N Lf M kf hf hk β _ (hA.preimage hg) S

/-- The two concrete requirements on an aligned coarsening are exactly
closed-link support and the full-configuration reflection commutation. -/
theorem exists_closedWilsonBlockPushMap {N : ℕ} {Lf Lc M kf kc : Fin 4 → ℕ}
    (hf : ∀ i, Lf i = 2 * (M i * kf i)) (hc : ∀ i, Lc i = 2 * (M i * kc i))
    (G : GaugeConfig N Lf → GaugeConfig N Lc) (hG : Continuous G)
    (hlocal : ∀ U V, (∀ e, IsWilsonClosedBlockLink kf e → U e = V e) →
      ∀ e, IsWilsonClosedBlockLink kc e → G U e = G V e)
    (heq : ∀ t U, G (wilsonBlockMoveOn hf Finset.univ t U) =
      wilsonBlockMoveOn hc Finset.univ t (G U)) :
    ∃ g : WilsonClosedBlockConfig N Lf kf → WilsonClosedBlockConfig N Lc kc,
      Continuous g ∧ ∀ t U, g (wilsonRectBlockPlacedConfig hf t U) =
        wilsonRectBlockPlacedConfig hc t (G U) := by
  let g : WilsonClosedBlockConfig N Lf kf → WilsonClosedBlockConfig N Lc kc :=
    fun v e => G (extendWilsonClosedBlockConfig v) e.1
  refine ⟨g, ?_, ?_⟩
  · exact continuous_pi fun e =>
      (continuous_apply e.1).comp (hG.comp continuous_extendWilsonClosedBlockConfig)
  · intro t U
    funext e
    change G (extendWilsonClosedBlockConfig (wilsonRectBlockPlacedConfig hf t U)) e.1 =
      wilsonBlockMoveOn hc Finset.univ t (G U) e.1
    rw [← heq]
    refine hlocal _ _ (fun f hf' => ?_) _ e.2
    simp only [extendWilsonClosedBlockConfig, dite_eq_left hf', wilsonRectBlockPlacedConfig]

end TruthMines.Core.MeasureTheory.GaugeTheory

end
