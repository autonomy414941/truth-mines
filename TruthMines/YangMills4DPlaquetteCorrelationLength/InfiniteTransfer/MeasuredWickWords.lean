module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickStoneWords
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.WickReconstruction

/-! # The measured closed-tube Wilson words

A single field family for the original Wilson law works simultaneously for all
continuous interpolants and the full closed tube. -/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open _root_.MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open scoped NNReal BigOperators

/-- The original, strictly positive-gap Euclidean measurements, with the true
cumulative lattice times in the given measure. -/
def ordinaryGapSamples {N n : ℕ} (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (f : Fin n → C(InfiniteGaugeConfig N,ℂ)) (d : Fin n → ℕ) : ℂ :=
  ∫ u, ∏ i, f i (translate (∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) ∂(μ : Measure _)

/-- The zero excess-gap input to the ordinary Wilson samples measures the
unit consecutive times in the original probability law. -/
theorem ordinaryGapSamples_zero_eq_consecutive {N n : ℕ}
    (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (f : Fin n → C(InfiniteGaugeConfig N, ℂ)) :
    ordinaryGapSamples μ f (fun _ => 0) =
      ∫ u, ∏ i, f i (translate ((i.val + 1 : ℕ) : ℤ) u) ∂(μ : Measure _) := by
  have clock (i : Fin n) : (∑ _j ∈ Finset.Iic i, (1 : ℤ)) = ((i.val + 1 : ℕ) : ℤ) := by
    simp [Fin.card_Iic]
  simp only [ordinaryGapSamples, Nat.zero_add, Nat.cast_one, clock]

private theorem supported_word {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (B : ℂ → H →L[ℂ] H) (hB : IsSupportedHolomorphicSemigroup B)
    (hs : ∀ k : ℕ, B ((k+1:ℕ):ℂ) = T^(k+1)) (x : H) (n : ℕ) (O : Fin n → H →L[ℂ] H)
    (z : Fin n → ℂ) (hz : z ∈ tube closedHalf n) :
    wordVector (fun r => B r) x n O z = wordVector (fun r => evolution T hT hn r) x n O z := by
  have agree (w : ℂ) (hw : w ∈ closedHalf) (v : H) : B w v = evolution T hT hn w v :=
    (evolution_agreement T hT hn (ContinuousLinearMap.id ℂ H) B hB (fun k y => by rw [hs]; rfl) v hw).symm
  induction n with
  | zero => rfl
  | succ n ih =>
    change B (z 0) (O 0 _) = evolution T hT hn (z 0) (O 0 _)
    rw [agree _ (hz 0)]
    exact congrArg (fun v => evolution T hT hn (z 0) (O 0 v)) (ih _ _ fun i => hz i.succ)

set_option maxHeartbeats 900000 in
/-- One set of actual fields realizes every measured closed-tube interpolant. -/
theorem measured_wick_words {N : ℕ} {β : ℝ}
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)} (hμ : IsEvenTimePeriodicLimit N β μ)
    (hβ : 0 ≤ β) (n : ℕ) (f : Fin n → C(InfiniteGaugeConfig N,ℂ)) (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) :
    let T := (measureStep hμ).forward.transfer
    let hT := wilson_transfer_positive hμ hβ
    let hn := (measureStep hμ).forward.norm_transfer_le_one
    let Ω := localQ hμ (vacuumObservable (SUN N))
    let c := ordinaryGapSamples μ f
    ∃ O : Fin n → (measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert,
      (∀ i (v : futureObservables (SUN N)), ∃ w : futureObservables (SUN N),
        w.val = f i * v.val ∧ O i (localQ hμ v) = localQ hμ w) ∧
      (∃ F, IsInterpolation c F ∧ ContinuousOn F (tube closedHalf n)) ∧
      ∀ G, IsInterpolation c G → ContinuousOn G (tube closedHalf n) → ∀ z ∈ tube closedHalf n,
        G z = inner ℂ Ω (wordVector (fun r => evolution T hT hn r) Ω n O z) := by
  let T := (measureStep hμ).forward.transfer
  let hT := wilson_transfer_positive hμ hβ
  let hn := (measureStep hμ).forward.norm_transfer_le_one
  let Ω := localQ hμ (vacuumObservable (SUN N))
  let c := ordinaryGapSamples μ f
  refine Exists.elim (wilson_ordered_wick_reconstruction N β μ hμ hβ) ?_
  intro B hB
  obtain ⟨O,hO⟩ := hB.2.2.2.2 n f hf hf0
  let F := fun z => inner ℂ Ω (wordVector (fun r => B r) Ω n O z)
  have hF : IsInterpolation c F := hO.2.1
  have hFc : ContinuousOn F (tube closedHalf n) := hO.2.2.1
  refine ⟨O,hO.1,⟨F,hF,hFc⟩,?_⟩
  intro G hG hGc z hz
  exact (closed_trace_unique hG hF hGc hFc hz).trans
    (congrArg (inner ℂ Ω) (supported_word T hT hn B hB.1 hB.2.1 Ω n O z hz))

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
