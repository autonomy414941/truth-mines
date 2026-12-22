module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickEnergySpectrum
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickStoneWords
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.WickReconstruction

/-! # Positive temporal Fourier support of the actual Wilson boundary correlations

The input consists of the ordinary ordered integrals of the original Wilson law.
The statement controls all real-time differences jointly after removing the
redundant absolute time, not just the energy of one transfer vector.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.TemporalSpectrum
open scoped BigOperators

set_option maxHeartbeats 900000 in
/-- The boundary coefficients of every candidate interpolant use the same
original fields, including for different choices of the time origin. -/
private theorem measured_coefficients {N : ℕ} {β : ℝ}
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) (n : ℕ)
    (f : Fin n → C(InfiniteGaugeConfig N,ℂ)) (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) :
    let T := (measureStep hμ).forward.transfer
    let hT := wilson_transfer_positive hμ hβ
    let hn := (measureStep hμ).forward.norm_transfer_le_one
    let Ω := localQ hμ (vacuumObservable (SUN N))
    let c := fun d : Fin n → ℕ => ∫ u, ∏ i, f i (translate
      (∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) ∂(μ : Measure _)
    ∃ O : Fin n → (measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert,
      (∃ F, IsInterpolation c F ∧ ContinuousOn F (tube closedHalf n)) ∧
      ∀ G, IsInterpolation c G → ContinuousOn G (tube closedHalf n) →
        (fun t : EuclideanSpace ℝ (Fin n) => G (fun i => (t i:ℂ)*Complex.I)) =
          coefficient T hT hn 0 Ω Ω n O := by
  let T := (measureStep hμ).forward.transfer
  let hT := wilson_transfer_positive hμ hβ
  let hn := (measureStep hμ).forward.norm_transfer_le_one
  let Ω := localQ hμ (vacuumObservable (SUN N))
  let c := fun d : Fin n → ℕ => ∫ u, ∏ i, f i (translate
      (∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) ∂(μ : Measure _)
  refine Exists.elim (wilson_ordered_wick_reconstruction N β μ hμ hβ) ?_
  intro B hB
  obtain ⟨O,hO⟩ := hB.2.2.2.2 n f hf hf0
  let F := fun w => inner ℂ Ω (wordVector (fun z => B z) Ω n O w)
  have hF : IsInterpolation c F := hO.2.1
  have hFc : ContinuousOn F (tube closedHalf n) := hO.2.2.1
  refine ⟨O,⟨F,hF,hFc⟩,?_⟩
  intro G hG hGc
  have eqB : (fun r : ℝ => B ((r:ℂ)*Complex.I)) = (fun r : ℝ => evolution T hT hn ((0:ℂ)+(r:ℂ)*Complex.I)) := by
    funext r
    ext x
    simp only [zero_add]
    have hr : (r:ℂ)*Complex.I ∈ closedHalf := by change 0 ≤ ((r:ℂ)*Complex.I).re; simp
    symm
    exact evolution_agreement T hT hn (ContinuousLinearMap.id ℂ _) B hB.1
      (fun k y => by rw [hB.2.1]; rfl) x hr
  have ev : (fun t : EuclideanSpace ℝ (Fin n) => G (fun i => (t i:ℂ)*Complex.I)) =
      coefficient T hT hn 0 Ω Ω n O := by
    funext t
    have ht : (fun i => (t i:ℂ)*Complex.I) ∈ tube closedHalf n := by
      intro i; change 0 ≤ ((t i:ℂ)*Complex.I).re; simp
    rw [closed_trace_unique hG hF hGc hFc ht]
    change inner ℂ Ω (wordVector (fun z => B z) Ω n O (fun i => (t i:ℂ)*Complex.I)) = _
    rw [← word_reparam B (fun r : ℝ => (r:ℂ)*Complex.I) Ω n O (fun i => t i)]
    exact congrArg (fun S => inner ℂ Ω (wordVector (fun r : ℝ => S r) Ω n O (fun i => t i))) eqB
  exact ev

/-- The actual boundary is tempered and spectrally positive separately in all
gap variables, including the formally redundant initial vacuum time. -/
theorem wilson_temporal_spectral_condition {N : ℕ} {β : ℝ}
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) (n : ℕ)
    (f : Fin n → C(InfiniteGaugeConfig N,ℂ)) (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) :
    let c := fun d : Fin n → ℕ => ∫ u, ∏ i, f i (translate
      (∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) ∂(μ : Measure _)
    (∃ F, IsInterpolation c F ∧ ContinuousOn F (tube closedHalf n)) ∧
    ∀ G, IsInterpolation c G → ContinuousOn G (tube closedHalf n) →
      PositiveEnergyBoundary n (fun t => G (fun i => (t i:ℂ)*Complex.I)) := by
  obtain ⟨O,hex,he⟩ := measured_coefficients hμ hβ n f hf hf0
  refine ⟨hex,?_⟩
  intro G hG hGc
  rw [he G hG hGc]
  exact actual_temporal_spectral_condition _ _ _ _ _ n O

/-- For an actual (n+1)-point Wilson experiment the initial absolute time
is unobservable. Its remaining n independent differences have positive-energy
distributional support without restricting an arbitrary distribution to a face. -/
theorem wilson_reduced_temporal_spectral_condition {N : ℕ} {β : ℝ}
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) (n : ℕ)
    (f : Fin (n+1) → C(InfiniteGaugeConfig N,ℂ)) (hf : ∀ i, GaugeInvariant (f i))
    (hf0 : ∀ i, DependsOn (fun u => f i u) {e : LinkZ4 | e.2 ≠ 0 ∧ e.1 0 = 0}) :
    let c := fun d : Fin (n+1) → ℕ => ∫ u, ∏ i, f i (translate
      (∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) ∂(μ : Measure _)
    (∃ F, IsInterpolation c F ∧ ContinuousOn F (tube closedHalf (n+1))) ∧
    ∃! w : EuclideanSpace ℝ (Fin n) → ℂ, PositiveEnergyBoundary n w ∧
      ∀ G, IsInterpolation c G → ContinuousOn G (tube closedHalf (n+1)) →
        ∀ (τ : ℝ) (t : EuclideanSpace ℝ (Fin n)),
          G (fun i => ((Fin.cons (α:=fun _ : Fin (n+1) => ℝ) τ (fun j => t j) i : ℝ):ℂ)*Complex.I) = w t := by
  let c := fun d : Fin (n+1) → ℕ => ∫ u, ∏ i, f i (translate
    (∑ j ∈ Finset.Iic i, ((d j+1:ℕ):ℤ)) u) ∂(μ : Measure _)
  obtain ⟨O,hex,he⟩ := measured_coefficients hμ hβ (n+1) f hf hf0
  let T := (measureStep hμ).forward.transfer
  let hT := wilson_transfer_positive hμ hβ
  let hn := (measureStep hμ).forward.norm_transfer_le_one
  let Ω := localQ hμ (vacuumObservable (SUN N))
  have fixed : T Ω = Ω := (transfer_localQ hμ (vacuumObservable (SUN N))).trans
    (congrArg (localQ hμ) forwardObservable_vacuum)
  let w := coefficient T hT hn 0 ((O 0).adjoint Ω) Ω n (fun i => O i.succ)
  have eval (G) (hG : IsInterpolation c G) (hGc : ContinuousOn G (tube closedHalf (n+1)))
      (τ : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
      G (fun i => ((Fin.cons (α:=fun _ : Fin (n+1) => ℝ) τ (fun j => t j) i : ℝ):ℂ)*Complex.I) = w t :=
    (congrFun (he G hG hGc) (WithLp.toLp 2 (Fin.cons (α:=fun _ : Fin (n+1) => ℝ) τ (fun j => t j)))).trans
      (remove_initial_gap T hT hn fixed Ω n O τ t)
  refine ⟨hex,w,⟨actual_temporal_spectral_condition T hT hn ((O 0).adjoint Ω) Ω n (fun i => O i.succ),eval⟩,?_⟩
  intro v hv
  obtain ⟨F,hF,hFc⟩ := hex
  funext t
  exact ((hv.2 F hF hFc 0 t).symm).trans (eval F hF hFc 0 t)

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
