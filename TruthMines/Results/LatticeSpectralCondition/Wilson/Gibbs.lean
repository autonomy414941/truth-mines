module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.FreeLaw
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.StrongCoupling

/-!
# Diagonal reflection positivity for the unique Gibbs law
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology ComplexOrder

variable {N : ℕ} {β : ℝ}

theorem closed_rp (i : Fin 3) :
    IsClosed {μ : ProbabilityMeasure (InfiniteGaugeConfig N) | DiagonalRP i (μ : Measure (InfiniteGaugeConfig N))} := by
  simp only [DiagonalRP, Set.ofPred_forall]
  refine isClosed_iInter fun F => isClosed_iInter fun hF => isClosed_iInter fun _ => ?_
  let f := BoundedContinuousFunction.mkOfCompact
    (⟨fun u => star (F (mirror i u)) * F u,
      (hF.comp (continuous_mirror i)).star.mul hF⟩ : C(InfiniteGaugeConfig N, ℂ))
  apply isClosed_le continuous_const
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (α := ProbabilityMeasure (InfiniteGaugeConfig N)) (x := 𝓝 μ)) f

theorem closed_equation (e : LinkZ4) :
    IsClosed {μ : ProbabilityMeasure (InfiniteGaugeConfig N) |
      SingleSiteEquation (sunHaar N) (linkEnergy β)
        (fun f => ∫ u, f u ∂(μ : Measure (InfiniteGaugeConfig N))) e} := by
  simp only [SingleSiteEquation, Set.ofPred_forall]
  refine isClosed_iInter fun F => isClosed_iInter fun hF => isClosed_iInter fun _ => ?_
  have hc {f : InfiniteGaugeConfig N → ℝ} (hf : Continuous f) :
      Continuous fun μ : ProbabilityMeasure (InfiniteGaugeConfig N) => ∫ u, f u ∂(μ : Measure (InfiniteGaugeConfig N)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)
  exact isClosed_eq (hc (continuous_siteAverage (energy_continuous β e) hF)) (hc hF)

/-- At each nonnegative inverse coupling a diagonal-RP Gibbs law exists
for a prescribed mirror. This construction by itself makes no assertion
of stationarity or coincidence for different mirrors. -/
theorem exists_gibbs_diagonal (N : ℕ) (i : Fin 3) (hβ : 0 ≤ β) :
    ∃ μ : ProbabilityMeasure (InfiniteGaugeConfig N),
      DiagonalRP i (μ : Measure (InfiniteGaugeConfig N)) ∧
      IsSingleSiteGibbs (sunHaar N) (linkEnergy β) (μ : Measure (InfiniteGaugeConfig N)) := by
  let A (e : LinkZ4) := {μ : ProbabilityMeasure (InfiniteGaugeConfig N) |
      SingleSiteEquation (sunHaar N) (linkEnergy β) (fun f => ∫ u, f u ∂(μ : Measure (InfiniteGaugeConfig N))) e}
  have hx := (closed_rp (N := N) i).isCompact.inter_iInter_nonempty A
    (fun e => closed_equation e)
  suffices h : ∀ u : Finset LinkZ4,
      ({μ : ProbabilityMeasure (InfiniteGaugeConfig N) | DiagonalRP i (μ : Measure (InfiniteGaugeConfig N))} ∩
        ⋂ e ∈ u, A e).Nonempty by
    obtain ⟨μ,h1,h2⟩ := hx h
    exact ⟨μ, h1, Set.mem_iInter.mp h2⟩
  intro u
  let S := u.biUnion incidentSet
  let R := fun p : Square => p.reflected i
  let T := S ∪ S.image R
  have he : T.image R = T := by
    have h : R ∘ R = id := funext fun p => p.reflected_reflected i
    simp only [T, Finset.image_union, Finset.image_image, h, Finset.image_id, Finset.union_comm]
  refine ⟨freeLaw N T β, freeLaw_rp i he hβ, Set.mem_iInter.mpr fun e =>
    Set.mem_iInter.mpr fun he => freeLaw_equation e ?_⟩
  intro p hp
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, hp⟩)

/-- At every coupling with a unique solution of the link equations, the
same Wilson state is reflection positive across every face diagonal. -/
theorem diagonal_of_unique {μ : ProbabilityMeasure (InfiniteGaugeConfig N)} (hβ : 0 ≤ β)
    (hu : ∀ ν : ProbabilityMeasure (InfiniteGaugeConfig N),
      IsSingleSiteGibbs (sunHaar N) (linkEnergy β) (ν : Measure (InfiniteGaugeConfig N)) → μ = ν)
    (i : Fin 3) : DiagonalRP i (μ : Measure (InfiniteGaugeConfig N)) := by
  obtain ⟨ν,hr,hg⟩ := exists_gibbs_diagonal N i hβ
  rwa [hu ν hg]

theorem strong_diagonal {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) (hs : 18 * Real.tanh β < 1)
    (i : Fin 3) : DiagonalRP i (μ : Measure (InfiniteGaugeConfig N)) := by
  apply diagonal_of_unique hβ
  intro ν hν
  have he : (μ : Measure (InfiniteGaugeConfig N)) = (ν : Measure (InfiniteGaugeConfig N)) :=
    (isSingleSiteGibbs_of_isEvenTimePeriodicLimit hμ).unique
      (finiteRangeInteraction_linkEnergy hβ) (by rw [card_linkNeighbour_index]; norm_num; exact hs) hν
  exact Subtype.ext he

end TruthMines.LatticeSpectralCondition.Wilson
