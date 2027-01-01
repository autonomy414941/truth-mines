/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverPartition
public import TruthMines.Results.YangMills4DMassGap.CenterCoverDefect

/-! # Exact dressed-sector mass identity for the frozen Wilson law

The good event and the measurable flux classifier must be supplied by the
geometric monopole filling argument. This file neither assumes that loops
are absent nor invents such a classifier. Given those actual measurable
objects it computes their unnormalized partition masses exactly.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.MeasureTheory.GaugeTheory
open Set MeasureTheory
open scoped BigOperators

variable {A : Type*} [AddCommGroup A] [Fintype A]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ)
  (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (β : ℝ)

theorem wilsonMeasureG_probability (hρ : Continuous ρ) :
    IsProbabilityMeasure (wilsonMeasureG ρ L β) := by
  let : Fact (Continuous ρ) := ⟨hρ⟩
  have hu : periodicWilsonLaw ρ L β univ = 1 := measure_univ
  have hl : Measurable (@periodicLift G L) :=
    (continuous_pi fun _ => continuous_apply _).measurable
  rw [periodicWilsonLaw,Measure.map_apply hl MeasurableSet.univ,preimage_univ] at hu
  exact ⟨hu⟩

/-- Failure probability in the actual original Wilson law. -/
def dressedFailure (good : Set (Link4D L → G)) : ℝ :=
  (wilsonMeasureG ρ L β).real goodᶜ

/-- The actual unnormalized Wilson mass in each good flux sector, divided
by the exact cardinality of the signed boundary subgroup. -/
def dressedSector (good : Set (Link4D L → G)) (label : (Link4D L → G) → FluxLabel A)
    (ω : FluxLabel A) : ℝ :=
  partitionFunctionG ρ L β / (Fintype.card A : ℝ)^(3*Fintype.card (Site4D L)-3) *
    (wilsonMeasureG ρ L β).real (good ∩ {U | label U = ω})

omit [AddCommGroup A] in
/-- Finite disjoint partition of the good event by the literal flux
classifier. Its complement is not discarded in the defect formula. -/
theorem dressedSector_sum (hρ : Continuous ρ)
    (good : Set (Link4D L → G)) (hg : MeasurableSet good)
    (label : (Link4D L → G) → FluxLabel A)
    (hl : ∀ ω, MeasurableSet {U | label U = ω}) :
    (∑ ω, dressedSector ρ L β good label ω) =
      partitionFunctionG ρ L β / (Fintype.card A : ℝ)^(3*Fintype.card (Site4D L)-3) *
        (1 - dressedFailure ρ L β good) := by
  classical
  let μ := wilsonMeasureG ρ L β
  let : IsProbabilityMeasure μ := wilsonMeasureG_probability ρ L β hρ
  let E : FluxLabel A → Set (Link4D L → G) := fun ω => good ∩ {U | label U = ω}
  have hd : (↑(Finset.univ : Finset (FluxLabel A)) : Set (FluxLabel A)).PairwiseDisjoint E := by
    intro i _ j _ hij
    change Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    intro U hi hj
    exact hij (hi.2.symm.trans hj.2)
  have hE : (⋃ ω ∈ (Finset.univ : Finset (FluxLabel A)), E ω) = good := by
    ext U
    simp only [Set.mem_iUnion,Finset.mem_univ]
    constructor
    · rintro ⟨ω,_,hω⟩; exact hω.1
    · intro hU; exact ⟨label U,trivial,hU,rfl⟩
  have hs : μ good = ∑ ω, μ (E ω) := by
    rw [← hE]
    exact measure_biUnion_finset hd (fun ω _ => hg.inter (hl ω))
  have hsum : μ.real good = ∑ ω, μ.real (E ω) := by
    unfold Measure.real
    rw [hs, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have hf := measureReal_add_measureReal_compl (μ:=μ) hg
  rw [probReal_univ] at hf
  unfold dressedSector dressedFailure
  rw [← Finset.mul_sum]
  change _ * (∑ ω, μ.real (E ω)) = _ * (1-μ.real goodᶜ)
  rw [← hsum]
  congr 1
  linarith

/-- Actual dressed ratio mean normalized by the vacuum sector. -/
def dressedMean (good : Set (Link4D L → G)) (label : (Link4D L → G) → FluxLabel A) : ℝ :=
  periodRatioMean (fun ω => dressedSector ρ L β good label ω / dressedSector ρ L β good label 0)

theorem dressedSector_factorization (hρ : Continuous ρ)
    (good : Set (Link4D L → G)) (hg : MeasurableSet good)
    (label : (Link4D L → G) → FluxLabel A)
    (hl : ∀ ω, MeasurableSet {U | label U = ω})
    (hz : 0 < dressedSector ρ L β good label 0)
    (he : dressedFailure ρ L β good < 1) :
    partitionFunctionG ρ L β =
      (Fintype.card A : ℝ)^(3*Fintype.card (Site4D L)-3) *
        (Fintype.card A : ℝ)^6 * dressedMean ρ L β good label *
          dressedSector ρ L β good label 0 / (1-dressedFailure ρ L β good) := by
  have hs := dressedSector_sum ρ L β hρ good hg label hl
  have hA : 0 < (Fintype.card A : ℝ) := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : A)⟩)
  have hE : 0 < 1-dressedFailure ρ L β good := by linarith
  unfold dressedMean periodRatioMean
  rw [← Finset.sum_div,hs]
  field_simp

omit [SecondCountableTopology G] in
/-- All dressed masses are nonnegative because the original partition
integrates a positive weight. -/
theorem dressedSector_nonneg (good : Set (Link4D L → G))
    (label : (Link4D L → G) → FluxLabel A) (ω : FluxLabel A) :
    0 ≤ dressedSector ρ L β good label ω := by
  have hz : 0 ≤ partitionFunctionG ρ L β := integral_nonneg (fun _ => (Real.exp_pos _).le)
  unfold dressedSector
  positivity

omit [SecondCountableTopology G] in
theorem dressedMean_pos (good : Set (Link4D L → G))
    (label : (Link4D L → G) → FluxLabel A)
    (hz : 0 < dressedSector ρ L β good label 0) :
    0 < dressedMean ρ L β good label := by
  have hq : 0 < (Fintype.card A : ℝ) := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:A)⟩)
  unfold dressedMean periodRatioMean
  apply div_pos _ (pow_pos hq _)
  have h := Finset.single_le_sum
    (s:=Finset.univ) (f:=fun ω : FluxLabel A => dressedSector ρ L β good label ω /
      dressedSector ρ L β good label 0)
    (fun ω _ => div_nonneg (dressedSector_nonneg ρ L β good label ω) hz.le)
    (Finset.mem_univ (0 : FluxLabel A))
  rw [div_self hz.ne'] at h
  exact zero_lt_one.trans_le h

/-- Theorem 4 for the actual Wilson partition functions and their
measurable dressed sector classifiers. -/
theorem dressed_wilson_defect {D : Fin 4 → ℕ} [∀ i, NeZero (D i)]
    (hρ : Continuous ρ) (hvol : Fintype.card (Site4D D) = 2*Fintype.card (Site4D L))
    (goodS : Set (Link4D L → G)) (goodD : Set (Link4D D → G))
    (hgS : MeasurableSet goodS) (hgD : MeasurableSet goodD)
    (labelS : (Link4D L → G) → FluxLabel A) (labelD : (Link4D D → G) → FluxLabel A)
    (hlS : ∀ ω, MeasurableSet {U | labelS U = ω})
    (hlD : ∀ ω, MeasurableSet {U | labelD U = ω})
    (hzS : 0 < dressedSector ρ L β goodS labelS 0)
    (hzD : 0 < dressedSector ρ D β goodD labelD 0)
    (heS : dressedFailure ρ L β goodS < 1) (heD : dressedFailure ρ D β goodD < 1) :
    2*Real.log (partitionFunctionG ρ L β) - Real.log (partitionFunctionG ρ D β) =
      3*Real.log (Fintype.card A) +
        (2*Real.log (dressedSector ρ L β goodS labelS 0) -
          Real.log (dressedSector ρ D β goodD labelD 0)) +
        2*Real.log (dressedMean ρ L β goodS labelS) -
          Real.log (dressedMean ρ D β goodD labelD) +
          defectFailure (dressedFailure ρ L β goodS) (dressedFailure ρ D β goodD) := by
  have hS := dressedSector_factorization ρ L β hρ goodS hgS labelS hlS hzS heS
  have hD := dressedSector_factorization ρ D β hρ goodD hgD labelD hlD hzD heD
  rw [hvol] at hD
  exact dressed_box_defect (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩)
    (Fintype.card_pos_iff.mpr ⟨(0:A)⟩) hzS hzD
    (dressedMean_pos ρ L β goodS labelS hzS) (dressedMean_pos ρ D β goodD labelD hzD)
    heS heD hS hD

end TruthMines.Results.YangMills4DMassGap.CenterCover
