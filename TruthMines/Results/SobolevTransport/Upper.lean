module

public import TruthMines.Results.SobolevTransport.Dilation
public import TruthMines.Results.SobolevTransport.Plan
public import TruthMines.Results.SobolevTransport.Slack

/-!
# The sharp uniform upper modulus from negative Sobolev energy
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier

variable {p h : ℝ}

/-- The transport cost has order p and the observed Sobolev norm has order
-(h+d/2). No continuity, doubling condition or growth at infinity is assumed
on the nondecreasing weight. -/
theorem upper (d : ℕ) [NeZero d] (hp : 1 ≤ p) (hh : 0 < h) (hs : p < h + loss d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : WeightedFourier.Profile) {D : ℝ}, 0 < D →
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      W.Fits p μ → W.Fits p ν → Energy μ ν h D →
      ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
        Integrable (fun z => dist z.1 z.2 ^ p) η ∧
        ∫ z, dist z.1 z.2 ^ p ∂η ≤ C * modulus W (p-h) ((h+loss d-p)/p) D := by
  obtain ⟨B,hB,hK⟩ := decay_bound (𝓕 (kernel (bell d))) h
  have hp' := zero_lt_one.trans_le hp
  have ha := sub_pos.mpr hs
  have hu := div_pos ha hp'
  refine ⟨(2:ℝ)^p * planFactor p (h+loss d-p) (constant d h B),mul_pos (by positivity)
    (planFactor_pos hp' ha (constant_pos _ _ hB)),?_⟩
  intro W D hD μ ν _ _ hμ hν E
  let F := modulus W (p-h) ((h+loss d-p)/p) D
  obtain ⟨n,hμ',hν'⟩ := ((eventual_fits hμ hp F).and (eventual_fits hν hp F)).exists
  obtain ⟨k,C⟩ := stop W (p-h) hu hD n
  have hm : Measurable (fun x : Space d => (2:ℝ)⁻¹ • x) := by fun_prop
  have : IsProbabilityMeasure (μ.map ((2:ℝ)⁻¹ • ·)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map ((2:ℝ)⁻¹ • ·)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨γ,hγ,hl,hr,hi,he⟩ := C.plan
    (E.shrink hh (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)) hp hh ha
    (by ring) (by ring) hD hB hK hμ' hν'
  rw [mul_assoc]
  exact lift_dilation γ hl hr hi he

end TruthMines.SobolevTransport
