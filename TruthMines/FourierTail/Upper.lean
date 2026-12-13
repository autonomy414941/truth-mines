module

public import TruthMines.CriticalFourierDisk.Ambient

/-!
# A single coupling for the full frequency envelope
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

open CriticalFourierDisk SlicingSharpness

variable {a b : ℝ}

theorem disk (d : ℕ) [NeZero d] (ha : 0 < a) (hb : a ≤ b) (hp : 1 < a + loss d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Budget a b)
      (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D : ℝ),
      M.Spherical (realize μ) (realize ν) D →
      ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
        WeightedSquare γ (M.weight d) (C * D) := by
  obtain ⟨B,hB,hk⟩ := decay_bound (𝓕 (kernel (bell d))) b
  let p := a + loss d
  let q := b + loss d
  let C := spectralCost d b B * multiplier d p q * amplification p
  have hc : 0 < C :=
    mul_pos (mul_pos (spectral_pos d b hB) (multiplier_pos d p q)) (amplification_pos hp)
  refine ⟨C,hc,?_⟩
  intro M μ ν _ _ D H
  have hq : p ≤ q := add_le_add_left hb _
  obtain ⟨γ,hγ,hl,hr,he⟩ := plan hp (hp.trans_le hq) (estimate H ha hb hB hk)
  refine ⟨γ,hγ,hl,hr,?_⟩
  rw [show C * D = spectralCost d b B * D * multiplier d p q * amplification p by
    unfold C; ring]
  exact he.tails ⟨hp,hq,M.weight_pos d,M.weight_lower d,M.weight_upper d⟩

/-- Only the angular root mean square at each frequency radius is needed. The
constant is uniform over all budgets in the given range of powers. -/
theorem upper (d : ℕ) [NeZero d] (ha : 0 < a) (hb : a ≤ b) (hp : 1 < a + loss d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Budget a b)
      (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D : ℝ),
      Inside μ 1 → Inside ν 1 → M.Spherical μ ν D →
      ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
        WeightedSquare γ (M.weight d) (C * D) := by
  obtain ⟨C,hC,h⟩ := disk d ha hb hp
  refine ⟨C,hC,?_⟩
  intro M μ ν _ _ D hμ hν hA
  obtain ⟨α,hα,rfl⟩ := restrict_disk hμ
  obtain ⟨β,hβ,rfl⟩ := restrict_disk hν
  obtain ⟨γ,hγ,hl,hr,he⟩ := h M α β D hA
  exact ⟨_,ambient_weighted (congrArg realize hl) (congrArg realize hr) he⟩

end TruthMines.FourierTail
