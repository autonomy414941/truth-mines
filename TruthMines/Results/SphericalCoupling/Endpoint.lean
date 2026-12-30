module

public import TruthMines.Results.SphericalCoupling.Dual

/-!
# Dimension-free coupling from spherical sliced transport
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.PhaseOverlap.Frame
open scoped TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

local notation "S" => sphere (0 : E) 1
local notation "O" => E ≃ₗᵢ[ℝ] E

open TruthMines.WeakSlicing
open scoped InnerProductSpace

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem simultaneous {m : ℕ} (hm : 0 < m) (hE : Module.finrank ℝ E = m+2) :
    ∃ γ : Measure ((S) × (S)), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
      ∀ B : Profile m, (∫ z, B.cost (dist z.1 z.2) ∂γ) ≤
        B.budget * (constant^(m+1) * SphericalSlicing.sliced μ ν) := by
  obtain ⟨J⟩ := has_chart (d := m+1) hE
  exact Profile.simultaneous μ ν (Chart.point J 0) (dual μ ν J hm rfl hE)

theorem coupling (hd : 2 ≤ d) (hE : Module.finrank ℝ E = d+1) :
    ∃ γ : Measure ((S) × (S)), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
      (∀ t : ℝ, 0 < t → t^d * γ.real {z | t ≤ dist z.1 z.2} ≤
        (4*constant)^d * SphericalSlicing.sliced μ ν) ∧
      (Odd d → (∫ z, dist z.1 z.2 ^ d ∂γ) ≤ (4*constant)^d * SphericalSlicing.sliced μ ν) := by
  obtain _|m := d
  · omega
  have hm : 0 < m := by omega
  obtain ⟨γ,hγ,hl,hr,he⟩ := simultaneous μ ν hm hE
  obtain ⟨ht,hc⟩ := Profile.guarantees hm constant_pos.le (SphericalSlicing.sliced_nonneg μ ν) γ he
  exact ⟨γ,hγ,hl,hr,ht,fun ho => hc ((Nat.even_or_odd m).resolve_right (Nat.odd_add_one.mp ho))⟩

/-- On the unit sphere of intrinsic dimension d, one coupling controls every
distance threshold, and also the critical moment when d is odd. The constant
after taking the d-th root is uniform in d and the ambient space. -/
theorem endpoint : ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ}, 2 ≤ d → Module.finrank ℝ X = d+1 →
    ∀ (μ ν : Measure (sphere (0:X) 1)), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    ∃ γ : Measure ((sphere (0:X) 1) × (sphere (0:X) 1)),
      IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
      (∀ t : ℝ, 0 < t → t^d * γ.real {z | t ≤ dist z.1 z.2} ≤
        C^d * SphericalSlicing.sliced μ ν) ∧
      (Odd d → (∫ z, dist z.1 z.2 ^ d ∂γ) ≤ C^d * SphericalSlicing.sliced μ ν) := by
  refine ⟨4*constant,mul_pos (by norm_num) constant_pos,?_⟩
  intro X _ _ _ _ _ d hd hX μ ν hμ hν
  exact coupling μ ν hd hX

end TruthMines.SphericalCoupling
