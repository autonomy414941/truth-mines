module

public import TruthMines.Results.WeakSlicing.Dual
public import TruthMines.Results.WeakSlicing.Threshold

/-!
# A uniform coupling theorem for every codimension
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open TruthMines.Core.Analysis.TransportDual

namespace Profile

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m : ℕ}

lemma tail_bound (hm : 0 < m) (γ : Measure (X × X)) [IsProbabilityMeasure γ]
    {t : ℝ} (ht : 0 < t) :
    t^(m+1) * γ.real {z | t ≤ dist z.1 z.2} ≤
      ∫ z, (Profile.threshold hm t ht).distanceCost X z ∂γ := by
  let B := Profile.threshold hm t ht
  have he : 0 ≤ᵐ[γ] (B.distanceCost X) :=
    ae_of_all _ fun _ => B.cost_nn dist_nonneg
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg he
    (compact_int (B.distanceCost X).continuous) (t^(m+1)))
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hz =>
    Profile.fare_above m ht hz)) (by positivity)

theorem simultaneous {K : ℝ} (x : X) (h : (moments X m K).Dual μ ν) :
    ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
      ∀ B : Profile m, (∫ z, B.cost (dist z.1 z.2) ∂γ) ≤ B.budget * K := by
  obtain ⟨γ,hγ,hl,hr,he⟩ := (moments X m K).plan μ ν x h
  exact ⟨γ,hγ,hl,hr,fun B => he _ _ ⟨B,rfl,rfl⟩⟩

theorem guarantees (hm : 0 < m) {C S : ℝ} (hC : 0 ≤ C) (hS : 0 ≤ S)
    (γ : Measure (X × X)) [IsProbabilityMeasure γ]
    (he : ∀ B : Profile m, (∫ z, B.cost (dist z.1 z.2) ∂γ) ≤ B.budget * (C^(m+1) * S)) :
    (∀ t : ℝ, 0 < t → t^(m+1) * γ.real {z | t ≤ dist z.1 z.2} ≤ (4*C)^(m+1) * S) ∧
    (Even m → (∫ z, dist z.1 z.2 ^ (m+1) ∂γ) ≤ (4*C)^(m+1) * S) := by
  have hnn := mul_nonneg (pow_nonneg hC (m+1)) hS
  have hc : (4:ℝ) ≤ 4^(m+1) := by
    simpa using pow_le_pow_right₀ (a := (4:ℝ)) (by norm_num) (by omega : 1 ≤ m+1)
  constructor
  · intro t ht
    refine ((tail_bound hm γ ht).trans (he (Profile.threshold hm t ht))).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_right hc hnn
  · intro hm'
    refine (he (Profile.critical hm')).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (1:ℝ) ≤ 4).trans hc) hnn

end Profile

variable {d m : ℕ} (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma tail (hm : 0 < m) (γ : Measure (Disk d × Disk d)) [IsProbabilityMeasure γ]
    {t : ℝ} (ht : 0 < t) :
    t^(m+1) * γ.real {z | t ≤ dist z.1 z.2} ≤
      ∫ z, (Profile.threshold hm t ht).test d z ∂γ :=
  Profile.tail_bound hm γ ht

theorem simultaneous (hm : 0 < m) (hd : m < d) (V : Submodule ℝ (Space d))
    (hv : Module.finrank ℝ V = m) :
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
      ∀ B : Profile m, (∫ z, B.cost (dist z.1 z.2) ∂γ) ≤
        B.budget * (constant^(m+1) * sliced μ ν V) := by
  obtain ⟨x,_⟩ := disk_nonempty d
  exact Profile.simultaneous μ ν x (dual μ ν hm hd V hv)

/-- All distances in the tail bound use the same probability coupling.
The constant is uniform in both the ambient and discarded dimensions.
In even codimension this coupling also satisfies the strong endpoint. -/
theorem endpoint : ∃ C : ℝ, 0 < C ∧
    ∀ (d m : ℕ), 0 < m → m < d →
    ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V = m →
    ∀ (μ ν : Measure (Disk d)), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    ∃ γ : Measure (Disk d × Disk d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
      (∀ t : ℝ, 0 < t → t^(m+1) * γ.real {z | t ≤ dist z.1 z.2} ≤
        C^(m+1) * sliced μ ν V) ∧
      (Even m → (∫ z, dist z.1 z.2 ^ (m+1) ∂γ) ≤ C^(m+1) * sliced μ ν V) := by
  refine ⟨4*constant,mul_pos (by norm_num) constant_pos,?_⟩
  intro d m hm hd V hv μ ν hμ hν
  obtain ⟨γ,hγ,hl,hr,he⟩ := simultaneous μ ν hm hd V hv
  exact ⟨γ,hγ,hl,hr,Profile.guarantees hm constant_pos.le (sliced_nn ..) γ he⟩

end TruthMines.WeakSlicing
