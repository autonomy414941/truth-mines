module
public import TruthMines.Results.WilsonAdjointEdge.Measurability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Integrating the number of successful centers under the finite-volume Wilson law. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section


variable {L : ℕ+} {β E : ℝ}

theorem card_vertex (L : ℕ+) : Fintype.card (Vertex L) = L.val^4 := by
  simp [Vertex,Site4D,Period,Fintype.card_pi,ZMod.card]

def successes (A : Finset (Vertex L)) (H : Vertex L → Set (Config L)) (U : Config L) :
    Finset (Vertex L) := by
  classical
  exact A.filter fun i => U ∈ H i

variable {A : Finset (Vertex L)} {H : Vertex L → Set (Config L)}

theorem mem_success {U : Config L} {i : Vertex L} :
    i ∈ successes A H U ↔ i ∈ A ∧ U ∈ H i := by
  classical
  exact Finset.mem_filter

theorem successes_eq (A : Finset (Vertex L)) (H : Vertex L → Set (Config L)) (U : Config L) :
    ((successes A H U).card : ℝ) = ∑ i ∈ A, (H i).indicator (fun _ => (1:ℝ)) U := by
  classical
  rw [successes, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : U ∈ H i <;> simp [hi]

theorem successes_int (μ : Measure (Config L)) [IsFiniteMeasure μ]
    (A : Finset (Vertex L)) (hH : ∀ i, MeasurableSet (H i)) :
    Integrable (fun U => ((successes A H U).card : ℝ)) μ := by
  simp_rw [successes_eq]
  exact integrable_finsetSum _ fun i _ => (integrable_const _).indicator (hH i)

theorem successes_mean (μ : Measure (Config L)) [IsFiniteMeasure μ]
    (A : Finset (Vertex L)) (hH : ∀ i, MeasurableSet (H i)) :
    ∫ U, ((successes A H U).card : ℝ) ∂μ = ∑ i ∈ A, μ.real (H i) := by
  simp_rw [successes_eq]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hH i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_indicator (hH i),setIntegral_const,smul_eq_mul,mul_one]

theorem density_mean (L : ℕ+) (β E : ℝ) :
    density L β E = (∫ U, (count U E : ℝ) ∂wilsonMeasure 2 (Period L) β) /
      (Fintype.card (Vertex L) : ℝ) := by
  rw [density,integral_wilsonMeasure,card_vertex,Nat.cast_pow]

theorem mean_lower (A : Finset (Vertex L)) (hH : ∀ i, MeasurableSet (H i))
    {P C : ℝ} (hp : 0 ≤ P) (hc : 0 < C)
    (ha : (Fintype.card (Vertex L) : ℝ) ≤ A.card * C)
    (hm : ∀ i, P ≤ (wilsonMeasure 2 (Period L) β).real (H i))
    (ht : ∀ U : Config L, (successes A H U).card ≤ count U E) :
    P / C ≤ density L β E := by
  let μ := wilsonMeasure 2 (Period L) β
  have hi := integral_mono (successes_int μ A hH) (count_integrable μ E)
    (fun U => Nat.cast_le.mpr (ht U))
  rw [successes_mean μ A hH] at hi
  have hs := (Finset.sum_le_sum (s := A) fun i _ => hm i).trans hi
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  rw [density_mean,div_le_div_iff₀ hc (by positivity)]
  calc
    _ ≤ P * (A.card * C) := mul_le_mul_of_nonneg_left ha hp
    _ = A.card * P * C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hc.le

theorem mean_upper (hH : ∀ i, MeasurableSet (H i)) {P C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ i, (wilsonMeasure 2 (Period L) β).real (H i) ≤ P)
    (ht : ∀ U : Config L, (count U E : ℝ) ≤ (successes Finset.univ H U).card * C) :
    density L β E ≤ P * C := by
  let μ := wilsonMeasure 2 (Period L) β
  have hi := integral_mono (count_integrable μ E)
    ((successes_int μ Finset.univ hH).mul_const C) ht
  rw [integral_mul_const,successes_mean μ Finset.univ hH] at hi
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hm i
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hs
  rw [density_mean,div_le_iff₀ (by positivity)]
  exact (hi.trans (mul_le_mul_of_nonneg_right hs hc)).trans (by ring_nf; exact le_rfl)

end
end
end TruthMines.Results.WilsonAdjointEdge
