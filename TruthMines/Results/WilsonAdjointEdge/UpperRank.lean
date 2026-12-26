module
public import TruthMines.Results.WilsonAdjointEdge.Variational
public import TruthMines.Results.WilsonAdjointEdge.Localization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Counting low-energy modes by the dimensions of exceptional windows. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ+} {s : Finset Grid} {U : Config L} {E Q : ℝ}

theorem Fits.some_low (h : Fits L s) {b : Grid → ℝ} (hb : Outside s b) (hm : sizeSq s b = 1)
    (hq : E + 4*free s b ≤ Q)
    {v : Field L} (he : energy U v ≤ E * mass v) (hv : v ≠ 0) :
    ∃ o : Vertex L, localized o s b v ≠ 0 ∧
      energy U (localized o s b v) ≤ Q * mass (localized o s b v) := by
  by_contra! ha
  have hl : Q * mass v < ∑ o, energy U (localized o s b v) := by
    rw [← h.mass_sum hm v,Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro o _
      by_cases ht : localized o s b v = 0
      · simp [ht]
      exact (ha o ht).le
    · have hx : ∃ o, localized o s b v ≠ 0 := by
        by_contra! hh
        have hu := h.mass_sum hm v
        simp [hh] at hu
        exact (mass_pos hv).ne hu
      obtain ⟨o,ho⟩ := hx
      exact ⟨o,Finset.mem_univ _,ha o ho⟩
  have ht := hl.trans_le (h.energy_sum hb hm U v)
  nlinarith [mul_le_mul_of_nonneg_right hq (mass_nn v)]

theorem Fits.upper_rank (h : Fits L s) {b : Grid → ℝ} (hb : Outside s b)
    (hm : sizeSq s b = 1) (hq : E + 4*free s b ≤ Q) (A : Finset (Vertex L))
    (ha : ∀ o : Vertex L, ∀ v, Supported (window o s) v → v ≠ 0 →
      energy U v ≤ Q * mass v → o ∈ A) :
    count U E ≤ A.card * s.card * 3 := by
  let p : ↥A × ↥s → Vertex L := fun t => chart t.1.val t.2.val
  have ht : Fintype.card (↥A × ↥s) = A.card * s.card := by simp
  rw [← ht]
  apply count_restrict p
  intro v he hz
  by_contra hv
  obtain ⟨o,ho,hle⟩ := h.some_low hb hm hq he hv
  have hA := ha o _ (local_support o s b v) ho hle
  apply ho
  apply local_zero
  intro x hx
  obtain ⟨z,hz',rfl⟩ := window_mem.mp hx
  exact hz (⟨o,hA⟩,⟨z,hz'⟩)

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
