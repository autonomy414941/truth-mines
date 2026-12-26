module

public import TruthMines.Results.WilsonSlabOverlap.Faces

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open WilsonGradient
open scoped Quaternion RealInnerProductSpace
variable {n : ℕ} [NeZero n]

/-- At most one marked edge occurrence per plaquette. -/
def Sparse (S : Finset (Edge n)) : Prop :=
  ∀ (p : Face n) i j, plaquetteEdge p i ∈ S → plaquetteEdge p j ∈ S → i = j

def Supported (g : Field n) (S : Finset (Edge n)) : Prop :=
  ∀ e, e ∉ S → g e = 1

omit [NeZero n] in
theorem cycle_mul {S : Finset (Edge n)} (hS : Sparse S) {g : Field n} (hg : Supported g S)
    (U : Field n) (q : Corner n) (h : slotLink q ∈ S) :
    cycle (g * U) q = cycle U q * (g (slotLink q))⁻¹ := by
  rcases q with ⟨p,i⟩
  have hz (j : Fin 4) (hj : j ≠ i) : g (plaquetteEdge p j) = 1 :=
    hg _ fun he => hj (hS p j i he h)
  fin_cases i
  · simp [cycle, slotLink, hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), mul_assoc]
  · simp [cycle, slotLink, hz 0 (by decide), hz 2 (by decide), hz 3 (by decide), mul_assoc]
  · simp [cycle, slotLink, hz 0 (by decide), hz 1 (by decide), hz 3 (by decide), mul_assoc]
  · simp [cycle, slotLink, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), mul_assoc]

/-- Integrate a change in the face action over the marked occurrences. -/
theorem sparse_sum {S : Finset (Edge n)} (hS : Sparse S)
    (f : Face n → ℝ) (hf : ∀ p, (∀ i, plaquetteEdge p i ∉ S) → f p = 0) :
    ∑ p, f p = ∑ e ∈ S, ∑ q ∈ incidentSlots e, f q.1 := by
  let F (q : Corner n) := if slotLink q ∈ S then f q.1 else 0
  calc
    _ = ∑ q, F q := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : ∃ i, plaquetteEdge p i ∈ S
      · obtain ⟨i,hi⟩ := h
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => ?_)]
        · simp [F, slotLink, hi]
        · simp [F, slotLink, show plaquetteEdge p j ∉ S from fun hj' => hj (hS p j i hj' hi)]
      · push Not at h
        simp [F, slotLink, h, hf p h]
    _ = _ := by
      rw [← Finset.sum_fiberwise Finset.univ slotLink F]
      have h : ∀ e, (∑ q ∈ incidentSlots e, F q) =
          if e ∈ S then (∑ q ∈ incidentSlots e, f q.1) else 0 := by
        intro e
        by_cases he : e ∈ S
        · rw [ite_eq_left he]
          exact Finset.sum_congr rfl fun q hq =>
            ite_eq_left ((Finset.mem_filter.mp hq).2.symm ▸ he)
        · rw [ite_eq_right he]
          exact Finset.sum_eq_zero fun q hq =>
            ite_eq_right (fun hx => he ((Finset.mem_filter.mp hq).2 ▸ hx))
      change (∑ e, ∑ q ∈ incidentSlots e, F q) = _
      simp_rw [h]
      rw [← Finset.sum_filter]
      simp

theorem action_twist {S : Finset (Edge n)} (hS : Sparse S) {g : Field n}
    (hg : Supported g S) (U : Field n) (b : ℝ) :
    -wilsonAction b (g * U) + wilsonAction b U =
      b * ∑ e ∈ S, ∑ q ∈ incidentSlots e,
        ((quat (cycle U q * (g e)⁻¹)).re - (quat (cycle U q)).re) := by
  let f (p : Face n) := (quat (plaquetteHolonomy (g*U) p)).re - (quat (plaquetteHolonomy U p)).re
  have hf (p : Face n) (h : ∀ i, plaquetteEdge p i ∉ S) : f p = 0 := by
    have h0 : cycle (g*U) (p,0) = cycle U (p,0) :=
      cycle_congr _ fun i => by simp [hg _ (h i)]
    unfold f
    rw [← cycle_re _ p 0, h0, cycle_re, sub_self]
  calc
    _ = b * ∑ p, f p := by
      unfold wilsonAction f
      simp_rw [Nat.cast_ofNat, halfTrace_eq, Finset.sum_sub_distrib]
      ring
    _ = _ := by
      rw [sparse_sum hS f hf]
      congr 1
      refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun q hq => ?_
      have h : slotLink q = e := (Finset.mem_filter.mp hq).2
      rw [← h, ← cycle_mul hS hg U q (h.symm ▸ he)]
      exact congrArg₂ (· - ·) (cycle_re (g * U) q.1 q.2).symm (cycle_re U q.1 q.2).symm

end TruthMines.Results.WilsonSlabOverlap
