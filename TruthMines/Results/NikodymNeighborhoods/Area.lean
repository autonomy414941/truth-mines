module

public import TruthMines.Results.NikodymNeighborhoods.Sections

/-!
# Upper bounds for a whole neighborhood
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

namespace Stage

variable {k n : ℕ} (s : Stage k) {z : Plane → ℝ} {ε : ℝ}

def cost : ℝ := 80 * ((k:ℝ)+2) * s.S.card

lemma cost_nonneg : 0 ≤ s.cost := by unfold cost; positivity

theorem area_upper (hn : s.Good n) (hε : 3/((k:ℝ)+1) ≤ ε)
    (hz : ∀ p ∈ square, |z p| ≤ 2)
    (hv : ∀ p ∈ square, |z p - (s.advance hn).velocity p| ≤ 2 * dyad (2*n)) :
    area z ε (dyad (2*n)) ≤ ENNReal.ofReal (s.cost/n) := by
  apply le_trans (b := ENNReal.ofReal ((((k:ℝ)+2) * (20 * s.S.card / n)) * (3 - (-1))))
  · apply area_by_width isOpen_thickening.measurableSet (by norm_num)
    · rintro ⟨x,y⟩ h
      obtain ⟨_,⟨p,hp,t,ht,rfl⟩,hd⟩ := mem_thickening_iff.mp h
      exact (s.tracks hn hp ht hε hd).2
    intro y
    let cover := fun i => s.cover n i y
    have H := union_bound (Finset.range (k+2)) cover (C := 20*s.S.card/n)
      (fun i _ => s.cover_bound n i y)
    rw [Finset.card_range] at H
    push_cast at H
    apply le_trans _ H
    apply measure_mono
    intro x h
    obtain ⟨_,⟨p,hp,t,ht,rfl⟩,hd⟩ := mem_thickening_iff.mp h
    have he : 0 ≤ ε := (show (0:ℝ) ≤ 3/(k+1:ℝ) by positivity).trans hε
    exact mem_iUnion₂.mpr ⟨bucket k p,Finset.mem_range.mpr (bucket_lt k hp),
      s.in_cover hn hp (s.tracks hn hp ht hε hd).1
        (s.horizontal_error hn hp (hz p hp) (hv p hp) ht he hd)⟩
  apply le_of_eq
  congr 1
  unfold cost
  ring

theorem weighted_upper (hn : s.Good n) (hε : 3/((k:ℝ)+1) ≤ ε)
    (hz : ∀ p ∈ square, |z p| ≤ 2)
    (hv : ∀ p ∈ square, |z p - (s.advance hn).velocity p| ≤ 2 * dyad (2*n)) :
    weighted z ε (dyad (2*n)) ≤ ENNReal.ofReal (2*s.cost) := by
  unfold weighted
  apply (mul_le_mul_right (s.area_upper hn hε hz hv) _).trans
  have hn0 := hn.pos
  have hc := s.cost_nonneg
  rw [← ENNReal.ofReal_mul' (by positivity), log_dyad]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  field_simp
  nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

end Stage

end TruthMines.Results.NikodymNeighborhoods
