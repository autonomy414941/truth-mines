module

public import TruthMines.Results.RuskaiAudenaert.Directions
public import TruthMines.Results.RuskaiAudenaert.Perturb

/-!
# Feasible rays drop the rank sum
-/
@[expose] public noncomputable section

namespace TruthMines.Results.RuskaiAudenaert

open Matrix Set Module
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder


variable {m n : ℕ} {P X Y Z H : Choi m n}

private theorem other (P X H : Choi m n) (t : ℝ) :
    P - (X + t • H) = P-X + t • (-H) := by module

private theorem forward (hx : X ∈ splits P) (hh : H ∈ directions X (P-X)) :
    ∃ t : ℝ, 0 < t ∧ X + t • H ∈ splits P := by
  obtain ⟨s, hs, sa⟩ := small_step hx.1 hh.1 hh.2.2.1
  have hn := (directions X (P-X)).neg_mem hh
  obtain ⟨t, ht, tb⟩ := small_step hx.2.1 hn.1 hn.2.2.2
  have hp := lt_min hs ht
  refine ⟨_, hp, sa _ hp.le (min_le_left _ _), ?_, ?_⟩
  · rw [other]
    exact tb _ hp.le (min_le_right _ _)
  · rw [map_add, map_smul, hh.2.1, smul_zero, add_zero, hx.2.2]

private theorem null_forward {A H : Choi m n} (h : null A ≤ null H) (t : ℝ) :
    null A ≤ null (A+t • H) := by
  intro x hx
  rw [mem_null, add_mulVec, smul_mulVec, mem_null.mp hx, mem_null.mp (h hx), smul_zero, add_zero]

theorem drop_on_ray {j : ℕ} (hx : X ∈ level P (j+1)) (hh : H ∈ directions X (P-X))
    (hne : H ≠ 0) : ∃ t : ℝ, 0 < t ∧ X+t • H ∈ level P j := by
  obtain ⟨t, ht, he, last⟩ := ray_end (compact_splits P) hne (forward hx.1 hh)
  refine ⟨t, ht, he, ?_⟩
  by_contra fail
  have ha := null_forward hh.2.2.1 t
  have hb : null (P-X) ≤ null (P-(X+t • H)) := by
    rw [other]
    exact null_forward ((directions X (P-X)).neg_mem hh).2.2.2 t
  have := rank_of_null_le ha
  have := rank_of_null_le hb
  have := hx.2
  have ha' := null_eq ha (by omega)
  have hb' := null_eq hb (by omega)
  have hh' : H ∈ directions (X+t • H) (P-(X+t • H)) :=
    ⟨hh.1, hh.2.1, by rw [← ha']; exact hh.2.2.1, by rw [← hb']; exact hh.2.2.2⟩
  obtain ⟨s, hs, st⟩ := forward he hh'
  exact last s hs st

theorem chord_direction (hx : X ∈ splits P) (hy : Y ∈ splits P) (hz : Z ∈ splits P)
    (seg : X ∈ openSegment ℝ Y Z) : Y-X ∈ directions X (P-X) := by
  obtain ⟨ha, hb⟩ := rank_segment hy hz seg (left_mem_segment ℝ Y Z)
  refine ⟨hy.1.isHermitian.sub hx.1.isHermitian, ?_, ?_, ?_⟩
  · rw [map_sub, hy.2.2, hx.2.2, sub_self]
  · intro x h
    rw [mem_null, sub_mulVec, mem_null.mp (ha h), mem_null.mp h, sub_self]
  · intro x h
    rw [mem_null, show Y-X = (P-X) - (P-Y) by abel, sub_mulVec, mem_null.mp h,
      mem_null.mp (hb h), sub_self]

end TruthMines.Results.RuskaiAudenaert
