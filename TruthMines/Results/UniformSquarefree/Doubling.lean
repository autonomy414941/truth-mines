module

public import TruthMines.Results.UniformSquarefree.Small
public import TruthMines.Results.UniformSquarefree.Large
public import TruthMines.Results.UniformSquarefree.Compactness

/-! # A doubling inequality uniform over all finite sets of moduli -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

def errors (f : ℤ[X]) (k N : ℕ) (s : Finset ℕ) := ∑ m ∈ s, discrepancy f k N m

theorem doubling (d : ℕ) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f N H}, Input f d N H →
    ∀ s : Finset ℕ, (∀ m ∈ s, 0 < m) →
      2 * errors f k N s ≤ C * window k N * H ^ ε + errors f k (2*N) s := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have he' := half_pos he
  obtain ⟨L,A,hA,h⟩ := uniform_witness d (show 0 < r by omega) he'
  obtain ⟨B,hB,hb⟩ := small_total d L hA he'
  obtain ⟨K,hK,hl⟩ := large_total d hA he'
  refine ⟨B+K,by positivity,?_⟩
  intro f N H hi s hs
  obtain ⟨D,hd,hD,_,hc⟩ := h hi
  unfold errors
  rw [mul_sum]
  refine (sum_le_sum (s := s) (fun m _ => change_triangle f (r+1) N m)).trans ?_
  rw [sum_add_distrib]
  refine add_le_add_left ?_ _
  let P (m : ℕ) := (residual m D : ℝ) ≤ window (r+1) N
  have ha := hb hi (Nat.succ_pos r) hd hD (s.filter P)
    (fun m hm => ⟨hs m (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩)
  have hz := hl hi (Nat.succ_pos r) hc (s.filter (¬P ·))
    (fun m hm => ⟨hs m (mem_filter.mp hm).1,lt_of_not_ge (mem_filter.mp hm).2⟩)
  rw [add_halves] at ha hz
  have hu := add_le_add ha hz
  rwa [sum_filter_add_sum_filter_not,← add_mul,← add_mul] at hu

end UniformSquarefree
