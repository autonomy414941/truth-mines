module

public import TruthMines.Results.NikodymNeighborhoods.Trajectory

/-!
# Counting lines within one height band

At the start of block k there are at most 2^(4^k−1) earlier bit
strings in any single band. Nesting ensures that a band has a unique
ancestry, so the numbers of bands in earlier generations do not enter.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

open scoped Classical

namespace Schedule

variable (s : Schedule)

theorem candidates (k i : ℕ) : ∃ F : Finset Plane,
    F.card ≤ 2^bits k ∧ ∀ p, s.band k p = i → s.line p k ∈ F := by
  induction k generalizing i with
  | zero => exact ⟨{0},by simp,fun _ _ => Finset.mem_singleton_self _⟩
  | succ k ih =>
    by_cases h : ∃ p, s.band (k+1) p = i
    · obtain ⟨p,rfl⟩ := h
      obtain ⟨F,hF,hL⟩ := ih (s.band k p)
      refine ⟨Greedy.prefixes F (s.step k (s.band k p)) (3*size k),?_,?_⟩
      · rw [bits_succ,pow_add]
        exact (Greedy.count ..).trans (Nat.mul_le_mul_right _ hF)
      intro q hq
      have hh := s.band_nested (Nat.le_succ k) hq
      rw [line,update,hh]
      exact Greedy.mem (hL q hh) _ _ _
    exact ⟨∅,by simp,fun p hp => (h ⟨p,hp⟩).elim⟩

def prefixLines (k i j : ℕ) :=
  Greedy.prefixes (s.candidates k i).choose (s.step k i) j

lemma prefixLines_card (k i j : ℕ) :
    (s.prefixLines k i j).card ≤ 2^(bits k+j) := by
  rw [pow_add]
  exact (Greedy.count ..).trans (Nat.mul_le_mul_right _ (s.candidates k i).choose_spec.1)

def prefixLine (k : ℕ) (p : Plane) (j : ℕ) :=
  Greedy.sweep (s.step k (s.band k p)) p (s.line p k) j

lemma prefixLine_mem (k : ℕ) (p : Plane) (j : ℕ) :
    s.prefixLine k p j ∈ s.prefixLines k (s.band k p) j :=
  Greedy.mem ((s.candidates k (s.band k p)).choose_spec.2 p rfl) _ _ _

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
