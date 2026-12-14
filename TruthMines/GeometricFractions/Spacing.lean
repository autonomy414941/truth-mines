module

public import TruthMines.GeometricFractions.Propagation
public import TruthMines.SparseFractions.Complexity

/-!
# Grid spacing and linear complexity

The prefix through the current grid point has length bounded by a
fixed multiple of the following gap.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open TruthMines.ContinuedFractions

variable {u : ℕ → ℕ} {a : ℤ} {d : ℕ → ℤ}

/-- A grid with all prefix lengths controlled by the following gaps. -/
structure Spaced (u : ℕ → ℕ) : Prop where
  strict : StrictMono u
  width : ∃ C : ℕ, ∀ n, u n + 1 ≤ C * gap u n

theorem Spaced.tendsto_gap (h : Spaced u) : Tendsto (gap u) atTop atTop := by
  obtain ⟨C,hC⟩ := h.width
  apply tendsto_atTop.2
  intro m
  filter_upwards [h.strict.tendsto_atTop.eventually (eventually_ge_atTop (C*m))] with n hn
  by_contra! hle
  have := Nat.mul_le_mul_left C hle.le
  have := hC n
  omega

theorem Spaced.linear (h : Spaced u) (hd : Sparse u a d) : LinearComplexity d := by
  obtain ⟨C,hC⟩ := h.width
  exact complexity_of_spacing h.strict (C := C) (Eventually.of_forall hC) hd

/-- Bounded integer factors of gap growth. They can vary at each step. -/
structure Geometric (u : ℕ → ℕ) : Prop where
  strict : StrictMono u
  ratios : ∃ B, ∀ n, ∃ q : ℕ, 2 ≤ q ∧ q ≤ B ∧ gap u (n+1) = gap u n * q

theorem spaced_of_double (hu : StrictMono u) (hg : ∀ n, 2 * gap u n ≤ gap u (n+1)) :
    Spaced u := by
  refine ⟨hu,u 0+1,?_⟩
  intro n
  induction n with
  | zero => exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (hu (Nat.lt_succ_self _)))
  | succ n ih =>
    have he : u (n+1) = u n + gap u n := (Nat.add_sub_of_le (hu.monotone (Nat.le_succ n))).symm
    have hl := Nat.mul_le_mul_left (u 0+1) (hg n)
    rw [← Nat.mul_assoc,Nat.mul_right_comm] at hl
    have hm : gap u n ≤ (u 0+1) * gap u n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega

theorem Geometric.spaced (h : Geometric u) : Spaced u := by
  refine spaced_of_double h.strict fun n => ?_
  obtain ⟨_,hB⟩ := h.ratios
  obtain ⟨q,hq,_,he⟩ := hB n
  rw [he,mul_comm 2]
  exact Nat.mul_le_mul_left _ hq

end TruthMines.GeometricFractions
