module

public import TruthMines.Results.CyclicCover.Analytic
public import TruthMines.Results.CyclicCover.Geometric
import Mathlib.FieldTheory.Finite.Extension

/-! A single tensor over a prescribed finite field, with different rank
bounds in two infinite sets of extension degrees. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Module
noncomputable section

variable {F : Type} [Field F] [Fintype F] {s n L : ℕ}

theorem family_proof (F : Type) [Field F] [Fintype F] (hp : L = s*n) (hs : 2 ≤ s) (hn : 0 < n) :
    ∃ T : Output s n L → (Fin s → Input L) → F, Bounds T := by
  let : NeZero L := ⟨by rw [hp]; positivity⟩
  let : Fact (ringChar F).Prime := ⟨(FiniteField.card F (ringChar F)).choose_spec.1⟩
  let K := FiniteField.Extension F (ringChar F) L
  let : Fintype K := Fintype.ofFinite K
  have hL : finrank F K = L := FiniteField.finrank_extension F (ringChar F) L
  let b := finBasisOfFinrankEq F K hL
  refine ⟨tensor s n b, fun _ => geometric hL b hp hs, ?_,
    fun E _ _ _ => ar_nonsplit E hL b hp hs, fun E _ _ _ => ar_split E hL b hp hs⟩
  have he : extend F (tensor s n b) = tensor s n b := by funext o j; simp [extend]
  rw [← he]
  exact ar_nonsplit F hL b hp hs (by rw [finrank_self]; exact Nat.coprime_one_right L)

theorem gap (hp : L = s*n) (hs : 3 ≤ s) (hn : 5 ≤ n) : low n L < high s L := by
  have hh : 2*n+1+s < L := by
    have h := Nat.mul_le_mul_right (n-1) hs
    simp only [Nat.mul_sub_one] at h
    omega
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have he : 2*(n:ℝ)+1+s < L := by exact_mod_cast hh
  unfold low high
  linarith only [mul_lt_mul_of_pos_left he hl]

end
end TruthMines.Results.CyclicCover
