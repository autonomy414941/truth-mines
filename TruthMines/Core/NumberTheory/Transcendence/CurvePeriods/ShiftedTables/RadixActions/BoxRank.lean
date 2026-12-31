module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ResidueFamily
import TruthMines.Core.Analysis.PolynomialGrowth

/-!
# Stabilizing the extra dimensions

At fixed precision only finitely many shift positions occur. The
dimension of the mixed box grows at most polynomially in the allowed
multiplicity of these positions. For any prescribed number N of steps
one can therefore start far enough out that these N steps at most double
the dimension. Crucially, the height cost never changes.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling along)
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables (atScale)

open Module Filter

variable [Sampling] {ι : Type} [Fintype ι] {C : ℝ} {x : ι → ℕ → ℚ} {D m : ℕ}

def mixed (R : ResidueFamily C) (x : ι → ℕ → ℚ)
    (p : Powers ι D × R.I m) : ℕ → ℚ :=
  powerProduct x _ p.1 * R.v m p.2

def boxRank (R : ResidueFamily C) (x : ι → ℕ → ℚ) (D m : ℕ) : ℕ :=
  finrank ℚ (space (fun p : Powers ι D × R.I m => mixed R x p))

theorem boxRank_pos (R : ResidueFamily C) (x : ι → ℕ → ℚ) (D m : ℕ) :
    0 < boxRank R x D m := by
  classical
  obtain ⟨i, hi⟩ := R.one m
  exact rank_pos (v := fun p : Powers ι D × R.I m => mixed R x p)
    ⟨(0, i), by simp [mixed, hi]⟩

theorem boxRank_slow (R : ResidueFamily C) (x : ι → ℕ → ℚ) (D N : ℕ) :
    ∃ m, boxRank R x D (m + N) ≤ 2 * boxRank R x D m := by
  classical
  obtain ⟨a,b,h⟩ := R.poly
  refine TruthMines.Core.Analysis.slow_growth (boxRank R x D) (C := Fintype.card (Powers ι D) * a) (d := b)
    (boxRank_pos ..) (fun m => ?_) N
  refine (finrank_range_le_card (R := ℚ)
    (fun p : Powers ι D × R.I m => atScale (mixed R x p))).trans ?_
  rw [Fintype.card_prod, mul_assoc]
  exact Nat.mul_le_mul_left _ (h m)

theorem height_mixed {H : ℝ} {R : ResidueFamily C}
    (hb : HeightBound (fun a : Powers ι D => powerProduct x _ a) (D * H)) :
    HeightBound (fun p : Powers ι D × R.I m => mixed R x p) (D * H + C) :=
  hb.prod (R.height m)

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
