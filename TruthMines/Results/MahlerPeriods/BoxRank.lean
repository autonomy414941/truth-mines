module

public import TruthMines.Results.MahlerPeriods.ResidueFamily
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

namespace TruthMines.MahlerPeriods

open Module Filter

variable [Sampling] {ι : Type} [Fintype ι] {C : ℝ} {x : ι → ℕ → ℚ} {D m : ℕ}

def mixed (R : ResidueFamily C) (x : ι → ℕ → ℚ)
    (p : Box ι D × R.I m) : ℕ → ℚ :=
  monomial x p.1 * R.v m p.2

def boxRank (R : ResidueFamily C) (x : ι → ℕ → ℚ) (D m : ℕ) : ℕ :=
  finrank ℚ (Submodule.span ℚ (Set.range fun p : Box ι D × R.I m => germ (mixed R x p)))

theorem boxRank_pos (R : ResidueFamily C) (x : ι → ℕ → ℚ) (D m : ℕ) :
    0 < boxRank R x D m := by
  classical
  let V := Submodule.span ℚ (Set.range fun p : Box ι D × R.I m => germ (mixed R x p))
  have : Module.Finite ℚ V := Module.Finite.span_of_finite _ (Set.finite_range _)
  have he : (1 : GermQ) ∈ V := by
    obtain ⟨i,hi⟩ := R.one m
    have hh : germ (mixed R x ((0 : Box ι D), i)) ∈ V :=
      Submodule.subset_span (Set.mem_range_self _)
    simpa [mixed,hi] using hh
  exact (finrank_pos_iff_exists_ne_zero (M := V)).mpr
    ⟨⟨1, he⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem boxRank_slow (R : ResidueFamily C) (x : ι → ℕ → ℚ) (D N : ℕ) :
    ∃ m, boxRank R x D (m + N) ≤ 2 * boxRank R x D m := by
  classical
  obtain ⟨a,b,h⟩ := R.poly
  refine TruthMines.Core.Analysis.slow_growth (boxRank R x D) (C := Fintype.card (Box ι D) * a) (d := b)
    (boxRank_pos ..) (fun m => ?_) N
  refine (finrank_range_le_card (R := ℚ)
    (fun p : Box ι D × R.I m => germ (mixed R x p))).trans ?_
  rw [Fintype.card_prod, mul_assoc]
  exact Nat.mul_le_mul_left _ (h m)

theorem height_mixed {H : ℝ} {R : ResidueFamily C}
    (hb : HeightBound (fun a : Box ι D => monomial x a) (D * H)) :
    HeightBound (fun p : Box ι D × R.I m => mixed R x p) (D * H + C) :=
  hb.prod (R.height m)

end TruthMines.MahlerPeriods
