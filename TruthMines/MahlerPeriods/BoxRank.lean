module

public import TruthMines.MahlerPeriods.ResidueFamily
import Mathlib.Analysis.SpecificLimits.Normed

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

private theorem slow_growth (r : ℕ → ℕ) {C d : ℕ}
    (hp : 0 < r 0) (hr : ∀ m, r m ≤ C * (m + 1) ^ d) (N : ℕ) :
    ∃ m, r (m + N) ≤ 2 * r m := by
  by_contra! h
  have he (j : ℕ) : 2 ^ j ≤ r (j * N) := by
    induction j with
    | zero => rw [pow_zero, zero_mul]; exact hp
    | succ j ih =>
      rw [Nat.succ_mul j, pow_succ']
      exact (Nat.mul_le_mul_left 2 ih).trans (h _).le
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul
    ((C * (N + 1) ^ d : ℕ) : ℝ)
  rw [mul_zero] at ht
  obtain ⟨j, hj, hj'⟩ := ((ht.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_gt_atTop 0)).exists
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hj
  have hh : C * (N + 1) ^ d * j ^ d < 2 ^ j := by exact_mod_cast hj
  apply hh.not_ge
  apply (he j).trans ((hr _).trans _)
  rw [mul_assoc, ← mul_pow, add_mul, one_mul, mul_comm N]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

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
  refine slow_growth (boxRank R x D) (C := Fintype.card (Box ι D) * a) (d := b)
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
