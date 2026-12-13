module

public import TruthMines.MahlerPeriods.ResidueBoxes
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

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : Finset Radix}
    {x : ι → ℕ → ℚ} {f : κ → Positions} {D m : ℕ}

def mixed (B : Finset Radix) (x : ι → ℕ → ℚ) (f : κ → Positions)
    (p : Box ι D × Box κ m) : ℕ → ℚ :=
  monomial x p.1 * residue B (total f p.2)

variable [Sampling]

def boxRank (B : Finset Radix) (x : ι → ℕ → ℚ) (f : κ → Positions) (D m : ℕ) : ℕ :=
  finrank ℚ (Submodule.span ℚ (Set.range fun p : Box ι D × Box κ m => germ (mixed B x f p)))

theorem boxRank_pos (B : Finset Radix) (x : ι → ℕ → ℚ) (f : κ → Positions) (D m : ℕ) :
    0 < boxRank B x f D m := by
  classical
  let V := Submodule.span ℚ (Set.range fun p : Box ι D × Box κ m => germ (mixed B x f p))
  have : Module.Finite ℚ V := Module.Finite.span_of_finite _ (Set.finite_range _)
  have he : (1 : GermQ) ∈ V := by
    have hh : germ (mixed B x f ((0 : Box ι D), (0 : Box κ m))) ∈ V :=
      Submodule.subset_span (Set.mem_range_self _)
    simpa [mixed] using hh
  exact (finrank_pos_iff_exists_ne_zero (M := V)).mpr
    ⟨⟨1, he⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem boxRank_slow (B : Finset Radix) (x : ι → ℕ → ℚ) (f : κ → Positions) (D N : ℕ) :
    ∃ m, boxRank B x f D (m + N) ≤ 2 * boxRank B x f D m := by
  classical
  refine slow_growth (boxRank B x f D) (C := Fintype.card (Box ι D)) (d := Fintype.card κ)
    (boxRank_pos ..) (fun m => ?_) N
  refine (finrank_range_le_card (R := ℚ)
    (fun p : Box ι D × Box κ m => germ (mixed B x f p))).trans_eq ?_
  rw [Fintype.card_prod, show Fintype.card (Box κ m) = (m + 1) ^ Fintype.card κ by
    unfold Box; rw [Fintype.card_fun, Fintype.card_fin]]

theorem height_mixed {H : ℝ}
    (hb : HeightBound (fun a : Box ι D => monomial x a) (D * H)) :
    HeightBound (fun p : Box ι D × Box κ m => mixed B x f p)
      (D * H + ∑ b ∈ B, b.cost) :=
  by
    have he := (hb.prod (height_residues B)).comp
      (fun p : Box ι D × Box κ m => (p.1, total f p.2))
    simpa only [Function.comp_def, mixed] using he

end TruthMines.MahlerPeriods
