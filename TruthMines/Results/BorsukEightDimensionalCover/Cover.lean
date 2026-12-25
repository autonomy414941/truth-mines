module

public import TruthMines.Results.BorsukEightDimensionalCover.Lower
public import TruthMines.Results.BorsukEightDimensionalCover.Layers
public import TruthMines.Results.BorsukEightDimensionalCover.Upper
public import Mathlib.Tactic.Ring

/-!
# Assembling the two angular covers

Splitting off the final coordinate turns the two ball conditions into scalar
inequalities for the height and the horizontal radius.
-/

public section

namespace TruthMines.Results.BorsukEightDimensionalCover

open scoped InnerProductSpace

private abbrev Ambient := EuclideanSpace ℝ (Fin 8)
private abbrev Horizontal := EuclideanSpace ℝ (Fin 7)

private def horiz (x : Ambient) : Horizontal := WithLp.toLp 2 fun i => x i.castSucc
private def height (x : Ambient) : ℝ := x (Fin.last 7)

private lemma inner_split (x y : Ambient) :
    inner ℝ x y = inner ℝ (horiz x) (horiz y) + height x * height y := by
  simp only [PiLp.inner_apply, Real.inner_apply, horiz, height]
  rw [Fin.sum_univ_castSucc]

private lemma norm_split (x : Ambient) :
    ‖x‖ ^ 2 = ‖horiz x‖ ^ 2 + height x ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using inner_split x x

private noncomputable def pole : Ambient :=
  (2 / 3 : ℝ) • EuclideanSpace.single (Fin.last 7) (1 : ℝ)

private lemma tip_dist (x : Ambient) :
    ‖x - pole‖ ^ 2 = ‖horiz x‖ ^ 2 + (height x - 2 / 3) ^ 2 := by
  rw [norm_sub_sq_real, norm_split]
  have he : ‖EuclideanSpace.single (Fin.last 7) (1 : ℝ)‖ = 1 := by simp
  simp only [pole, real_inner_smul_right, EuclideanSpace.inner_single_right, norm_smul, he,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), mul_one,
    RCLike.conj_to_real, one_mul, height]
  ring

private lemma dist_split (x y : Ambient) :
    dist x y ^ 2 = ‖horiz x‖ ^ 2 + height x ^ 2 + ‖horiz y‖ ^ 2 + height y ^ 2 -
      2 * height x * height y - 2 * inner ℝ (horiz x) (horiz y) := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_split, norm_split, inner_split]
  ring

private lemma ball_bounds {x : Ambient} (hx : ‖x‖ ≤ 2 / 3) (hx' : ‖x - pole‖ ≤ 1) :
    ‖horiz x‖ ^ 2 + height x ^ 2 ≤ (2 / 3 : ℝ) ^ 2 ∧
    ‖horiz x‖ ^ 2 + (height x - 2 / 3) ^ 2 ≤ 1 := by
  rw [← norm_split, ← tip_dist]
  constructor
  · exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  · simpa using pow_le_pow_left₀ (norm_nonneg _) hx' 2

/-- The two horizontal angular covers color the whole lens with 86 colors. -/
theorem lens_coloring :
    ∃ color : EuclideanSpace ℝ (Fin 8) → Fin 86, ∀ x y,
      ‖x‖ ≤ 2 / 3 → ‖x - (2 / 3 : ℝ) • EuclideanSpace.single (Fin.last 7) 1‖ ≤ 1 →
      ‖y‖ ≤ 2 / 3 → ‖y - (2 / 3 : ℝ) • EuclideanSpace.single (Fin.last 7) 1‖ ≤ 1 →
      color x = color y → dist x y ^ 2 ≤ 599677 / 600000 := by
  classical
  obtain ⟨lower, hlow⟩ := lowerSectorColoring
  obtain ⟨upper, hupp⟩ := upperSectorColoring
  let sector (x : Ambient) : Fin 78 ⊕ Fin 8 :=
    if height x ≤ 81 / 200 then Sum.inl (lower (horiz x)) else Sum.inr (upper (horiz x))
  refine ⟨fun x => finSumFinEquiv (sector x), fun x y hx hx' hy hy' hxy => ?_⟩
  obtain ⟨rx, sx⟩ := ball_bounds hx hx'
  obtain ⟨ry, sy⟩ := ball_bounds hy hy'
  have hs := finSumFinEquiv.injective hxy
  rw [dist_split]
  by_cases hz : height x ≤ 81 / 200 <;> by_cases hw : height y ≤ 81 / 200 <;>
    simp only [sector, hz, hw, ite_true, ite_false, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at hs
  · exact lower_layer_bound (norm_nonneg _) (norm_nonneg _) rx ry sx sy hz hw (hlow _ _ hs)
  · exact upper_layer_bound (norm_nonneg _) (norm_nonneg _) rx ry (le_of_not_ge hz)
      (le_of_not_ge hw) (hupp _ _ hs)

end TruthMines.Results.BorsukEightDimensionalCover
