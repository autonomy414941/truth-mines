module

public import TruthMines.OrientedSiteSurvival.Suffix

/-!
# The local inequality at a moving cut
-/

@[expose] public section

namespace TruthMines.OrientedSiteSurvival

noncomputable section

namespace Table

variable (d : Table) (p : ℝ) (a b c : Bool)

/-- Move the cut past b, whose neighbors are a and c. The first generation
has adjacent bits s and t. Its child at the cut is z. -/
def gap (x : Col) (y : Ends) : ℝ :=
  coin p (a || b) fun s => coin p (b || c) fun t => coin p (s || t) fun z =>
    d.D (some (b,c,t)) (d.T b x) (y t) - d.D (some (a,b,s)) x (d.T z (y t))

/-- The left of the cut is deterministic. Its right is propagated through
the two layers of independent site variables. -/
def mixed (x : Col) (w : Row) : ℝ :=
  coin p (a || b) fun s => d.D (some (a,b,s)) x (d.suffix p b w terminal s)

lemma gap_mixed (x : Col) (w : Row) :
    d.gap p a b c x (d.suffix p c w terminal) =
      d.mixed p b c (d.T b x) w - d.mixed p a b x (c :: w) := by
  simp only [gap, mixed, coin_sub, coin_const, suffix, apply_Q, map_coin]

lemma gap_left_add (x x' : Col) (y : Ends) :
    d.gap p a b c (x + x') y = d.gap p a b c x y + d.gap p a b c x' y := by
  simp only [gap, map_add, LinearMap.add_apply, add_sub_add_comm, coin_add]

lemma gap_right_add (x : Col) (y y' : Ends) :
    d.gap p a b c x (y + y') = d.gap p a b c x y + d.gap p a b c x y' := by
  simp only [gap, Pi.add_apply, map_add, add_sub_add_comm, coin_add]

lemma gap_left_scale (r : ℝ) (x : Col) (y : Ends) :
    d.gap p a b c (r • x) y = r • d.gap p a b c x y := by
  simp only [gap, map_smul, LinearMap.smul_apply, ← smul_sub, coin_scale]

lemma gap_right_scale (r : ℝ) (x : Col) (y : Ends) :
    d.gap p a b c x (r • y) = r • d.gap p a b c x y := by
  simp only [gap, Pi.smul_apply, map_smul, ← smul_sub, coin_scale]

lemma forward_add (u : Row) (x x' : Col) :
    d.forward u (x + x') = d.forward u x + d.forward u x' := by
  induction u generalizing x x' <;> simp [forward, *]

lemma forward_scale (u : Row) (r : ℝ) (x : Col) :
    d.forward u (r • x) = r • d.forward u x := by
  induction u generalizing x <;> simp [forward, *]

lemma forward_zero (u : Row) : d.forward u 0 = 0 := by
  induction u <;> simp [forward, *]

/-- Comparison with four original bits read on the left and three
transitions remaining to the right of c. -/
def test (u v : Row) (x : Col) (y : Ends) : ℝ :=
  d.gap p (u.getLastD false) b c (d.forward u x) (d.suffix p c v y)

def LocalTest : Prop :=
  ∀ (b c h : Bool) (u v : Row), u.length = 4 → v.length = 3 →
    ∀ i j : ℕ, i ≤ 16 → j ≤ 15 →
      0 ≤ d.test p b c u v (ray i) (isolated h (ray j))

lemma test_left_add (u v : Row) (x x' : Col) (y : Ends) :
    d.test p b c u v (x + x') y =
    d.test p b c u v x y + d.test p b c u v x' y := by
  simp only [test, forward_add, gap_left_add]

lemma test_right_add (u v : Row) (x : Col) (y y' : Ends) :
    d.test p b c u v x (y + y') =
    d.test p b c u v x y + d.test p b c u v x y' := by
  simp only [test, suffix_add, gap_right_add]

lemma test_left_scale (u v : Row) (r : ℝ) (x : Col) (y : Ends) :
    d.test p b c u v (r • x) y = r * d.test p b c u v x y := by
  simp only [test, forward_scale, gap_left_scale, smul_eq_mul]

lemma test_right_scale (u v : Row) (r : ℝ) (x : Col) (y : Ends) :
    d.test p b c u v x (r • y) = r * d.test p b c u v x y := by
  simp only [test, suffix_scale, gap_right_scale, smul_eq_mul]

end Table

end

end TruthMines.OrientedSiteSurvival
