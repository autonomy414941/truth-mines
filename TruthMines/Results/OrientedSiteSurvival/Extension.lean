module

public import TruthMines.Results.OrientedSiteSurvival.Cutoff

/-!
# From finitely many ray comparisons to all columns of the cone
-/

@[expose] public section

namespace TruthMines.Results.OrientedSiteSurvival

noncomputable section

lemma cut_ray (i m : ℕ) (hm : 1 ≤ m) :
    ∃ j ≤ m, ∃ z, High m z ∧ ray i = ray j + z := by
  induction i with
  | zero => exact ⟨0, Nat.zero_le _, 0, .zero, (add_zero _).symm⟩
  | succ i ih =>
    by_cases h : i + 1 ≤ m
    · exact ⟨i + 1, h, 0, .zero, (add_zero _).symm⟩
    obtain ⟨j, hj, z, hz, he⟩ := ih
    refine ⟨j, hj, z + weight (i+1) • e (i+1), .add hz (.scale _ (.atom _ (by omega))), ?_⟩
    have hi : ray i = interval i := by cases i <;> first | rfl | omega
    rw [ray, interval, ← hi, he, add_assoc]

lemma isolated_add (h : Bool) (x y : Col) :
    isolated h (x + y) = isolated h x + isolated h y := by
  ext1 s
  by_cases hs : s = h <;> simp [isolated, hs]

lemma isolated_scale (h : Bool) (r : ℝ) (x : Col) :
    isolated h (r • x) = r • isolated h x := by
  ext1 s
  by_cases hs : s = h <;> simp [isolated, hs]

namespace Table

variable {d : Table} {p : ℝ} {u v : Row} (hb : d.Boundary) (hl : d.LocalTest p)
    (b c : Bool) (hu : u.length = 4) (hv : v.length = 3)

include hb hl hu hv

lemma all_rays (h : Bool) (i j : ℕ) :
    0 ≤ d.test p b c u v (ray i) (isolated h (ray j)) := by
  obtain ⟨k, hk, x, hx, ex⟩ := cut_ray i (12 + u.length) (by omega)
  obtain ⟨l, hj, y, hy, ey⟩ := cut_ray j (12 + v.length) (by omega)
  have hy' (s : Bool) : High (12 + v.length) (isolated h y s) := by
    unfold isolated
    split
    · exact hy
    · exact .zero
  rw [ex, test_left_add, test_high_left hb _ _ _ _ _ hx, add_zero,
      ey, isolated_add, test_right_add, test_high_right hb _ _ _ _ _ hy', add_zero]
  exact hl _ _ _ _ _ hu hv _ _ (by omega) (by omega)

lemma one_end (h : Bool) (i : ℕ) {y : Col} (hy : Cone y) :
    0 ≤ d.test p b c u v (ray i) (isolated h y) := by
  induction hy with
  | zero =>
    have he : isolated h 0 = 0 := by ext1 s; simp [isolated]
    simp [he, test, suffix_zero, gap]
  | ray j => exact all_rays hb hl b c hu hv _ _ _
  | add _ _ h h' => rw [isolated_add, test_right_add]; exact add_nonneg h h'
  | scale k hk _ ih =>
    rw [isolated_scale, test_right_scale]
    exact mul_nonneg hk ih

lemma all_cone {x : Col} (hx : Cone x) {y : Ends} (hy : ∀ t, Cone (y t)) :
    0 ≤ d.test p b c u v x y := by
  induction hx with
  | zero => simp [test, forward_zero, gap]
  | ray i =>
    have he : y = isolated false (y false) + isolated true (y true) := by
      ext1 s
      cases s <;> simp [isolated]
    rw [he, test_right_add]
    exact add_nonneg (one_end hb hl _ _ hu hv _ _ (hy false))
      (one_end hb hl _ _ hu hv _ _ (hy true))
  | add _ _ h h' => rw [test_left_add]; exact add_nonneg h h'
  | scale k hk _ ih => rw [test_left_scale]; exact mul_nonneg hk ih

end Table

end

end TruthMines.Results.OrientedSiteSurvival
