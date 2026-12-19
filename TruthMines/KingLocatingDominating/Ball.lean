import TruthMines.KingLocatingDominating.Defs

/-!
# Balls of the king grid

The graph distance of the king grid is the Chebyshev distance, so the radius-`r` ball
`B_r(v)` is the square `[v.1 - r, v.1 + r] × [v.2 - r, v.2 + r]`.
-/

set_option autoImplicit false

namespace TruthMines.KingLocatingDominating

theorem kingGrid_adj_iff {p q : ℤ × ℤ} :
    kingGrid.Adj p q ↔ p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1 := by
  unfold kingGrid
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, by rw [abs_sub_comm]; exact h.1, by rw [abs_sub_comm]; exact h.2⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

/-- A walk of length `n` moves each coordinate by at most `n`. -/
theorem abs_sub_le_length {u v : ℤ × ℤ} (w : kingGrid.Walk u v) :
    |u.1 - v.1| ≤ w.length ∧ |u.2 - v.2| ≤ w.length := by
  induction w with
  | nil => simp
  | cons h p ih =>
    rw [kingGrid_adj_iff] at h
    obtain ⟨_, h1, h2⟩ := h
    simp only [abs_le, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one] at h1 h2 ih ⊢
    omega

/-- One king move from `x` towards `y` in a single coordinate. -/
def stepTo (x y : ℤ) : ℤ :=
  if x < y then x + 1 else if y < x then x - 1 else x

theorem stepTo_spec (x y : ℤ) (r : ℕ) (h : |x - y| ≤ (r + 1 : ℕ)) :
    |x - stepTo x y| ≤ 1 ∧ |stepTo x y - y| ≤ r ∧ (stepTo x y = x ↔ x = y) := by
  rw [abs_le] at h
  unfold stepTo
  push_cast at h
  split_ifs with h1 h2 <;> refine ⟨?_, ?_, ?_⟩ <;> (try rw [abs_le]) <;> constructor <;>
    intros <;> omega

theorem mem_ball_iff (r : ℕ) (u v : ℤ × ℤ) :
    u ∈ ball r v ↔ |u.1 - v.1| ≤ r ∧ |u.2 - v.2| ≤ r := by
  unfold ball
  rw [Set.mem_ofPred_eq]
  constructor
  · intro h
    have hne : kingGrid.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) h
    obtain ⟨w, hw⟩ := (SimpleGraph.reachable_of_edist_ne_top hne).exists_walk_length_eq_edist
    rw [← hw] at h
    have hl : w.length ≤ r := by exact_mod_cast h
    obtain ⟨h1, h2⟩ := abs_sub_le_length w
    constructor <;> [exact le_trans h1 (by exact_mod_cast hl);
      exact le_trans h2 (by exact_mod_cast hl)]
  · induction r generalizing u with
    | zero =>
      rintro ⟨h1, h2⟩
      have : u = v := by
        rw [abs_le] at h1 h2
        push_cast at h1 h2
        exact Prod.ext (by omega) (by omega)
      subst this
      simp
    | succ r ih =>
      rintro ⟨h1, h2⟩
      obtain ⟨a1, b1, c1⟩ := stepTo_spec u.1 v.1 r h1
      obtain ⟨a2, b2, c2⟩ := stepTo_spec u.2 v.2 r h2
      set w : ℤ × ℤ := (stepTo u.1 v.1, stepTo u.2 v.2) with hw
      have hwv := ih w ⟨b1, b2⟩
      have huw : kingGrid.edist u w ≤ 1 := by
        rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
        by_cases huv : u = v
        · right
          subst huv
          simp only [hw]
          exact Prod.ext (c1.mpr rfl).symm (c2.mpr rfl).symm
        · left
          rw [kingGrid_adj_iff]
          refine ⟨?_, a1, a2⟩
          intro heq
          apply huv
          have e1 : stepTo u.1 v.1 = u.1 := by rw [hw] at heq; exact (congrArg Prod.fst heq).symm
          have e2 : stepTo u.2 v.2 = u.2 := by rw [hw] at heq; exact (congrArg Prod.snd heq).symm
          exact Prod.ext (c1.mp e1) (c2.mp e2)
      calc kingGrid.edist u v ≤ kingGrid.edist u w + kingGrid.edist w v :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + r := add_le_add huw hwv
        _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; ring

end TruthMines.KingLocatingDominating
