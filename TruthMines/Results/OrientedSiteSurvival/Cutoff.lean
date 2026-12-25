module

public import TruthMines.Results.OrientedSiteSurvival.Local

/-!
# Why bounded endpoint indices suffice
-/

@[expose] public section

namespace TruthMines.Results.OrientedSiteSurvival

noncomputable section

/-- Linear span of the basis columns with index at least n. -/
inductive High (n : ℕ) : Col → Prop
  | zero : High n 0
  | atom (j : ℕ) : n ≤ j → High n (e j)
  | add {x y : Col} : High n x → High n y → High n (x + y)
  | scale {x : Col} (r : ℝ) : High n x → High n (r • x)

lemma High.any (x : Col) : High 0 x := by
  induction x using col_induction with
  | hz => exact .zero
  | he j => exact .atom _ (Nat.zero_le _)
  | ha _ _ hx hy => exact .add hx hy
  | hs c _ hx => exact .scale c hx

lemma High.mix {n : ℕ} (p : ℝ) (b : Bool) {f : Bool → Col} (h : ∀ t, High n (f t)) :
    High n (coin p b f) := by
  cases b with
  | false => exact h _
  | true => exact .add (.scale _ (h _)) (.scale _ (h _))

namespace Table

variable {d : Table} {n : ℕ} {x y : Col} {p : ℝ}

lemma high_step (d : Table) (b : Bool) (hn : 7 ≤ n) (hx : High (n+1) x) :
    High n (d.T b x) := by
  induction hx with
  | zero => rw [map_zero]; exact .zero
  | atom j hj =>
    rw [d.T_tail _ (by omega : 7 ≤ j)]
    exact .add (.add (.scale _ (.atom _ (by omega))) (.scale _ (.atom _ (by omega))))
      (.scale _ (.atom _ (by omega)))
  | add _ _ h h' => rw [map_add]; exact .add h h'
  | scale r _ h => rw [map_smul]; exact .scale _ h

lemma high_forward (d : Table) (u : Row) (hx : High (12 + u.length) x) :
    High 12 (d.forward u x) := by
  induction u generalizing x with
  | nil => exact hx
  | cons b u ih =>
    rw [List.length_cons, ← Nat.add_assoc] at hx
    exact ih (d.high_step b (by omega) hx)

lemma high_suffix (d : Table) (p : ℝ) (c : Bool) (v : Row) {y : Ends} (hn : 7 ≤ n)
    (hy : ∀ s, High (n + v.length) (y s)) (s : Bool) : High n (d.suffix p c v y s) := by
  induction v generalizing n c s with
  | nil => exact hy s
  | cons b v ih =>
    rw [suffix]
    apply High.mix
    intro t
    rw [apply_Q]
    apply High.mix
    intro z
    apply d.high_step z hn
    apply ih _ (by omega)
    intro a
    have := hy a
    rwa [List.length_cons, Nat.add_comm v.length, ← Nat.add_assoc] at this

lemma commute_high (h : d.Boundary) (u v : Bool × Bool × Bool) (b z : Bool)
    {r t : ℕ} (hrt : 12 ≤ r ∨ 12 ≤ t) (hx : High r x) (hy : High t y) :
    d.D (some u) (d.T b x) y = d.D (some v) x (d.T z y) := by
  induction hx with
  | zero => simp
  | atom i hi =>
    induction hy with
    | zero => simp
    | atom j hj => exact commute (i := i) (j := j) h (some u) (some v) rfl b z (by omega)
    | add _ _ h h' => simp [h, h']
    | scale _ _ h => simp [h]
  | add _ _ h h' => simp [h, h']
  | scale _ _ h => simp [h]

lemma gap_high (h : d.Boundary) (a b c : Bool) {y : Ends}
    (hxy : High 12 x ∨ ∀ t, High 12 (y t)) : d.gap p a b c x y = 0 := by
  have he (s t z : Bool) :
      d.D (some (b,c,t)) (d.T b x) (y t) - d.D (some (a,b,s)) x (d.T z (y t)) = 0 := by
    apply sub_eq_zero.mpr
    rcases hxy with hx | hy
    · exact commute_high h (b,c,t) (a,b,s) b z (.inl le_rfl) hx (High.any (y t))
    · exact commute_high h (b,c,t) (a,b,s) b z (.inr le_rfl) (High.any x) (hy t)
  simp only [gap, he, coin_const]

lemma test_high_left (h : d.Boundary) (b c : Bool) (u v : Row) (y : Ends)
    (hx : High (12 + u.length) x) : d.test p b c u v x y = 0 :=
  gap_high h _ _ _ (.inl (d.high_forward _ hx))

lemma test_high_right (h : d.Boundary) (b c : Bool) (u v : Row) (x : Col) {y : Ends}
    (hy : ∀ s, High (12 + v.length) (y s)) : d.test p b c u v x y = 0 :=
  gap_high h _ _ _ (.inr (d.high_suffix p c _ (by decide : 7 ≤ 12) hy))

end Table

end

end TruthMines.Results.OrientedSiteSurvival
