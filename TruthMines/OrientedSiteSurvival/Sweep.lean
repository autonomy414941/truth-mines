module

public import TruthMines.OrientedSiteSurvival.Extension

/-!
# Telescoping across a finite row with dry outside parents
-/

@[expose] public section

namespace TruthMines.OrientedSiteSurvival

noncomputable section

namespace Table

variable {d : Table} {p : ℝ} {a : Bool} {x : Col}

/-- The four most recent bits on the left are retained in the test. -/
def History (d : Table) (a : Bool) (x : Col) : Prop :=
  ∃ (u : Row) (z : Col), u.length = 4 ∧ Cone z ∧ a = u.getLastD false ∧ x = d.forward u z

lemma initial (hb : d.Boundary) : d.History false (e 0) := by
  refine ⟨[false,false,false,false], e 0, rfl, .origin, rfl, ?_⟩
  simp [forward, hb.dry]

lemma update (hc : d.ConeTest) (ha : d.History a x) (b : Bool) :
    d.History b (d.T b x) := by
  obtain ⟨u, z, hu, hz, rfl, rfl⟩ := ha
  cases u with
  | nil => simp at hu
  | cons i u =>
    refine ⟨u ++ [b], d.T i z, ?_, preserves hc _ hz, ?_, ?_⟩
    · simpa using hu
    · simp
    · simp only [forward_append, forward]

structure Tests (d : Table) (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  prob : p ≤ 1
  bound : d.Boundary
  cone : d.ConeTest
  windows : d.LocalTest p

lemma advance (h : d.Tests p) (ha : d.History a x) (b c : Bool)
    (w : Row) (hw : 3 ≤ w.length) :
    d.mixed p a b x (c :: w) ≤ d.mixed p b c (d.T b x) w := by
  obtain ⟨u, z, hu, hz, rfl, rfl⟩ := ha
  rw [← sub_nonneg, ← gap_mixed]
  let v := w.take 3
  have hv : v.length = 3 := by simp [v, hw]
  have hw' : w = v ++ w.drop 3 := (List.take_append_drop _ _).symm
  conv_rhs => rw [hw', suffix_append]
  exact all_cone h.bound h.windows b c hu hv hz
    (suffix_cone h.cone h.nonneg h.prob _ _ (fun _ => .origin))

def padding : Row := [false, false, false, false, false]

lemma finish (hb : d.Boundary) (x : Col) :
    d.mixed p false false x [false,false,false] = d.g 0 * mass x := by
  simp [mixed, suffix, apply_Q, terminal, hb.dry]
  exact last hb edge (.inr rfl) _

/-- Sweep the cut until the pair defining its position is completely
outside the input row. -/
lemma sweep (h : d.Tests p) (ha : d.History a x) (b : Bool) (w : Row) :
    d.mixed p a b x (w ++ padding) ≤ d.g 0 * mass (d.forward w (d.T b x)) := by
  induction w generalizing a b x with
  | nil =>
    apply le_trans (advance h ha b false [false,false,false,false] (by decide))
    apply le_trans (advance h (update h.cone ha b) false false [false,false,false] (by decide))
    rw [finish h.bound, mass_dry h.bound, forward]
  | cons c w ih =>
    rw [List.cons_append, forward]
    exact (advance h ha b c _ (by simp [padding])).trans (ih (update h.cone ha b) c)

lemma remove_padding (hb : d.Boundary) (a : Bool) (w : Row) :
    d.suffix p a (w ++ padding) terminal =
    d.suffix p a (w ++ [false,false]) terminal := by
  induction w generalizing a with
  | nil =>
    ext1 s
    simp [padding, suffix, terminal, apply_Q, hb.dry]
  | cons b w ih => simp only [List.cons_append, suffix, ih]

lemma drift (h : d.Tests p) (w : Row) :
    generation p w (fun v => generation p v d.potential) ≤ d.potential w := by
  have he := sweep h (initial h.bound) false w
  rw [mixed, remove_padding h.bound, Bool.or_self, coin_dry, h.bound.dry, reverse_read h.bound]
    at he
  rw [first h.bound (some (false, false, false)) (.inr rfl), two_steps] at he
  exact le_of_mul_le_mul_left he h.bound.pos

end Table

end

end TruthMines.OrientedSiteSurvival
