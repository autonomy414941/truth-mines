module

public import TruthMines.Results.LogBipartisation.Spine

/-!
# A ball bound with an additive exponent

Remove paths from the center to the leftmost and rightmost points of a ball.
The width drops and the remaining balls have radii decreasing with depth.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

namespace Ordered

variable {E : Edges} {x y r w : ℕ}

private def strip (E : Edges) (x r : ℕ) (P : ℕ → Prop) : Edges :=
  E.filter fun e => e.1 ∈ ball E x r ∧ e.2 ∈ ball E x r ∧ ¬(P e.1 ∧ P e.2)

private lemma mem_strip {P : ℕ → Prop} {e : ℕ × ℕ} (h : e ∈ strip E x r P) :
    e ∈ E ∧ e.1 ∈ ball E x r ∧ e.2 ∈ ball E x r ∧ ¬(P e.1 ∧ P e.2) :=
  mem_filter.mp h

private lemma strip_step {P : ℕ → Prop} (hu : x ∈ ball E y r)
    {v : ℕ} (hv : v ∈ ball E y r) (hp : ¬P v) (e : link E x v) :
    link (strip E y r P) x v := by
  apply mem_filter.mpr
  refine ⟨e, ?_⟩
  dsimp
  rcases le_total x v with hh | hh
  · rw [min_eq_left hh, max_eq_right hh]
    exact ⟨hu, hv, fun h => hp h.2⟩
  · rw [min_eq_right hh, max_eq_left hh]
    exact ⟨hv, hu, fun h => hp h.1⟩

private lemma decrease (hw : Width E (w+1)) (x r : ℕ) :
    ∃ f g : ℕ → ℕ, f 0 = x ∧
      Width (strip E x r fun v => OnPath E x f v ∨ OnPath E x g v) w := by
  let B := ball E x r
  have hn : B.Nonempty := ⟨x, center ..⟩
  let a := B.min' hn
  let b := B.max' hn
  have hx : x ∈ B := center ..
  have ax : a ≤ x := min'_le _ _ hx
  have xb : x ≤ b := le_max' _ _ hx
  obtain ⟨f, hf, fcut⟩ := path_crossings (show a ∈ ball E x r from min'_mem B hn)
  obtain ⟨g, _, gcut⟩ := path_crossings (show b ∈ ball E x r from max'_mem B hn)
  let P := fun v => OnPath E x f v ∨ OnPath E x g v
  refine ⟨f, g, hf, fun k => ?_⟩
  let C := crossing (strip E x r P) k
  change C.card ≤ w
  by_cases hn' : C.Nonempty
  · obtain ⟨e, he⟩ := hn'
    obtain ⟨he, h₁, h₂⟩ := mem_filter.mp he
    obtain ⟨_, h₃, h₄, _⟩ := mem_strip he
    have ak : a ≤ k := (min'_le B e.1 h₃).trans h₁
    have kb : k < b := h₂.trans_le (le_max' B e.2 h₄)
    have lost : ∃ d ∈ crossing E k, P d.1 ∧ P d.2 := by
      by_cases h : x ≤ k
      · obtain ⟨d, hd, u, v⟩ := gcut k (by omega)
        exact ⟨d, hd, Or.inr u, Or.inr v⟩
      · obtain ⟨d, hd, u, v⟩ := fcut k (by omega)
        exact ⟨d, hd, Or.inl u, Or.inl v⟩
    obtain ⟨d, hd, hh⟩ := lost
    have sub : C ⊂ crossing E k := by
      constructor
      · intro p hp
        obtain ⟨hp, ht⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_strip hp).1, ht⟩
      · intro h
        exact (mem_strip (mem_filter.mp (h hd)).1).2.2.2 hh
    exact Nat.le_of_lt_succ ((card_lt_card sub).trans_le (hw k))
  · simp [not_nonempty_iff_eq_empty.mp hn']

private lemma cover (f g : ℕ → ℕ) (hf : f 0 = x)
    {n : ℕ} (hn : n ≤ r) (hy : Near (link E) (x = ·) n y) :
    let E' := strip E x r fun v => OnPath E x f v ∨ OnPath E x g v
    ∃ i ≤ n, ∃ z, (z = f i ∨ z = g i) ∧ Near (link E') (z = ·) (n-i) y := by
  let P := fun v => OnPath E x f v ∨ OnPath E x g v
  induction n generalizing y with
  | zero =>
    change x = y at hy
    exact ⟨0, le_rfl, x, Or.inl hf.symm, Near.start hy⟩
  | succ n ih =>
    by_cases h : P y
    · obtain ⟨i, hi, hiy⟩ : ∃ i ≤ n+1, y = f i ∨ y = g i := by
        rcases h with ⟨i, he, hj⟩ | ⟨i, he, hj⟩
        · exact ⟨i, hj _ hy, Or.inl he.symm⟩
        · exact ⟨i, hj _ hy, Or.inr he.symm⟩
      exact ⟨i, hi, y, hiy, Near.start rfl⟩
    have hm := mem_ball.mpr (hy.mono hn)
    rcases hy with hy | ⟨v, hv, e⟩
    · obtain ⟨i, hi, z, he, hz⟩ := ih (by omega) hy
      exact ⟨i, by omega, z, he, hz.mono (by omega)⟩
    · obtain ⟨i, hi, z, he, hz⟩ := ih (by omega) hv
      have hh := strip_step (mem_ball.mpr (hv.mono (m := r) (by omega))) hm h e
      exact ⟨i, by omega, z, he, (hz.step hh).mono (by omega)⟩

private lemma series (r w : ℕ) :
    ∑ i ∈ range (r+1), (2 * 4^(r-i+w)) ≤ 3 * 4^(r+w) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.succ_add, pow_succ]
    omega

theorem ball_bound (hw : Width E w) (x r : ℕ) :
    (ball E x r).card ≤ 4^(r+w) := by
  induction w generalizing E x r with
  | zero =>
    have sub : ball E x r ⊆ {x} := by
      intro y hy
      by_cases h : y = x
      · simp [h]
      obtain ⟨f, _, hf⟩ := path_crossings hy
      obtain ⟨e, he, _⟩ := hf (min x y) (by omega)
      have := (card_pos.mpr (show (crossing E (min x y)).Nonempty from ⟨e, he⟩))
      exact (not_lt.mpr (hw _) this).elim
    exact (card_le_card sub).trans (by rw [card_singleton]; exact Nat.one_le_pow _ _ (by decide))
  | succ w ih =>
    obtain ⟨f, g, hf, hw'⟩ := decrease hw x r
    let E' := strip E x r fun v => OnPath E x f v ∨ OnPath E x g v
    let C := fun i => ball E' (f i) (r-i) ∪ ball E' (g i) (r-i)
    have sub : ball E x r ⊆ (range (r+1)).biUnion C := by
      intro y hy
      obtain ⟨i, hi, z, he, hz⟩ := cover f g hf le_rfl (mem_ball.mp hy)
      refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_union.mpr ?_⟩
      rcases he with rfl | rfl
      · exact Or.inl (mem_ball.mpr hz)
      · exact Or.inr (mem_ball.mpr hz)
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    refine le_trans (b := ∑ i ∈ range (r+1), 2 * 4^(r-i+w)) ?_ ?_
    · apply sum_le_sum
      intro i _
      rw [two_mul]
      exact (card_union_le ..).trans (Nat.add_le_add (ih hw' _ _) (ih hw' _ _))
    · have h := series r w
      rw [← Nat.add_assoc]
      omega

end Ordered
end TruthMines.Results.LogBipartisation
