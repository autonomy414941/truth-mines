module

public import TruthMines.Results.PolynomialOrder.Pattern
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Polynomial
open scoped Classical
namespace TruthMines.Results.PolynomialOrder

/-!
## Alternating signs with an interior anchor

A single fixed pair of polynomials, corresponding to the two rows,
prevents all of the witnesses from escaping to the right endpoint.
Then we can prescribe alternating signs on arbitrarily long increasing
lists of witnesses, always keeping the same extra witness on the
positive side.
-/

theorem root_between {p : ℝ[X]} {a b : ℝ}
    (h₁ : 0 < p.eval a) (h₂ : p.eval b < 0) :
    ∃ x ∈ Set.Ioo (min a b) (max a b), p.eval x = 0 := by
  have hc : Continuous (fun x => p.eval x) := p.differentiable.continuous
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact intermediate_value_Ioo' h hc.continuousOn ⟨h₂, h₁⟩
  rw [min_eq_right h, max_eq_left h]
  exact intermediate_value_Ioo h hc.continuousOn ⟨h₂, h₁⟩

namespace Witnesses
variable {s t : ℝ} {F : Test → ℝ[X]} (w : Witnesses s t F)
include w

theorem interior :
    ∃ u < t, ∃ a : ℕ → Atom, Function.Injective a ∧ ∀ n, w.x (a n) ≤ u := by
  let p := F (row true) - F (row false)
  have hp (n : ℕ) : 0 < p.eval (w.x (n, true)) := by
    simpa [p] using w.separates (n, true) (row true) (row false) (by simp [row]) (by simp [row])
  have hn (n : ℕ) : p.eval (w.x (n, false)) < 0 := by
    simpa [p] using w.separates (n, false) (row false) (row true) (by simp [row]) (by simp [row])
  have hne : p ≠ 0 := by intro h; have := hp 0; simp [h] at this
  let r := p.roots.toFinset.filter (· < t)
  have hh (n : ℕ) : ∃ y ∈ r, min (w.x (n, true)) (w.x (n, false)) < y := by
    obtain ⟨y, hy, he⟩ := root_between (hp n) (hn n)
    have hyt := hy.2.trans_le (max_le (w.inside _).2 (w.inside _).2)
    exact ⟨y, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hne).mpr he), hyt⟩, hy.1⟩
  obtain ⟨z, hz, _⟩ := hh 0
  let u := r.max' ⟨z, hz⟩
  have hu : u < t := (mem_filter.mp (r.max'_mem ⟨z, hz⟩)).2
  let a (n : ℕ) : Atom := (n, decide (w.x (n, true) ≤ w.x (n, false)))
  refine ⟨u, hu, a, fun _ _ h => congrArg Prod.fst h, fun n => ?_⟩
  obtain ⟨y, hy, he⟩ := hh n
  apply le_trans _ (show y ≤ u from le_max' _ _ hy)
  by_cases ht : w.x (n, true) ≤ w.x (n, false)
  · simpa [a, ht, min_eq_left ht] using he.le
  · simpa [a, ht, min_eq_right (le_of_not_ge ht)] using he.le

/-- Select n disjoint intervals with endpoints among the witnesses
of positive indices, keeping index zero free. -/
theorem pairs (a : ℕ → Atom) (ha : Function.Injective a) (n : ℕ) :
    ∃ l r : Fin n → ℕ,
      (∀ i, 0 < l i ∧ 0 < r i ∧ w.x (a (l i)) < w.x (a (r i))) ∧
      ∀ i j, i < j → w.x (a (r i)) < w.x (a (l j)) := by
  let y (i : ℕ) := w.x (a (i + 1))
  have hy : Function.Injective y := by
    intro i j h
    exact Nat.succ.inj (ha (w.injective h))
  let p := (range (2 * n)).image y
  have hc : p.card = 2 * n := by unfold p; rw [card_image_of_injective _ hy, card_range]
  let e := p.orderEmbOfFin hc
  have h (i : Fin (2 * n)) : ∃ k : ℕ, 0 < k ∧ w.x (a k) = e i := by
    obtain ⟨k, _, hk⟩ := mem_image.mp (p.orderEmbOfFin_mem hc i)
    exact ⟨k + 1, Nat.succ_pos _, hk⟩
  choose k hk he using h
  let L (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by omega⟩
  let R (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
  refine ⟨fun i => k (L i), fun i => k (R i), fun i => ⟨hk _, hk _, ?_⟩, fun i j hij => ?_⟩
  · rw [he, he]
    exact e.strictMono (show L i < R i from Nat.lt_succ_self _)
  · rw [he, he]
    exact e.strictMono (show R i < L j by change 2 * i.val + 1 < 2 * j.val; omega)

theorem oscillate (a : ℕ → Atom) (ha : Function.Injective a) {u : ℝ}
    (hu : ∀ i, w.x (a i) ≤ u) (n : ℕ) :
    ∃ A B : Test, ∃ roots : Finset ℝ, roots.card = n ∧
      w.gap (a 0) ≤ (F A - F B).eval (w.x (a 0)) ∧
      ∀ y ∈ roots, y ∈ Set.Icc s u ∧ (F A - F B).eval y = 0 := by
  obtain ⟨l, r, hl, hr⟩ := w.pairs a ha n
  let S := insert (a 0) (univ.image (fun i => a (l i)))
  let A := small S
  let B := large S
  let p := F A - F B
  have hpos (i : Atom) (hi : i ∈ S) : w.gap i ≤ p.eval (w.x i) :=
    w.read i A B hi (by simp [B, large, hi])
  have hneg (i : Fin n) : a (r i) ∉ S := by
    have h₀ : a (r i) ≠ a 0 := fun h => (hl i).2.1.ne' (ha h)
    unfold S; rw [mem_insert, mem_image]
    rintro (he | ⟨j, _, hj⟩)
    · exact h₀ he
    replace hj := congrArg w.x hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hr i j hij).ne hj.symm
    · subst j; exact (hl i).2.2.ne hj
    · exact ((hl j).2.2.trans ((hr j i hij).trans (hl i).2.2)).ne hj
  have hroot (i : Fin n) : ∃ y ∈ Set.Ioo (w.x (a (l i))) (w.x (a (r i))), p.eval y = 0 := by
    have hp := (w.positive _).trans_le (hpos (a (l i)) (by simp [S]))
    have hn : p.eval (w.x (a (r i))) < 0 := by
      unfold p; rw [eval_sub, sub_neg]
      exact w.separates _ B A (by simp [B, large, hneg i]) (hneg i)
    simpa only [min_eq_left (hl i).2.2.le, max_eq_right (hl i).2.2.le] using root_between hp hn
  choose z hz he using hroot
  have hz' : StrictMono z := fun i j h => (hz i).2.trans ((hr i j h).trans (hz j).1)
  refine ⟨A, B, univ.image z, by rw [card_image_of_injective _ hz'.injective, card_univ,
    Fintype.card_fin], hpos _ (mem_insert_self _ _), ?_⟩
  intro y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  exact ⟨⟨(w.inside _).1.trans (hz i).1.le, (hz i).2.le.trans (hu _)⟩, he i⟩

end Witnesses

end TruthMines.Results.PolynomialOrder
