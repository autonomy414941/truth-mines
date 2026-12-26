module

public import TruthMines.Results.SignedBall.Dual
public import TruthMines.Results.SignedBall.Projections

/-!
# Fractional coverage for a difference of two signed complexes

Write a partial labeling as (domain, positive labels) and an interval as
(bottom domain, top row). Both use the same pair type. The incidence
matrix contains every interval topped by a total labeling, even those
outside the larger class.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open Finset

abbrev Pair (X : Type) := Finset X × Finset X

variable {X : Type} [DecidableEq X] [Fintype X]

noncomputable def hit (C : Finset (Finset X)) (q : Pair X) : ℝ :=
  if q.2 ∈ traces C q.1 then 1 else 0

noncomputable def incidence (p q : Pair X) : ℝ :=
  if p.1 ⊆ q.1 ∧ q.1 ∩ p.2 = q.2 then 1 else 0

structure Cover (A D : Finset (Finset X)) (c : Pair X → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ c p
  exact_mass : ∀ s y : Finset X,
    (∑ p with p.1 ⊆ s ∧ s ∩ p.2 = y, c p) = hit A (s,y) - hit D (s,y)

theorem score_interval (p : Pair X) (w : Pair X → ℝ) :
    score (incidence p) w = ∑ t with p.1 ⊆ t, w (t, t ∩ p.2) := by
  rw [score, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : p.1 ⊆ t <;> simp [incidence, ht, ite_mul]

theorem dual_witness {A D : Finset (Finset X)} (h : ∀ c, ¬Cover A D c) :
    ∃ w : Pair X → ℝ, (∀ s x, 0 ≤ ∑ t with s ⊆ t, w (t, t ∩ x)) ∧
      score (hit A) w - score (hit D) w < 0 := by
  by_contra! hn
  have pos (w : Pair X → ℝ) (hw : ∀ i ∈ univ, 0 ≤ score (incidence i) w) :
      0 ≤ score (fun j => hit A j - hit D j) w := by
    have hh := hn w fun s x => by simpa only [score_interval] using hw (s,x) (mem_univ _)
    simpa only [score, sub_mul, sum_sub_distrib] using hh
  have strict (p : Pair X) : 0 < score (incidence p) (fun _ => 1) := by
    rw [score_interval, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨p.1, mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩⟩)
  obtain ⟨c, hc, he⟩ := multipliers univ incidence _ _ strict pos
  apply h c
  refine ⟨hc, fun s y => ?_⟩
  simpa only [incidence, mul_ite, mul_one, mul_zero, sum_filter] using he (s,y)

end TruthMines.Results.SignedBall
