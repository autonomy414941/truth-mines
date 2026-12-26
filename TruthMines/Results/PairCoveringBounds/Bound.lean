module

public import TruthMines.Results.PairCoveringBounds.Gram
public import TruthMines.Results.PairCoveringBounds.Incidence
public import TruthMines.Results.PairCoveringBounds.Partition

/-!
# A partition bound for pair coverings

Write `r` for the minimum replication forced by counting, `n = r - lam`,
`d = r*(k-1) - lam*(v-1)`, and `D = d+k-1`. When `d < n`,
`d*D < n*(n+1)` and `D < p*(n+1)`, use all points of replication `r`
and a large class in a minimum-cost partition of the points of replication
`r+1`. The rank bound gives

    (p + (p-1)*r) * v ≤ (p + (p-1)*k) * b.

In particular, for two classes, `(r+2)*v ≤ (k+2)*b`.
-/

@[expose] public section

namespace TruthMines.Results.PairCoveringBounds

open Finset

/-- Choose integer weights with ratio `a/c` at least `1/p`, strictly
above `d/n`, and small enough that the weighted heavy rows are strict. -/
private lemma weights {p n d D : ℕ} (hp : 2 ≤ p) (hd : d < n)
    (hprod : d * D < n * (n + 1)) (hD : D < p * (n + 1)) :
    ∃ a c : ℕ, a ≤ c ∧ c ≤ p * a ∧ d * c < n * a ∧ D * a < (n + 1) * c := by
  let m := max D (n + 1)
  have hm : n + 1 ≤ m := le_max_right _ _
  have hdm : d * m < n * (n + 1) := by
    rcases max_choice D (n + 1) with h | h
    · simpa only [m, h] using hprod
    · simp only [m, h]
      exact Nat.mul_lt_mul_of_pos_right hd (by omega)
  have hmp : m < p * (n + 1) := by
    exact max_lt hD (by nlinarith)
  let a := p * n * (n + 1) - 1
  let c := p * n * m
  have ha : a + 1 = p * n * (n + 1) := Nat.sub_add_cancel (by
    have hn : 0 < n := by omega
    have hpp : 0 < p := by omega
    exact Nat.one_le_of_lt (by positivity))
  refine ⟨a, c, ?_, ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_left (p * n) hm
    unfold c
    omega
  · have hn : 1 ≤ n := by omega
    have : n * m < p * n * (n + 1) := by
      rw [mul_comm p n, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hmp hn
    rw [show c = p * (n * m) by unfold c; ring]
    exact Nat.mul_le_mul_left p (by omega)
  · have hsmall : d * m * p + p ≤ n * (n + 1) * p := by
      simpa [add_mul] using Nat.mul_le_mul_right p hdm
    have hlt : d * m * p < a := by
      rw [show n * (n + 1) * p = p * n * (n + 1) by ring] at hsmall
      omega
    rw [show d * c = n * (d * m * p) by unfold c; ring]
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
  · calc
      D * a ≤ m * a := Nat.mul_le_mul_right _ (le_max_left _ _)
      _ < m * (p * n * (n + 1)) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = (n + 1) * c := by unfold c; ring

variable {v k b lam p r d : ℕ} {B : Fin b → Finset (Fin v)}

private lemma count_layers (h : IsPairCover B k lam) (hp : 2 ≤ p)
    (hr : (r - 1) * (k - 1) < lam * (v - 1)) :
    (p + (p - 1) * r) * v ≤
      p * (univ.filter (fun x => rep B x = r)).card +
      (univ.filter (fun x => rep B x = r + 1)).card + (p - 1) * (b * k) := by
  have point (x : Fin v) : p + (p - 1) * r ≤
      p * (if rep B x = r then 1 else 0) +
      (if rep B x = r + 1 then 1 else 0) + (p - 1) * rep B x := by
    have := rep_lower h hr x
    by_cases h0 : rep B x = r
    · simp [h0]
    by_cases h1 : rep B x = r + 1
    · simp only [h1, ite_true, Nat.mul_add, mul_one]
      omega
    · have h2 := Nat.mul_le_mul_left (p - 1) (show r + 2 ≤ rep B x by omega)
      rw [Nat.mul_add] at h2
      simp only [ite_eq_right h0, ite_eq_right h1, mul_zero, zero_add]
      omega
  have ht := sum_le_sum (s := univ) (fun x _ => point x)
  rw [card_filter, card_filter, ← rep_sum h]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_comm v] at ht
  simpa only [sum_add_distrib, ← mul_sum] using ht

/-- A lower bound for pair coverings of arbitrary positive multiplicity.
The hypotheses on `r` and `d` express the ceiling defining minimum replication
and its remainder, without division. -/
theorem partition_bound (h : IsPairCover B k lam) (hp : 2 ≤ p)
    (hr : (r - 1) * (k - 1) < lam * (v - 1))
    (hdef : r * (k - 1) = lam * (v - 1) + d)
    (hd : d < r - lam) (hprod : d * (d + (k - 1)) < (r - lam) * (r - lam + 1))
    (hD : d + (k - 1) < p * (r - lam + 1)) :
    (p + (p - 1) * r) * v ≤ (p + (p - 1) * k) * b := by
  obtain ⟨a, c, hac, hca, ha, hc⟩ := weights hp hd hprod hD
  let L := univ.filter (fun x => rep B x = r)
  let H := univ.filter (fun x => rep B x = r + 1)
  let E := excess B lam
  have dis : Disjoint L H := by
    rw [disjoint_left]
    intro x hL hH
    have := (mem_filter.mp hL).2
    have := (mem_filter.mp hH).2
    omega
  obtain ⟨T, hT, big, sparse⟩ := exists_sparse_class H E
    (excess_symm B) (excess_self B) (show 0 < p by omega)
  have dt := dis.mono_right hT
  let w (x : Fin v) := if x ∈ L then a else c
  have dom (x : Fin v) (hx : x ∈ L ∪ T) :
      ∑ y ∈ L ∪ T, E x y * w y < (rep B x - lam) * w x := by
    have row : ∑ y, E x y + lam * (v - 1) = rep B x * (k - 1) := excess_sum h x
    rcases mem_union.mp hx with hL | ht
    · have hrep := (mem_filter.mp hL).2
      rw [hrep] at row ⊢
      rw [show w x = a from ite_eq_left hL]
      have hsum : ∑ y, E x y = d := by omega
      calc
        _ ≤ ∑ y ∈ L ∪ T, E x y * c := sum_le_sum fun y _ =>
          Nat.mul_le_mul_left _ (by unfold w; split <;> omega)
        _ ≤ ∑ y, E x y * c := sum_le_sum_of_subset (subset_univ _)
        _ < _ := by rw [← sum_mul, hsum]; exact ha
    · have hrep := (mem_filter.mp (hT ht)).2
      rw [hrep, add_mul, one_mul] at row
      have hsum : ∑ y, E x y = d + (k - 1) := by omega
      have notL : ∀ y ∈ T, y ∉ L := fun y hy hyL => disjoint_left.mp dt hyL hy
      rw [hrep, show w x = c from ite_eq_right (notL _ ht), show r + 1 - lam = r - lam + 1 by omega]
      have htwt : (∑ y ∈ T, E x y) * c ≤ (∑ y ∈ H, E x y) * a := by
        calc
          _ ≤ (∑ y ∈ T, E x y) * (p * a) := Nat.mul_le_mul_left _ hca
          _ = p * (∑ y ∈ T, E x y) * a := by ring
          _ ≤ _ := Nat.mul_le_mul_right a (sparse x ht)
      calc
        _ = (∑ y ∈ L, E x y) * a + (∑ y ∈ T, E x y) * c := by
          rw [sum_union dt, sum_mul, sum_mul]
          congr 1
          · exact sum_congr rfl fun y hy => by simp [w, hy]
          · exact sum_congr rfl fun y hy => by simp [w, notL y hy]
        _ ≤ (∑ y ∈ L ∪ H, E x y) * a := by
          rw [sum_union dis, add_mul]
          exact Nat.add_le_add_left htwt _
        _ ≤ (∑ y, E x y) * a := Nat.mul_le_mul_right a (sum_le_sum_of_subset (subset_univ _))
        _ < _ := by rw [hsum]; exact hc
  have hs := rank_bound (L ∪ T) (entry B) E (fun x => rep B x - lam) w lam
    (excess_symm B) dom (gram_eq h (by omega : lam ≤ r) hr)
  rw [card_union_of_disjoint dt] at hs
  calc
    _ ≤ p * L.card + H.card + (p - 1) * (b * k) := count_layers h hp hr
    _ ≤ p * b + (p - 1) * (b * k) := by
      have := Nat.mul_le_mul_left p hs
      rw [mul_add] at this
      omega
    _ = _ := by ring

end TruthMines.Results.PairCoveringBounds
