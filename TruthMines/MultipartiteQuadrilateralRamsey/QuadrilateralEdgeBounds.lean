module

public import TruthMines.MultipartiteQuadrilateralRamsey.HighDegreePaths

/-!
# Finite quadrilateral bounds from high-degree neighbours

A certificate is a list of linear combinations of two path counts. Each combination
is checked on the local data (degree d, number x of neighbours of degree > q).
For every possible number h of vertices of degree > q, at least one combination
rules out the proposed degree sum. Both checks use kernel reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.MultipartiteQuadrilateralRamsey

open Finset

/-- Weights on the two path counts, constant, degree, high-degree indicator
and incidence balance, respectively. -/
structure PathWeights where
  within : ℕ
  fromHigh : ℕ
  offset : ℕ
  degree : ℕ
  high : ℕ
  balance : ℕ

namespace PathWeights

def localTest (c : PathWeights) (q d x : ℕ) : Bool :=
  decide (c.degree * d + (if q < d then c.high else 0) + c.balance * x ≤
    c.offset + (if q < d then c.balance * d else 0) +
      c.within * (x * (x - 1)) + c.fromHigh * (x * (d - 1)))

def valid (c : PathWeights) (q n : ℕ) : Bool :=
  decide (c.degree ≤ c.balance) &&
  ((List.range (q+1)).all fun d => (List.range (d+1)).all (c.localTest q d)) &&
  (List.range (n+1)).all (c.localTest q (q+1))

/-- Above the degree threshold we only need the row for q+1, extended across
all possible x. The right side then grows at least as fast as the left. -/
theorem local_bound {c : PathWeights} {q n d x : ℕ} (hc : c.valid q n)
    (hx : x ≤ d) (hd : d ≤ n) :
    c.degree * d + (if q < d then c.high else 0) + c.balance * x ≤
    c.offset + (if q < d then c.balance * d else 0) +
      c.within * (x * (x - 1)) + c.fromHigh * (x * (d - 1)) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    localTest] at hc
  by_cases h : q < d
  · have hb := hc.2 x (by omega)
    simp only [ite_eq_left h, ite_eq_left (Nat.lt_succ_self q)] at hb ⊢
    have hg := Nat.mul_le_mul_right (d - (q+1)) hc.1.1
    have hd' : d = q+1+(d-(q+1)) := by omega
    have he (a : ℕ) : a*d = a*(q+1) + a*(d-(q+1)) := by
      rw [← Nat.mul_add, ← hd']
    have hm := Nat.mul_le_mul_left c.fromHigh (Nat.mul_le_mul_left x
      (show q+1-1 ≤ d-1 by omega))
    rw [he c.degree, he c.balance]
    omega
  · exact hc.1.2 d (by omega) x (by omega)

def excludes (c : PathWeights) (n m h : ℕ) : Bool :=
  decide (c.offset * n + c.within * (h * (h-1)) + c.fromHigh * (h * (n-1)) <
    c.degree * (2*m+2) + c.high * h)

/-- The incidence terms cancel since summing x counts degrees in H. -/
theorem total_bound {c : PathWeights} {q n : ℕ} (hc : c.valid q n)
    {V : Type} [Fintype V] [DecidableEq V] (hn : Fintype.card V = n)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ¬ HasQuadrilateral G) :
    let H := univ.filter fun v => q < degreeOf G v
    c.degree * (∑ v, degreeOf G v) + c.high * H.card ≤
      c.offset * n + c.within * (H.card * (H.card-1)) + c.fromHigh * (H.card * (n-1)) := by
  intro H
  have hs := sum_le_sum (s := univ) fun v _ => local_bound hc (neighboursIn_le G H v)
    (show degreeOf G v ≤ n by rw [← hn]; exact card_le_univ _)
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul, card_univ,
    hn, sum_neighboursIn] at hs
  have ha := Nat.mul_le_mul_left c.within (sum_paths_subset G hG (Subset.refl H))
  have hb := Nat.mul_le_mul_left c.fromHigh (sum_paths_from G hG H)
  rw [hn] at hb
  rw [Nat.mul_comm c.high, Nat.mul_comm c.offset]
  unfold H at *
  omega

end PathWeights

def checkPathWeights (n m q : ℕ) (cs : List PathWeights) : Bool :=
  (cs.all fun c => c.valid q n) &&
  ((List.range (n+1)).all fun h => cs.any fun c => c.excludes n m h)

theorem turan_of_pathWeights (n m q : ℕ) (cs : List PathWeights)
    (hc : checkPathWeights n m q cs) : TuranQuadrilateralBound n m := by
  intro V _ _ hn G _ hG
  let H := univ.filter fun v => q < degreeOf G v
  have hh : H.card < n+1 := Nat.lt_succ_of_le ((card_le_univ H).trans_eq hn)
  simp only [checkPathWeights, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range] at hc
  obtain ⟨c, hmem, he⟩ := hc.2 H.card hh
  simp only [PathWeights.excludes, decide_eq_true_eq] at he
  have hb := PathWeights.total_bound (hc.1 c hmem) hn G hG
  dsimp only at hb
  by_contra! h
  have ht := even_sum_degreeOf G
  have hm := Nat.mul_le_mul_left c.degree (show 2*m+2 ≤ ∑ v, degreeOf G v by omega)
  unfold H at he
  omega

theorem turan_quadrilateral_fortyFive : TuranQuadrilateralBound 45 157 :=
  turan_of_pathWeights 45 157 7
    [⟨1, 4, 145, 19, 231, 30⟩, ⟨1, 6, 140, 20, 268, 36⟩,
     ⟨1, 2, 44, 6, 108, 14⟩, ⟨1, 2, 90, 10, 158, 20⟩] (by decide)

theorem turan_quadrilateral_fortySix : TuranQuadrilateralBound 46 161 :=
  turan_of_pathWeights 46 161 7
    [⟨1, 0, 20, 0, 64, 8⟩, ⟨11, 34, 900, 122, 1828, 238⟩,
     ⟨1, 6, 140, 20, 268, 36⟩, ⟨1, 4, 100, 14, 196, 26⟩,
     ⟨1, 0, 30, 0, 80, 10⟩, ⟨1, 0, 12, 0, 48, 6⟩] (by decide)

theorem turan_quadrilateral_fortySeven : TuranQuadrilateralBound 47 166 :=
  turan_of_pathWeights 47 166 7
    [⟨1, 0, 20, 0, 64, 8⟩, ⟨3, 6, 172, 22, 374, 48⟩,
     ⟨1, 14, 450, 64, 626, 86⟩, ⟨1, 0, 30, 0, 80, 10⟩,
     ⟨1, 2, 44, 6, 108, 14⟩] (by decide)

theorem turan_quadrilateral_fortyEight : TuranQuadrilateralBound 48 171 :=
  turan_of_pathWeights 48 171 7
    [⟨1, 0, 30, 0, 80, 10⟩, ⟨1, 4, 100, 14, 196, 26⟩,
     ⟨5, 7, 240, 27, 546, 69⟩, ⟨1, 4, 125, 17, 213, 28⟩] (by decide)

theorem turan_quadrilateral_fortyNine : TuranQuadrilateralBound 49 176 :=
  turan_of_pathWeights 49 176 7
    [⟨1, 0, 30, 0, 80, 10⟩, ⟨0, 1, 42, 6, 42, 6⟩,
     ⟨5, 7, 240, 27, 546, 69⟩, ⟨1, 4, 125, 17, 213, 28⟩,
     ⟨3, 6, 172, 22, 374, 48⟩, ⟨1, 0, 12, 0, 48, 6⟩] (by decide)

theorem turan_quadrilateral_fifty : TuranQuadrilateralBound 50 182 :=
  turan_of_pathWeights 50 182 7
    [⟨1, 0, 30, 0, 80, 10⟩, ⟨1, 4, 202, 28, 202, 28⟩,
     ⟨1, 2, 75, 9, 141, 18⟩, ⟨1, 0, 20, 0, 64, 8⟩] (by decide)

theorem turan_quadrilateral_oneHundredTwentySix : TuranQuadrilateralBound 126 734 :=
  turan_of_pathWeights 126 734 11
    [⟨1, 4, 580, 50, 568, 50⟩, ⟨1, 0, 90, 0, 216, 18⟩,
     ⟨1, 1, 144, 8, 287, 24⟩] (by decide)

theorem turan_quadrilateral_oneHundredSixtyFive : TuranQuadrilateralBound 165 1088 :=
  turan_of_pathWeights 165 1088 13
    [⟨1, 0, 90, 0, 252, 18⟩, ⟨2, 9, 792, 60, 1576, 116⟩,
     ⟨5, 13, 1296, 92, 2701, 196⟩, ⟨1, 0, 42, 0, 168, 12⟩,
     ⟨1, 0, 110, 0, 280, 20⟩, ⟨6, 7, 260, 20, 1156, 84⟩] (by decide)

theorem upper_four_five_twelve : MultipartiteQuadrilateralRamseyUpper 4 5 12 :=
  multipartite_upper_of_turanBound (B := 171) (by decide) turan_quadrilateral_fortyEight (by decide)

theorem upper_six_nine_twentyOne : MultipartiteQuadrilateralRamseyUpper 6 9 21 :=
  multipartite_upper_of_turanBound (B := 734) (by decide)
    turan_quadrilateral_oneHundredTwentySix (by decide)

theorem upper_five_ten_thirtyThree : MultipartiteQuadrilateralRamseyUpper 5 10 33 :=
  multipartite_upper_of_turanBound (B := 1088) (by decide)
    turan_quadrilateral_oneHundredSixtyFive (by decide)

end TruthMines.MultipartiteQuadrilateralRamsey
