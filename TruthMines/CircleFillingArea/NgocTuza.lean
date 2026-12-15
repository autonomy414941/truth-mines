module

public import TruthMines.CircleFillingArea.FoldedGraph
public import TruthMines.CircleFillingArea.SquareBound
import Mathlib.Tactic.Linarith

/-!
# From odd girth to filling area

We use a subdivision factor `t = 2*n` and an odd cycle of length
`L = t*n - t - 1`. The bound on graph order gives the asymptotic square
count since `L ≥ (t+1)*(n-2)`. The graph estimate is an open hypothesis.
-/

@[expose] public noncomputable section

open Filter Real

namespace TruthMines.CircleFillingArea

namespace Rectangles

private lemma order_estimate {t n N L : ℕ} {δ : ℝ} (hd : δ ≤ 1) (hn : 2 ≤ n)
    (hl : (t+1)*(n-2) ≤ L) (hp : 2*(t*n)+1 ≤ (t+1)^2)
    (h : (1-δ) * (L : ℝ)^2 ≤ 2 * ((N * (t+1)^2 + (2*(t*n)+1) : ℕ) : ℝ)) :
    (1-δ) * ((n : ℝ)-2)^2 ≤ 2 * ((N : ℝ)+1) := by
  have hh : ((t : ℝ)+1) * ((n : ℝ)-2) ≤ L := by
    have hh' : ((t+1 : ℕ) : ℝ) * ((n-2 : ℕ) : ℝ) ≤ L := by exact_mod_cast hl
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hn, Nat.cast_ofNat] using hh'
  have hu : 2*((t : ℝ)*n)+1 ≤ ((t : ℝ)+1)^2 := by exact_mod_cast hp
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (by positivity) (sub_nonneg.mpr hn')) hh 2) (sub_nonneg.mpr hd)
  apply le_of_mul_le_mul_right _ (show 0 < ((t : ℝ)+1)^2 by positivity)
  push_cast at h
  linarith

/-- An asymptotic form of the Ngoc–Tuza estimate implies the asymptotic
square count for integral chains. -/
theorem NgocTuzaLimit.squares (H : NgocTuzaLimit) : SquareLimit := by
  intro ε hε
  let δ := min (ε/2) 1
  have hd : 0 < δ := lt_min (by positivity) zero_lt_one
  have hd' : δ ≤ 1 := min_le_right _ _
  obtain ⟨L₀, h₀⟩ := eventually_atTop.1 (H δ hd)
  filter_upwards [eventually_ge_atTop (L₀+4),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12 / ε))] with n hn he
  intro N Q hq hz
  let t := 2*n
  let L := t*n-t-1
  have hn' : 2 ≤ n := by omega
  have ht : t % 2 = 0 := by unfold t; omega
  have hL : (t+1)*(n-2) ≤ L := by
    rw [Nat.mul_sub, Nat.add_mul, Nat.one_mul]
    unfold L t
    omega
  have hb : n ≤ L := by
    have := Nat.le_mul_of_pos_right (t+1) (show 0 < n-2 by omega)
    unfold t at *
    omega
  have ho : Odd L := by
    have hp := Nat.mul_le_mul_left t hn'
    have hm : t*n % 2 = 0 := by rw [Nat.mul_mod, ht]; simp
    rw [Nat.odd_iff]
    unfold L
    unfold t at *
    omega
  obtain ⟨S, hS, hg, hc⟩ := Lattice.folded_graph (show 0 < n by omega) ht
    (show 0 < t by unfold t; omega) (show 1 < L by omega) ho
    (show L ≤ t*n-t by unfold L; omega) Q hq hz
  have hu := h₀ L (by omega) ho S _ hg hc
  rw [Fintype.card_coe] at hu
  have hp : 2*(t*n)+1 ≤ (t+1)^2 := by unfold t; nlinarith
  have hv := order_estimate (N := N) hd' hn' hL hp
    (hu.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS) (by norm_num)))
  have hh : 12 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp he
  have hm := Nat.cast_nonneg (α := ℝ) n
  have hn'' : 2 ≤ (n : ℝ) := by exact_mod_cast hn'
  have hδ : δ ≤ ε/2 := min_le_left _ _
  nlinarith only [hv, mul_le_mul_of_nonneg_right hh hm, mul_nonneg hd.le hm, hd',
    mul_le_mul_of_nonneg_right hδ (sq_nonneg (n : ℝ)), hn'']

end Rectangles

/-- The order bound for graphs without a proper 3-coloring suffices for
the sharp area bound for all spanning patch families. -/
theorem area_ge_two_pi_of_ngocTuzaLimit (H : Rectangles.NgocTuzaLimit)
    {X J : Type*} [PseudoMetricSpace X] [Fintype J] {c : ℝ → X} (hc : IsCircle c)
    {P : J → Patch X} (hP : Spans P c) :
    2 * π ≤ ∑ j, (P j).area :=
  area_ge_two_pi_of_squareLimit H.squares hc hP

end TruthMines.CircleFillingArea
