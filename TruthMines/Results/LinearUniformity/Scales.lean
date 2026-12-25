module

public import TruthMines.Results.LinearUniformity.Coloring
public import Mathlib.Order.Sigma

/-! # Packing blocks on interlaced dyadic grids -/

@[expose] public section

open Finset Filter Module
open scoped Classical
noncomputable section
namespace TruthMines.Results.LinearUniformity

def width (r : ℕ) := 2 ^ r / (2 * r)
def count (T r : ℕ) := T / (256 * 2 ^ r)

abbrev Index (k T : ℕ) := Σₗ i : Fin k, Fin (count T (i.val + 4))

variable {k T : ℕ}

def level (i : Index k T) := i.1.val + 4
def dim (i : Index k T) := width (level i)
def tag (i : Index k T) := 2 ^ level i * (2 * i.2.val + 1)

lemma level_width (i : Index k T) : level i * dim i + 2 < 2 ^ level i := by
  have hh : 16 ≤ 2 ^ level i := Nat.pow_le_pow_right (n := 2) (by decide)
    (show 4 ≤ level i by unfold level; omega)
  have := Nat.mul_div_le (2 ^ level i) (2 * level i)
  unfold dim width
  rw [mul_assoc] at this
  omega

lemma dim_bound (i : Index k T) : dim i ≤ 2 ^ (k+4) := by
  exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right i.1.isLt.le _))

lemma tag_bounds (i : Index k T) :
    2 ^ level i ≤ tag i ∧ 128 * tag i ≤ T := by
  unfold tag
  constructor
  · exact Nat.le_mul_of_pos_right _ (by omega)
  · have h : i.2.val + 1 ≤ count T (level i) := i.2.isLt
    have hs := (Nat.mul_le_mul_left (256 * 2 ^ level i) h).trans (Nat.mul_div_le _ _)
    nlinarith [show 0 < 2 ^ level i by positivity]

lemma tag_gap (i j : Index k T) (h : i < j) :
    tag i + 2 ^ level i ≤ tag j ∨ tag j + 2 ^ level i ≤ tag i := by
  have hdiv : ∃ t, tag j = 2 ^ level i * t ∧ t ≠ 2 * i.2.val + 1 := by
    obtain ⟨a, x⟩ := i
    obtain ⟨b, y⟩ := j
    rcases h with ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩
    · have hle : a.val + 4 + 1 ≤ b.val + 4 := by omega
      obtain ⟨u, hu⟩ := Nat.pow_dvd_pow 2 hle
      rw [pow_succ 2 (a.val+4)] at hu
      refine ⟨2 * (u * (2 * y.val + 1)), ?_, by dsimp; omega⟩
      simp only [tag, level, hu, mul_assoc]
    · rename_i y'
      have hy : x.val < y'.val := hlt
      exact ⟨2 * y'.val + 1, rfl, by dsimp; omega⟩
  obtain ⟨t, ht, hne⟩ := hdiv
  rw [ht]
  unfold tag
  rcases hne.lt_or_gt with h | h
  · right
    simpa [mul_add] using Nat.mul_le_mul_left (2 ^ level i) h
  · left
    simpa [mul_add] using Nat.mul_le_mul_left (2 ^ level i) h

private lemma half_div (a b : ℕ) (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  have hu := Nat.lt_mul_div_succ a hb
  have hl := Nat.mul_le_mul_left b ((Nat.le_div_iff_mul_le hb).mpr (show 1 * b ≤ a by simpa))
  nlinarith

private lemma scale_lower (i : ℕ) (h : 256 * 2 ^ (i + 4) ≤ T) :
    (T : ℝ) / 8192 * (1 / (i + 1 : ℝ)) ≤
      ((count T (i + 4) * width (i + 4) : ℕ) : ℝ) := by
  let r := i + 4
  have hd : 2 * r ≤ 2 ^ r := by
    have := Nat.lt_two_pow_self (n := i)
    unfold r
    rw [pow_add]
    omega
  have hm := Nat.mul_le_mul (half_div T _ (by positivity) h) (half_div _ _ (by omega) hd)
  have ha : T ≤ 8192 * (i+1) * (count T r * width r) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ r by positivity)
    calc
      T * 2 ^ r ≤ 2048 * r * (count T r * width r) * 2 ^ r := by
        convert hm using 1
        unfold count width r
        ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        unfold r
        omega
  have hc : (T : ℝ) ≤ 8192 * (i+1) * ((count T r * width r : ℕ) : ℝ) := by exact_mod_cast ha
  change (T : ℝ) / 8192 * (1 / (i + 1 : ℝ)) ≤ ((count T r * width r : ℕ) : ℝ)
  field_simp
  nlinarith

lemma many_blocks (C : ℕ) : ∃ k : ℕ, ∀ᶠ T : ℕ in atTop,
    C * T < ∑ i : Index k T, dim i := by
  obtain ⟨k, hk⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (8192 * (C : ℝ)))).exists
  refine ⟨k, ?_⟩
  filter_upwards [eventually_ge_atTop (256 * 2 ^ (k+4))] with T hT
  have ht : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T from lt_of_lt_of_le (by positivity) hT)
  have hs : (∑ i : Index k T, dim i) =
      ∑ i ∈ range k, count T (i+4) * width (i+4) := by
    rw [Fintype.sum_equiv (ofLex : Index k T ≃ (Σ i : Fin k, Fin (count T (i.val+4))))
      dim (fun i => width (i.1.val+4)) (fun _ => rfl), Fintype.sum_sigma]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Fin.sum_univ_eq_sum_range (fun i => count T (i+4) * width (i+4)) _
  rw [hs]
  have hb : (C : ℝ) * T < ∑ i ∈ range k, ((count T (i+4) * width (i+4) : ℕ) : ℝ) := by
    refine lt_of_lt_of_le ?_ (sum_le_sum (fun i hi => scale_lower i
      ((Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (mem_range.mp hi).le 4))).trans hT)))
    rw [← mul_sum]
    nlinarith [mul_lt_mul_of_pos_left hk ht]
  exact_mod_cast hb

end TruthMines.Results.LinearUniformity
