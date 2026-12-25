module

public import TruthMines.Results.MontgomeryPairs.Gap
public import TruthMines.Results.MontgomeryPairs.Residual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting all close pairs with centre in one window

Only the centre of a pair is weighted. In particular a pair crossing
the endpoint of the plateau still contributes with full weight.
-/

@[expose] public section

noncomputable section

open Real Filter Finset

namespace TruthMines.Results.MontgomeryPairs

def neighbours (z : Spectrum) (X δ : ℝ) (i : ℕ) : Finset ℕ :=
  (range (z.n (2*X))).filter fun j => j ≠ i ∧ |z.γ i - z.γ j| ≤ δ / scale X

def localPairs (z : Spectrum) (X δ : ℝ) (d : Data) : ℝ :=
  sample z X d (fun i => ((neighbours z X δ i).card : ℝ))

variable {z : Spectrum} {K : ℝ → ℝ} {C X δ : ℝ} {d : Data}

def NearOne (K : ℝ → ℝ) (δ : ℝ) : Prop := ∀ t, |t| ≤ δ → 0.999999 ≤ K t

private theorem Window.formula_bound (h : Window z K C X d) (hk : ∀ t, 0 ≤ K t)
    (hn : NearOne K δ) (hd : 0 < δ) (hs : 0 < scale X)
    {i : ℕ} (hi : i ∈ range (z.n (2*X))) (hw : 0 < d.w i) :
    ((neighbours z X δ i).card + 1 : ℝ) * 0.999999 ≤ 2 - 2 * (d.Q i).re + 0.000001 := by
  let s := insert i (neighbours z X δ i)
  have he : s ⊆ range (z.n (2*X)) := insert_subset hi (filter_subset _ _)
  have hcard : (s.card : ℝ) = (neighbours z X δ i).card + 1 := by
    unfold s
    rw [card_insert_of_notMem (show i ∉ neighbours z X δ i by simp [neighbours]),
      Nat.cast_add, Nat.cast_one]
  rw [← hcard, ← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (h.formula i hw)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg he (fun j _ _ => hk _))
  apply sum_le_sum
  intro j hj
  apply hn
  rcases mem_insert.mp hj with rfl | hj'
  · simpa using hd.le
  · have hu := (mem_filter.mp hj').2.2
    rw [abs_mul, abs_of_pos hs, mul_comm]
    exact (le_div_iff₀ hs).mp hu

private theorem Window.pointwise (h : Window z K C X d) (hX : 100000 ≤ X)
    (hL : 1 ≤ scale X) (hk : ∀ t, 0 ≤ K t)
    (hn : NearOne K δ) (hd : 0 < δ) (hd' : δ ≤ 1) {i : ℕ} (hi : i ∈ range (z.n (2*X))) :
    d.w i * ((neighbours z X δ i).card : ℝ) ≤
      1.0002 * (d.w i * residual (d.D i) (d.Q i)) +
      (20000 * (δ / scale X ^ 3)) * gapCost z d X i := by
  have hp := zero_lt_one.trans_le hL
  have h₀ := h.gapCost_nn i
  have hr := residual_nn (d.D i) (d.Q i)
  rcases (h.nonneg i).eq_or_lt with he | hw
  · rw [← he, zero_mul]
    positivity
  by_cases hem : (neighbours z X δ i).card = 0
  · rw [hem, Nat.cast_zero, mul_zero]
    positivity
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hem)
  have ⟨hne,hg⟩ := (mem_filter.mp hj).2
  have ht := h.detector_small hX hL hw hne hd hd' hg
  have hb := cluster_bound (d.D i) (d.Q i) _ hem (h.formula_bound hk hn hd hp hi hw)
  linarith only [mul_le_mul_of_nonneg_left hb hw.le, ht,
    mul_le_mul_of_nonneg_right (h.bounded i) (sq_nonneg (d.D i).re)]

theorem Window.local_bound (h : Window z K C X d) (hX : 100000 ≤ X)
    (hL : 1 ≤ scale X) (hk : ∀ t, 0 ≤ K t)
    (hn : NearOne K δ) (hd : 0 < δ) (hd' : δ ≤ 1) (hC : δ*C ≤ 1/1000000000)
    (hm : 0 ≤ mainTerm X) : localPairs z X δ d ≤ 0.29285 * mainTerm X := by
  have hp := zero_lt_one.trans_le hL
  have hc : 0 ≤ 20000 * (δ / scale X ^ 3) := by positivity
  have ht := sum_le_sum (s := range (z.n (2*X))) (fun _ hi => h.pointwise hX hL hk hn hd hd' hi)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at ht
  apply ht.trans
  have he := mul_le_mul_of_nonneg_left (h.sum_gapCost (by linarith) (z.n (2*X))) hc
  rw [show 20000 * (δ / scale X ^ 3) * (2 * (C * mainTerm X * scale X ^ 3)) =
      40000 * (δ*C) * mainTerm X by field_simp; ring] at he
  have hr := h.residual_sum
  unfold sample at hr
  linarith only [he, hr, hm, mul_le_mul_of_nonneg_right hC hm]

end TruthMines.Results.MontgomeryPairs
