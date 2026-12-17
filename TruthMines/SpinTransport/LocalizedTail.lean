import TruthMines.SpinTransport.FarProduct
import TruthMines.SpinTransport.Increment

/-!
# Square-root summation on the short ramps

The two sums in the increment of a smoothed ordered tensor have one
short transverse block per summand. If the blocks are far apart, turn
the chain on the left of a cut between them. The transverse blocks have
opposite parities and the two transfers are even, including at the
endpoint shared by all terms. Only a band of width O(l) needs the
single-term norm bound.
-/

open Matrix Real Finset
noncomputable section
namespace TruthMines.SpinTransport
open Axis

variable {n p m l r : ℕ} {b t w : ℝ}

private lemma band_sum {C : ℝ} (f : ℕ → Chain n) (hl : 2 ≤ l)
    (hc : 0 ≤ C) (hm : (m:ℝ) ≤ C^2)
    (h : ∀ i < m, size (f i) ≤ C)
    (hf : ∀ i j, i+132*l ≤ j → j < m → |pair (f i) (f j)| ≤ 1) :
    size (∑ i ∈ range m, f i) ≤ 32 * √((m:ℝ)*l) * C := by
  have row (i : ℕ) (hi : i ∈ range m) :
      ∑ j ∈ range m, pair (f i) (f j) ≤ 1024*l*C^2 := by
    replace hi := mem_range.mp hi
    let W := (range m).filter fun j => i-132*l ≤ j ∧ j < i+132*l
    have hcW : W.card ≤ 264*l := by
      refine (card_le_card (t := Ico (i-132*l) (i+132*l)) ?_).trans ?_
      · exact fun _ hj => mem_Ico.mpr (mem_filter.mp hj).2
      · rw [Nat.card_Ico]
        omega
    calc
      _ ≤ ∑ j ∈ range m, (1 + if i-132*l ≤ j ∧ j < i+132*l then C^2 else 0) := by
        apply sum_le_sum
        intro j hj
        replace hj := mem_range.mp hj
        refine (le_abs_self _).trans ?_
        split_ifs with hclose
        · exact ((pair_le ..).trans ((mul_le_mul (h i hi) (h j hj) (size_nn _) hc).trans_eq
            (pow_two _).symm)).trans (le_add_of_nonneg_left one_pos.le)
        rw [add_zero]
        rcases (show i+132*l ≤ j ∨ j+132*l ≤ i by omega) with he | he
        · exact hf i j he hj
        rw [pair_swap]
        exact hf j i he hi
      _ = m + (W.card:ℝ)*C^2 := by
        rw [sum_add_distrib, ← sum_filter]
        simp [W]
      _ ≤ 1024*l*C^2 := by
        have h₁ : (W.card:ℝ) ≤ 264*l := by exact_mod_cast hcW
        have h₂ : (2:ℝ) ≤ l := by exact_mod_cast hl
        linarith only [hm, mul_le_mul_of_nonneg_right h₁ (sq_nonneg C),
          mul_le_mul_of_nonneg_right h₂ (sq_nonneg C), sq_nonneg C]
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq, pair_sum_l, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  simp_rw [pair_sum_r]
  exact (sum_le_sum row).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]; ring)

private lemma leg_sum {a d : Axis} {q : ℕ} {s : ℝ} (had : d ≠ a)
    (hq : p ≤ q) (hq' : q ≤ p+m) (ht : 0 < t) (ht' : t ≤ l)
    (hs : 0 ≤ s) (hs' : s ≤ l)
    (hn : p+2*m+65*l < n) (hp : 64*l ≤ p)
    (hl : 2 ≤ l) (hm : m ≤ l^2)
    (hr : 100 ≤ r) (he : b = 2^r) (hw : 1 ≤ w) (hL : (l:ℝ) = b^8) (hM : (m:ℝ) ≤ b^14)
    (h : Quiet n p m l r b t w)
    (u k : ℕ → ℕ) (hu : ∀ i < m, u i = q ∧ k i = i ∨ u i = q+(i+1) ∧ k i = m-(i+1)) :
    size (∑ i ∈ range m, step (generator n) t (box n a (u i) (k i) l) *
      flow (generator n) s (block n d (q+i) l)) ≤ 32 * √((m:ℝ)*l) * (b^9*w) := by
  have hb : 1 ≤ b := by rw [he]; exact one_le_pow₀ (by norm_num)
  have hc : (m:ℝ) ≤ (b^9*w)^2 := by
    rw [mul_pow, ← pow_mul]
    exact hM.trans ((pow_le_pow_right₀ hb (by norm_num : 14 ≤ 9*2)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw)))
  apply band_sum _ hl (by positivity) hc
  · intro i hi
    have := hu i hi
    have hk : k i ≤ m := by omega
    exact step_product_wide a d hr he ((Nat.cast_le.mpr hk).trans hM) hL (by omega)
      hw s (h a (u i) (k i) (by omega) (by omega) hk)
  intro i j hij hj
  let c := q+i+66*l
  have hi : i < m := by omega
  have hi' := hu i hi
  have hj' := hu j hj
  have h₁ : Side c l (q+i) (-1) := .inl ⟨by unfold c; omega,rfl⟩
  have h₂ : Side c l (q+j) 1 := .inr ⟨by unfold c; omega,rfl⟩
  have aux (v : ℕ) (hv : v = q ∨ v = q+i ∨ v = q+(i+1) ∨ v = q+j ∨ v = q+(j+1) ∨ v = q+m) :
      ∃ e, Side c l v e := by
    rcases le_or_gt (v+65*l) c with h' | h'
    · exact ⟨-1,.inl ⟨h',rfl⟩⟩
    exact ⟨1,.inr ⟨by unfold c at *; omega,rfl⟩⟩
  obtain ⟨e,he₁⟩ := aux (u i) (by omega)
  obtain ⟨f,he₂⟩ := aux (u i+k i) (by omega)
  obtain ⟨g,he₃⟩ := aux (u j) (by omega)
  obtain ⟨v,he₄⟩ := aux (u j+k j) (by omega)
  exact opposite hl
    (product_parity had hl (by omega) (by unfold Buffer; omega) (by unfold Buffer; omega)
      (by unfold Buffer; omega) he₁ he₂ h₁ ht ht' hs hs')
    (product_parity had hl (by omega) (by unfold Buffer; omega) (by unfold Buffer; omega)
      (by unfold Buffer; omega) he₃ he₄ h₂ ht ht' hs hs')

/-- Up to time l, sum along the two sides of the ordered triangle with
square-root cost in the number of well-separated short intervals. -/
theorem local_step (ht : 0 < t) (ht' : t ≤ l)
    (hn : p+2*m+65*l < n) (hp : 64*l ≤ p)
    (hl : 2 ≤ l) (hm : m ≤ l^2) (hm' : 0 < m)
    (hr : 100 ≤ r) (he : b = 2^r) (hw : 1 ≤ w) (hL : (l:ℝ) = b^8) (hM : (m:ℝ) ≤ b^14)
    (h : Quiet n p m l r b t w) :
    size (step (generator n) t (test n p m l)) ≤
      (l:ℝ)^2 * (6*t) + 64 * √((m:ℝ)*l) * (b^9*w) := by
  rw [test, step_sub, step_smul, smoothed, step_smul, step_sum]
  refine (size_sub ..).trans (add_le_add ?_ ?_)
  · rw [size_smul, abs_of_nonneg (sq_nonneg _), mul_comm 6 t]
    exact mul_le_mul_of_nonneg_left ((step_bound (generator_adj n) ht _).trans
      (mul_le_mul_of_nonneg_left (charge_rate hm' (by omega)) ht.le)) (sq_nonneg _)
  apply size_avg hm'
  intro u hu
  rw [expand_step]
  have h₁ := leg_sum (a := x) (d := y) (by decide)
    (by omega : p ≤ p+u) (by omega) ht ht' ht.le ht' hn hp hl hm hr he hw hL hM h
    (fun _ => p+u) (fun i => i) (fun _ _ => .inl ⟨rfl,rfl⟩)
  have h₂ := leg_sum (a := y) (d := x) (by decide)
    (by omega : p ≤ p+u) (by omega) ht ht' le_rfl (by positivity) hn hp hl hm hr he hw hL hM h
    (fun i => p+u+(i+1)) (fun i => m-(i+1)) (fun _ _ => .inr ⟨rfl,rfl⟩)
  rw [← size_adj, conjTranspose_sum] at h₂
  simp only [flow_zero, conjTranspose_mul, block_adj, step, conjTranspose_sub,
    flow_adj (generator_adj n), box_adj] at h₂
  exact (size_add ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end TruthMines.SpinTransport
