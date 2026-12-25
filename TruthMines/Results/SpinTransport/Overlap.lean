module

public import TruthMines.Results.SpinTransport.Smoothing

/-!
# Static overlap with the spin current

The unsmoothed triangle counts all its internal bonds in the forward direction.
On two smoothed legs, the forward and backward contributions cancel except
for at most two terms for each ordered pair of blocks.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport
open Axis

def probe (n p m : ℕ) := box n z p (3*m) (3*m)

variable {n p m i j l : ℕ}

private lemma bond_pair (hi : i < n) (hj : j < n) (k : ℕ) :
    pair (current n z k) (spin n x i * spin n y j) =
      (if i = k ∧ j = k+1 then 1 else 0) - (if j = k ∧ i = k+1 then 1 else 0) := by
  rw [current, spin_comm n z.pred z.succ (by omega : k ≠ k+1), pair_sub_l,
    pair_swap, pair_swap (spin n z.succ (k+1) * _)]
  change pair _ (spin n x k * spin n y (k+1)) - pair _ (spin n x (k+1) * spin n y k) = _
  rw [pair_two x y (by decide) hi hj, pair_two x y (by decide) hi hj]
  simp only [and_comm]

private lemma count_bonds (hi : p ≤ i) (hi' : i < p+l) (j : ℕ) :
    (∑ k ∈ range l, if i = p+k ∧ j = p+k+1 then (1:ℝ) else 0) =
      if i+1 = j then 1 else 0 := by
  rw [sum_eq_single_of_mem (i-p) (mem_range.mpr (by omega)) (by
    intro k _ hne
    exact ite_eq_right (by omega))]
  simp [Nat.add_sub_of_le hi, eq_comm]

private lemma word_pair (h : p+6*m < n) (hi : p ≤ i) (hi' : i < p+3*m)
    (hj : p ≤ j) (hj' : j < p+3*m) :
    pair (rate (generator n) (probe n p m)) (spin n x i * spin n y j) =
      (if i+1 = j then 1 else 0) - (if j+1 = i then 1 else 0) := by
  rw [probe, box_rate z (by omega), pair_sub_l]
  have hz : pair (flux n z (p+3*m) (3*m)) (spin n x i * spin n y j) = 0 := by
    rw [flux, pair_sum_l]
    apply sum_eq_zero
    intro k _
    rw [bond_pair (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      sub_zero]
  rw [hz, sub_zero, flux, pair_sum_l]
  simp only [bond_pair (show i < n by omega) (show j < n by omega), sum_sub_distrib,
    count_bonds hi hi', count_bonds hj hj']

private lemma charge_pair (h : p+6*m < n) (hm : 0 < m) :
    pair (rate (generator n) (probe n p m)) (charge n p m) = m-1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [charge, pair_smul_r, pair_sum_r]
  have hh (a : ℕ) (ha : a ∈ range m) :
      pair (rate (generator n) (probe n p m)) (area n (p+a) m) = m-1 := by
    replace ha := mem_range.mp ha
    rw [area, pair_sum_r]
    have he (j : ℕ) (hj : j ∈ range m) :
        pair (rate (generator n) (probe n p m))
          (block n x (p+a) j * spin n y (p+a+j+1)) = if j = 0 then 0 else 1 := by
      replace hj := mem_range.mp hj
      rw [block, sum_mul, pair_sum_r]
      cases j with
      | zero => simp
      | succ j =>
        rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_self _)) (by
          intro i hi hne
          replace hi := mem_range.mp hi
          rw [word_pair h (by omega) (by omega) (by omega) (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), sub_zero])]
        rw [word_pair h (by omega) (by omega) (by omega) (by omega),
          ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    rw [sum_congr rfl he, ← sum_range_add_sum_Ico _ (show 1 ≤ m from hm)]
    have hi (j : ℕ) (hj : j ∈ Ico 1 m) : (if j = 0 then (0:ℝ) else 1) = 1 :=
      ite_eq_right (by have := mem_Ico.mp hj; omega)
    rw [sum_congr rfl hi]
    simp [Nat.cast_sub hm]
  rw [sum_congr rfl hh, sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hm'.ne']

private lemma hit (k j l : ℕ) :
    (∑ v ∈ range l, if k = j+v then (1:ℝ) else 0) ≤ 1 := by
  by_cases hk : j ≤ k ∧ k < j+l
  · rw [sum_eq_single_of_mem (k-j) (mem_range.mpr (by omega)) (fun v _ hv =>
      ite_eq_right (by omega)), ite_eq_left (by omega)]
  · rw [sum_eq_zero (by intro v hv; have := mem_range.mp hv; exact ite_eq_right (by omega))]
    norm_num

private lemma block_overlap (i j l : ℕ) :
    (∑ u ∈ range l, ∑ v ∈ range l,
      ((if i+u+1 = j+v then (1:ℝ) else 0) - (if j+v+1 = i+u then 1 else 0))) ≤ 2 := by
  let f (k : ℕ) := ∑ v ∈ range l, if i+k = j+1+v then (1:ℝ) else 0
  have he (u : ℕ) :
      (∑ v ∈ range l, ((if i+u+1 = j+v then (1:ℝ) else 0) -
        (if j+v+1 = i+u then 1 else 0))) = f (u+2) - f u := by
    unfold f
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    split_ifs <;> first | omega | rfl
  rw [sum_congr rfl (fun u _ => he u), sum_sub_distrib, shift_prefix f, sum_range_succ,
    sum_range_one, sum_range_succ, sum_range_one]
  have hf (k : ℕ) : f k ≤ 1 := hit ..
  have hn (k : ℕ) : 0 ≤ f k := by unfold f; apply sum_nonneg; intros; split <;> norm_num
  linarith [hf (l+0), hf (l+1), hn 0, hn 1]

private lemma tail_pair (h : p+6*m < n) (hl : l ≤ m) {a : ℕ} (ha : a < m) :
    pair (rate (generator n) (probe n p m)) (tail n (p+a) m l) ≤ 2*(m:ℝ)^2 := by
  rw [tail_expand, pair_sum_r]
  calc
    _ ≤ ∑ _ ∈ range m, (m:ℝ)*2 := by
      apply sum_le_sum
      intro j hj
      replace hj := mem_range.mp hj
      rw [pair_sum_r]
      refine le_trans (b := ∑ _ ∈ range j, (2:ℝ)) ?_ (by simp; gcongr)
      apply sum_le_sum
      intro i hi
      replace hi := mem_range.mp hi
      simp only [pair_sum_r]
      refine le_trans ?_ (block_overlap (p+a+i+1) (p+a+j+1) l)
      apply sum_le_sum
      intro u hu
      replace hu := mem_range.mp hu
      apply sum_le_sum
      intro v hv
      replace hv := mem_range.mp hv
      rw [word_pair h (by omega) (by omega) (by omega) (by omega)]
      rw [show p+a+(i+u)+1 = p+a+i+1+u by omega,
        show p+a+(j+v)+1 = p+a+j+1+v by omega]
    _ = _ := by simp; ring

theorem overlap (h : p+6*m < n) (hm : 0 < m) (hl : l ≤ m) :
    (l:ℝ)^2 * (m-1) - 2*(m:ℝ)^2 ≤ pair (rate (generator n) (probe n p m)) (test n p m l) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [test, pair_sub_r, pair_smul_r, charge_pair h hm, smoothed, pair_smul_r, pair_sum_r]
  apply sub_le_sub_left
  rw [inv_mul_le_iff₀ hm']
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range m) (fun a ha => tail_pair h hl (mem_range.mp ha))

end TruthMines.Results.SpinTransport
