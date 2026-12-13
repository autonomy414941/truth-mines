import TruthMines.PolynomialPowerFree.Residues

/-!
# A Dirichlet series bound from a bound on initial sums

Each index m pays into the next m initial sums. Use a convergent
p-series to bound the resulting double sum in the other order.
-/

open Filter Polynomial Real Finset

noncomputable section

namespace PolynomialPowerFree

private lemma spread (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) {r : ℝ} (hr : 0 < r)
    {m n : ℕ} (hm : m < n) :
    (2 : ℝ)^(-(r+1)) * (a m * (m : ℝ)^(-r)) ≤
      ∑ j ∈ Icc 1 (2*n), if 1 ≤ m ∧ m ≤ j then a m * (j : ℝ)^(-(r+1)) else 0 := by
  by_cases hm' : m = 0
  · simp [hm', zero_rpow (by linarith : -r ≠ 0)]
  have hp := Nat.pos_of_ne_zero hm'
  have ht := Nat.cast_pos (α := ℝ) |>.mpr hp
  have he : (2 : ℝ)^(-(r+1)) * (a m * (m : ℝ)^(-r)) =
      ∑ _j ∈ Ico m (2*m), a m * (2 * (m : ℝ))^(-(r+1)) := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*m-m=m by omega,
      mul_rpow (by norm_num) ht.le, show -r = -(r+1)+1 by ring, rpow_add_one ht.ne']
    ring
  rw [he, ← sum_filter]
  refine le_trans (b := ∑ j ∈ Ico m (2*m), a m * (j : ℝ)^(-(r+1))) ?_ ?_
  · apply sum_le_sum
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr (hp.trans_le hl)) (by exact_mod_cast hu.le) (by linarith)) (ha m)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨hl,hu⟩ := mem_Ico.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.trans_le hl, by omega⟩,hp,hl⟩
    · intro j _ _
      exact mul_nonneg (ha m) (by positivity)

theorem summable_of_prefix (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) {δ : ℝ} (hd : 0 < δ)
    (hu : Prefix a (δ/2)) :
    Summable fun m : ℕ => a m * (m : ℝ)^(-(1+δ)) := by
  obtain ⟨C,hC,h⟩ := hu
  let r := 1+δ
  have hr : 0 < r := by unfold r; positivity
  let b := (2 : ℝ)^(-(r+1))
  have hb : 0 < b := by unfold b; positivity
  have hs : Summable (fun j : ℕ => (j : ℝ)^(-(1+δ/2))) := summable_nat_rpow.mpr (by linarith)
  apply summable_of_sum_range_le (c := C * series (1+δ/2) / b)
    (fun m => mul_nonneg (ha m) (by positivity))
  intro n
  rw [le_div_iff₀ hb, mul_comm, mul_sum]
  apply (sum_le_sum (s := range n) (fun _ hm => spread a ha hr (mem_range.mp hm))).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (Icc 1 (2*n))
    (fun i _ => by positivity)) hC.le)
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← sum_filter, ← sum_mul]
  have hpos : (0 : ℝ) < j := Nat.cast_pos.mpr (mem_Icc.mp hj).1
  have ht := h j (mem_Icc.mp hj).1 ((range n).filter (fun m => 1 ≤ m ∧ m ≤ j))
    (fun _ hi => mem_Icc.mpr (mem_filter.mp hi).2)
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (j : ℝ)^(-(r+1)))).trans
  rw [mul_assoc, ← rpow_add hpos, show 1+δ/2 + -(r+1) = -(1+δ/2) by unfold r; ring]

theorem summable_residues {F : ℤ[X]} (hn : F ≠ 0) (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ)
    {l : ℕ} (hl : 1 ≤ l) {δ : ℝ} (hd : 0 < δ) :
    Summable fun m : ℕ => rho F (m^(l+1)) * (m : ℝ)^(-(1+δ)) :=
  summable_of_prefix _ (fun _ => rho_nonneg ..) hd
    (prefix_of_weighted hn hw hl (half_pos hd))

end PolynomialPowerFree
