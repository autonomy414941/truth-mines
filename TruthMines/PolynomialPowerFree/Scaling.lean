import TruthMines.PolynomialPowerFree.Series

/-!
# Discrepancy on either side of the k-th root

Write B^k = N. Above B we use positive moments of the two counts,
below B their periodic discrepancy. The calculation works with
the additional weight m^σ for any 0 ≤ σ < k - 1.
-/

open Filter Polynomial Real Finset

noncomputable section

namespace PolynomialPowerFree

private lemma scale {l : ℕ} {a r d x σ δ : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hx : 0 < x) (hσ : 0 ≤ σ) (hδ : 0 < δ) (hl : σ+δ ≤ l)
    (h : |a - x^(l+1)*r| ≤ r+d) :
    x^(-σ) * |a - x^(l+1)*r| ≤ x^(1+δ) * (r+d) + x^(-(l:ℝ)) * a := by
  rcases le_total 1 x with h' | h'
  · refine (mul_le_mul (rpow_le_rpow_of_exponent_le h'
      (by linarith : -σ ≤ 1+δ)) h (abs_nonneg _) (by positivity)).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  have he : x^(-σ) * x^(l+1) ≤ x^(1+δ) := by
    rw [← rpow_natCast, ← rpow_add hx, Nat.cast_add, Nat.cast_one]
    exact rpow_le_rpow_of_exponent_ge hx h' (by linarith)
  have hh : |a - x^(l+1)*r| ≤ a + x^(l+1)*r := by
    have := mul_nonneg (pow_nonneg hx.le (l+1)) hr
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x^(-σ))).trans
  rw [mul_add, ← mul_assoc, add_comm]
  exact add_le_add (mul_le_mul he (le_add_of_nonneg_right hd) hr (by positivity))
    (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge hx h' (by linarith)) ha)

def majorant (F : ℤ[X]) (k : ℕ) (δ : ℝ) (m : ℕ) :=
  (rho F (m^k) + F.natDegree) * (m : ℝ)^(-(1+δ))

lemma majorant_nonneg (F : ℤ[X]) (k : ℕ) (δ : ℝ) (m : ℕ) : 0 ≤ majorant F k δ m :=
  mul_nonneg (add_nonneg (rho_nonneg ..) (Nat.cast_nonneg _)) (by positivity)

lemma majorant_summable {F : ℤ[X]} (hn : F ≠ 0) (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ)
    {l : ℕ} (hl : 1 ≤ l) {δ : ℝ} (hd : 0 < δ) : Summable (majorant F (l+1) δ) := by
  have hs : Summable (fun m : ℕ => (m : ℝ)^(-(1+δ))) := summable_nat_rpow.mpr (by linarith)
  unfold majorant
  simp only [add_mul]
  exact (summable_residues hn hw hl hd).add (hs.mul_left _)

lemma discrepancy_zero (F : ℤ[X]) (N l : ℕ) : discrepancy F (l+1) N 0 = 0 := by
  simp [discrepancy, frequency, actual, hit]

theorem scaled_discrepancy {F : ℤ[X]} (hn : F ≠ 0) {N l : ℕ} {B σ δ : ℝ}
    (hB : 0 < B) (hN : B^(l+1) = N) (hσ : 0 ≤ σ) (hδ : 0 < δ) (hl : σ+δ ≤ l)
    (m : ℕ) :
    (m : ℝ)^σ * discrepancy F (l+1) N m ≤
      B^(σ+(1+δ)) * majorant F (l+1) δ m +
        B^(σ-(l : ℝ)) * ((m : ℝ)^l * actual F (l+1) N m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [discrepancy_zero, mul_zero]
    exact add_nonneg (mul_nonneg (by positivity) (majorant_nonneg ..))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (actual_nonneg ..)))
  have hm' := Nat.cast_pos (α := ℝ) |>.mpr hm
  have hx : 0 < B / (m : ℝ) := by positivity
  have heq : (N : ℝ) * frequency F (l+1) m =
      (B / m)^(l+1) * rho F (m^(l+1)) := by
    rw [div_pow, hN, div_mul_eq_mul_div, mul_div_assoc, frequency]
  have hu := small_error hn (l+1) N hm
  rw [discrepancy, heq] at hu ⊢
  have he : (m : ℝ)^σ = B^σ * (B/m)^(-σ) := by
    rw [rpow_neg hx.le, div_rpow hB.le hm'.le]
    have := rpow_pos_of_pos hB σ
    field_simp
  rw [he, mul_assoc]
  apply (mul_le_mul_of_nonneg_left (scale (actual_nonneg ..) (rho_nonneg ..)
    (Nat.cast_nonneg _) hx hσ hδ hl hu) (by positivity : 0 ≤ B^σ)).trans_eq
  rw [mul_add, majorant, rpow_add hB, rpow_sub hB, rpow_neg hx.le, rpow_natCast,
    div_pow, div_rpow hB.le hm'.le, rpow_neg hm'.le, rpow_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end PolynomialPowerFree
