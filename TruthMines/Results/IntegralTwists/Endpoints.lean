module

public import TruthMines.Results.IntegralTwists.Statement
public import TruthMines.Core.NumberTheory.PowerFree.ExactExtraction

/-!
# Discrepancies with arbitrary endpoints

At modulus m the endpoint may be *any* integer up to M. For m above
the k-th root of M, compare with the count at M by monotonicity.
Below the root use periodicity. The resulting simultaneous bounds can
be summed even with a small positive power of m as weight.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

variable {F : ℤ[X]} {k N M m : ℕ}

lemma actual_mono (F : ℤ[X]) (k m : ℕ) {N M : ℕ} (h : N ≤ M) :
    actual F k N m ≤ actual F k M m :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => hit_nonneg ..)

lemma freq_nonneg (F : ℤ[X]) (k m : ℕ) : 0 ≤ frequency F k m :=
  div_nonneg (rho_nonneg ..) (by positivity)

private lemma compare_endpoints (F : ℤ[X]) (k m : ℕ) (h : N ≤ M) :
    discrepancy F k N m ≤ discrepancy F k M m + M * frequency F k m := by
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) (freq_nonneg F k m)
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (freq_nonneg F k m)
  unfold discrepancy
  have ha := le_abs_self (actual F k M m - M * frequency F k m)
  have hb := abs_nonneg (actual F k M m - M * frequency F k m)
  exact abs_sub_le_iff.mpr ⟨by linarith [actual_mono F k m h],
    by linarith [actual_nonneg F k N m]⟩

private lemma uniform_point (hn : F ≠ 0) {B σ : ℝ} (hb : 0 < B) (hM : B^k = M)
    (hs : 0 < σ) (hs' : 1+2*σ ≤ k) (h : N ≤ M) (hm : 0 < m) :
    (m : ℝ)^σ * discrepancy F k N m ≤ (m : ℝ)^σ * discrepancy F k M m +
      B^(1+2*σ) * majorant F k σ m := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hm
  have hx : 0 < B / (m : ℝ) := by positivity
  have hρ := rho_nonneg F (m^k)
  have hu : discrepancy F k N m ≤ discrepancy F k M m +
      (B / (m : ℝ))^(1+2*σ) * (rho F (m^k) + F.natDegree) := by
    rcases le_total 1 (B / (m : ℝ)) with hc | hc
    · apply (small_error hn k N hm).trans
      apply le_add_of_nonneg_of_le (abs_nonneg _)
      exact le_mul_of_one_le_left (by positivity) (one_le_rpow hc (by positivity))
    · apply (compare_endpoints F k m h).trans
      apply add_le_add (le_refl _)
      rw [frequency, ← hM, ← mul_div_assoc, ← div_mul_eq_mul_div, ← div_pow,
        ← rpow_natCast]
      exact mul_le_mul (rpow_le_rpow_of_exponent_ge hx hc hs')
        (le_add_of_nonneg_right (by positivity)) hρ (by positivity)
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (m : ℝ)^σ)).trans_eq
  rw [mul_add, div_rpow hb.le hp.le, majorant, div_eq_mul_inv, ← rpow_neg hp.le,
    show -(1+σ) = σ + -(1+2*σ) by ring, rpow_add hp]
  ring

/-- A common summable majorant for the weighted absolute errors. -/
theorem envelope (hn : F ≠ 0) (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ) (hk : 2 ≤ k)
    {ε : ℝ} (he : 0 < ε) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∃ E : ℕ → ℝ,
      (∀ m, 0 ≤ E m) ∧ (∀ m : ℕ, 0 < m → ∀ N ≤ M,
        (m : ℝ)^σ * discrepancy F k N m ≤ E m) ∧
      ∀ s : Finset ℕ, ∑ m ∈ s, E m ≤ C * (M : ℝ)^(1/(k : ℝ)+ε) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hl : 1 ≤ l := by omega
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have hk' : (1 : ℝ) ≤ ((l+1 : ℕ) : ℝ) := by push_cast; linarith
  let σ := min (1/3) (ε/2)
  have hs : 0 < σ := lt_min (by norm_num) (by positivity)
  have hs₁ : σ ≤ 1/3 := min_le_left ..
  have hs₂ : σ ≤ ε/2 := min_le_right ..
  have hd := majorant_summable hn hw hl hs
  obtain ⟨C,hC,h⟩ := distribution_of_weighted hn hw hl hs.le (by linarith) hs
  let R := ∑' m, majorant F (l+1) σ m
  have hr : 0 ≤ R := tsum_nonneg fun _ => majorant_nonneg ..
  refine ⟨σ,C+R,hs,by positivity,?_⟩
  intro M hM
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let B := (M : ℝ)^(((l+1 : ℕ) : ℝ)⁻¹)
  have hb : 0 < B := by unfold B; positivity
  have hB : B^(l+1) = M := rpow_inv_natCast_pow (by positivity) (by omega)
  refine ⟨fun m => (m : ℝ)^σ * discrepancy F (l+1) M m +
    B^(1+2*σ) * majorant F (l+1) σ m,fun m => add_nonneg
      (mul_nonneg (by positivity) (abs_nonneg _))
      (mul_nonneg (by positivity) (majorant_nonneg ..)),?_,?_⟩
  · intro m hpos N hN
    exact uniform_point hn hb hB hs (by push_cast; linarith) hN hpos
  intro s
  rw [sum_add_distrib, ← mul_sum, add_mul]
  apply add_le_add
  · apply (((h M hM).1.sum_le_tsum s (fun _ _ => mul_nonneg (by positivity)
      (abs_nonneg _))).trans (h M hM).2).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply rpow_le_rpow_of_exponent_le hm
    rw [add_div]
    linarith [div_le_self hs.le hk']
  · rw [mul_comm R]
    refine mul_le_mul ?_ (hd.sum_le_tsum s (fun _ _ => majorant_nonneg ..))
      (sum_nonneg (fun _ _ => majorant_nonneg ..)) (by positivity)
    unfold B
    rw [← rpow_mul (by positivity : 0 ≤ (M : ℝ))]
    apply rpow_le_rpow_of_exponent_le hm
    rw [inv_mul_eq_div, add_div]
    linarith [div_le_self (by positivity : 0 ≤ 2*σ) hk']

end IntegralTwists
