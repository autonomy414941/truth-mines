import TruthMines.PolynomialPowerFree.Scaling

/-!
# Total discrepancy of power divisibility

The bound is for the sum of absolute errors. In particular every
choice of signs on the moduli is allowed.
-/

open Filter Polynomial Real Finset

noncomputable section

namespace PolynomialPowerFree

def Distribution (F : ℤ[X]) (k : ℕ) (σ ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    Summable (fun m : ℕ => (m : ℝ)^σ * discrepancy F k N m) ∧
    ∑' m : ℕ, (m : ℝ)^σ * discrepancy F k N m ≤ C * (N : ℝ)^((1+σ)/k+ε)

private lemma balance {N : ℕ} (hN : 1 ≤ N) {l : ℕ}
    {σ ε δ : ℝ} (hd : 0 < δ) (he : δ ≤ ε) :
    let B := (N : ℝ)^(((l+1 : ℕ) : ℝ)⁻¹)
    let T := (N : ℝ)^((1+σ)/((l+1 : ℕ) : ℝ)+ε)
    B^(σ+(1+δ)) ≤ T ∧ B^(σ-(l : ℝ)) * (N : ℝ)^(1+ε) = T := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hk : (1 : ℝ) ≤ ((l+1 : ℕ) : ℝ) := by norm_cast; omega
  dsimp only
  constructor
  · rw [← rpow_mul hn'.le]
    apply rpow_le_rpow_of_exponent_le hn
    rw [inv_mul_eq_div, show σ+(1+δ) = 1+σ+δ by ring, add_div]
    exact add_le_add le_rfl ((div_le_self hd.le hk).trans he)
  · rw [← rpow_mul hn'.le, ← rpow_add hn']
    congr 1
    push_cast
    field_simp
    ring

theorem distribution_of_weighted {F : ℤ[X]} (hn : F ≠ 0)
    (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ) {l : ℕ} (hl : 1 ≤ l)
    {σ ε : ℝ} (hσ : 0 ≤ σ) (hσ' : σ < l) (he : 0 < ε) :
    Distribution F (l+1) σ ε := by
  let δ := min ((l : ℝ)-σ) ε
  have hd : 0 < δ := lt_min (sub_pos.mpr hσ') he
  have hδ : σ+δ ≤ l := by linarith [show δ ≤ (l : ℝ)-σ from min_le_left ..]
  have hs := majorant_summable hn hw hl hd
  let R := ∑' m, majorant F (l+1) δ m
  have hr : 0 ≤ R := tsum_nonneg (fun i => majorant_nonneg ..)
  obtain ⟨C,hC,h⟩ := hw ε he
  refine ⟨R+C, by positivity, ?_⟩
  intro N hN
  let B := (N : ℝ)^(((l+1 : ℕ) : ℝ)⁻¹)
  let T := (N : ℝ)^((1+σ)/((l+1 : ℕ) : ℝ)+ε)
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hb : 0 < B := by unfold B; positivity
  have hbn : B^(l+1) = N := rpow_inv_natCast_pow hn'.le (Nat.succ_ne_zero _)
  have heq : B^(σ+(1+δ)) ≤ T ∧ B^(σ-(l : ℝ)) * (N : ℝ)^(1+ε) = T :=
    balance hN hd (min_le_right ..)
  have hbnd (s : Finset ℕ) : ∑ m ∈ s, (m : ℝ)^σ * discrepancy F (l+1) N m ≤ (R+C)*T := by
    refine (sum_le_sum (fun m _ => scaled_discrepancy hn hb hbn hσ hd hδ m)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_mul]
    apply add_le_add
    · rw [mul_comm R]
      exact mul_le_mul heq.1 (hs.sum_le_tsum _ (fun _ _ => majorant_nonneg ..))
        (sum_nonneg (fun _ _ => majorant_nonneg ..)) (by unfold T; positivity)
    · apply (mul_le_mul_of_nonneg_left (h N l hN hl s)
        (by positivity : 0 ≤ B^(σ-(l : ℝ)))).trans_eq
      rw [mul_left_comm, heq.2]
  have hp : (0 : ℕ → ℝ) ≤ fun m : ℕ => (m : ℝ)^σ * discrepancy F (l+1) N m :=
    fun m => mul_nonneg (by positivity) (abs_nonneg _)
  exact ⟨summable_of_sum_le hp hbnd, Real.tsum_le_of_sum_le hp hbnd⟩

lemma Distribution.unweighted {F : ℤ[X]} {k : ℕ} {ε : ℝ} (h : Distribution F k 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      Summable (discrepancy F k N) ∧
      ∑' m : ℕ, discrepancy F k N m ≤ C * (N : ℝ)^(1/(k : ℝ)+ε) := by
  simpa [Distribution] using h

end PolynomialPowerFree
