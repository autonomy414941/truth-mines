import TruthMines.ExponentialRank.Characters

/-! A rank decomposition for multiplying m elements. Each character
determines a ground-field trace functional in each slot. -/

namespace TruthMines.ExponentialRank
open Finset Module
noncomputable section

variable {F K R W : Type} [Field F] [Field K] [Algebra F K] [Fintype W]
  {L q n m : ℕ}

def ProductRule (F K W : Type) [Field F] [Field K] [Algebra F K] [Fintype W] (m : ℕ) : Prop :=
  ∃ (g : Fin m → W → (K →+ F)) (c : W → K),
    ∀ x : Fin m → K, (∑ w, c w * ∏ i, algebraMap F K (g i w (x i))) = ∏ i, x i

variable [Fintype F] [Fintype K]

def probe (F : Type) [Field F] [Algebra F K] (a : K) : K →+ F where
  toFun x := Algebra.trace F K (a*x)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]

theorem probe_value (hq : Fintype.card F = q) (hn : finrank F K = n) {a : K}
    (ha : a ≠ 0) (x : K) :
    a⁻¹ * algebraMap F K (probe F a x) =
      ∑ i : Fin n, a ^ (q ^ i.val - 1) * x ^ (q ^ i.val) := by
  have hp : 0 < q := hq ▸ Fintype.card_pos
  change a⁻¹ * algebraMap F K (Algebra.trace F K (a*x)) = _
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hn, Nat.card_eq_fintype_card, hq,
    ← Fin.sum_univ_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow, ← mul_assoc, ← div_eq_inv_mul, pow_sub₀ _ ha (by exact pow_pos hp _), pow_one,
    div_eq_mul_inv]

variable [Fintype R] [DecidableEq R]

theorem recover (z : Kˣ) (hz : orderOf z = L) (hq : Fintype.card F = q)
    (hn : finrank F K = n) [NeZero n] {a : Fin m → R → ℕ} (h : Separates L q n a)
    (x : Fin m → K) :
    (∑ w : R → Fin L, ∏ i,
      (character z (a i) w)⁻¹ * algebraMap F K (probe F (character z (a i) w) (x i))) =
        (Fintype.card (R → Fin L) : K) * ∏ i, x i := by
  simp_rw [probe_value hq hn (character_ne _ _ _), Fintype.prod_sum, prod_mul_distrib]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_eq_single (0 : Fin m → Fin n)]
  · simp
  · intro j _ hj
    have hex : ∃ r, ¬L ∣ ∑ i, a i r * (q ^ (j i).val - 1) := by
      by_contra! h'
      exact hj (funext fun i => Fin.ext (h j h' i))
    obtain ⟨r, hr⟩ := hex
    rw [orthogonal hz (a := a) (e := fun i => q ^ (j i).val - 1) r hr, zero_mul]
  · simp

theorem product_rule (z : Kˣ) (hz : orderOf z = L) (hq : Fintype.card F = q)
    (hn : finrank F K = n) [NeZero n] {a : Fin m → R → ℕ} (h : Separates L q n a)
    (hc : (Fintype.card (R → Fin L) : K) ≠ 0) : ProductRule F K (R → Fin L) m := by
  refine ⟨fun i w => probe F (character z (a i) w),
    fun w => (Fintype.card (R → Fin L) : K)⁻¹ * ∏ i, (character z (a i) w)⁻¹, ?_⟩
  intro x
  simp_rw [mul_assoc, ← prod_mul_distrib]
  rw [← mul_sum, recover z hz hq hn h, inv_mul_cancel_left₀ hc]

end
end TruthMines.ExponentialRank
