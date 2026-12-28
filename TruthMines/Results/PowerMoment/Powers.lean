module

public import TruthMines.Results.PowerMoment.Shells
public import TruthMines.Results.PowerMoment.FarBound

/-! # Combining short-relation counts with long-relation fiber bounds -/

@[expose] public section

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PowerMoment

variable {ℓ K j : ℕ}

lemma layer_energy (hℓ : 3 ≤ ℓ) (hK : 0 < K) (hj : j ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Triple, (∀ x ∈ s, Box (X^K) x ∧ Primitive x) →
      energy (sumPow ℓ) (layer ℓ X K j s) ≤ (X:ℝ)^(3*K+10) := by
  filter_upwards [small_layers hℓ hK, far_bound hℓ hj] with X hc hf s hs
  have hm (n) : #{x ∈ layer ℓ X K j s | sumPow ℓ x = n} ≤ X^(2*(K-j)+6) := by
    refine hf n _ fun x hx => ?_
    obtain ⟨hl,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hl
    exact ⟨(hs x hx).1,(hs x hx).2,he,hh.1⟩
  apply (energy_max _ _ _ hm).trans
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hc j hj s hs))
    (Nat.cast_nonneg _))
  rw [Nat.cast_pow,Nat.cast_pow,← pow_add]
  exact le_of_eq (congrArg ((X:ℝ)^·) (by omega))

theorem primitive_powers (hℓ : 3 ≤ ℓ) (hK : 0 < K) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Triple, (∀ x ∈ s, Box (X^K) x ∧ Primitive x) →
      energy (sumPow ℓ) s ≤ ((K+1:ℕ):ℝ)^2 * (X:ℝ)^(3*K+10) := by
  have hh : ∀ᶠ X : ℕ in atTop, ∀ j ∈ range (K+1), ∀ s : Finset Triple,
      (∀ x ∈ s, Box (X^K) x ∧ Primitive x) →
      energy (sumPow ℓ) (layer ℓ X K j s) ≤ (X:ℝ)^(3*K+10) :=
    (eventually_all_finite (range (K+1)).finite_toSet).mpr
      fun _ hj => layer_energy hℓ hK (Nat.lt_succ_iff.mp (mem_range.mp hj))
  filter_upwards [hh] with X h s hs
  apply (energy_cover (sumPow ℓ) (layers_cover ℓ s X K)).trans
  calc
    _ ≤ (∑ _j ∈ range (K+1), √((X:ℝ)^(3*K+10)))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact sum_le_sum fun j hj => sqrt_le_sqrt (h j hj s hs)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_pow,Real.sq_sqrt (by positivity)]

end PowerMoment
