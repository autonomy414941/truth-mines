module

public import TruthMines.AdderRenyi.PowerTilt

/-!
# Rényi entropy of sums of two independent binary vectors
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRenyi

open Finset Function Real
open scoped Classical

open Sandglass

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Rényi entropy in nats for orders below one, including the Hartley endpoint. -/
def sumEntropy (a : ℝ) (p q : Law (I → Bool)) : ℝ :=
  if a = 0 then log ((univ.filter fun s ↦ 0 < mass p q s).card : ℝ)
  else log (∑ s, mass p q s ^ a) / (1 - a)

private theorem exists_pos (p q : Law (I → Bool)) : ∃ s, 0 < mass p q s := by
  have ht := sum_mass p q (fun _ ↦ 1)
  simp only [mul_one, p.const, q.const] at ht
  by_contra! h
  exact one_pos.not_ge (ht.symm.trans_le (sum_nonpos (fun s _ ↦ h s)))

/-- The fair input pair attains n times the entropy of (1/4, 1/2, 1/4). -/
theorem uniform_entropy (I : Type) [Fintype I] [DecidableEq I] {a : ℝ} (hu : a < 1) :
    sumEntropy a (Law.uniform (I → Bool)) (Law.uniform _) =
      Fintype.card I * (log (factor a) / (1 - a)) := by
  rw [sumEntropy]
  split
  next h =>
    subst a
    have he : (univ.filter fun s : I → Fin 3 ↦ 0 < mass (Law.uniform _) (Law.uniform _) s)
        = univ := by
      exact filter_true_of_mem fun s _ ↦ (uniform_mass s).symm ▸ reference_pos s
    rw [he, card_univ, Fintype.card_fun, Nat.cast_pow, log_pow]
    norm_num [factor]
  next =>
    rw [uniform_power_sum I hu, log_pow, mul_div_assoc]

/-- Ajjanagadde–Polyanskiy, Conjecture 1 (Allerton 2015).
The two inputs are independent and may have different laws. Coordinates
within either input may be arbitrarily dependent. -/
theorem ajjanagadde_polyanskiy (p q : Law (I → Bool)) {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) :
    sumEntropy a p q ≤ Fintype.card I * (log (factor a) / (1 - a)) := by
  obtain ⟨s, hs⟩ := exists_pos p q
  rw [sumEntropy]
  split
  next h =>
    subst a
    have he := log_le_log (show 0 < ((univ.filter fun s ↦ 0 < mass p q s).card : ℝ)
      by exact_mod_cast card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩)
      (Nat.cast_le.mpr (card_le_univ _))
    rw [Fintype.card_fun, Nat.cast_pow, log_pow] at he
    norm_num [factor] at *
    exact he
  next h =>
    have hp : 0 < ∑ t, mass p q t ^ a :=
      sum_pos' (fun t _ ↦ rpow_nonneg (mass_nonneg _ _ _) a)
        ⟨s, mem_univ _, rpow_pos_of_pos hs a⟩
    rw [← mul_div_assoc, ← log_pow]
    exact div_le_div_of_nonneg_right
      (log_le_log hp (power_sum_le p q (lt_of_le_of_ne ha (Ne.symm h)) hu)) (sub_pos.mpr hu).le

theorem uniform_maximizes (p q : Law (I → Bool)) {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) :
    sumEntropy a p q ≤ sumEntropy a (Law.uniform (I → Bool)) (Law.uniform _) :=
  (ajjanagadde_polyanskiy p q ha hu).trans_eq (uniform_entropy I hu).symm

end TruthMines.AdderRenyi
