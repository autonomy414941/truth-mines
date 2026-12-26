module

public import TruthMines.Results.ManyAdder.Polynomial
public import TruthMines.Results.ManyAdder.Normalization

/-!
# The power sum bound for all numbers of users and all block lengths
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

variable {h n : ℕ} {a : ℝ}

private theorem slice_polynomial {B : ℝ} (hh : 0 < h) (ha : 0 < a) (hu : a < 1)
    (hB : 0 < B) (ih : ∀ q : Weights h n, Valid q → lp a (mass q) ≤ B)
    {p : Weights h (n+1)} (hp : Valid p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∑ k : Count h, lp a (fun s : Output h n ↦ mass p (Fin.cons k s)) / B *
      term k x y) ≤ (average p * x + (1 - average p) * y) ^ h := by
  let F (k : Count h) (s : Output h n) := mass p (Fin.cons k s)
  have he := reverse_minkowski ha hu F (fun _ _ ↦ mass_nonneg hp _) (fun k ↦ term k x y)
    (fun k ↦ (term_pos k hx hy).le)
  simp only [F, sum_slices] at he
  have hn := normalize ha ih (tilt p x y) (tilt_nonneg hp hx hy) (tilt_pos hp hx hy)
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact (div_le_iff₀ hB).mpr (he.trans (hn.trans
    (mul_le_mul_of_nonneg_right (tilt_product hh hp hx hy) hB.le)))

private theorem induction_step (hh : 0 < h) (ha : 0 < a) (hu : a < 1)
    (ih : ∀ q : Weights h n, Valid q → ∑ s, mass q s ^ a ≤ binPowers h a (1/2) ^ n)
    {p : Weights h (n+1)} (hp : Valid p) :
    ∑ s, mass p s ^ a ≤ binPowers h a (1/2) ^ (n+1) := by
  let Z := binPowers h a (1/2)
  let B := (Z ^ n) ^ a⁻¹
  have hZ : 0 < Z := binPowers_pos h a (by norm_num) (by norm_num)
  have hB : 0 < B := rpow_pos_of_pos (pow_pos hZ _) _
  have ih' (q : Weights h n) (hq : Valid q) : lp a (mass q) ≤ B :=
    rpow_le_rpow (sum_nonneg fun s _ ↦ rpow_nonneg (mass_nonneg hq s) _) (ih q hq)
      (inv_nonneg.mpr ha.le)
  let F (k : Count h) (s : Output h n) := mass p (Fin.cons k s)
  have hf (k s) : 0 ≤ F k s := mass_nonneg hp _
  obtain ⟨hl,hr⟩ := average_mem hh hp
  have ht := polynomial_bound (z := fun k ↦ lp a (F k) / B) hh ha hu hl hr
    (fun k ↦ div_nonneg (lp_nonneg a (hf k)) hB.le)
    (fun _ _ hx hy ↦ slice_polynomial hh ha hu hB ih' hp hx hy)
  have he : B ^ a = Z ^ n := rpow_inv_rpow (pow_pos hZ _).le ha.ne'
  simp only [div_rpow (lp_nonneg a (hf _)) hB.le, lp_power ha (hf _), he, ← sum_div] at ht
  rw [sum_cons, pow_succ']
  exact (div_le_iff₀ (pow_pos hZ n)).mp ht

/-- Sharp upper bound. Each input law on the whole word is arbitrary. -/
theorem power_sum (hh : 0 < h) (ha : 0 < a) (hu : a < 1)
    {p : Weights h n} (hp : Valid p) :
    ∑ s, mass p s ^ a ≤ binPowers h a (1/2) ^ n := by
  induction n with
  | zero =>
    have ht := mass_total hp
    rw [Fintype.sum_unique] at ht
    rw [Fintype.sum_unique, ht, one_rpow, pow_zero]
  | succ n ih => exact induction_step hh ha hu (fun _ hq ↦ ih hq) hp

end TruthMines.Results.ManyAdder
