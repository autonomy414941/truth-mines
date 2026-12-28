module

public import TruthMines.Results.SquarefreeBoxes.Slopes

/-! # A spacing inequality for many square divisors in one fibre -/

@[expose] public section

open Real Finset
noncomputable section
namespace SquarefreeBoxes

variable {σ ι : Type} [Fintype σ] [Fintype ι] [Nonempty ι]
  {p : Poly σ} {c : σ} {x : σ ⊕ ι → ℕ} {b : ℕ} {g : ι → ℕ}

theorem Sample.spacing (h : Sample p c x b g) {H Z ε : ℝ} (hH : 1 ≤ H) (hZ : 0 < Z)
    (hk : Fintype.card σ + (2 : ℝ) ≤ Fintype.card ι * ε)
    (hb : (b : ℝ) ≤ H) (hh : Inside H x)
    (hg : ∀ j, Z < (b : ℝ) * g j) (he : Estimate (family p c) H x) :
    ∃ j, Z / H ^ ε < |(gap x c j : ℝ)| := by
  by_contra! hclose
  have h₁ := h.bound hh hclose he
  have hHp := zero_lt_one.trans_le hH
  rw [log_div hZ.ne' (rpow_pos_of_pos hHp ε).ne', log_rpow hHp] at h₁
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr h.mod_pos
  have h₂ : (Fintype.card ι : ℝ) * log Z <
      Fintype.card ι * log b + ∑ j, log (g j) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_const, ← sum_add_distrib]
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro j _
    rw [← log_mul hb'.ne' (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (h.hit j).large).ne')]
    exact log_lt_log hZ (hg j)
  linarith only [h₁, h₂, log_le_log hb' hb, mul_le_mul_of_nonneg_right hk (log_nonneg hH)]

end SquarefreeBoxes
