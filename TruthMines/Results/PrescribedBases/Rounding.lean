module

public import TruthMines.Results.PrescribedBases.Estimate

/-! # Locating the cell by rounding the unreduced target -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

lemma nearest_multiple (x : ℤ) {m : ℤ} (hm : 0 < m) :
    ∃ c : ℤ, 2 * |x - m*c| ≤ m := by
  let c := x / m
  have he : x % m + m*c = x := Int.emod_add_mul_ediv _ _
  have h₀ := Int.emod_nonneg x hm.ne'
  have h₁ := Int.emod_lt_of_pos x hm
  by_cases h : 2 * (x % m) ≤ m
  · exact ⟨c, by rw [← Int.natCast_natAbs]; omega⟩
  · refine ⟨c+1, ?_⟩
    rw [mul_add, mul_one, ← Int.natCast_natAbs]
    omega

private lemma cell_range {P M y j k : ℤ} (hp : 0 < P) (hm : 0 < M)
    (hy : j * M ≤ y) (hy' : y < (j + 1) * M) {T c : ℤ}
    (ht : |T| ≤ k * P) (hc : 2 * |y * P - M * T - M * P * c| ≤ M * P) :
    j - (k + 2) ≤ c ∧ c ≤ j + (k + 2) := by
  have hl := mul_le_mul_of_nonneg_right hy hp.le
  have hu := mul_le_mul_of_nonneg_right hy'.le hp.le
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hm.le
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hm.le
  have h₁ := le_abs_self (y * P - M * T - M * P * c)
  have h₂ := neg_le_abs (y * P - M * T - M * P * c)
  have hh := mul_pos hm hp
  constructor
  · apply le_of_mul_le_mul_left _ hh
    linarith
  · apply le_of_mul_le_mul_left _ hh
    linarith

theorem choose_offset {P M y a b k : ℕ} (hp : 0 < P) (hm : 0 < M)
    (hl : a + (k + 2) ≤ y / M) (hu : y / M + (k + 2) < a + b) {T : ℤ}
    (ht : |T| ≤ (k : ℤ) * P) :
    ∃ i : Fin b, 2 * |(y : ℤ) * P - M * T - M * (P : ℤ) * ((a : ℤ) + i.val)| ≤ M * (P : ℤ) := by
  have hr : 0 < (M : ℤ) := by exact_mod_cast hm
  have hs : 0 < (P : ℤ) := by exact_mod_cast hp
  obtain ⟨c, hc⟩ := nearest_multiple ((y : ℤ)*P - M*T) (mul_pos hr hs)
  have h₁ : ((y / M : ℕ) : ℤ) * M ≤ (y : ℤ) := by exact_mod_cast Nat.div_mul_le_self y M
  have h₂ : (y : ℤ) < (((y / M : ℕ) : ℤ) + 1) * M := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _))
  have hh := cell_range hs hr h₁ h₂ ht hc
  let i : Fin b := ⟨(c - a).toNat, by omega⟩
  have hi : (a : ℤ) + i.val = c := by unfold i; dsimp; omega
  exact ⟨i, by rwa [hi]⟩

namespace Plan.Frame

variable {V S : Type} {q b k P B : ℕ} [Fintype V] [NeZero q]
    {D : Plan V S q b k} (F : D.Frame P B)

noncomputable def target (s : ZMod q) (y : ℕ) (j : Fin b) : ℤ :=
  (y : ℤ) * P - F.M * (∑ i, F.posDigit s y i) - F.M * (P : ℤ) * ((↑(s.val * b) : ℤ) + j.val)

theorem locate (s : ZMod q) (y : ℕ)
    (hl : s.val * b + (k+2) ≤ y / F.M) (hu : y / F.M + (k+2) < s.val * b + b) :
    ∃ j : Fin b, 2 * |F.target s y j| ≤ F.M * (P : ℤ) := by
  apply choose_offset F.P_pos F.pos hl hu
  have hh (i : Fin k) : |F.posDigit s y i| ≤ (P : ℤ) := by
    have := F.posDigit_bound s y i
    have := F.gap
    omega
  simpa only [Fintype.card_fin] using abs_total _ hh

end Plan.Frame

end TruthMines.Results.PrescribedBases
