module

public import TruthMines.Results.UniformSquarefree.Cells

/-! # The cell count does not depend on the discriminant or the precision -/

@[expose] public section

open Finset Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

variable {p k a b j : ℕ} {f : ℤ[X]}

lemma norm_iff (hp : p.Prime) (a b j : ℕ) :
    padicNorm p ((a : ℚ) - b) ≤ (p : ℚ)^(-(j : ℤ)) ↔ b ≡ a [MOD p^j] := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.modEq_iff_dvd,padicNorm.dvd_iff_norm_le]
  simp

lemma parent_radius (hp : p.Prime) (h : ¬b ≡ a [MOD p^(j+1)]) :
    (p : ℚ)^(-(j : ℤ)) ≤ padicNorm p ((a : ℚ) - b) := by
  have hn : (a : ℚ) - b ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne
    (by intro he; subst b; exact h (Nat.ModEq.refl _)))
  have ht := lt_of_not_ge (mt (norm_iff hp a b (j+1)).mp h)
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hn,zpow_lt_zpow_iff_right₀ hp'] at ht
  rw [padicNorm.eq_zpow_of_nonzero hn]
  exact zpow_le_zpow_right₀ hp'.le (by omega)

theorem cells_bound (hp : p.Prime) (k : ℕ) (f : ℤ[X]) :
    #(cells f p k) ≤ f.natDegree + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let s := cells f p k
  by_contra! h
  have h₁ : 1 < #s := lt_of_le_of_lt (by omega) h
  obtain ⟨a,ha,hw⟩ := exists_min_image s (weight p s) (card_pos.mp (by omega))
  obtain ⟨j,hj⟩ := (mem_cells hp).mp ha
  have hsep (i : ℕ) (hi : i ∈ s) (hne : i ≠ a) : ¬ i ≡ a [MOD p^j] := by
    obtain ⟨_,hc⟩ := (mem_cells hp).mp hi
    exact mt (hj.sep hc) hne
  cases j with
  | zero =>
    apply h₁.not_ge
    refine card_le_one.mpr (fun x hx y hy => ?_)
    have he (i : ℕ) (hi : i ∈ s) : i = a := by
      by_contra hn
      exact hsep i hi hn (by rw [pow_zero]; exact Nat.modEq_one)
    exact (he _ hx).trans (he _ hy).symm
  | succ j =>
    apply (Nat.not_succ_le_self j)
    apply hj.minimal
    intro n hn
    have hh (i : ℕ) (hi : i ∈ s) : p^k ∣ value f i := by
      obtain ⟨_,hc⟩ := (mem_cells hp).mp hi
      exact hc.all _ (Nat.ModEq.refl _)
    apply redundant (Nat.lt_of_succ_lt h) hh ha hw n
    exact fun i hi hne => ((norm_iff hp n a j).mpr hn.symm).trans
      (parent_radius hp (hsep i hi hne))

end UniformSquarefree
