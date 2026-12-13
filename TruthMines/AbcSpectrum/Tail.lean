import TruthMines.AbcSpectrum.Exponent
import TruthMines.Core.NumberTheory.ABC.Effective.Statement

/-!
# Comparing a height window with the abc ratio

The ratio uses the radical in the effective theorem. The equality
`ABC.radical_eq` identifies this with Mathlib's radical in the window.
-/

open Filter Real TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace AbcSpectrum

/-- All primitive ordered positive triples beating the multiplier `exp L`
at exponent `1 + δ`. No height constraint enters this definition. -/
def tail (δ L : ℝ) : Set Triple := {t | Admissible t ∧ exp L < ratio δ t}

lemma rad_pos (n : ℕ) : 0 < (ABC.radical n : ℝ) := by
  rw [ABC.radical_eq]
  exact Nat.cast_pos.mpr (Nat.radical_pos _)

theorem window_subset_tail {δ h H L : ℝ} (hd : 0 ≤ δ) (hL : 0 ≤ L) :
    window h H (L + δ * H) ⊆ tail δ L := by
  rintro ⟨a,b,c⟩ ⟨ha,hb,hab,hp,_,hu,hl⟩
  refine ⟨⟨ha,hb,hab,hp⟩,?_⟩
  change 0 < a at ha
  change 0 < b at hb
  change a+b = c at hab
  change log c ≤ H at hu
  have hc : 0 < c := by omega
  have hc' : 0 < (c:ℝ) := by positivity
  have hH := (log_nonneg (show (1:ℝ) ≤ c by exact_mod_cast hc)).trans hu
  let R : ℝ := ABC.radical (a*b*c)
  have hr : 0 < R := rad_pos _
  rw [← ABC.radical_eq] at hl
  change log R + (L + δ * H) < log c at hl
  have hm : log R ≤ H := by linarith [mul_nonneg hd hH]
  change exp L < (c:ℝ) / R^(1+δ)
  rw [lt_div_iff₀ (rpow_pos_of_pos hr _), ← log_lt_log_iff (by positivity) hc',
    log_mul (exp_pos _).ne' (rpow_pos_of_pos hr _).ne', log_exp, log_rpow hr]
  linarith [mul_le_mul_of_nonneg_left hm hd]

theorem triple_pairwise {a b c : ℕ} (ht : Admissible (a,b,c)) :
    ({a,b,c} : Set ℕ).Pairwise Nat.Coprime := by
  have hb : a+b = c := ht.2.2.1
  have h : Nat.Coprime a b := ht.2.2.2
  have hac : Nat.Coprime a c := by rwa [← hb,Nat.coprime_self_add_right]
  have hbc : Nat.Coprime b c := by rw [← hb, add_comm, Nat.coprime_self_add_right]; exact h.symm
  intro i hi j hj hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact h | exact h.symm | exact hac | exact hac.symm | exact hbc |
      exact hbc.symm | exact (hn rfl).elim

lemma baseline {δ : ℝ} (hδ : 0 ≤ δ) : ratio δ (1,1,2) ≤ 1 := by
  have he : ABC.radical (1*1*2) = 2 := by
    norm_num [ABC.radical_eq, Nat.radical_eq_prod_primeFactors, Nat.Prime.primeFactors Nat.prime_two]
  change (↑(2:ℕ) : ℝ) / (ABC.radical (1*1*2) : ℝ) ^ (1+δ) ≤ 1
  rw [he, div_le_one (by positivity)]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ (↑(2:ℕ) : ℝ)) (le_add_of_nonneg_right hδ : 1 ≤ 1+δ)

end AbcSpectrum
