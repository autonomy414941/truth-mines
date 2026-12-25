module

import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import TruthMines.Results.TridiscGrowth.Polynomial
public import TruthMines.Results.TridiscGrowth.Tree

/-!
# Growth of the scalar von Neumann constant on the tridisc

For every positive integer `t` the worst ratio for degree at most `4^(t^6+1)` is
at least `t/32`. In particular, even on triples of commuting nilpotent contractions
in finite dimension there is no degree-independent bound.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TridiscGrowth

private lemma dimension_bound (m : ℕ) :
    Module.finrank ℂ (Model m) ≤ (4 ^ (m ^ 3 + 1)) ^ 3 := by
  refine (LinearMap.range (embed m)).finrank_le.trans ?_
  have hb : (box m).card = (size m + 1) ^ 3 := by
    simp [box, Pi.card_Iic, Axis]
  rw [show Module.finrank ℂ (Ambient m) = (box m).card + (box m).card by
    simp [Ambient, Fintype.card_sum], hb, pow_succ]
  let q := (4 : ℕ) ^ (m ^ 3)
  have hq : 1 ≤ q := Nat.pow_pos (by decide)
  have hs : size m + 1 ≤ 3 * q := by change 2 * q + 1 ≤ 3 * q; omega
  calc
    _ ≤ (3 * q) ^ 3 + (3 * q) ^ 3 := Nat.add_le_add (Nat.pow_le_pow_left hs _)
      (Nat.pow_le_pow_left hs _)
    _ = 54 * q ^ 3 := by ring
    _ ≤ 64 * q ^ 3 := Nat.mul_le_mul_right _ (by decide)
    _ = (q * 4) ^ 3 := by ring

/-- A power of log degree lower bound for Paulsen's scalar polynomial inequality
for three commuting contractions (AIM 045). -/
theorem tridisc_growth_proof (t : ℕ) (ht : 0 < t) :
    ∃ (p : MvPolynomial (Fin 3) ℂ),
      p.totalDegree ≤ 4 ^ (t ^ 6 + 1) ∧
      (∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z p‖ ≤ 1) ∧
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
        (_ : FiniteDimensional ℂ E) (T : Fin 3 → E →L[ℂ] E),
        Module.finrank ℂ E ≤ (4 ^ (t ^ 6 + 1)) ^ 3 ∧
        (∀ i j, Commute (T i) (T j)) ∧ (∀ i, ‖T i‖ ≤ 1) ∧
        (∀ i, IsNilpotent (T i)) ∧ (t : ℝ) / 32 ≤ ‖opEval T p‖ := by
  obtain ⟨F, hF, hm, hn⟩ := scalar_wave ht
  obtain ⟨hd, hs, hv⟩ := to_polynomial hF
  rw [← pow_mul t 2 3] at hd
  refine ⟨polynomial F, hd, closed_bound _ (fun z hz => by rw [hv]; exact hn z hz),
    Model (t ^ 2), inferInstance, inferInstance, inferInstance, triple (t ^ 2),
    ?_, triple_commute _, triple_contract _, triple_nilpotent _, ?_⟩
  · have hdim := dimension_bound (t ^ 2)
    rw [← pow_mul t 2 3] at hdim
    exact hdim
  let R := ‖opEval (triple (t ^ 2)) (polynomial F)‖
  have hr : 0 ≤ R := norm_nonneg (opEval (triple (t ^ 2)) (polynomial F))
  have hw : weight (t ^ 2) 0 ≤ 4 * (t : ℝ) ^ 2 := by
    refine (weight_le _ _).trans ?_
    rw [Nat.cast_pow]
    have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith
  have he : ‖selected (t ^ 2) (polynomial F)‖ = (t : ℝ) ^ 3 / 8 := by
    rw [hs, hm, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
  have hl : (t : ℝ) ^ 3 / 8 ≤ R * (4 * (t : ℝ) ^ 2) := by
    rw [← he]
    exact (selected_le _ _).trans (mul_le_mul_of_nonneg_left hw hr)
  change (t : ℝ) / 32 ≤ R
  apply le_of_mul_le_mul_right _ (show 0 < (t : ℝ) ^ 2 by positivity)
  linarith only [hl]

/-- The same bound at every degree cutoff. The sixth power avoids
fractional exponents. Here `Nat.log 4 n` is the integer part of log base four. -/
theorem tridisc_growth_at_degree_proof (n : ℕ) (hn : 16 ≤ n) :
    ∃ (p : MvPolynomial (Fin 3) ℂ),
      p.totalDegree ≤ n ∧
      (∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z p‖ ≤ 1) ∧
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
        (_ : FiniteDimensional ℂ E) (T : Fin 3 → E →L[ℂ] E),
        Module.finrank ℂ E ≤ n ^ 3 ∧
        (∀ i j, Commute (T i) (T j)) ∧ (∀ i, ‖T i‖ ≤ 1) ∧
        (∀ i, IsNilpotent (T i)) ∧ (Nat.log 4 n : ℝ) ≤ (64 * ‖opEval T p‖) ^ 6 := by
  let k := Nat.log 4 n
  let t := Nat.nthRoot 6 (k - 1)
  have hk : 2 ≤ k :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 4) (by omega : n ≠ 0)).mpr hn
  have ht : 0 < t :=
    (Nat.le_nthRoot_iff (by decide : 6 ≠ 0)).mpr (by simp; omega)
  have ht₁ : t ^ 6 ≤ k - 1 := (Nat.le_nthRoot_iff (by decide : 6 ≠ 0)).mp le_rfl
  have ht₂ : k - 1 < (t + 1) ^ 6 :=
    (Nat.nthRoot_lt_iff (by decide : 6 ≠ 0)).mp (Nat.lt_succ_self t)
  have hdeg : 4 ^ (t ^ 6 + 1) ≤ n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 4) (by omega : n ≠ 0)).mp
      (show t ^ 6 + 1 ≤ k by omega)
  obtain ⟨p, hp, hb, E, g, i, d, T, hdim, hc, hT, hnil, hr⟩ := tridisc_growth_proof t ht
  refine ⟨p, hp.trans hdeg, hb, E, g, i, d, T, hdim.trans (Nat.pow_le_pow_left hdeg _),
    hc, hT, hnil, ?_⟩
  have hcast : (k : ℝ) ≤ ((t : ℝ) + 1) ^ 6 := by
    exact_mod_cast (show k ≤ (t + 1) ^ 6 by omega)
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  exact hcast.trans (pow_le_pow_left₀ (by positivity) (by linarith only [ht', hr]) 6)

end TruthMines.Results.TridiscGrowth
