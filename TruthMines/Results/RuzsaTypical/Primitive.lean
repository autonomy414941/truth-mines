module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Many distinct short directions

Keeping the first two coordinates coprime makes the reduction to projective
classes injective. The elementary union bound below suffices at the critical
cube-root scale.
-/

open Finset

@[expose] public section

namespace TruthMines.Results.RuzsaTypical

private theorem inv_sq_bound {T : ℕ} (hT : 2 ≤ T) :
    ∑ d ∈ Icc 2 T, 1 / (d : ℝ) ^ 2 ≤ 3 / 4 - 1 / (T : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
    push_cast
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      field_simp
      linarith
    linarith

private def multiples (T d : ℕ) := (Icc 1 (T / d)).image (d * ·)

private theorem mem_multiples {T d u : ℕ} (hu : u ∈ Icc 1 T) (hd : 0 < d) (h : d ∣ u) :
    u ∈ multiples T d := by
  obtain ⟨hu₁, hu₂⟩ := mem_Icc.mp hu
  exact mem_image.mpr ⟨u / d, mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd hu₁ h) hd, Nat.div_le_div_right hu₂⟩, Nat.mul_div_cancel' h⟩

private theorem card_multiples (T d : ℕ) : (multiples T d).card ≤ T / d := by
  refine card_image_le.trans ?_
  simp

/-- Primitive in the first two coordinates, with each entry in `[1,T]`. -/
def directions (T : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (((Icc 1 T) ×ˢ (Icc 1 T)).filter fun uv ↦ uv.1.Coprime uv.2) ×ˢ Icc 1 T

theorem mem_directions {T u v t : ℕ} :
    ((u, v), t) ∈ directions T ↔
      ((1 ≤ u ∧ u ≤ T) ∧ (1 ≤ v ∧ v ≤ T)) ∧ u.Coprime v ∧ (1 ≤ t ∧ t ≤ T) := by
  simp only [directions, mem_product, mem_filter, mem_Icc, and_assoc]

theorem directions_upper (T : ℕ) : (directions T).card ≤ T ^ 3 := by
  rw [directions, card_product]
  refine (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans ?_
  simp [pow_succ]

theorem directions_lower {T : ℕ} (hT : 2 ≤ T) :
    T ^ 3 ≤ 4 * (directions T).card := by
  let S := (Icc 1 T) ×ˢ (Icc 1 T)
  let bad := S.filter fun uv ↦ ¬uv.1.Coprime uv.2
  have hsub : bad ⊆ (Icc 2 T).biUnion fun d ↦ multiples T d ×ˢ multiples T d := by
    rintro ⟨u, v⟩ h
    obtain ⟨hmem, hnc⟩ := mem_filter.mp h
    obtain ⟨hu, hv⟩ := mem_product.mp hmem
    have hg : 0 < u.gcd v := Nat.gcd_pos_of_pos_left _ (mem_Icc.mp hu).1
    have hg' : u.gcd v ≠ 1 := hnc
    refine mem_biUnion.mpr ⟨u.gcd v, mem_Icc.mpr ⟨by omega, ?_⟩, mem_product.mpr
      ⟨mem_multiples hu hg (Nat.gcd_dvd_left u v), mem_multiples hv hg (Nat.gcd_dvd_right u v)⟩⟩
    exact (Nat.gcd_le_left v (mem_Icc.mp hu).1).trans (mem_Icc.mp hu).2
  have hcard : bad.card ≤ ∑ d ∈ Icc 2 T, (T / d) ^ 2 := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun d _ ↦ ?_))
    rw [card_product, sq]
    exact Nat.mul_le_mul (card_multiples T d) (card_multiples T d)
  have hbound : 4 * bad.card ≤ 3 * T ^ 2 := by
    have hb : (bad.card : ℝ) ≤ (T : ℝ) ^ 2 * (3 / 4) := by
      calc
        _ ≤ ((∑ d ∈ Icc 2 T, (T / d) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
        _ ≤ (T : ℝ) ^ 2 * ∑ d ∈ Icc 2 T, 1 / (d : ℝ) ^ 2 := by
          rw [mul_sum, Nat.cast_sum]
          apply sum_le_sum
          intro d _
          rw [Nat.cast_pow, ← mul_div_assoc, mul_one, ← div_pow]
          gcongr
          exact Nat.cast_div_le
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((inv_sq_bound hT).trans (sub_le_self _ (by positivity))) (by positivity)
    exact_mod_cast (show 4 * (bad.card : ℝ) ≤ 3 * (T : ℝ) ^ 2 by linarith)
  have he := card_filter_add_card_filter_not (s := S) (fun uv ↦ uv.1.Coprime uv.2)
  change _ + bad.card = S.card at he
  rw [show S.card = T ^ 2 by simp [S, sq]] at he
  rw [directions, card_product, show (Icc 1 T).card = T by simp, ← mul_assoc, pow_succ]
  apply Nat.mul_le_mul_right
  change T ^ 2 ≤ 4 * (S.filter fun uv ↦ uv.1.Coprime uv.2).card
  omega

end TruthMines.Results.RuzsaTypical
