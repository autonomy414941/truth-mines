module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted coverage and private contributions
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace RandomTranslateCoverage

variable {N : ℕ} [NeZero N]
variable (W : ZMod N → ℝ) (P Q B : Finset (ZMod N))

/-- Fraction of the cyclic group left uncovered. -/
noncomputable def holes (A B : Finset (ZMod N)) : ℝ :=
  1 - ((A + B).card : ℝ) / N

/-- The remaining weight, pointwise. -/
noncomputable def residual (W : ZMod N → ℝ) (P B : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  if x ∈ P + B then 0 else W x

/-- Mean weight left after translating the rows P by the shifts B. -/
noncomputable def loss (W : ZMod N → ℝ) (P B : Finset (ZMod N)) : ℝ :=
  (∑ x, residual W P B x) / N

/-- Total weight newly hit by adding a shift. -/
noncomputable def gain (W : ZMod N → ℝ) (P B : Finset (ZMod N)) (b : ZMod N) : ℝ :=
  ∑ a ∈ P, residual W P B (a + b)

/-- Condition (2) with an arbitrary absolute margin. -/
def PrivateSurplus (W : ZMod N → ℝ) (P B : Finset (ZMod N)) (margin : ℝ) : Prop :=
  ∀ b ∈ B, (P.card : ℝ) * loss W P B + margin ≤ gain W P (B.erase b) b

/-- Multiplicity of the point x. -/
def hits (P B : Finset (ZMod N)) (x : ZMod N) : ℕ :=
  (P.filter fun a => x - a ∈ B).card

omit [NeZero N] in
lemma hits_pos_iff (x : ZMod N) : 0 < hits P B x ↔ x ∈ P + B := by
  rw [hits, card_pos, mem_add]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (mem_filter.mp ha).1, x - a, (mem_filter.mp ha).2, add_sub_cancel ..⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, mem_filter.mpr ⟨ha, by simpa using hb⟩⟩

omit [NeZero N] in
lemma residual_bound (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) (x : ZMod N) :
    residual W P B x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold residual
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hW x

lemma loss_nonneg (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ loss W P B :=
  div_nonneg (sum_nonneg fun x _ => (residual_bound W P B hW x).1) (by positivity)

lemma loss_one : loss (fun _ => 1) P B = holes P B := by
  have he : ∀ x : ZMod N, residual (fun _ => 1) P B x =
      1 - if x ∈ P + B then (1 : ℝ) else 0 := by
    intro x
    unfold residual
    split <;> simp
  simp only [loss, he, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, sum_boole, filter_mem_eq_inter, univ_inter, holes]
  have hN := NeZero.pos N
  rw [sub_div, div_self (by positivity)]

lemma loss_insert (b : ZMod N) :
    loss W P (insert b B) = loss W P B - gain W P B b / N := by
  have hd : (∑ x, residual W P B x) - ∑ x, residual W P (insert b B) x = gain W P B b := by
    rw [← sum_sub_distrib, ← Equiv.sum_comp (Equiv.addRight b)]
    have he (a : ZMod N) :
        residual W P B (a + b) - residual W P (insert b B) (a + b) =
        if a ∈ P then residual W P B (a + b) else 0 := by
      have hi : a + b ∈ P + insert b B ↔ a ∈ P ∨ a + b ∈ P + B := by
        simp only [mem_add, mem_insert]
        constructor
        · rintro ⟨c, hc, d, rfl | hd, h⟩
          · exact Or.inl (add_right_cancel h ▸ hc)
          · exact Or.inr ⟨c, hc, d, hd, h⟩
        · rintro (ha | ⟨c, hc, d, hd, h⟩)
          · exact ⟨a, ha, b, Or.inl rfl, rfl⟩
          · exact ⟨c, hc, d, Or.inr hd, h⟩
      by_cases ha : a ∈ P <;> simp [residual, hi, ha]
    simp only [Equiv.coe_addRight, he, sum_ite_mem, univ_inter, gain]
  unfold loss
  rw [← hd, ← sub_div, sub_sub_cancel]

lemma loss_erase (b : ZMod N) (hb : b ∈ B) :
    loss W P (B.erase b) = loss W P B + gain W P (B.erase b) b / N := by
  have h := loss_insert W P (B.erase b) b
  rw [insert_erase hb] at h
  linarith

lemma loss_empty : loss (fun _ => 1) P ∅ = 1 := by
  simp [loss_one, holes]

lemma exists_gain_ge :
    ∃ b, P.card * loss W P B ≤ gain W P B b := by
  have ha : ∑ b, gain W P B b = ∑ _b : ZMod N, P.card * loss W P B := by
    unfold gain loss
    rw [sum_comm]
    have hN := NeZero.pos N
    have he (a : ZMod N) : ∑ b, residual W P B (a + b) = ∑ b, residual W P B b :=
      Equiv.sum_comp (Equiv.addLeft a) (residual W P B)
    simp_rw [he]
    simp only [sum_const, nsmul_eq_mul, card_univ, ZMod.card]
    field_simp
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le univ_nonempty ha.ge
  exact ⟨b, hb⟩

/-- Greedy deterministic upper bound, valid for every source and every budget. -/
theorem exists_good_shifts (b : ℕ) :
    ∃ B : Finset (ZMod N), B.card ≤ b ∧
       holes P B ≤ Real.exp (-((P.card : ℝ) * b / N)) := by
  simp_rw [← loss_one]
  induction b with
  | zero => exact ⟨∅, le_rfl, by simp [loss_empty]⟩
  | succ b ih =>
    obtain ⟨B, hc, hb⟩ := ih
    obtain ⟨a, ha⟩ := exists_gain_ge (fun _ => 1) P B
    refine ⟨insert a B, (card_insert_le ..).trans (Nat.succ_le_succ hc), ?_⟩
    rw [loss_insert, Nat.cast_succ, mul_add, add_div, mul_one, neg_add, Real.exp_add]
    have nn := loss_nonneg (fun _ => 1) P B (fun _ => ⟨zero_le_one, le_rfl⟩)
    calc
      _ ≤ loss (fun _ => 1) P B - P.card * loss (fun _ => 1) P B / N :=
        sub_le_sub_left (div_le_div_of_nonneg_right ha (by positivity)) _
      _ = loss (fun _ => 1) P B * (-(P.card / (N : ℝ)) + 1) := by ring
      _ ≤ loss (fun _ => 1) P B * Real.exp (-(P.card / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) nn
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

end RandomTranslateCoverage
