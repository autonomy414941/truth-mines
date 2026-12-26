module

public import TruthMines.Results.ErgoregionCurrents.Statement.Jet
import Mathlib.Tactic.LinearCombination

/-! Linear spaces of formal curvature data in the signed frame. -/
@[expose] public noncomputable section
open Finset
namespace TruthMines.Results.ErgoregionCurrents

variable {C D : Four} {Y Z : Five}

theorem Weyl.altRight (h : Weyl C) (i j k l : I) : C i j k l = -C i j l k := by
  rw [h.pair, h.alt k l, h.pair l k]

theorem Weyl.trace (h : Weyl C) (j l : I) :
    ∑ i, sign i * C i j i l = 0 := by
  simpa only [TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci,
    h.altRight _ j l, mul_neg, sum_neg_distrib, neg_eq_zero] using h.vac l j

theorem Weyl.zero : Weyl 0 := by
  constructor <;> intros <;>
    simp [TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci]

theorem Weyl.add (h : Weyl C) (g : Weyl D) : Weyl (C + D) := by
  constructor
  · intro i j k l
    simp only [Pi.add_apply]
    linear_combination h.alt i j k l + g.alt i j k l
  · intro i j k l
    exact congrArg₂ (· + ·) (h.pair i j k l) (g.pair i j k l)
  · intro i j k l
    simp only [Pi.add_apply]
    linear_combination h.cycle i j k l + g.cycle i j k l
  · intro i j
    unfold TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    exact (congrArg₂ (· + ·) (h.vac i j) (g.vac i j)).trans (add_zero 0)

theorem Weyl.smul (r : ℝ) (h : Weyl C) : Weyl (r • C) := by
  constructor
  · intro i j k l
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (congrArg (r * ·) (h.alt i j k l)).trans (mul_neg _ _)
  · intro i j k l
    exact congrArg (r * ·) (h.pair i j k l)
  · intro i j k l
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, h.cycle, mul_zero]
  · intro i j
    unfold TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (sign _) r, ← mul_sum]
    exact (congrArg (r * ·) (h.vac i j)).trans (mul_zero _)

def vacuum : Submodule ℝ Four where
  carrier := {C | Weyl C}
  zero_mem' := Weyl.zero
  add_mem' := Weyl.add
  smul_mem' := fun r _ h => Weyl.smul r h

theorem Bianchi.zero : Bianchi 0 :=
  ⟨fun _ => Weyl.zero, fun _ _ _ _ _ => by simp⟩

theorem Bianchi.add (h : Bianchi Y) (g : Bianchi Z) : Bianchi (Y + Z) := by
  refine ⟨fun a => (h.slice a).add (g.slice a), ?_⟩
  intro a i j k l
  simp only [Pi.add_apply]
  linear_combination h.cycle a i j k l + g.cycle a i j k l

theorem Bianchi.smul (r : ℝ) (h : Bianchi Y) : Bianchi (r • Y) := by
  refine ⟨fun a => (h.slice a).smul r, ?_⟩
  intro a i j k l
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, h.cycle, mul_zero]

theorem Bianchi.sub (h : Bianchi Y) (g : Bianchi Z) : Bianchi (Y - Z) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

theorem Weyl.action_mem {F : Two} (h : Weyl C) (hf : skew F) : Weyl (action F C) := by
  constructor
  · intro i j k l
    unfold action
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro b _
    linear_combination
      sign b * F i b * (h.alt b j k l) + sign b * F j b * (h.alt i b k l) +
      sign b * F k b * (h.alt i j b l) + sign b * F l b * (h.alt i j k b)
  · intro i j k l
    unfold action
    apply sum_congr rfl
    intro b _
    rw [h.pair b j k l, h.pair i b k l, h.pair i j b l, h.pair i j k b]
    ring
  · intro i j k l
    unfold action
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro b _
    linear_combination
      sign b * F i b * (h.cycle b j k l) + sign b * F j b * (h.cycle i b k l) +
      sign b * F k b * (h.cycle i j b l) + sign b * F l b * (h.cycle i j k b)
  · intro i j
    unfold TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci action
    simp only [mul_sum, mul_add, sum_add_distrib]
    have cancel : ∑ a, ∑ b, sign a * (sign b * (F a b * C b j i a)) =
        -(∑ a, ∑ b, sign a * (sign b * (F a b * C a j i b))) := by
      rw [sum_comm, ← sum_neg_distrib]
      apply sum_congr rfl
      intro b _
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro a _
      rw [hf a b]
      ring
    have v (j i : I) : ∑ a, sign a * C a j i a = 0 := h.vac i j
    have mid (j i : I) : ∑ a, ∑ b, sign a * (sign b * (F j b * C a b i a)) = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro b _
      simp only [mul_left_comm (sign _) (sign b), mul_left_comm (sign _) (F j b),
        ← mul_sum, v, mul_zero]
    have last : ∑ a, ∑ b, sign a * (sign b * (F i b * C a j b a)) = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro b _
      simp only [mul_left_comm (sign _) (sign b), mul_left_comm (sign _) (F i b),
        ← mul_sum, v, mul_zero]
    rw [cancel, mid, last, add_zero, add_zero, neg_add_cancel]

end TruthMines.Results.ErgoregionCurrents
