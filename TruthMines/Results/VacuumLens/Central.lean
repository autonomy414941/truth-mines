module

public import TruthMines.Results.VacuumLens.EndConditions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corrections at the two central slots of a confluent pair
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

theorem shift_sum {s : Finset ℝ} {h : ℝ} (hh : h ∈ s) (a k : ℝ → ℝ) (c : ℝ) :
    (∑ i ∈ s, a i * (k i + if i=h then c else 0)) =
    (∑ i ∈ s, a i * k i) + a h*c := by
  simp [mul_add, mul_ite, sum_add_distrib, hh]

theorem shift_sq {s : Finset ℝ} {h : ℝ} (hh : h ∈ s) (k : ℝ → ℝ) (c : ℝ) :
    (∑ i ∈ s, (k i + if i=h then c else 0)^2) =
    (∑ i ∈ s, k i^2) + 2*k h*c + c^2 := by
  simp [add_sq, mul_ite, ite_pow, sum_add_distrib, hh]

namespace Exterior
open Test
variable {e : Exterior} {j₁ j₂ : ℝ}

theorem Spectral.central_linear (p : e.Spectral j₁ j₂) (P : Test) :
    e.A.puncture P * e.A.puncture e.A.rowF / (e.A.tip*(e.A.tip-e.h)) =
      -(e.A.own P e.h - e.B.opp e.h P e.h)*e.adjustK := by
  have hl := p.left.pole
  unfold Chain.central at hl
  unfold adjustK Chain.puncture Chain.own Chain.opp Chain.rowF
  by_cases h : e.h = 0 <;> simp only [hl,h,ite_true,ite_false,sub_zero] <;> ring

theorem Spectral.central_norm (p : e.Spectral j₁ j₂) :
    -(e.A.entry e.h e.B e.A.rowF e.A.rowF).extra*(2*e.A.tip-e.h)/
        (e.A.tip*(e.A.tip-e.h))^2 =
      -2*(e.baseK e.h-e.baseK' e.h)*e.adjustK := by
  have ht := p.length.trans_lt p.separated
  have hl := p.left.pole
  unfold Chain.central at hl
  simp only [Chain.entry,Chain.puncture,Chain.rowF,baseK,baseK',adjustK,hl]
  by_cases h : e.h = 0
  · simp only [h,ite_true,sub_zero,zero_add]
    field_simp
    ring
  · simp [h]

theorem Spectral.central_inverse (p : e.Spectral j₁ j₂) :
    (e.B.entry e.h e.A clock e.A.dual).extra / ((e.h-e.A.tip)*(e.h-e.A.tip-e.h)) =
      -(e.B.time e.h-e.A.jump)*e.adjustZ := by
  have hl := p.right.pole
  unfold Chain.central at hl
  simp only [Chain.entry,Chain.puncture,Chain.dual,clock,adjustZ,hl]
  by_cases h : e.h = 0 <;> simp only [h,ite_true,ite_false,zero_sub,sub_zero] <;> ring

theorem Spectral.central_inverse_norm (p : e.Spectral j₁ j₂) :
    -(e.B.entry e.h e.A e.A.dual e.A.dual).extra*(2*(e.h-e.A.tip)-e.h)/
        ((e.h-e.A.tip)*(e.h-e.A.tip-e.h))^2 =
      -2*(e.baseZ' e.h-e.baseZ e.h)*e.adjustZ := by
  have ht := p.length.trans_lt p.separated
  have hl := p.right.pole
  unfold Chain.central at hl
  simp only [Chain.entry,Chain.puncture,Chain.dual,baseZ,baseZ',β,adjustZ,hl,ite_true]
  by_cases h : e.h = 0
  · simp only [h,ite_true,sub_zero,zero_add,zero_sub]
    field_simp
    ring
  · simp [h]

end Exterior

end TruthMines.Results.VacuumLens
