module

public import TruthMines.Results.LiftComposition.Pair
public import TruthMines.Results.LiftComposition.Condition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Selecting physical vectors after outcomes on disjoint registers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

open Function

variable {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X]
  (p : Law (A → X)) (a : A) (S : Submodule ℂ (X → ℂ))

/-- Unnormalized slices at one site are physical, including zero slices. -/
def admissible : Prop :=
  ∀ w : A → X, ∃ u ∈ S, ∀ x, p.w (update w a x) = ‖u x‖^2

theorem adm_observe (hp : admissible p a S) (g : (A → X) → Y)
    (hg : ∀ w x, g (update w a x) = g w) (y : Y) (hy : 0 < p.cell g y) :
    admissible (given p g y) a S := by
  intro w
  obtain ⟨u,hu,he⟩ := hp w
  by_cases h : g w = y
  · let c := (Real.sqrt (p.cell g y))⁻¹
    refine ⟨(c : ℂ) • u,S.smul_mem _ hu,fun x => ?_⟩
    rw [given_weight p g hy, hg, h,ite_eq_left rfl,he]
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,c,inv_pow,Real.sq_sqrt hy.le,div_eq_mul_inv]
    ring
  refine ⟨0,S.zero_mem,fun x => ?_⟩
  simp [given_weight p g hy,hg,h]

private theorem double_count (F : (A → X) → ℝ) :
    (∑ w : A → X, ∑ x, F (update w a x)) =
    Fintype.card X * (∑ w, F w) := by
  have h := Equiv.sum_comp (toggle (V := A) (D := X) a) (fun p => F p.1)
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  exact h

private theorem slice_small (f : X → ℝ) :
    ∃ w : A → X, 0 < ∑ x, p.w (update w a x) ∧
      (∑ x, p.w (update w a x) * f x) ≤
        (∑ x, p.w (update w a x)) * p.mean (fun z => f (z a)) := by
  obtain ⟨z,hz,_⟩ := choose_le p (fun _ => 0)
  let m := fun w => ∑ x, p.w (update w a x)
  let d := fun w => ∑ x, p.w (update w a x) * f x
  let c := p.mean fun z => f (z a)
  have h : ∑ w, d w = ∑ w, m w * c := by
    have e := double_count a (fun w => p.w w * f (w a))
    simp only [update_self] at e
    unfold d m
    rw [e,← sum_mul,double_count a p.w,p.total,mul_one]
    rfl
  have h₀ (w : A → X) : 0 ≤ m w := sum_nonneg fun x _ => p.nonneg _
  have hz' : 0 < m z := by
    have hh : p.w (update z a (z a)) ≤ m z :=
      single_le_sum (f := fun x => p.w (update z a x)) (fun _ _ => p.nonneg _) (mem_univ _)
    rw [update_eq_self] at hh
    exact hz.trans_le hh
  by_contra! hn
  apply h.le.not_gt
  refine sum_lt_sum (fun w _ => ?_) ⟨z,mem_univ _,hn z hz'⟩
  rcases (h₀ w).eq_or_lt with hw|hw
  · have hall (x) : p.w (update w a x) = 0 :=
      le_antisymm ((single_le_sum (f := fun t => p.w (update w a t))
        (fun _ _ => p.nonneg _) (mem_univ x)).trans_eq hw.symm) (p.nonneg _)
    simp [← hw,d,hall]
  exact (hn w hw).le

/-- The minimum unary cost over legal unit vectors is at most its expectation. -/
theorem select_vector (hp : admissible p a S) (f : X → ℝ) :
    ∃ u ∈ S, unit u ∧ ∑ x, ‖u x‖^2 * f x ≤ p.mean fun z => f (z a) := by
  obtain ⟨w,hm,h⟩ := slice_small p a f
  obtain ⟨u,hu,he⟩ := hp w
  let m := ∑ x, p.w (update w a x)
  let c := (Real.sqrt m)⁻¹
  have ha : ∀ x, ‖((c : ℂ) • u) x‖^2 = m⁻¹ * p.w (update w a x) := by
    intro x
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,c,inv_pow,Real.sq_sqrt (show 0 ≤ m from hm.le),he]
  refine ⟨(c : ℂ) • u, S.smul_mem _ hu,?_,?_⟩
  · simp only [unit,ha,←mul_sum]
    exact inv_mul_cancel₀ hm.ne'
  simp only [ha,mul_assoc,←mul_sum]
  exact (inv_mul_le_iff₀ hm).mpr h

end TruthMines.Results.LiftComposition
