module

public import TruthMines.Results.LiftComposition.Shadow
public import TruthMines.Results.LiftComposition.Analysis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Resolving selected matrix entries and identities on all spectator qubits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace Frame
open scoped ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {k : ℕ}

private theorem select_product (p : Fin k → A) (hp : Function.Injective p)
    (f : A → B → ℂ) (g : Fin k → B → ℂ) :
    (∑ w : A → B, (∏ a, f a (w a)) * ∏ i, g i (w (p i))) =
    (∏ a ∈ univ \ (univ.image p), ∑ b, f a b) *
      ∏ i, ∑ b, f (p i) b * g i b := by
  let u := fun a b => ∏ i, if a = p i then g i b else 1
  let v := fun a b => f a b * u a b
  have hv (w : A → B) : (∏ a, v a (w a)) =
      (∏ a, f a (w a)) * ∏ i, g i (w (p i)) := by
    unfold v u
    rw [prod_mul_distrib,prod_comm]
    simp only [Fintype.prod_ite_eq']
  simp_rw [← hv]
  rw [← Fintype.prod_sum v, ← prod_sdiff (subset_univ (univ.image p)),prod_image hp.injOn]
  congr 1
  · refine prod_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
    have h (i) : a ≠ p i :=
      fun e => (mem_sdiff.mp ha).2 (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
    simp [v,u,h]
  exact prod_congr rfl fun i _ => sum_congr rfl fun b _ => by simp [v,u,hp.eq_iff]

private theorem site_entries (p : Fin k → A) (hp : Function.Injective p)
    (x y : A → Bool) (i j : Bits k) :
    (∑ w : A → Outcome,
      (∏ a, star (row (w a) (x a)) * row (w a) (y a)) *
      ∏ l, dual (w (p l)) (i l) (j l)) =
    (if ∀ a ∉ Set.range p, x a = y a then (1:ℂ) else 0) *
      if x ∘ p = i ∧ y ∘ p = j then 1 else 0 := by
  rw [select_product p hp (fun a b => star (row b (x a)) * row b (y a))
    (fun l b => dual b (i l) (j l))]
  simp only [iso,resolve_one,prod_boole,mem_univ,true_implies]
  simp [funext_iff,Set.mem_range,forall_and]

/-- The lifted diagonal reconstruction is the actual operator on the indicated
qubits tensored with identity on the complement, tested on every basis pair. -/
theorem reconstruction (p : Fin k → A) (hp : Function.Injective p)
    {E : Matrix (Bits k) (Bits k) ℂ} (hE : E.PosSemidef) (x y : A → Bool) :
    (∑ w : A → Outcome,
      (∏ a, star (row (w a) (x a)) * row (w a) (y a)) * ↑(score E (w ∘ p))) =
    if ∀ a ∉ Set.range p, x a = y a then E (x ∘ p) (y ∘ p) else 0 := by
  have h : (∑ w : A → Outcome,
      (∏ a, star (row (w a) (x a)) * row (w a) (y a)) * ↑(score E (w ∘ p))) =
      ∑ i, ∑ j, E i j * ∑ w : A → Outcome,
        (∏ a, star (row (w a) (x a)) * row (w a) (y a)) *
        ∏ l, dual (w (p l)) (i l) (j l) := by
    simp only [score_eq hE,mul_sum,Function.comp_apply]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun _ _ => mul_left_comm ..
  rw [h]
  simp_rw [site_entries p hp]
  split
  · simp [ite_and,mul_ite]
  simp

end Frame

end TruthMines.Results.LiftComposition
