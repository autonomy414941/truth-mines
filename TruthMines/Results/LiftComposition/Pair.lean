module

public import TruthMines.Results.LiftComposition.Statement.Graphs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exchange errors and a comparison inequality along paths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V]

/-- Amplitudes on a finite collection of registers with alphabet D. -/
abbrev Vector (V D : Type) := (V → D) → ℂ

/-- Set the diagonal to zero when comparing different interaction graphs. -/
def loss (w : Vector V D) (a b : V) : ℝ :=
  if a = b then 0 else (∑ x, ‖w x + w (x ∘ Equiv.swap a b)‖^2) / 4

theorem loss_nonneg (w : Vector V D) (a b : V) : 0 ≤ loss w a b := by
  unfold loss
  split <;> positivity

theorem loss_symm (w : Vector V D) (a b : V) : loss w a b = loss w b a := by
  unfold loss
  by_cases h : a = b
  · subst b; rfl
  rw [ite_eq_right h, ite_eq_right (Ne.symm h), Equiv.swap_comm a b]

/-- Exchange a chosen coordinate and a separate copy of the alphabet. -/
def toggle (a : V) : Equiv.Perm ((V → D) × D) :=
  Function.Involutive.toPerm (fun p => (Function.update p.1 a p.2, p.1 a)) (by
    intro p
    simp [Function.update_idem, Function.update_eq_self])

theorem relabel (σ : Equiv.Perm V) (f : (V → D) → ℝ) :
    ∑ x, f (x ∘ σ) = ∑ x, f x :=
  Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl D)) f

private theorem scalar_path (a b c d : ℂ) :
    ‖a+d‖^2 ≤ 3 * (‖a+b‖^2 + ‖b+c‖^2 + ‖c+d‖^2) := by
  have h : ‖a+d‖ ≤ ‖a+b‖ + ‖b+c‖ + ‖c+d‖ := by
    calc
      _ = ‖((a+b) - (b+c)) + (c+d)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le ..).trans (add_le_add_left (norm_sub_le ..) _)
  have l := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a+b‖ - ‖b+c‖), sq_nonneg (‖a+b‖ - ‖c+d‖),
    sq_nonneg (‖b+c‖ - ‖c+d‖)]

/-- Route one transposition using the word (a b)(b c)(a b). -/
theorem loss_path (w : Vector V D) (a b c : V) :
    loss w a c ≤ 6 * loss w a b + 3 * loss w b c := by
  by_cases h : a = c
  · simpa [loss, h] using add_nonneg
      (mul_nonneg (show (0:ℝ) ≤ 6 by norm_num) (loss_nonneg w a b))
      (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (loss_nonneg w b c))
  by_cases h₁ : a = b
  · subst b
    linarith [loss_nonneg w a a, loss_nonneg w a c]
  by_cases h₂ : b = c
  · subst b
    linarith [loss_nonneg w c c, loss_nonneg w a c]
  let p := Equiv.swap a b
  let q := Equiv.swap b c
  have he (x : V → D) : x ∘ Equiv.swap a c = ((x ∘ p) ∘ q) ∘ p := by
    have hh := Equiv.swap_mul_swap_mul_swap (x := c) (y := b) (z := a) (Ne.symm h₂) (Ne.symm h)
    rw [Equiv.swap_comm b a, Equiv.swap_comm c b] at hh
    rw [← hh]
    rfl
  let f := fun x => ‖w x + w (x ∘ p)‖^2
  let g := fun x => ‖w x + w (x ∘ q)‖^2
  have hl : ∑ x, ‖w x + w (x ∘ Equiv.swap a c)‖^2 ≤
      ∑ x, 3 * (f x + g (x ∘ p) + f ((x ∘ p) ∘ q)) := by
    apply sum_le_sum
    intro x _
    rw [he]
    exact scalar_path (w x) (w (x ∘ p)) (w ((x ∘ p) ∘ q)) _
  rw [← mul_sum, sum_add_distrib,sum_add_distrib,relabel p g,
    relabel p (fun x => f (x ∘ q)), relabel q f] at hl
  simp only [loss, h, h₁,h₂,↓reduceIte]
  unfold f g p q at hl
  linarith

end TruthMines.Results.LiftComposition
