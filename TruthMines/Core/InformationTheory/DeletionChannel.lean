module

public import TruthMines.Core.InformationTheory.FiniteProductInformation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Induction

/-!
# Exact inversion of independent deletion

The retained subsequence is obtained from an independent Boolean mask with
the finite probability law `Law.iid`. Its complex expectation is the pair
of real expectations. The triangular inverse on arbitrary source functionals
recovers the source exactly in expectation when retention probability is
positive; zero deletion mass is allowed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.DeletionChannel

open Finset

variable {α : Type}

/-- Keep exactly the entries selected by a mask of the input length,
preserving their order. -/
def masked (x : List α) (m : Fin x.length → Bool) : List α :=
  ((List.ofFn m).zip x).filterMap fun ba => if ba.1 then some ba.2 else none

@[simp] theorem masked_nil (m : Fin (List.nil : List α).length → Bool) :
    masked [] m = [] := by
  simp [masked]

@[simp] theorem masked_cons (a : α) (x : List α) (b : Bool) (m : Fin x.length → Bool) :
    masked (a :: x) (Fin.cons b m) = if b then a :: masked x m else masked x m := by
  cases b <;> simp [masked, List.ofFn_succ]

/-- Expectation of an ordinary deletion trace, under the existing iid finite law.
The weight at `false` is deletion, and the weight at `true` retention. -/
def mean (p : Law Bool) (x : List α) (f : List α → ℝ) : ℝ :=
  (p.iid x.length).mean (fun m => f (masked x m))

@[simp] theorem mean_nil (p : Law Bool) (f : List α → ℝ) : mean p [] f = f [] := by
  simp [mean]

theorem mean_cons (p : Law Bool) (x : List α) (a : α) (f : List α → ℝ) :
    mean p (a :: x) f = p.w false * mean p x f +
      p.w true * mean p x (fun y => f (a :: y)) := by
  change (p.iid (x.length + 1)).mean (fun m => f (masked (a :: x) m)) =
    p.w false * (p.iid x.length).mean (fun m => f (masked x m)) +
      p.w true * (p.iid x.length).mean (fun m => f (a :: masked x m))
  rw [Law.iid_step, Law.mean]
  simp [add_comm]

/-- Real and imaginary expectations of a complex test of the retained list. -/
def complexMean (p : Law Bool) (x : List α) (f : List α → ℂ) : ℂ :=
  ⟨mean p x (fun y => (f y).re), mean p x (fun y => (f y).im)⟩

@[simp] theorem complexMean_nil (p : Law Bool) (f : List α → ℂ) :
    complexMean p [] f = f [] := by
  apply Complex.ext <;> simp [complexMean]

theorem complexMean_cons (p : Law Bool) (x : List α) (a : α) (f : List α → ℂ) :
    complexMean p (a :: x) f = p.w false * complexMean p x f +
      p.w true * complexMean p x (fun y => f (a :: y)) := by
  apply Complex.ext <;> simp [complexMean, mean_cons]

theorem complexMean_append_singleton (p : Law Bool) (x : List α) (a : α)
    (f : List α → ℂ) :
    complexMean p (x ++ [a]) f = complexMean p x
      (fun y => p.w false * f y + p.w true * f (y ++ [a])) := by
  induction x generalizing f with
  | nil => simp [complexMean_cons]
  | cons b x ih => simp only [List.cons_append, complexMean_cons, ih]

/-- Triangular inverse of the independent deletion channel, on arbitrary
complex functionals of finite words. -/
def inverseTest (p : Law Bool) (f : List α → ℂ) (x : List α) : ℂ :=
  List.reverseRec (motive := fun _ : List α => (List α → ℂ) → ℂ) (fun g => g [])
    (fun _ b h g => (h (fun l => g (l ++ [b])) - p.w false * h g) / p.w true) x f

@[simp] theorem inverse_nil (p : Law Bool) (f : List α → ℂ) :
    inverseTest p f [] = f [] := by simp [inverseTest]

theorem inverse_append (p : Law Bool) (f : List α → ℂ) (x : List α) (a : α) :
    inverseTest p f (x ++ [a]) =
      (inverseTest p (fun y => f (y ++ [a])) x - p.w false * inverseTest p f x) /
        p.w true := by
  simp [inverseTest]

theorem inverse_mix (p : Law Bool) (f g : List α → ℂ) (x : List α) (c d : ℂ) :
    inverseTest p (fun y => c * f y + d * g y) x =
      c * inverseTest p f x + d * inverseTest p g x := by
  induction x using List.reverseRecOn generalizing f g with
  | nil => simp
  | append_singleton x b ih =>
    rw [inverse_append, ih (fun l => f (l ++ [b])) (fun l => g (l ++ [b])),
      ih, inverse_append, inverse_append]
    ring

/-- A constant test needs no correction, since the two mask masses sum to one. -/
theorem inverse_const (p : Law Bool) (hp : 0 < p.w true) (c : ℂ) (x : List α) :
    inverseTest p (fun _ => c) x = c := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    rw [inverse_append, ih]
    have hs : p.w false + p.w true = 1 := by simpa [add_comm] using p.total
    have hs' : (p.w false : ℂ) + p.w true = 1 := by exact_mod_cast hs
    apply (div_eq_iff (Complex.ofReal_ne_zero.mpr hp.ne')).mpr
    linear_combination -c * hs'

/-- Every source test is recovered in expectation from its exact inverse
test under independent deletion, with positive retention probability. -/
theorem inverse_unbiased (p : Law Bool) (hp : 0 < p.w true)
    (f : List α → ℂ) (x : List α) :
    complexMean p x (inverseTest p f) = f x := by
  induction x using List.reverseRecOn generalizing f with
  | nil => simp
  | append_singleton x b ih =>
    rw [complexMean_append_singleton]
    have hp' : (p.w true : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    simp_rw [inverse_append p f _ b, mul_div_cancel₀ _ hp', add_sub_cancel]
    exact ih (fun l => f (l ++ [b]))

end TruthMines.Core.InformationTheory.DeletionChannel
