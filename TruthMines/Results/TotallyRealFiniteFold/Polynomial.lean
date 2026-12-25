module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.FunProp

/-!
# Polynomial functions on tuples

A semantic wrapper around multivariate polynomials keeps changes of the
input and witness indices out of the arithmetic proofs.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open MvPolynomial

variable {α β ι : Type*} {R : Type*} [CommRing R]

def PolyFn (f : (α → R) → R) : Prop :=
  ∃ p : MvPolynomial α R, ∀ x, eval x p = f x

attribute [fun_prop] PolyFn

namespace PolyFn

variable {f g : (α → R) → R}

@[fun_prop] theorem const (r : R) : PolyFn (fun _ : α → R => r) :=
  ⟨C r, fun _ => eval_C r⟩

@[fun_prop] theorem proj (i : α) : PolyFn (fun x : α → R => x i) :=
  ⟨X i, fun _ => eval_X _⟩

@[fun_prop] theorem add (hf : PolyFn f) (hg : PolyFn g) : PolyFn (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by rw [map_add, hp, hq]⟩

@[fun_prop] theorem sub (hf : PolyFn f) (hg : PolyFn g) : PolyFn (fun x => f x - g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun x => by rw [map_sub, hp, hq]⟩

@[fun_prop] theorem mul (hf : PolyFn f) (hg : PolyFn g) : PolyFn (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x => by rw [map_mul, hp, hq]⟩

@[fun_prop] theorem pow (hf : PolyFn f) (n : ℕ) : PolyFn (fun x => f x ^ n) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ n, fun x => by rw [map_pow, hp]⟩

@[fun_prop] theorem sum [Fintype ι] {h : ι → (α → R) → R}
    (hh : ∀ i, PolyFn (h i)) : PolyFn (fun x => ∑ i, h i x) := by
  choose p hp using hh
  exact ⟨∑ i, p i, fun x => by simp [map_sum, hp]⟩

theorem eval_comp {g : (β → R) → α → R} (hg : ∀ i, PolyFn (fun x => g x i))
    (p : MvPolynomial α R) : PolyFn (fun x => eval (g x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (const (α := β) a)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (hg i)

theorem comp (hf : PolyFn f) {u : (β → R) → α → R}
    (hu : ∀ i, PolyFn (fun x => u x i)) : PolyFn (fun x => f (u x)) := by
  obtain ⟨p, hp⟩ := hf
  simpa only [hp] using eval_comp hu p

theorem reindex (hf : PolyFn f) (i : α → β) : PolyFn (fun x => f (x ∘ i)) :=
  hf.comp fun a => proj (i a)

end PolyFn

end TruthMines.Results.TotallyRealFiniteFold
