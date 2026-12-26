module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite distributions through their expectations
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

variable {α β ι : Type*} {P : α → Prop} {R : β → Prop}

/-- Expectation of a random outcome satisfying P. Monotonicity only needs
to be checked on the support. We extract ordinary probability weights
on the finite set of outcomes in the final theorem. -/
structure Law (P : α → Prop) where
  E : (α → ℝ) → ℝ
  const (a : ℝ) : E (fun _ => a) = a
  add (f g : α → ℝ) : E (fun x => f x + g x) = E f + E g
  mul (a : ℝ) (f : α → ℝ) : E (fun x => a * f x) = a * E f
  mono {f g : α → ℝ} : (∀ x, P x → f x ≤ g x) → E f ≤ E g

namespace Law

variable (L : Law P)

theorem congr {f g : α → ℝ} (h : ∀ x, P x → f x = g x) : L.E f = L.E g :=
  le_antisymm (L.mono fun x hx => (h x hx).le) (L.mono fun x hx => (h x hx).ge)

theorem nn {f : α → ℝ} (h : ∀ x, P x → 0 ≤ f x) : 0 ≤ L.E f :=
  (L.const 0).ge.trans (L.mono h)

theorem sub (f g : α → ℝ) : L.E (fun x => f x - g x) = L.E f - L.E g := by
  have h := L.add (fun x => f x - g x) g
  simp only [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

theorem right (f : α → ℝ) (a : ℝ) : L.E (fun x => f x * a) = L.E f * a := by
  simp only [mul_comm _ a, L.mul]

theorem sum (s : Finset ι) (f : ι → α → ℝ) :
    L.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, L.E (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, L.const]
  | @insert i s hi ih => simp only [sum_insert hi, L.add, ih]

def point (x : α) (h : P x) : Law P where
  E f := f x
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono le := le x h

def map (f : α → β) (h : ∀ x, P x → R (f x)) : Law R where
  E g := L.E (fun x => g (f x))
  const := L.const
  add _ _ := L.add _ _
  mul _ _ := L.mul _ _
  mono le := L.mono fun x hx => le _ (h x hx)

def bind (K : α → Law R) : Law R where
  E f := L.E fun x => (K x).E f
  const a := by simp only [Law.const]
  add f g := by simp only [Law.add]
  mul a f := by simp only [Law.mul]
  mono le := L.mono fun x _ => (K x).mono le

def mix (M : Law P) (p : ℝ) (hn : 0 ≤ p) (hp : p ≤ 1) : Law P where
  E f := p * L.E f + (1-p) * M.E f
  const a := by rw [L.const, M.const]; ring
  add f g := by rw [L.add, M.add]; ring
  mul a f := by rw [L.mul, M.mul]; ring
  mono le := add_le_add (mul_le_mul_of_nonneg_left (L.mono le) hn)
    (mul_le_mul_of_nonneg_left (M.mono le) (sub_nonneg.mpr hp))

/-- Uniformly choose a tag, then sample the corresponding law. -/
def pool {s : Finset ι} (hs : s.Nonempty) (K : ∀ i ∈ s, Law P) : Law P where
  E f := (∑ i ∈ s.attach, (K i.1 i.2).E f) / #s
  const a := by
    have hc : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr hs
    simp only [Law.const, sum_const, card_attach, nsmul_eq_mul]
    field_simp
  add f g := by simp only [Law.add, sum_add_distrib, add_div]
  mul a f := by simp only [Law.mul, ← mul_sum, mul_div_assoc]
  mono le := div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => (K i.1 i.2).mono le) (by positivity)

theorem pool_le {s : Finset ι} {hs : s.Nonempty} {K : ∀ i ∈ s, Law P}
    {f : α → ℝ} {a : ℝ} (g : ι → ℝ)
    (le : ∀ i hi, (K i hi).E f ≤ g i) (tot : ∑ i ∈ s, g i ≤ a * #s) :
    (pool hs K).E f ≤ a := by
  have hc : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr hs
  refine (div_le_iff₀ hc).mpr ?_
  refine (sum_le_sum (s := s.attach) fun i _ => le i.1 i.2).trans ?_
  rwa [sum_attach]

theorem pool_eq {s : Finset ι} {hs : s.Nonempty} {K : ∀ i ∈ s, Law P}
    {f : α → ℝ} {a : ℝ} (eq : ∀ i hi, (K i hi).E f = a) :
    (pool hs K).E f = a := by
  have hc : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr hs
  simp only [pool, eq, sum_const, card_attach, nsmul_eq_mul]
  field_simp

end Law

end TruthMines.Results.CliqueFreeFractional
