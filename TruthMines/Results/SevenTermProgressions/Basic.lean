module

public import Mathlib.Data.Int.Interval
public import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seven observations and integer words

All sequences in this package are tested at indices zero through six.
Degree bounds are expressed by vanishing finite differences, allowing
repeated observations.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions

abbrev Seq := ℕ → ℤ

def d2 (f : Seq) (i : ℕ) : ℤ := f i - 2 * f (i+1) + f (i+2)

def d3 (f : Seq) (i : ℕ) : ℤ := -f i + 3 * f (i+1) - 3 * f (i+2) + f (i+3)

def d4 (f : Seq) (i : ℕ) : ℤ :=
  f i - 4 * f (i+1) + 6 * f (i+2) - 4 * f (i+3) + f (i+4)

def d5 (f : Seq) (i : ℕ) : ℤ :=
  -f i + 5 * f (i+1) - 10 * f (i+2) + 10 * f (i+3) - 5 * f (i+4) + f (i+5)

def Linear (f : Seq) : Prop := ∀ i < 5, d2 f i = 0

def Quadratic (f : Seq) : Prop := ∀ i < 4, d3 f i = 0

def Quartic (f : Seq) : Prop := ∀ i < 2, d5 f i = 0

def InSet (A : Finset ℤ) (f : Seq) : Prop := ∀ i < 7, f i ∈ A

def NoLinear (A : Finset ℤ) : Prop :=
  ∀ f : Seq, InSet A f → Linear f → f 0 = f 1

/-- Only quadratics with nonzero second difference are needed at this stage. -/
def NoQuadratic (A : Finset ℤ) : Prop :=
  ∀ f : Seq, InSet A f → Quadratic f → d2 f 0 = 0

def NoQuartic (A : Finset ℤ) : Prop :=
  ∀ f : Seq, InSet A f → Quartic f → d4 f 0 = 0

def digit (q : ℤ) (j : ℕ) (x : ℤ) : ℤ := x / q^j % q

def words (q : ℤ) (S : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | d+1 => (S ×ˢ words q S d).image (fun p => p.1 + q * p.2)

variable {q x : ℤ} {S : Finset ℤ} {d : ℕ}

theorem mem_words_succ : x ∈ words q S (d+1) ↔
    ∃ a ∈ S, ∃ b ∈ words q S d, a + q*b = x := by
  simp [words]
  aesop

theorem low_high (hq : 0 < q) (hS : S ⊆ Ico 0 q) (hx : x ∈ words q S (d+1)) :
    x % q ∈ S ∧ x / q ∈ words q S d := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_words_succ.mp hx
  obtain ⟨ha₀, ha₁⟩ := mem_Ico.mp (hS ha)
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha₀ ha₁,
    Int.add_mul_ediv_left _ _ hq.ne', Int.ediv_eq_zero_of_lt ha₀ ha₁, zero_add]
  exact ⟨ha, hb⟩

theorem words_bound (hq : 0 < q) (hS : S ⊆ Ico 0 q) :
    words q S d ⊆ Ico 0 (q^d) := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_words_succ.mp hx
    obtain ⟨ha₀, ha₁⟩ := mem_Ico.mp (hS ha)
    obtain ⟨hb₀, hb₁⟩ := mem_Ico.mp (ih hb)
    rw [mem_Ico, pow_succ']
    have hh := mul_le_mul_of_nonneg_left
      (show b+1 ≤ q^d by omega) hq.le
    exact ⟨by positivity, by linarith⟩

theorem words_card (hq : 0 < q) (hS : S ⊆ Ico 0 q) :
    #(words q S d) = #S ^ d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words, card_image_iff.mpr _, card_product, ih, pow_succ']
    rintro ⟨a,b⟩ hab ⟨c,e⟩ hce h
    obtain ⟨ha₀,ha₁⟩ := mem_Ico.mp (hS (mem_product.mp hab).1)
    obtain ⟨hc₀,hc₁⟩ := mem_Ico.mp (hS (mem_product.mp hce).1)
    change a + q*b = c + q*e at h
    have H := congrArg (· % q) h
    simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha₀ ha₁,
      Int.emod_eq_of_lt hc₀ hc₁] at H
    subst c
    exact Prod.ext rfl (mul_left_cancel₀ hq.ne' (add_left_cancel h))

theorem words_digit (hq : 0 < q) (hS : S ⊆ Ico 0 q) (hx : x ∈ words q S d)
    {j : ℕ} (hj : j < d) : digit q j x ∈ S := by
  induction d generalizing j x with
  | zero => omega
  | succ d ih =>
    obtain ⟨h,hh⟩ := low_high hq hS hx
    cases j with
    | zero => simpa [digit] using h
    | succ j =>
      have t := ih hh (show j < d by omega)
      simpa [digit, pow_succ', Int.ediv_ediv, not_lt.mpr hq.le] using t

/-- An exact denominator form of the averaging bound. -/
theorem large_fiber {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    (f : α → β) (hb : B.Nonempty) (hf : ∀ a ∈ A, f a ∈ B) :
    ∃ b ∈ B, #A ≤ #B * #{a ∈ A | f a = b} := by
  obtain ⟨b,hb',h⟩ := B.exists_max_image (fun b => #{a ∈ A | f a = b}) hb
  refine ⟨b,hb',?_⟩
  have H := card_le_mul_card_image_of_maps_to hf _ h
  rwa [mul_comm] at H

end TruthMines.Results.SevenTermProgressions
