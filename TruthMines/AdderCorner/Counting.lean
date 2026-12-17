module

public import TruthMines.AdderCorner.Cube

/-!
# Weighted counting for the binary adder

The sum in the definition is in the natural numbers. Differences are
also injective, by swapping the two messages of the second user. Encode
a difference as a word of optional bits, keeping the second bit exactly
where it differs from the first bit.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Function Real TruthMines.Core.InformationTheory
open scoped Classical

variable {I A B : Type} (X : A → Word I) (Y : B → Word I)

def Decodes : Prop :=
  ∀ a b a' b', (∀ i, (X a i).toNat + (Y b i).toNat = (X a' i).toNat + (Y b' i).toNat) →
    a = a' ∧ b = b'

def diff (x y : Bool) : Option Bool := if x = y then none else some y

variable {X Y} (h : Decodes X Y)

include h

theorem Decodes.first [Nonempty B] : Injective X := by
  obtain ⟨b⟩ := ‹Nonempty B›
  exact fun a a' e ↦ (h a b a' b (by simp [e])).1

theorem Decodes.output :
    Injective (fun z : A × B ↦ fun i ↦ diff (X z.1 i) (Y z.2 i)) := by
  have swap : ∀ x y x' y' : Bool, diff x y = diff x' y' →
      x.toNat + y'.toNat = x'.toNat + y.toNat := by decide
  rintro ⟨a,b⟩ ⟨a',b'⟩ he
  obtain ⟨ha,hb⟩ := h a b' a' b fun i ↦ swap _ _ _ _ (congrFun he i)
  exact Prod.ext ha hb.symm

variable [Fintype I] [Fintype A] [Fintype B]

theorem Decodes.pack (w : I → Option Bool → ℝ) (hw : ∀ i z, 0 ≤ w i z)
    (c : ℝ) (hc : ∀ i, ∑ z, w i z = c) :
    (∑ a, ∑ b, ∏ i, w i (diff (X a i) (Y b i))) ≤ c ^ Fintype.card I := by
  let f := fun z : A × B ↦ fun i ↦ diff (X z.1 i) (Y z.2 i)
  let g := fun z : I → Option Bool ↦ ∏ i, w i (z i)
  have he : (∑ z, g z) = c ^ Fintype.card I := by
    unfold g
    rw [← Fintype.prod_sum w]
    simp [hc]
  rw [← he]
  refine Eq.trans_le ?_ (sum_le_univ_sum_of_nonneg (s := univ.image f)
    (f := g) (fun _ ↦ prod_nonneg fun i _ ↦ hw i _))
  rw [sum_image h.output.injOn,Fintype.sum_prod_type]

omit h [Fintype I] [Fintype B] in
theorem log_mean [Nonempty A] {f : A → ℝ} (hf : ∀ a, 0 < f a) {w : ℝ} (hs : ∑ a, f a ≤ w) :
    log (Fintype.card A) + (Law.uniform A).mean (fun a ↦ log (f a)) ≤ log w := by
  have hw := (sum_pos (fun a _ ↦ hf a) univ_nonempty).trans_le hs
  have hh := (Law.uniform A).gibbs (fun a ↦ f a / w)
    (fun a ↦ (div_pos (hf a) hw).le)
    (by simp only [div_eq_mul_inv,← sum_mul]; rw [← div_eq_mul_inv]; exact (div_le_one hw).mpr hs)
    (fun a _ ↦ div_pos (hf a) hw)
  have he : (fun a ↦ -log (f a / w)) = fun a ↦ log w - log (f a) := by
    funext a
    rw [log_div (hf a).ne' hw.ne',neg_sub]
  rw [he,Law.sub,Law.const,Law.entropy_uniform] at hh
  exact le_sub_iff_add_le.mp hh

end TruthMines.AdderCorner
