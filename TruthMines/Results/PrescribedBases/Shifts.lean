module

public import TruthMines.Results.PrescribedBases.Encoding

/-! # Separating a double point using a bounded choice of translations -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {h n : ℕ}

def shifts (h : ℕ) := 2*h + 2

private lemma choose_pair {X : Type} (f g : Fin (shifts h) → X) (hf : Function.Injective f)
    (hg : Function.Injective g) (hd : ∀ i j, f i = g i → f j = g j → i = j)
    (S : Finset X) (hs : S.card ≤ h) :
    ∃ i, f i ∉ S ∧ g i ∉ S ∧ f i ≠ g i := by
  let A := univ.filter fun i => f i ∈ S
  let B := univ.filter fun i => g i ∈ S
  let C := univ.filter fun i => f i = g i
  have ha : A.card ≤ h := (card_le_card_of_injOn f
    (fun _ hx => (mem_filter.mp hx).2) hf.injOn).trans hs
  have hb : B.card ≤ h := (card_le_card_of_injOn g
    (fun _ hx => (mem_filter.mp hx).2) hg.injOn).trans hs
  have hc : C.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    hd i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hh : (A ∪ B ∪ C).card ≤ h+h+1 := (card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ha hb)) hc)
  by_contra! hn
  have hu : univ ⊆ A ∪ B ∪ C := by
    intro i _
    by_cases h₁ : f i ∈ S
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h₁⟩))
    by_cases h₂ : g i ∈ S
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h₂⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hn i h₁ h₂⟩)
  have := (card_le_card hu).trans hh
  rw [card_univ, Fintype.card_fin, shifts] at this
  omega

def Replacements (h : ℕ) (A B : Finset (ZMod n)) :=
  ∀ x ∈ A, ∀ S : Finset (ZMod n), S.card ≤ h →
    ∃ y ∈ B, ∃ z ∈ B, y ∉ S ∧ z ∉ S ∧ y ≠ z ∧ y + z = x + x

theorem enrich [NeZero n] {A U V : Finset (ZMod n)} (hs : Split A U V)
    (hn : 2 * shifts h ≤ n) :
    ∃ B : Finset (ZMod n), A ⊆ B ∧ B.card ≤ A.card + shifts h * (U.card + V.card) ∧
      Replacements h A B := by
  let f (z : Fin (shifts h) × U) : ZMod n := z.2.val + z.2.val + z.1.val
  let g (z : Fin (shifts h) × V) : ZMod n := z.2.val + z.2.val - z.1.val
  refine ⟨A ∪ (outputs f ∪ outputs g), subset_union_left, ?_, ?_⟩
  · apply (card_union_le _ _).trans
    rw [mul_add]
    apply Nat.add_le_add_left
    apply (card_union_le _ _).trans
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
      Nat.add_le_add (card_outputs_le f) (card_outputs_le g)
  intro x hx S hS
  obtain ⟨u,hu,v,hv,rfl⟩ := hs x hx
  let a (i : Fin (shifts h)) := f (i,⟨u,hu⟩)
  let b (i : Fin (shifts h)) := g (i,⟨v,hv⟩)
  have hi {i j : Fin (shifts h)} (he : (i.val : ZMod n) = j.val) : i = j := by
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : i.val < n),
        ZMod.val_natCast_of_lt (by omega : j.val < n)] at hh
    exact Fin.ext hh
  have ha : Function.Injective a := fun _ _ he => hi (add_left_cancel he)
  have hb : Function.Injective b := fun _ _ he => hi (sub_right_injective he)
  have hd (i j) (hi : a i = b i) (hj : a j = b j) : i = j := by
    change u + u + i.val = v + v - i.val at hi
    change u + u + j.val = v + v - j.val at hj
    have he : ((2 * i.val : ℕ) : ZMod n) = ((2 * j.val : ℕ) : ZMod n) := by
      push_cast
      linear_combination hi - hj
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : 2 * i.val < n),
        ZMod.val_natCast_of_lt (by omega : 2 * j.val < n)] at hh
    exact Fin.ext (by omega)
  obtain ⟨i,hi,hj,hij⟩ := choose_pair a b ha hb hd S hS
  refine ⟨a i,mem_union_right _ (mem_union_left _ (mem_outputs.mpr ⟨_,rfl⟩)),
    b i,mem_union_right _ (mem_union_right _ (mem_outputs.mpr ⟨_,rfl⟩)),hi,hj,hij,?_⟩
  change u + u + i.val + (v + v - i.val) = u + v + (u + v)
  abel

end TruthMines.Results.PrescribedBases
