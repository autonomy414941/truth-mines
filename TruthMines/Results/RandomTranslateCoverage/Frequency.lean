module

public import TruthMines.Results.RandomTranslateCoverage.Representatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting failures on products and finite unions
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real
open scoped BigOperators Pointwise

noncomputable section

variable {α β ι : Type*} [Fintype α] [Fintype β] {ε δ : ℝ} {P Q : α → Prop}

/-- At most an ε fraction of the finite sample space violates P. -/
def Typically (P : α → Prop) (ε : ℝ) : Prop :=
  ∀ bad : Finset α, (∀ a ∈ bad, ¬ P a) →
    (bad.card : ℝ) ≤ Fintype.card α * ε

lemma Typically.trivial (h : ∀ a, P a) (he : 0 ≤ ε) : Typically P ε := by
  intro bad hb
  rw [eq_empty_iff_forall_notMem.mpr (fun x hx => hb x hx (h x)), card_empty, Nat.cast_zero]
  positivity

lemma Typically.mono (hp : Typically P ε) (h : ∀ a, P a → Q a) : Typically Q ε :=
  fun bad hb => hp bad (fun a ha hpa => hb a ha (h a hpa))

lemma Typically.weaken (hp : Typically P ε) (h : ε ≤ δ) : Typically P δ :=
  fun bad hb => (hp bad hb).trans (mul_le_mul_of_nonneg_left h (by positivity))

lemma Typically.and (hp : Typically P ε) (hq : Typically Q δ) :
    Typically (fun x => P x ∧ Q x) (ε + δ) := by
  classical
  intro bad hb
  rw [← card_filter_add_card_filter_not (s := bad) P, Nat.cast_add, mul_add, add_comm]
  exact add_le_add (hp _ (fun x hx => (mem_filter.mp hx).2)) (hq _ (fun x hx h =>
    hb x (mem_filter.mp hx).1 ⟨(mem_filter.mp hx).2, h⟩))

lemma Typically.all (I : Finset ι) {p : ι → α → Prop} (h : ∀ i ∈ I, Typically (p i) ε) :
    Typically (fun x => ∀ i ∈ I, p i x) (I.card * ε) := by
  classical
  intro bad hb
  let D i := bad.filter fun x => ¬ p i x
  have hh : bad ⊆ I.biUnion D := by
    intro x hx
    by_contra hn
    exact hb x hx fun i hi => by
      by_contra hg
      exact hn (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hx, hg⟩⟩)
  apply (Nat.cast_le.mpr ((card_le_card hh).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (s := I) fun i hi =>
    h i hi (D i) (fun _ hx => (mem_filter.mp hx).2)).trans_eq
  rw [sum_const, nsmul_eq_mul, mul_left_comm]

lemma Typically.pull (e : α ≃ β) {p : β → Prop} (h : Typically p ε) :
    Typically (fun x => p (e x)) ε := by
  classical
  intro bad hb
  have ht := h (bad.image e) (by
    intro b hb'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb'
    exact hb x hx)
  rwa [card_image_of_injective _ e.injective, ← Fintype.card_congr e] at ht

/-- Average the conditional error before introducing any restriction on
the outside coordinates. -/
lemma Typically.fiber {p : α → β → Prop} (h : ∀ x, Typically (p x) ε) :
    Typically (fun z : α × β => p z.1 z.2) ε := by
  classical
  intro bad hb
  let D (x : α) := univ.filter fun y => (x,y) ∈ bad
  let E (x : α) := (D x).image (Prod.mk x)
  have hh : bad ⊆ univ.biUnion E := by
    rintro ⟨x,y⟩ hz
    exact mem_biUnion.mpr ⟨x, mem_univ _, mem_image.mpr
      ⟨y, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hh).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  have he (x : α) : ((E x).card : ℝ) ≤ Fintype.card β * ε :=
    (Nat.cast_le.mpr card_image_le).trans
      (h x (D x) (fun y hy => hb (x,y) (mem_filter.mp hy).2))
  apply (sum_le_sum (s := univ) fun x _ => he x).trans_eq
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul, mul_assoc]

lemma Typically.left {p : α → β → Prop} (h : ∀ y, Typically (fun x => p x y) ε) :
    Typically (fun z : α × β => p z.1 z.2) ε :=
  Typically.pull (Equiv.prodComm α β) (Typically.fiber (p := fun y x => p x y) h)

variable {N : ℕ} [NeZero N]

abbrev Word (N n : ℕ) := Fin n → ZMod N

lemma word_size (n : ℕ) : (Fintype.card (Word N n) : ℝ) = (N : ℝ) ^ n := by
  simp [Word, ZMod.card]


omit [NeZero N] in
lemma cons_rows {n : ℕ} (a : ZMod N) (x : Word N n) :
    univ.image (Fin.cons a x : Word N (n+1)) = insert a (univ.image x) := by
  ext b
  simp [Fin.exists_fin_succ, eq_comm]

omit [NeZero N] in
lemma append_rows {n s : ℕ} (x : Word N n) (y : Word N s) :
    univ.image (Fin.append x y) = univ.image x ∪ univ.image y := by
  ext b
  simp only [mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i, (Fin.append_left ..).symm⟩
    | right i => exact Or.inr ⟨i, (Fin.append_right ..).symm⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_, Fin.append_left x y i⟩
    · exact ⟨_, Fin.append_right x y i⟩

omit [NeZero N] in
lemma word_card {n : ℕ} {x : Word N n} (hx : Function.Injective x) :
    (univ.image x).card = n := by rw [card_image_of_injective _ hx, card_univ, Fintype.card_fin]

omit [NeZero N] in
lemma append_inj {n s : ℕ} {x : Word N n} {y : Word N s}
    (h : Function.Injective (Fin.append x y)) :
    Function.Injective x ∧ Function.Injective y ∧ Disjoint (univ.image x) (univ.image y) := by
  have hx : Function.Injective x := by
    intro i j he
    have hh := h (show Fin.append x y (Fin.castAdd s i) = Fin.append x y (Fin.castAdd s j)
      by simpa using he)
    simpa using hh
  have hy : Function.Injective y := by
    intro i j he
    have hh := h (show Fin.append x y (Fin.natAdd n i) = Fin.append x y (Fin.natAdd n j)
      by simpa using he)
    simpa using hh
  refine ⟨hx, hy, ?_⟩
  have ht := word_card h
  rw [append_rows] at ht
  exact card_union_eq_card_add_card.mp (by rw [ht, word_card hx, word_card hy])

end

end TruthMines.Results.RandomTranslateCoverage
