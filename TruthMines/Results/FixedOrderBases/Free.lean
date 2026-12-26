module

public import TruthMines.Results.FixedOrderBases.IntegerDirections
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Independent integral columns, with one row or column singled out -/

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T R J : Type}

def Free [Fintype J] (d : T → R → ℤ) (f : J ↪ T) : Prop :=
  ∀ x : J → ℤ, (∀ i, ∑ j, d (f j) i * x j = 0) → x = 0

def Full [Fintype R] (d : T → R → ℤ) : Prop := ∀ f : R ↪ T, Free d f

def tail (d : T → Option R → ℤ) : T → R → ℤ := fun t i => d t (some i)

def atop (w : T → ℤ) (d : T → R → ℤ) : T → Option R → ℤ :=
  fun t i => i.elim (w t) (d t)

noncomputable def others (j : Option R) : R ↪ Option R :=
  Function.Embedding.some.trans (Equiv.swap none j).toEmbedding

lemma others_ne (j : Option R) (i : R) : others j i ≠ j := by
  change Equiv.swap none j (some i) ≠ j
  exact ((Equiv.swap none j).injective.ne (by simp : some i ≠ none)).trans_eq
    (Equiv.swap_apply_left ..)

section Finite
variable [Fintype R]

theorem free_iff [DecidableEq R] (d : T → R → ℤ) (f : R ↪ T) :
    Free d f ↔ (columns d f).det ≠ 0 := by
  rw [ne_eq, ← exists_mulVec_eq_zero_iff, not_exists]
  exact ⟨fun h x he => he.1 (h x fun i => congrFun he.2 i),
    fun h x hx => by_contra fun hn => h x ⟨hn, funext hx⟩⟩

theorem Full.det [DecidableEq R] {d : T → R → ℤ} (h : Full d) (f : R ↪ T) :
    (columns d f).det ≠ 0 := (free_iff d f).mp (h f)

theorem sum_others {M : Type} [AddCommMonoid M] (j : Option R) (g : Option R → M) :
    ∑ i, g i = g j + ∑ i, g (others j i) := by
  rw [← Equiv.sum_comp (Equiv.swap none j) g, Fintype.sum_option, Equiv.swap_apply_left]
  rfl

omit [Fintype R] in
theorem zero_others (j : Option R) {x : Option R → ℤ} (hj : x j = 0)
    (hh : ∀ i, x (others j i) = 0) : x = 0 := by
  ext a
  obtain ⟨_ | i, rfl⟩ := (Equiv.swap none j).surjective a
  · rw [Equiv.swap_apply_left]; exact hj
  · exact hh i

theorem full_extend [Fintype T] {d : T → Option R → ℤ}
    (hd : Full d) (ht : Fintype.card R < Fintype.card T) (f : R ↪ T) : Free d f := by
  have he : ¬Function.Surjective f :=
    fun h => ht.not_ge (Fintype.card_le_of_surjective f h)
  obtain ⟨a, ha⟩ := not_forall.mp he
  let g : Option R ↪ T :=
    ⟨fun i => i.elim a f, by
      rintro (_ | i) (_ | j) hij
      · rfl
      · exact False.elim (ha ⟨j, hij.symm⟩)
      · exact False.elim (ha ⟨i, hij⟩)
      · exact congrArg some (f.injective hij)⟩
  intro x hx
  have hh : (fun i : Option R => i.elim 0 x) = 0 := by
    apply hd g
    intro i
    rw [Fintype.sum_option]
    change d a i * 0 + (∑ j, d (f j) i * x j) = 0
    rw [mul_zero, zero_add, hx]
  exact funext fun i => congrFun hh (some i)

end Finite

theorem Full.comp [Fintype R] {d : T → R → ℤ} (h : Full d) (f : J ↪ T) :
    Full (d ∘ f) := fun g => h (g.trans f)

theorem just_some (f : R ↪ Option T) (h : ∀ i, f i ≠ none) :
    ∃ g : R ↪ T, ∀ i, f i = some (g i) := by
  choose g hg using fun i => Option.ne_none_iff_exists'.mp (h i)
  exact ⟨⟨g, fun i j he => f.injective (by rw [hg, hg, he])⟩, hg⟩

end TruthMines.Results.FixedOrderBases
