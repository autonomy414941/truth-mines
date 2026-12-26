module

public import TruthMines.Results.FixedOrderBases.Projection

/-! # Simultaneous shears for the first and auxiliary rows and the full matrix -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T J : Type} [Fintype J]

/-- Row none is first, some none is delayed, some (some i) is auxiliary. -/
abbrev AllRows (J : Type) := Option (Option J)
abbrev Family (T J : Type) := T → AllRows J → ℤ

def front (d : Family T J) : T → Option J → ℤ :=
  fun t i => d t (i.map some)

def aux (d : Family T J) := tail (front d)

structure Prepared (d : Family T J) : Prop where
  all : Ready d
  front : Ready (FixedOrderBases.front d)

omit [Fintype J] in
lemma front_adjoin (d : Family T J) :
    front (adjoinFirst d) = adjoinFirst (front d) := by
  ext (_ | l) (_ | i) <;> rfl

omit [Fintype J] in
lemma front_shear (d : Family T J) (D : ℤ) (u : Option J → ℤ) :
    front (shear d D u) = shear (front d) D (u ∘ some) := by
  ext l (_ | i) <;> rfl

theorem Prepared.comp {S : Type} {d : Family T J} (h : Prepared d) (f : S ↪ T) :
    Prepared (d ∘ f) := ⟨h.all.comp f, h.front.comp f⟩

variable [Fintype T]

private theorem avoid_both (d : Family T J) {D : ℤ} (hD : D ≠ 0) :
    ∃ u : Option J → ℤ, (∀ f, pole D u ∉ wall d f) ∧
      ∀ f, pole D (u ∘ some) ∉ wall (front d) f := by
  let bad (p : (Option J ↪ T) ⊕ (J ↪ T)) (u : Option J → ℤ) :=
    Sum.elim (fun f => pole D u ∈ wall d f)
      (fun f => pole D (u ∘ some) ∈ wall (front d) f) p
  let line (x y : Option J → ℤ) (n : ℕ) := x + (n : ℤ) • (y - x)
  have he (p) : ∃ u, ¬bad p u := by
    rcases p with f | f
    · exact pole_exists d f hD
    · obtain ⟨v, hv⟩ := pole_exists (front d) f hD
      exact ⟨fun i => i.elim 0 v, hv⟩
  have ht (p x y a b) (h : a ≠ b) (ha : bad p (line x y a)) (hb : bad p (line x y b)) :
      bad p x ∧ bad p y := by
    rcases p with f | f
    · change pole D _ ∈ wall d f at ha hb
      unfold line at ha hb
      rw [pole_line] at ha hb
      exact two_mem _ _ _ h ha hb
    · have hline (n) : (line x y n ∘ some) = x ∘ some + (n : ℤ) • (y ∘ some - x ∘ some) := rfl
      change pole D (line x y a ∘ some) ∈ wall (front d) f at ha
      change pole D (line x y b ∘ some) ∈ wall (front d) f at hb
      rw [hline, pole_line] at ha hb
      exact two_mem _ _ _ h ha hb
  obtain ⟨u, hu⟩ := avoid bad line ht he
  exact ⟨u, fun f => hu (.inl f), fun f => hu (.inr f)⟩

theorem prepare {d : Family T J} (ha : Balanced d) (hf : Balanced (front d))
    (ht : Fintype.card J < Fintype.card T) :
    ∃ d' : Family T J, Prepared d' ∧ ∀ l, d l none = 0 → d' l = d l := by
  let A (f : AllRows J ↪ T) := (columns d f).det
  let B (f : Option J ↪ T) := (columns (front d) f).det
  let D := (∏ f, A f) * (∏ f, B f)
  have hD : D ≠ 0 := mul_ne_zero (prod_ne_zero_iff.mpr fun f _ => ha.full.det f)
    (prod_ne_zero_iff.mpr fun f _ => hf.full.det f)
  obtain ⟨u, hu, hv⟩ := avoid_both d hD
  refine ⟨shear d D u, ⟨?_, ?_⟩, shear_zero d D u⟩
  · have hd (f) : (columns d f).det ∣ D :=
      dvd_mul_of_dvd_left (dvd_prod_of_mem A (mem_univ f)) _
    refine ⟨shear_balanced ha hd u, fun f => project_free f ?_ D u (hu f)⟩
    intro x hx
    exact hf.full f x fun i => hx (i.map some)
  · rw [front_shear]
    have hd (f) : (columns (front d) f).det ∣ D :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem B (mem_univ f)) _
    exact ⟨shear_balanced hf hd _, fun f =>
      project_free f (full_extend hf.full ht f) D _ (hv f)⟩

end TruthMines.Results.FixedOrderBases
