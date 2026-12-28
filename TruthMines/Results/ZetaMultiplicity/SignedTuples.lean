module

public import TruthMines.Results.ZetaMultiplicity.ProductCharacters

/-!
# Counting tuples with a free signed permutation orbit

In a group of odd order, appending one coordinate must avoid the
identity and both orientations of each previous coordinate.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Wreath

variable {X : Type} [Group X] {n : ℕ}

def turn (b : Bool) (x : X) := if b then x⁻¹ else x

def signed (x : Fin n → X) (p : Fin n × Bool) := turn p.2 (x p.1)

theorem signed_ne_one {x : Fin n → X} (hx : Function.Injective (signed x))
    (p : Fin n × Bool) : signed x p ≠ 1 := by
  rintro h
  have he : signed x (p.1,!p.2) = 1 := by
    rcases p with ⟨j,b⟩
    cases b <;> simp [signed, turn] at h ⊢ <;> exact h
  have := congrArg Prod.snd (hx (he.trans h.symm))
  simp at this

theorem signed_injective {x : Fin n → X} (hx : Function.Injective (signed x)) :
    Function.Injective (fun a : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      fun i => signed x (a.1 i, a.2 i)) := by
  rintro ⟨σ,b⟩ ⟨τ,c⟩ he
  have hl (i : Fin n) := hx (congrFun he i)
  exact Prod.ext (Equiv.ext (fun i => congrArg Prod.fst (hl i)))
    (funext fun i => congrArg Prod.snd (hl i))

variable [Fintype X]

def tuples (X : Type) [Group X] [Fintype X] (n : ℕ) : Finset (Fin n → X) :=
  univ.filter (fun x => Function.Injective (signed x))

theorem mem_tuples {x : Fin n → X} : x ∈ tuples X n ↔ Function.Injective (signed x) := by
  simp [tuples]

theorem tuples_support : tuples X n ⊆ support X n := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, fun i => signed_ne_one (mem_tuples.mp hx) (i,false)⟩

theorem tuples_stable (x : Fin n → X) (hx : x ∈ tuples X n) (y : Fin n → X)
    (hy : Subgroup.zpowers y = Subgroup.zpowers x) : y ∈ tuples X n := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp
    (show x ∈ Subgroup.zpowers y by rw [hy]; exact Subgroup.mem_zpowers _)
  have he (p : Fin n × Bool) : signed (y^k) p = (signed y p)^k := by
    rcases p with ⟨j,b⟩
    cases b <;> simp [signed, turn]
  exact mem_tuples.mpr fun p q h => mem_tuples.mp hx (by rw [he, he, h])

omit [Fintype X] in
theorem turn_injective (ho : Odd (Nat.card X)) {a : X} (ha : a ≠ 1) :
    Function.Injective (fun b => turn b a) := by
  have hn : a ≠ a⁻¹ := by
    intro he
    have hu : orderOf a = 2 := orderOf_eq_prime (by rw [sq, mul_eq_one_iff_eq_inv]; exact he) ha
    have hd := orderOf_dvd_natCard a
    rw [hu] at hd
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
  rintro (_|_) (_|_) he <;> simp [turn, hn, Ne.symm hn] at he ⊢

theorem tuples_join (ho : Odd (Nat.card X)) (a : X) (x : Fin n → X) :
    Function.Injective (signed (join X n (a,x))) ↔
      a ∉ insert 1 (univ.image (signed x)) ∧ x ∈ tuples X n := by
  have h0 (b : Bool) : signed (join X n (a,x)) (0,b) = turn b a := by
    simp [signed, join, Fin.consEquiv_apply]
  have hs (i : Fin n) (b : Bool) : signed (join X n (a,x)) (i.succ,b) = signed x (i,b) := by
    simp [signed, join, Fin.consEquiv_apply]
  constructor
  · intro h
    refine ⟨?_, mem_tuples.mpr ?_⟩
    · rw [mem_insert, not_or]
      refine ⟨fun ha => signed_ne_one h (0,false) (by rw [h0]; exact ha), ?_⟩
      intro he
      obtain ⟨⟨j,b⟩,_,he⟩ := mem_image.mp he
      exact j.succ_ne_zero (congrArg Prod.fst
        (h (show signed (join X n (a,x)) (j.succ,b) = signed (join X n (a,x)) (0,false)
          by rw [hs, he, h0]; rfl)))
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have hu := h (show signed (join X n (a,x)) (i.succ,b) =
        signed (join X n (a,x)) (j.succ,c) by rw [hs, hs, he])
    simpa using hu
  · rintro ⟨ha,hx⟩
    rw [mem_insert, not_or] at ha
    have hne (b : Bool) (i : Fin n) (c : Bool) : turn b a ≠ signed x (i,c) := by
      intro he
      apply ha.2
      cases b
      · exact mem_image.mpr ⟨(i,c),mem_univ _,he.symm⟩
      · refine mem_image.mpr ⟨(i,!c),mem_univ _,?_⟩
        cases c <;> simpa [signed,turn] using congrArg Inv.inv he.symm
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [h0,hs] at he
    · rw [turn_injective ho ha.1 he]
    · exact (hne _ _ _ he).elim
    · exact (hne _ _ _ he.symm).elim
    · simpa using mem_tuples.mp hx he

theorem tuples_card (ho : Odd (Nat.card X)) :
    (tuples X n).card = ∏ j ∈ range n, (Nat.card X - (2*j+1)) := by
  induction n with
  | zero =>
    have he : tuples X 0 = univ := by
      ext x
      exact iff_of_true (mem_tuples.mpr (fun p => Fin.elim0 p.1)) (mem_univ _)
    simp [he]
  | succ n ih =>
    rw [prod_range_succ, ← ih, tuples, card_filter, ← (join X n).toEquiv.sum_comp,
      Fintype.sum_prod_type, sum_comm, ← smul_eq_mul, ← sum_const, tuples, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    change (∑ a : X, if Function.Injective (signed (join X n (a,x))) then 1 else 0) = _
    simp_rw [tuples_join ho]
    by_cases hx : x ∈ tuples X n
    · have he : 1 ∉ univ.image (signed x) := by
        intro h
        obtain ⟨p,_,hp⟩ := mem_image.mp h
        exact signed_ne_one (mem_tuples.mp hx) p hp
      rw [← card_filter]
      have ht : (univ.filter fun a : X => a ∉ insert 1 (univ.image (signed x)) ∧ x ∈ tuples X n) =
          univ \ insert 1 (univ.image (signed x)) := by ext a; simp [hx]
      rw [ht, card_sdiff_of_subset (subset_univ _), card_insert_of_notMem he,
        card_image_of_injective _ (mem_tuples.mp hx)]
      simp [Nat.card_eq_fintype_card, mul_comm, mem_tuples.mp hx]
    · have ht := mt mem_tuples.mpr hx
      simp [hx,ht]

end TruthMines.ZetaMultiplicity.Wreath
