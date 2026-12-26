module

public import TruthMines.Results.CyclicTripleBasis.Images

/-! # Unordered label triples and their random shifts -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.CyclicTripleBasis

variable {T G : Type}

abbrev Triple (T : Type) := {s : Finset T // s.card = 3}

lemma card_triple [Fintype T] : Fintype.card (Triple T) = (Fintype.card T).choose 3 :=
  Fintype.card_finset_len 3

noncomputable def labels (p : Triple T) : Fin 3 ↪ T :=
  (Fintype.equivFinOfCardEq (α := p.val) ((Fintype.card_coe _).trans p.2)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

variable [AddCommGroup G]

def shift (p : Triple T) : (T → G) →+ G where
  toFun t := ∑ x ∈ p.val, t x
  map_zero' := by simp
  map_add' _ _ := by simp [sum_add_distrib]

lemma shift_sum (p : Triple T) (t : T → G) :
    shift p t = ∑ a, t (labels p a) := by
  let e := (Fintype.equivFinOfCardEq (α := p.val) ((Fintype.card_coe _).trans p.2)).symm
  have H := Equiv.sum_comp e (fun x => t x.val)
  exact ((H.trans (sum_attach p.val t))).symm

lemma distinguish {p q : Triple T} (h : p ≠ q) :
    ∃ i ∈ p.val, i ∉ q.val := by
  apply not_subset.mp
  exact fun hs => h (Subtype.ext (eq_of_subset_of_card_le hs (by rw [p.2, q.2])))

private noncomputable def impulse (i : T) (x : G) : T → G := fun j => if i = j then x else 0

private lemma shift_impulse (p : Triple T) (i : T) (x : G) :
    shift p (impulse i x) = if i ∈ p.val then x else 0 := by
  change (∑ j ∈ p.val, if i = j then x else 0) = _
  exact sum_ite_eq _ i (fun _ => x)

lemma shift_onto {p q : Triple T} (h : p ≠ q) :
    Function.Surjective (shift (G := G) p - shift (G := G) q) := by
  obtain ⟨i, hi, hj⟩ := distinguish h
  exact fun x => ⟨impulse i x, by simp [shift_impulse, hi, hj]⟩

/-- Two shift differences are jointly uniform. A label in p but not q
agrees in membership with exactly one of them in r. It can therefore
correct one coordinate while leaving the other fixed. -/
theorem shifts_onto {p q r : Triple T} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Function.Surjective ((shift (G := G) p - shift (G := G) r).prod (shift (G := G) q - shift (G := G) r)) := by
  obtain ⟨i, hi, hj⟩ := distinguish hpq
  rintro ⟨x, y⟩
  by_cases hk : i ∈ r.val
  · obtain ⟨t, ht⟩ := shift_onto hpr x
    refine ⟨t + impulse i (shift q t - shift r t - y), ?_⟩
    rw [AddMonoidHom.sub_apply] at ht
    rw [AddMonoidHom.prod_apply, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply]
    simp only [map_add,
      shift_impulse, ite_eq_left hi, ite_eq_right hj, ite_eq_left hk, add_zero, add_sub_add_right_eq_sub,
      ht, Prod.mk.injEq, true_and]
    abel
  · obtain ⟨t, ht⟩ := shift_onto hqr y
    refine ⟨t + impulse i (x - (shift p t - shift r t)), ?_⟩
    rw [AddMonoidHom.sub_apply] at ht
    rw [AddMonoidHom.prod_apply, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply]
    simp only [map_add,
      shift_impulse, ite_eq_left hi, ite_eq_right hj, ite_eq_right hk, add_zero, ht, Prod.mk.injEq, and_true]
    abel

end TruthMines.Results.CyclicTripleBasis
