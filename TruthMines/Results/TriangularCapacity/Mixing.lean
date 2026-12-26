module

public import TruthMines.Results.TriangularCapacity.Rates
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Choose

/-!
# Mixing disjoint regions

For every assignment of positions to regions take an independent
code in each fibre. The real-valued rates then add by expansion
of a power of a sum.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularCapacity

variable {A X J T : Type}

private abbrev Fibre (u : T → J) (j : J) := {t : T // u t = j}

private def mix (P : J → Region A X) (R : Region A X)
    (disj : ∀ i j x, P i x → P j x → i = j)
    (sub : ∀ i x, P i x → R x)
    [Fintype T] [Fintype J] (C : (u : T → J) → (j : J) → Code (P j) (Fibre u j)) :
    Code R T where
  I := Σ u : T → J, ∀ j, (C u j).I
  finite := inferInstance
  box w t := (C w.1 (w.1 t)).box (w.2 (w.1 t)) ⟨t,rfl⟩
  fits w _ x := sub _ _ ((C _ _).fits _ _ x)
  sep := by
    rintro ⟨u,i⟩ ⟨v,j⟩ w z e
    have eq : u = v := by
      funext t
      have h := (C u (u t)).fits (i (u t)) ⟨t,rfl⟩ (w t)
      have k := (C v (v t)).fits (j (v t)) ⟨t,rfl⟩ (z t)
      exact disj _ _ _ h ((e t).symm ▸ k)
    subst v
    have localEq (a : J) :
        i a = j a ∧ (fun t : Fibre u a => w t) = (fun t : Fibre u a => z t) := by
      refine (C u a).sep _ _ _ _ ?_
      rintro ⟨t, rfl⟩
      exact e t
    have ij : i = j := funext fun a => (localEq a).1
    exact ⟨by rw [ij], funext fun t => congrFun (localEq (u t)).2 ⟨t,rfl⟩⟩

theorem mix_rates [Fintype J] (P : J → Region A X) (R : Region A X)
    (disj : ∀ i j x, P i x → P j x → i = j) (sub : ∀ i x, P i x → R x)
    (r : J → ℝ) (hr : ∀ j, Rate (P j) (r j)) : Rate R (∑ j, r j) := by
  choose c hc codes using fun j => (hr j).2
  refine ⟨sum_nonneg (fun j _ => (hr j).1), ∏ j, c j, prod_pos (fun j _ => hc j), ?_⟩
  intro T fT
  choose C hC using fun (u : T → J) (j : J) => codes j (Fibre u j)
  refine ⟨mix P R disj sub C, ?_⟩
  change _ ≤ (Fintype.card (Σ u : T → J, ∀ j, (C u j).I) : ℝ)
  rw [Fintype.card_sigma, Nat.cast_sum,
    show (∑ j, r j) ^ Fintype.card T = ∏ _ : T, ∑ j, r j by simp,
    Fintype.prod_sum, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [Fintype.card_pi, Nat.cast_prod, ← Fintype.prod_fiberwise' u r, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => mul_nonneg (hc j).le
    (prod_nonneg fun _ _ => (hr j).1)) fun j _ => ?_
  simpa only [prod_const, card_univ] using hC u j

theorem plus_rates {P Q R : Region A X} {r s : ℝ} (p : Rate P r) (q : Rate Q s)
    (disj : ∀ x, P x → Q x → False) (sub : ∀ x, P x → R x) (sub' : ∀ x, Q x → R x) :
    Rate R (r+s) := by
  let U := fun b : Bool => if b then P else Q
  let a := fun b : Bool => if b then r else s
  have h : ∀ b, Rate (U b) (a b) := by rintro (_|_); exact q; exact p
  have ds : ∀ i j x, U i x → U j x → i = j := by
    rintro (_|_) (_|_) x hi hj
    · rfl
    · exact (disj _ hj hi).elim
    · exact (disj _ hi hj).elim
    · rfl
  have sb : ∀ i x, U i x → R x := by rintro (_|_); exact sub'; exact sub
  simpa [a, add_comm] using mix_rates U R ds sb a h

theorem Full.add {Y : Type} {r s : ℝ} (p : Full X r) (q : Full Y s) :
    Full (X ⊕ Y) (r+s) := by
  let P := fun u : Unit → X ⊕ Y => ∃ x, u () = .inl x
  let Q := fun u : Unit → X ⊕ Y => ∃ y, u () = .inr y
  have p' : Rate P r := Rate.map p Sum.inl Sum.inl_injective (fun x _ => ⟨_,rfl⟩)
  have q' : Rate Q s := Rate.map q Sum.inr Sum.inr_injective (fun y _ => ⟨_,rfl⟩)
  refine plus_rates p' q' ?_ (fun _ _ => trivial) (fun _ _ => trivial)
  rintro x ⟨u, h⟩ ⟨v, k⟩
  cases h.symm.trans k

end TruthMines.Results.TriangularCapacity
