module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Zariski

/-!
# Equations on an empty projective fibre

Specialize the equations in the affine coordinates at a point outside
the projection. Hilbert's Nullstellensatz then supplies a power of
each projective variable in the specialized ideal.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset MvPolynomial

variable {I J K : Type}

variable (S : Set (Points (I ⊕ K))) (x : Points I)

def fibreIdeal : Ideal (Equation K) where
  carrier := {q | ∃ p : Equation (I ⊕ K),
    (∀ u ∈ S, eval u p = 0) ∧ ∀ y, eval (join x y) p = eval y q}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨p,hp,ha⟩ ⟨q,hq,hb⟩
    exact ⟨p+q,fun u hu => by rw [map_add,hp u hu,hq u hu,add_zero],by simp [ha,hb]⟩
  smul_mem' := by
    rintro a b ⟨q,hq,hb⟩
    have hr : Substitution (@right I K) := subs_coord Sum.inr
    obtain ⟨p,hp⟩ := hr.polynomial a
    refine ⟨p*q,fun u hu => by rw [map_mul,hq u hu,mul_zero],fun y => ?_⟩
    rw [smul_eq_mul,map_mul,map_mul,hp,hb,right_join]

def projectAway (S : Set (Points (I ⊕ K))) : Set (Points I) :=
  {x | ∃ y : Points K, y ≠ 0 ∧ join x y ∈ S}

variable {S x}

theorem specialize_eq (p : Equation (I ⊕ K)) (x : Points I) :
    ∃ q : Equation K, ∀ y, eval y q = eval (join x y) p := by
  have hs : Substitution (fun y : Points K => join x y) :=
    subs_join (subs_const x) (subs_coord id)
  exact hs.polynomial p

theorem fibre_empty (hs : ZClosed S) (hx : x ∉ projectAway S) {y : Points K}
    (hy : y ∈ zeroLocus ℂ (fibreIdeal S x)) : y = 0 := by
  by_contra hn
  refine hx ⟨y,hn,hs ?_⟩
  intro p hp
  obtain ⟨q,hq⟩ := specialize_eq p x
  have hq' : q ∈ fibreIdeal S x := ⟨p,hp,fun y => (hq y).symm⟩
  rw [← hq, ← aeval_eq_eval]
  exact mem_zeroLocus_iff.mp hy q hq'

theorem variable_power [Fintype K] (hs : ZClosed S) (hx : x ∉ projectAway S) (i : K) :
    ∃ n : ℕ, (X i)^n ∈ fibreIdeal S x := by
  have h : X i ∈ vanishingIdeal ℂ (zeroLocus ℂ (fibreIdeal S x)) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [aeval_X, fibre_empty hs hx hy]
    rfl
  rw [vanishingIdeal_zeroLocus_eq_radical] at h
  exact h

theorem word_power [Fintype K] (hs : ZClosed S) (hx : x ∉ projectAway S) :
    ∃ D : ℕ, ∀ w : Fin D → K, (∏ i, X (w i)) ∈ fibreIdeal S x := by
  classical
  choose e he using variable_power hs hx
  let D := (∑ j, e j) + 1
  refine ⟨D,fun w => ?_⟩
  obtain ⟨j,hj⟩ : ∃ j, e j ≤ #{i | w i = j} := by
    by_contra! h
    have hh := sum_le_sum (s := univ) (fun j _ => (h j).le)
    rw [sum_card_fiberwise_eq_card_filter univ univ w] at hh
    simp [D] at hh
  rw [← prod_filter_mul_prod_filter_not univ (fun i => w i = j)]
  apply Ideal.mul_mem_right
  rw [prod_eq_pow_card (b := X j) (fun i hi => by rw [(mem_filter.mp hi).2])]
  rw [← Nat.sub_add_cancel hj, pow_add]
  exact Ideal.mul_mem_left _ _ (he j)

theorem word_lift [Fintype K] (hs : ZClosed S) (hx : x ∉ projectAway S) :
    ∃ D : ℕ, ∀ w : Fin D → K, ∃ p : Equation (I ⊕ K),
      (∀ u ∈ S, eval u p = 0) ∧ ∀ y, eval (join x y) p = ∏ i, y (w i) := by
  obtain ⟨D,hD⟩ := word_power hs hx
  refine ⟨D,fun w => ?_⟩
  obtain ⟨p,hp,he⟩ := hD w
  exact ⟨p,hp,by simp [he]⟩

end Graph

end

end TruthMines.MixedRamification
