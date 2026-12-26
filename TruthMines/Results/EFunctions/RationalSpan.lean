module

public import TruthMines.Results.EFunctions.LiftedRows

/-!
# Rational spans inside formal series

Work throughout inside the power series ring. Membership in the rational
span of a polynomial module permits a nonzero polynomial denominator.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Module Finset PowerSeries

def rationalSpan (W : Submodule Poly Series) : Submodule Poly Series where
  carrier := {x | ∃ p : Poly, p ≠ 0 ∧ p • x ∈ W}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  add_mem' := by
    rintro x y ⟨p,hp,hx⟩ ⟨q,hq,hy⟩
    refine ⟨p*q,mul_ne_zero hp hq,?_⟩
    rw [smul_add, mul_comm, mul_smul, mul_comm, mul_smul]
    exact W.add_mem (W.smul_mem q hx) (W.smul_mem p hy)
  smul_mem' := by
    rintro a x ⟨p,hp,hx⟩
    exact ⟨p,hp,by rw [smul_comm]; exact W.smul_mem a hx⟩

variable {W U : Submodule Poly Series} {x : Series} {I : Type}

lemma le_rationalSpan : W ≤ rationalSpan W :=
  fun x hx => ⟨1,one_ne_zero,by rwa [one_smul]⟩

lemma rationalSpan_le (h : W ≤ rationalSpan U) : rationalSpan W ≤ rationalSpan U := by
  rintro x ⟨p,hp,h⟩
  obtain ⟨q,hq,hx⟩ := ‹W ≤ rationalSpan U› h
  exact ⟨q*p,mul_ne_zero hq hp,by rwa [mul_smul]⟩

lemma rationalSpan_mono (h : W ≤ U) : rationalSpan W ≤ rationalSpan U :=
  rationalSpan_le (h.trans le_rationalSpan)

lemma diff_rationalSpan (h : ∀ y ∈ W, derivative y ∈ rationalSpan W)
    (hx : x ∈ rationalSpan W) : derivative x ∈ rationalSpan W := by
  obtain ⟨p,hp,hx'⟩ := hx
  have hd := h _ hx'
  rw [deriv_smul] at hd
  have hl := (rationalSpan W).smul_mem (Polynomial.derivative p) (show x ∈ rationalSpan W from ⟨p,hp,hx'⟩)
  have hy : p • derivative x ∈ rationalSpan W :=
    ((rationalSpan W).add_mem_iff_right hl).mp hd
  obtain ⟨q,hq,hq'⟩ := hy
  exact ⟨q*p,mul_ne_zero hq hp,by rwa [mul_smul]⟩

/-- Clear a finite family of denominators, optionally requiring all of them
to be nonzero at the point of specialization. -/
lemma common_polynomial [Fintype I] (v : I → Series) (P : Poly → Prop)
    (h₁ : P 1) (hm : ∀ p q, P p → P q → P (p*q))
    (h : ∀ i, ∃ p : Poly, P p ∧ p • v i ∈ W) :
    ∃ p : Poly, P p ∧ ∀ i, p • v i ∈ W := by
  classical
  choose p hp h' using h
  refine ⟨∏ i, p i,prod_induction p P (fun a b ha hb => hm _ _ ha hb) h₁ (fun i _ => hp i),?_⟩
  intro i
  obtain ⟨q,hq⟩ := dvd_prod_of_mem p (mem_univ i)
  rw [hq, mul_comm, mul_smul]
  exact W.smul_mem q (h' i)

theorem card_le_span [Fintype I] [Module.Finite Poly W] {v : I → Series}
    (hi : LinearIndependent Poly v) (hv : ∀ i, v i ∈ rationalSpan W) :
    Fintype.card I ≤ finrank Poly W := by
  obtain ⟨p,hp,h⟩ := common_polynomial (W := W) v (· ≠ 0) one_ne_zero
    (fun _ _ => mul_ne_zero) hv
  let f : I → W := fun i => ⟨_,h i⟩
  have hf : LinearIndependent Poly f := by
    apply LinearIndependent.of_comp W.subtype
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    change ∑ j, c j • p • v j = 0 at hc
    simp_rw [smul_comm _ p, ← smul_sum] at hc
    exact Fintype.linearIndependent_iff.mp hi c ((smul_eq_zero.mp hc).resolve_left hp) i
  exact hf.fintype_card_le_finrank

lemma full_span [Module.Finite Poly W] {d : ℕ} (hd : finrank Poly W = d)
    {v : Fin d → Series} (hi : LinearIndependent Poly v)
    (hv : ∀ i, v i ∈ rationalSpan W) :
    rationalSpan W ≤ rationalSpan (Submodule.span Poly (Set.range v)) := by
  intro x hx
  by_contra h
  have hli : LinearIndependent Poly (Fin.cons x v : Fin (d+1) → Series) := by
    refine LinearIndependent.finCons' x v hi fun c y hy he => ?_
    by_contra hc
    exact h ⟨c,hc,by rw [eq_neg_of_add_eq_zero_left he]; exact Submodule.neg_mem _ hy⟩
  have hv' (i : Fin (d+1)) : (Fin.cons x v : Fin (d+1) → Series) i ∈ rationalSpan W := by
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => simpa using hv i
  have := card_le_span hli hv'
  rw [Fintype.card_fin,hd] at this
  omega

end TruthMines.EFunctions
