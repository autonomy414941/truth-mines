-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), ZilberPink/Jacobi/Mahler/Dependence.
-- Modified for Truth Mines and Lean 4.35.0. Use the minimality of the
-- dependent family to make every partial derivative nonzero at the point.
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables

/-!
# An equation for a circuit in the algebraic matroid

Over a field of characteristic zero a minimally dependent tuple admits
one polynomial equation with every partial derivative nonzero at the
tuple. The minimum-degree argument works in any nontrivial algebra.
-/

public section
noncomputable section

namespace TruthMines.Core.Algebra.PolynomialCircuit

open MvPolynomial

variable {K A I : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]

private theorem occurs {p : MvPolynomial I K} {i : I} (hi : i ∈ p.vars) :
    pderiv i p ≠ 0 := by
  obtain ⟨d,hd,hi'⟩ := (mem_vars_iff_mem_support _).mp hi
  have le := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr
    (Finsupp.mem_support_iff.mp hi'))
  intro h
  have hc := coeff_pderiv (i := i) p (d - Finsupp.single i 1)
  rw [h,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,tsub_add_cancel_of_le le,
    ← Nat.cast_add_one] at hc
  exact mul_ne_zero (mem_support_iff.mp hd) (by norm_cast) hc.symm

omit [CharZero K] in
private theorem degree_drop {p : MvPolynomial I K} {i : I} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m,hm,e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun m => m.sum fun _ n => n)
  rw [totalDegree,e]
  rw [mem_support_iff,coeff_pderiv] at hm
  have := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at this
  simpa using this

theorem equation {x : I → A} (h : ¬ AlgebraicIndependent K x)
    (ht : ∀ i, AlgebraicIndependent K (fun j : {j // j ≠ i} => x j.val)) :
    ∃ p : MvPolynomial I K, aeval x p = 0 ∧ ∀ j, aeval x (pderiv j p) ≠ 0 := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p,⟨hv,hp⟩,hm⟩ := (measure totalDegree).wf.has_min
    {p : MvPolynomial I K | aeval x p = 0 ∧ p ≠ 0} h
  refine ⟨p,hv,fun i he => ?_⟩
  have hi : i ∈ p.vars := by
    by_contra hn
    obtain ⟨q,hq⟩ := exists_rename_eq_of_vars_subset_range p
      (Subtype.val : {j // j ≠ i} → I) Subtype.val_injective
      (fun j hj => ⟨⟨j,fun e => hn (e ▸ hj)⟩,rfl⟩)
    rw [← hq,aeval_rename] at hv
    have hz := (ht i).eq_zero_of_aeval_eq_zero q hv
    exact hp (by rw [← hq,hz,map_zero])
  exact hm _ ⟨he,occurs hi⟩ (degree_drop (occurs hi))

end TruthMines.Core.Algebra.PolynomialCircuit
