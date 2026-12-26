/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.Ring.SumsOfSquares

/-!
# The unique ordering of a real closed field

The Mathlib predicate `IsRealClosed` already captures the odd-root and
square-or-negative-square conditions. Its cone of sums of squares is
the unique native ring ordering; in fact each sum is a square. The
ordering gives rigidity of finite-order field automorphisms, and the
odd-root condition rules out every nontrivial finite odd-degree field
extension.
-/

@[expose] public noncomputable section

open Polynomial

namespace TruthMines.Core.FieldTheory.RealClosed

universe u v
variable (K : Type u) [Field K]

/-- The canonical sums-of-squares preordering of a semireal field. -/
def sumSqPreordering [IsSemireal K] : RingPreordering K :=
  RingPreordering.mk' {x | IsSumSq x}
    (fun hx hy => hx.add hy) (fun hx hy => hx.mul hy)
    IsSumSq.mul_self (IsSemireal.not_isSumSq_neg_one K)

@[simp] theorem mem_sumSqPreordering [IsSemireal K] (x : K) :
    x ∈ sumSqPreordering K ↔ IsSumSq x := Iff.rfl

variable [IsRealClosed K]

/-- Every sum of squares in a real closed field is a square. -/
theorem isSquare_iff_isSumSq (x : K) : IsSquare x ↔ IsSumSq x := by
  constructor
  · exact IsSquare.isSumSq
  · intro h
    rcases IsRealClosed.isSquare_or_isSquare_neg x with hs | hs
    · exact hs
    · have h0 := (sumSqPreordering K).eq_zero_of_mem_of_neg_mem h hs.isSumSq
      simpa [h0]

/-- The preordering is an actual total native ordering. -/
instance sumSqPreordering_isOrdering : (sumSqPreordering K).IsOrdering := by
  letI : HasMemOrNegMem (sumSqPreordering K) :=
    ⟨fun x => (IsRealClosed.isSquare_or_isSquare_neg x).imp
      IsSquare.isSumSq IsSquare.isSumSq⟩
  exact ⟨⟩

/-- Any ordering (even any preordering) equals the sums-of-squares
ordering. -/
theorem preordering_eq (P : RingPreordering K) : P = sumSqPreordering K := by
  ext x
  constructor
  · intro hx
    rcases IsRealClosed.isSquare_or_isSquare_neg x with h | h
    · exact h.isSumSq
    · have h0 := P.eq_zero_of_mem_of_neg_mem hx (P.mem_of_isSquare h)
      simp [h0]
  · exact P.mem_of_isSumSq

/-- A nonzero sum-of-squares difference cannot occur between two
points in a finite orbit of a field automorphism. -/
theorem ringEquiv_eq_one_of_pow_eq_one (σ : K ≃+* K) (n : ℕ)
    (hn : n ≠ 0) (hσ : σ^n = 1) : σ = 1 := by
  ext a
  let P := sumSqPreordering K
  have haux (τ : K ≃+* K) (hτ : τ^n = 1) (b : K) (h : τ b - b ∈ P) :
      τ b = b := by
    have hmem (j : ℕ) : (τ^(j+1)) b - (τ^j) b ∈ P := by
      have hs : IsSquare (τ b-b) := (isSquare_iff_isSumSq K _).2 h
      have hh := hs.map (τ^j).toRingHom
      apply (isSquare_iff_isSumSq K _).1
      change IsSquare ((τ^j) (τ b-b)) at hh
      rw [map_sub] at hh
      rw [pow_succ]
      exact hh
    have htail (i : ℕ) : (τ^(i+1)) b-τ b ∈ P := by
      induction i with
      | zero => simp
      | succ i ih =>
        have he : (τ^(i+1+1)) b-τ b =
            ((τ^(i+1+1)) b-(τ^(i+1)) b) + ((τ^(i+1)) b-τ b) := by ring
        rw [he]
        exact add_mem (hmem (i+1)) ih
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hm : b-τ b ∈ P := by simpa [hτ] using htail m
    have hzero := P.eq_zero_of_mem_of_neg_mem h (by simpa [neg_sub] using hm)
    exact sub_eq_zero.mp hzero
  rcases IsRealClosed.isSquare_or_isSquare_neg (σ a-a) with h | h
  · exact haux σ hσ a h.isSumSq
  · have h' : σ.symm a-a ∈ P := by
      have hh := h.map σ.symm.toRingHom
      apply (isSquare_iff_isSumSq K _).1
      simpa [map_neg,map_sub,neg_sub] using hh
    have hτ : σ.symm^n = 1 := by
      change σ⁻¹^n = 1
      rw [inv_pow,hσ,inv_one]
    have hh := congrArg σ (haux σ.symm hτ a h')
    simpa using hh.symm

/-- A finite extension of a real closed field of odd degree is trivial. -/
theorem finrank_eq_one_of_odd (E : Type v) [Field E] [Algebra K E]
    [FiniteDimensional K E] (h : Odd (Module.finrank K E)) :
    Module.finrank K E = 1 := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element K E
  have hdeg : (minpoly K a).natDegree = Module.finrank K E := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite K a),ha]
    exact IntermediateField.finrank_top'
  obtain ⟨x,hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
    (f := minpoly K a) (hdeg.symm ▸ h)
  by_contra hn
  exact (minpoly.irreducible (IsIntegral.of_finite K a)).not_isRoot_of_natDegree_ne_one
    (hdeg.symm ▸ hn) hx

end TruthMines.Core.FieldTheory.RealClosed
