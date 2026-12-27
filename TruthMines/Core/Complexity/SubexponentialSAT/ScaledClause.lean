module

public import TruthMines.Core.Complexity.SubexponentialSAT.Counting

/-! Clearing the fixed table denominators before polynomial evaluation.
For a clause of d literal slots, every scaled polynomial contribution
carries exactly D^d. Consequently the complete counting polynomial
has a single common scale D^M, where M is the actual incidence count. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial Classical
open Finset Polynomial

variable {V E I R : Type*} [Fintype V] [Fintype E] [Fintype I] [CommRing R]

/-- The integer-polynomial version of the scaled clause product, also
valid over any commutative coefficient ring. -/
noncomputable def scaledClauseFactor (F : ClauseIncidenceSystem V E I)
    (D : R) (u : I → Polynomial R) (e : E) : Polynomial R :=
  let d := (univ.filter fun i => F.clauseOf i = e).card
  C (D ^ d) - if F.dummy e then 0 else
    ∏ i ∈ univ.filter (fun i => F.clauseOf i = e),
      if F.positive i then C D - u i else u i

omit [Fintype V] [Fintype E] in
theorem scaledClauseFactor_eq (F : ClauseIncidenceSystem V E I)
    (D : R) (u : I → Polynomial R) (e : E) :
    scaledClauseFactor F D (fun i => C D * u i) e =
      C (D ^ (univ.filter fun i => F.clauseOf i = e).card) * clauseFactor F u e := by
  unfold scaledClauseFactor clauseFactor
  by_cases hd : F.dummy e
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ite_false]
    have h (i : I) :
        (if F.positive i then C D - C D * u i else C D * u i) =
          C D * (if F.positive i then 1 - u i else u i) := by
      split <;> ring
    simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, map_pow]
    ring

noncomputable def scaledClauseProduct (F : ClauseIncidenceSystem V E I)
    (D : R) (u : I → Polynomial R) : Polynomial R :=
  ∏ e : E, scaledClauseFactor F D u e

omit [Fintype V] in
theorem scaledClauseProduct_eq (F : ClauseIncidenceSystem V E I)
    (D : R) (u : I → Polynomial R) :
    scaledClauseProduct F D (fun i => C D * u i) =
      C (D ^ Fintype.card I) * clauseProduct F u := by
  unfold scaledClauseProduct clauseProduct
  simp_rw [scaledClauseFactor_eq, Finset.prod_mul_distrib, map_pow, Finset.prod_pow_eq_pow_sum]
  have hs := sum_card_fiberwise_eq_card_filter
    (univ : Finset I) (univ : Finset E) F.clauseOf
  simp only [mem_univ, filter_true, card_univ] at hs
  rw [hs]

variable {S : Type*} [CommRing S]

omit [Fintype V] [Fintype E] in
theorem scaledClauseFactor_map (F : ClauseIncidenceSystem V E I)
    (f : R →+* S) (D : R) (u : I → Polynomial R) (e : E) :
    (scaledClauseFactor F D u e).map f =
      scaledClauseFactor F (f D) (fun i => (u i).map f) e := by
  unfold scaledClauseFactor
  simp only [Polynomial.map_sub, map_pow, Polynomial.map_pow, Polynomial.map_C]
  split
  · simp
  · rw [Polynomial.map_prod]
    apply congrArg (fun p => C (f D) ^ (univ.filter fun i => F.clauseOf i = e).card - p)
    apply prod_congr rfl
    intro i hi
    split <;> simp

omit [Fintype V] in
theorem scaledClauseProduct_map (F : ClauseIncidenceSystem V E I)
    (f : R →+* S) (D : R) (u : I → Polynomial R) :
    (scaledClauseProduct F D u).map f =
      scaledClauseProduct F (f D) (fun i => (u i).map f) := by
  simp [scaledClauseProduct, Polynomial.map_prod, scaledClauseFactor_map]

/-- Explicit integral polynomial for the globally scaled count,
assuming each incidence coefficient polynomial has been cleared once. -/
noncomputable def scaledCountingPolynomial (F : ClauseIncidenceSystem V E I)
    (D : ℤ) (p : I → V → Polynomial ℤ) : Polynomial ℤ :=
  ∑ x : V → Bool, scaledClauseProduct F D (affineForm p x)

theorem scaledCountingPolynomial_map (F : ClauseIncidenceSystem V E I)
    (D : ℤ) (p : I → V → Polynomial ℤ) (q : I → V → Polynomial ℚ)
    (hp : ∀ i v, (p i v).map (Int.castRingHom ℚ) = C (D : ℚ) * q i v) :
    (scaledCountingPolynomial F D p).map (Int.castRingHom ℚ) =
      C ((D : ℚ) ^ Fintype.card I) * countingPolynomial F q := by
  classical
  unfold scaledCountingPolynomial countingPolynomial
  rw [Polynomial.map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [scaledClauseProduct_map]
  have he : (fun i => (affineForm p x i).map (Int.castRingHom ℚ)) =
      fun i => C (D : ℚ) * affineForm q x i := by
    funext i
    unfold affineForm
    rw [Polynomial.map_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro v hv
    cases x v <;> simp [hp]
  rw [show (Int.castRingHom ℚ) D = (D : ℚ) from rfl, he, scaledClauseProduct_eq]

end TruthMines.Core.Complexity.SubexponentialSAT

