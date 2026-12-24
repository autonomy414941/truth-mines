module

public import TruthMines.OddRadon.Orbit
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The scheme-theoretic equation along the incidence graph

Over a chart the homogeneous coordinates of the marked root are
(u² : v²). The other roots are arbitrary pairs of regular functions.
The pullback equation generates the product of the fixed hyperplane ideal
and the product of the marked linear ideals.
-/

@[expose] public section


namespace TruthMines.OddRadon

noncomputable section

open Polynomial Finset

variable {K R : Type*} [Field K] [DecidableEq K] [CommRing R]
  {s : Finset K} {r : K → K} {P : R[X]} {c : K}
variable {I : Type*} [Fintype I]

/-- The polynomial of an ordered tuple of homogeneous pairs. -/
def rootsForm (x y : I → R) : R[X] := ∏ i, (C (y i) * X - C (x i))

theorem degree_roots (x y : I → R) :
    (rootsForm x y).natDegree ≤ Fintype.card I := by
  unfold rootsForm
  refine (natDegree_prod_le (s := Finset.univ) (f := fun i => C (y i) * X - C (x i))).trans ?_
  calc
    _ ≤ ∑ _i : I, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      change (C (y i) * X - C (x i)).natDegree ≤ 1
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le (y i) (X : R[X])).trans natDegree_X_le
      · rw [natDegree_C]; decide
    _ = _ := by simp

theorem pullback_ideal (ι : K →+* R) (hc : c ∈ s)
    (hr : ∀ t ∈ s, r t ^ 2 = t) (hp : P.natDegree + 3 ≤ #s) (u v : R) :
    Ideal.span {orbitForm ι s r c u v (insertSheet u v P)} =
      Ideal.span {factors ι s r u v} * Ideal.span {fixedForm ι s r P} := by
  rw [orbit_insert ι hc hr hp, Ideal.span_singleton_mul_span_singleton]

theorem pullback_off_poles (ι : K →+* R) (hc : c ∈ s)
    (hr : ∀ t ∈ s, r t ^ 2 = t) (hp : P.natDegree + 3 ≤ #s)
    {u v : R} (hunit : ∀ t ∈ s, IsUnit (u + ι (r t) * v)) :
    Ideal.span {orbitForm ι s r c u v (insertSheet u v P)} =
      Ideal.span {fixedForm ι s r P} := by
  have hu : IsUnit (factors ι s r u v) := by
    unfold factors
    exact IsUnit.prod_iff.mpr hunit
  rw [orbit_insert ι hc hr hp, Ideal.span_singleton_mul_left_unit hu]

end

end TruthMines.OddRadon
