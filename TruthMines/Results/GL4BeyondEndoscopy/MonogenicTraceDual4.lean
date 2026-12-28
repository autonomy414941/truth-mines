-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.Statement
public import Mathlib.RingTheory.DedekindDomain.Different

/-! # The actual monogenic order and its principal trace dual

Yun's order zeta function counts submodules of the trace dual. For
the monogenic order in the frozen claim this is the principal multiple
by the reciprocal derivative, using Mathlib's native theorem on
trace duals of monogenic lattices. Neither arithmetic order nor
Gorenstein property is an assumed parameter. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set
open scoped Classical Pointwise Polynomial
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

abbrev monogenicRationalAlgebra4 (P : ℤ[X]) := AdjoinRoot (P.map (algebraMap ℤ ℚ))

section BaseChange

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The natural map from a monic polynomial quotient under coefficient
extension. This applies to the genuine global and local integral orders. -/
def monogenicBaseMap4 (i : R →+* S) (P : R[X]) : AdjoinRoot P →+* AdjoinRoot (P.map i) :=
  AdjoinRoot.map i P (P.map i) (dvd_refl _)

theorem monogenicBaseMap4_mk (i : R →+* S) (P q : R[X]) :
    monogenicBaseMap4 i P (AdjoinRoot.mk P q) = AdjoinRoot.mk (P.map i) (q.map i) := by
  rw [monogenicBaseMap4,AdjoinRoot.map,AdjoinRoot.lift_mk,← Polynomial.eval₂_map]
  rw [← AdjoinRoot.algebraMap_eq,← Polynomial.aeval_def,AdjoinRoot.aeval_eq]

theorem monogenicBaseMap4_injective (i : R →+* S) (hi : Function.Injective i)
    (P : R[X]) (hP : P.Monic) : Function.Injective (monogenicBaseMap4 i P) := by
  have hzero (x : AdjoinRoot P) (hx : monogenicBaseMap4 i P x = 0) : x = 0 := by
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [monogenicBaseMap4_mk,AdjoinRoot.mk_eq_zero] at hx
    exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.map_dvd_map i hi hP).mp hx)
  intro x y h
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub,h,sub_self]

end BaseChange

/-- The natural map from the actual polynomial order to its rational
algebra, with no change of defining polynomial. -/
abbrev monogenicRatEmbed4 (P : ℤ[X]) : AdjoinRoot P →+* monogenicRationalAlgebra4 P :=
  monogenicBaseMap4 (algebraMap ℤ ℚ) P

theorem monogenicRatEmbed4_mk (P q : ℤ[X]) :
    monogenicRatEmbed4 P (AdjoinRoot.mk P q) =
      AdjoinRoot.mk (P.map (algebraMap ℤ ℚ)) (q.map (algebraMap ℤ ℚ)) :=
  monogenicBaseMap4_mk _ _ _

theorem monogenicRatEmbed4_injective (P : ℤ[X]) (hP : P.Monic) :
    Function.Injective (monogenicRatEmbed4 P) :=
  monogenicBaseMap4_injective _ (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective) _ hP

def monogenicRationalOrder4 (P : ℤ[X]) : Subalgebra ℤ (monogenicRationalAlgebra4 P) :=
  Algebra.adjoin ℤ {AdjoinRoot.root (P.map (algebraMap ℤ ℚ))}

/-- The natural quotient-order map has exactly the expected integral
monogenic image, not a larger algebra containing denominators. -/
theorem monogenicRationalOrder4_range (P : ℤ[X]) :
    Set.range (monogenicRatEmbed4 P) = (monogenicRationalOrder4 P : Set (monogenicRationalAlgebra4 P)) := by
  ext x
  change x ∈ Set.range (monogenicRatEmbed4 P) ↔
    x ∈ (Algebra.adjoin ℤ {AdjoinRoot.root (P.map (algebraMap ℤ ℚ))} :
      Set (monogenicRationalAlgebra4 P))
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective y
    exact ⟨q,by rw [monogenicRatEmbed4_mk]; exact AdjoinRoot.aeval_eq_of_algebra _ _⟩
  · rintro ⟨q,rfl⟩
    exact ⟨AdjoinRoot.mk P q,by
      rw [monogenicRatEmbed4_mk]
      exact (AdjoinRoot.aeval_eq_of_algebra _ q).symm⟩

theorem monogenicRationalRoot4_isIntegral (P : ℤ[X]) (hP : P.Monic) :
    IsIntegral ℤ (AdjoinRoot.root (P.map (algebraMap ℤ ℚ))) :=
  ⟨P,hP,(AdjoinRoot.aeval_eq_of_algebra _ P).trans AdjoinRoot.mk_self⟩

section Field

variable (P : ℤ[X])
variable [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]

local notation "E" => monogenicRationalAlgebra4 P
local notation "Pq" => P.map (algebraMap ℤ ℚ)
local notation "α" => AdjoinRoot.root Pq

/-- The genuine derivative is nonzero in the actual number field. -/
theorem monogenicDerivative4_ne_zero : (aeval α (Polynomial.derivative Pq) : E) ≠ 0 :=
  (Fact.out : Irreducible Pq).separable.aeval_derivative_ne_zero (AdjoinRoot.aeval_eq Pq |>.trans AdjoinRoot.mk_self)

/-- The Gorenstein trace-dual identity needed to compare Yun's ideal
count with the frozen count of actual ideals. -/
theorem monogenicTraceDual4_eq (hP : P.Monic) :
    (Algebra.traceForm ℚ E).dualSubmodule (monogenicRationalOrder4 P).toSubmodule =
      (aeval α (Polynomial.derivative Pq) : E)⁻¹ • (monogenicRationalOrder4 P).toSubmodule := by
  have hq : Monic Pq := hP.map _
  let : FiniteDimensional ℚ E := (AdjoinRoot.powerBasis hq.ne_zero).finite
  have hmin : minpoly ℚ α = Pq := by
    exact (minpoly.eq_of_irreducible_of_monic (Fact.out : Irreducible Pq)
      ((AdjoinRoot.aeval_eq Pq).trans AdjoinRoot.mk_self) hq).symm
  have hdual := traceForm_dualSubmodule_adjoin ℤ ℚ (AdjoinRoot.adjoinRoot_eq_top (f := Pq))
    (monogenicRationalRoot4_isIntegral P hP)
  have hd : (aeval α (Polynomial.derivative (minpoly ℚ α)) : E) =
      aeval α (Polynomial.derivative Pq) := congrArg (fun p : ℚ[X] => (aeval α (Polynomial.derivative p) : E)) hmin
  rw [← hd]
  exact hdual

/-- The same irreducible rational polynomial algebra is a number field. -/
theorem monogenicRationalNumberField4 : NumberField E := by
  let : CharZero E := ⟨fun m n h => by
    apply Nat.cast_injective (R := ℚ)
    apply RingHom.injective (algebraMap ℚ E)
    simpa only [map_natCast] using h⟩
  let : FiniteDimensional ℚ E := (AdjoinRoot.powerBasis ((Fact.out : Irreducible Pq).ne_zero)).finite
  exact {}

end Field

end TruthMines.Results.GL4BeyondEndoscopy
