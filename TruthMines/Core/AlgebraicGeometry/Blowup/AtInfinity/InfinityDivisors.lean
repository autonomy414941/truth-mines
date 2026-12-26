/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.DeformationCover

/-! # The scheme-theoretic divisors in the deformation blowup charts

The total zero fibre has local equation c·q, the exceptional divisor c,
and the strict transform q. Saturation by the exceptional equation
gives exactly (q), retaining the scheme structure of the closure.
These are ideal identities, including over nonreduced bases. -/

@[expose] public noncomputable section
open Polynomial
open scoped Polynomial nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {R : Type u} [CommRing R] (I : Ideal R) (a : I)
local notation "A" => affineAlgebra I a
local notation "c" => algebraMap R A a.val
local notation "a'" => spatialGenerator I a
local notation "B" => affineAlgebra (center I) a'

/-- The exceptional equation is the extension of the centre ideal, not
a reduced equation obtained by discarding multiplicities. -/
theorem spatial_exceptional_equation :
    ((center I).map (algebraMap R[X] B)).map (spatialChartEquiv I a).toRingHom =
      Ideal.span ({C c} : Set A[X]) := by
  rw [exceptional_ideal,Ideal.map_span,Set.image_singleton]
  change Ideal.span ({spatialMap I a (algebraMap R[X] B (C a.val))} : Set A[X]) = _
  rw [spatialMap_base,spatialTimeMap_C]

/-- Pullback of the actual time coordinate on the original axis. -/
theorem spatial_total_equation :
    spatialChartEquiv I a (algebraMap R[X] B X) = C c * X :=
  (spatialMap_base I a X).trans (spatialTimeMap_X I a)

theorem transverse_mem_iff (p : A[X]) :
    p ∈ Ideal.span ({X} : Set A[X]) ↔ p.eval 0 = 0 := by
  rw [Ideal.mem_span_singleton,Polynomial.X_dvd_iff,coeff_zero_eq_eval_zero]

/-- Removing the exceptional locus from the total fibre and taking
scheme-theoretic closure extracts the equation q, including over rings
with nilpotents: this is the saturation test on every polynomial. -/
theorem strict_saturation (p : A[X]) :
    (∃ n : ℕ, (C c)^n * p ∈ Ideal.span ({C c * X} : Set A[X])) ↔
      p ∈ Ideal.span ({X} : Set A[X]) := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨h,hh⟩ := Ideal.mem_span_singleton.mp hn
    apply (transverse_mem_iff I a p).mpr
    have e := congrArg (Polynomial.eval (0:A)) hh
    simp only [eval_mul,eval_pow,eval_C,eval_X,mul_zero,zero_mul] at e
    exact mem_nonZeroDivisors_iff_right.mp (pow_mem (exceptional_regular I a) n) _
      ((mul_comm _ _).trans e)
  · intro hp
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp hp
    refine ⟨1,Ideal.mem_span_singleton.mpr ⟨q,?_⟩⟩
    rw [pow_one,hq,mul_assoc]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
