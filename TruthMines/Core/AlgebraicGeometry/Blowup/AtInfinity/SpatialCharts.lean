/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.TimeChart
public import Mathlib.Algebra.Polynomial.RingDivision

/-! # The space charts in the deformation blowup

On the chart indexed by an original ideal generator a, the time-blowup
is Spec of the polynomial ring over the actual old chart R[I/a].
Its coordinate q is time/a; the real two equations of the exceptional
component and of the strict transform are a and q respectively. -/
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
local notation "J" => center I
local notation "a'" => spatialGenerator I a
local notation "B" => affineAlgebra J a'
local notation "cA" => algebraMap R A a.val
local notation "cB" => algebraMap R[X] B (C a.val)
local notation "cb" => RingHom.comp (algebraMap R[X] B) (C : R →+* R[X])

def spatialTimeMap : R[X] →+* A[X] :=
  eval₂RingHom (C.comp (algebraMap R A)) (C cA * X)

@[simp] theorem spatialTimeMap_C (r : R) : spatialTimeMap I a (C r) = C (algebraMap R A r) :=
  Polynomial.eval₂_C ..

@[simp] theorem spatialTimeMap_X : spatialTimeMap I a X = C cA * X := Polynomial.eval₂_X ..

theorem spatial_center_le : J ≤ (Ideal.span ({C cA} : Set A[X])).comap
    (spatialTimeMap I a) := by
  apply sup_le
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change spatialTimeMap I a (C r) ∈ Ideal.span ({C cA} : Set A[X])
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨C (generator I a ⟨r,hr⟩),?_⟩
    rw [←map_mul,generator_mul]
    simp [spatialTimeMap]
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = X)
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨X,?_⟩
    rw [spatialTimeMap_X,mul_comm X]

theorem spatial_exists : ∃ g : B →+* A[X],
    g.comp (algebraMap R[X] _) = spatialTimeMap I a := by
  refine (existsUnique_lift (S := A[X]) J a' (spatialTimeMap I a) ?_ ?_).exists
  · change spatialTimeMap I a (C a.val) ∈ _
    have h : (C cA : A[X]) ∈ A[X]⁰ :=
      Polynomial.mem_nonZeroDivisors_of_leadingCoeff (by simpa using exceptional_regular I a)
    rw [spatialTimeMap_C]
    exact h
  · intro b
    change spatialTimeMap I a (C a.val) ∣ spatialTimeMap I a b.val
    rw [spatialTimeMap_C]
    exact (Ideal.mem_span_singleton.mp (spatial_center_le I a b.property))

def spatialMap : B →+* A[X] := (spatial_exists I a).choose

@[simp] theorem spatialMap_base (r : R[X]) :
    spatialMap I a (algebraMap R[X] _ r) = spatialTimeMap I a r :=
  DFunLike.congr_fun (spatial_exists I a).choose_spec r

theorem old_exists : ∃ g : A →+* B, g.comp (algebraMap R A) = cb := by
  apply (existsUnique_lift I a cb ?_ ?_).exists
  · exact exceptional_regular J a'
  · intro b
    refine ⟨generator J a' (spatialGenerator I b),?_⟩
    change algebraMap R[X] B (C b.val) = cB * generator J a' (spatialGenerator I b)
    rw [mul_comm]; exact (generator_mul J a' (spatialGenerator I b)).symm

def oldChartMap : A →+* B := (old_exists I a).choose

@[simp] theorem oldChartMap_base (r : R) :
    oldChartMap I a (algebraMap R A r) = algebraMap R[X] B (C r) :=
  DFunLike.congr_fun (old_exists I a).choose_spec r

def transverse : B := generator J a' (timeGenerator I)

theorem transverse_mul : transverse I a * cB = algebraMap R[X] B X :=
  generator_mul J a' (timeGenerator I)

def spatialBack : A[X] →+* B := eval₂RingHom (oldChartMap I a) (transverse I a)

theorem spatialMap_transverse : spatialMap I a (transverse I a) = X := by
  have reg : IsRegular (C cA : A[X]) :=
    isRegular_iff_mem_nonZeroDivisors.mpr (Polynomial.mem_nonZeroDivisors_of_leadingCoeff
      (by simpa using exceptional_regular I a))
  apply reg.right
  have e := congrArg (spatialMap I a) (transverse_mul I a)
  rw [map_mul,spatialMap_base,spatialMap_base] at e
  dsimp only
  rw [mul_comm (X : A[X])]
  simpa only [spatialTimeMap_X,spatialTimeMap_C] using e

theorem chartHom_ext {D : Type u} [CommRing D] (g h : A →+* D)
    (eqb : g.comp (algebraMap R A) = h.comp (algebraMap R A))
    (hr : g (algebraMap R A a.val) ∈ D⁰) : g = h := by
  let t := g.comp (algebraMap R A)
  have dv (b : I) : t a.val ∣ t b.val := by
    refine ⟨g (generator I a b),?_⟩
    exact (congrArg g (generator_mul I a b)).symm.trans (by rw [map_mul,mul_comm]; rfl)
  exact (existsUnique_lift I a t hr dv).unique rfl eqb.symm

theorem old_on_old : (spatialMap I a).comp (oldChartMap I a) = C := by
  refine chartHom_ext I a (D := A[X]) ((spatialMap I a).comp (oldChartMap I a))
    (C : A →+* A[X]) ?_ ?_
  · apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply,oldChartMap_base,spatialMap_base,spatialTimeMap_C]
  · simp only [RingHom.comp_apply,oldChartMap_base,spatialMap_base,spatialTimeMap_C]
    exact Polynomial.mem_nonZeroDivisors_of_leadingCoeff (by simpa using exceptional_regular I a)

@[simp] theorem spatialBack_C (v : A) : spatialBack I a (C v) = oldChartMap I a v :=
  Polynomial.eval₂_C ..

@[simp] theorem spatialBack_X : spatialBack I a X = transverse I a := Polynomial.eval₂_X ..

theorem spatial_left :
    (spatialBack I a).comp (spatialMap I a) = RingHom.id B := by
  have reg := exceptional_regular J a'
  have dv (b : J) : algebraMap R[X] B (spatialGenerator I a).val ∣ algebraMap R[X] B b.val :=
    ⟨generator J a' b,by rw [mul_comm,generator_mul]⟩
  obtain ⟨g,hg,hu⟩ := existsUnique_lift J a' (algebraMap R[X] B) reg dv
  apply (hu _ ?_).trans (hu _ rfl).symm
  apply Polynomial.ringHom_ext
  · intro r
    simp [spatialBack,spatialTimeMap]
  · simp only [RingHom.comp_apply,spatialMap_base,spatialTimeMap_X,map_mul]
    rw [spatialBack_C,spatialBack_X]
    rw [oldChartMap_base,mul_comm,transverse_mul]

theorem spatial_right :
    (spatialMap I a).comp (spatialBack I a) = RingHom.id A[X] := by
  apply Polynomial.ringHom_ext
  · intro r
    change spatialMap I a (spatialBack I a (C r)) = C r
    simpa [spatialBack] using DFunLike.congr_fun (old_on_old I a) r
  · simp [spatialBack,spatialMap_transverse]

/-- The transverse parameter on every old chart is genuinely independent:
the affine chart of the new blowup is a full polynomial ring in time/a. -/
def spatialChartEquiv : B ≃+* A[X] :=
  RingEquiv.ofRingHom (spatialMap I a) (spatialBack I a) (spatial_right I a) (spatial_left I a)

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
