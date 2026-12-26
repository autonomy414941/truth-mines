/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.SmoothParameterIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing

/-! # Actual smooth orbit jets on the open unit group of an algebra

The local Archimedean general linear group is the unit group of its
matrix algebra. Its Banach-valued orbit derivatives at a translated
point are obtained from the derivatives at the unit. The exact matrix
sandwich map controls their polynomial growth along column unipotents.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Classical ContDiff
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (ρ : Aˣ→*(E→L[ℂ] E))

/-- The genuine open unit locus in a real algebra chart. -/
def unitAlgebraDomain (A : Type*) [Monoid A] : Set A := {a | IsUnit a}

omit [NormedAlgebra ℝ A] in
@[simp] theorem mem_unitAlgebraDomain (a : A) : a∈unitAlgebraDomain A ↔ IsUnit a := Iff.rfl

/-- Write the actual unit orbit in the ambient real algebra chart. Its
extension by zero at nonunits is used only to give a total function. -/
def unitOrbit (x : E) (a : A) : E :=
  if h : IsUnit a then ρ h.unit x else 0

omit [NormedAlgebra ℝ A] in
@[simp] theorem unitOrbit_coe (x : E) (a : Aˣ) : unitOrbit ρ x (a:A)=ρ a x := by
  rw [unitOrbit,dite_eq_left a.isUnit]
  have h : a.isUnit.unit=a := Units.ext a.isUnit.unit_spec
  rw [h]

/-- Smooth vectors are defined by differentiability in the true open
unit-algebra chart. -/
def SmoothUnitVector (x : E) : Prop :=
  ContDiffOn ℝ ∞ (unitOrbit ρ x) (unitAlgebraDomain A)

omit [NormedAlgebra ℝ A] in
theorem unitOrbit_mul_left (x : E) (a : Aˣ) (b : A) :
    unitOrbit ρ x ((a:A)*b)=ρ a (unitOrbit ρ x b) := by
  by_cases hb : IsUnit b
  · obtain ⟨u,rfl⟩ := hb
    rw [←Units.val_mul,unitOrbit_coe,unitOrbit_coe,map_mul]
    rfl
  · have hab : ¬IsUnit ((a:A)*b) := fun h=>hb (by
      have h' := a⁻¹.isUnit.mul h
      rw [←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul] at h'
      exact h')
    rw [unitOrbit,dite_eq_right hab,unitOrbit,dite_eq_right hb,map_zero]

omit [NormedAlgebra ℝ A] in
theorem unitOrbit_mul_right (x : E) (a : A) (b : Aˣ) :
    unitOrbit ρ x (a*(b:A))=unitOrbit ρ (ρ b x) a := by
  by_cases ha : IsUnit a
  · obtain ⟨u,rfl⟩ := ha
    rw [←Units.val_mul,unitOrbit_coe,unitOrbit_coe,map_mul]
    rfl
  · have hab : ¬IsUnit (a*(b:A)) := fun h=>ha (by
      have h' := h.mul b⁻¹.isUnit
      rw [mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] at h'
      exact h')
    rw [unitOrbit,dite_eq_right hab,unitOrbit,dite_eq_right ha]

/-- Real continuous-linear equivalence of the native algebra given by
left and right multiplication by units. -/
def unitSandwich (a b : Aˣ) : A ≃L[ℝ] A where
  toLinearEquiv := {
    toFun := ContinuousLinearMap.mulLeftRight ℝ A (a:A) (b:A)
    invFun := ContinuousLinearMap.mulLeftRight ℝ A (a⁻¹:Aˣ) (b⁻¹:Aˣ)
    left_inv := by
      intro x
      simp only [ContinuousLinearMap.mulLeftRight_apply]
      calc
        _ = ((a⁻¹:Aˣ):A)*(a:A)*x*((b:A)*((b⁻¹:Aˣ):A)) := by noncomm_ring
        _ = x := by simp
    right_inv := by
      intro x
      simp only [ContinuousLinearMap.mulLeftRight_apply]
      calc
        _ = (a:A)*((a⁻¹:Aˣ):A)*x*(((b⁻¹:Aˣ):A)*(b:A)) := by noncomm_ring
        _ = x := by simp
    map_add' := map_add _
    map_smul' := map_smul _ }
  continuous_toFun := (ContinuousLinearMap.mulLeftRight ℝ A (a:A) (b:A)).continuous
  continuous_invFun :=
    (ContinuousLinearMap.mulLeftRight ℝ A ((a⁻¹:Aˣ):A) ((b⁻¹:Aˣ):A)).continuous

@[simp] theorem unitSandwich_apply (a b : Aˣ) (x : A) :
    unitSandwich a b x=(a:A)*x*(b:A) := rfl

theorem norm_unitSandwich_le (a b : Aˣ) :
    ‖(unitSandwich a b : A→L[ℝ] A)‖≤‖(a:A)‖*‖(b:A)‖ :=
  ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ A (a:A) (b:A)

/-- Actual right and inverse right actions extend to real linear
equivalences of the Banach space. -/
def unitActionEquiv (a : Aˣ) : E ≃L[ℝ] E where
  toLinearEquiv := {
    toFun := ρ a
    invFun := ρ a⁻¹
    left_inv := by
      intro x
      rw [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one]
      rfl
    right_inv := by
      intro x
      rw [←mul_apply_eq_comp,←map_mul,mul_inv_cancel,map_one]
      rfl
    map_add' := map_add _
    map_smul' := map_smul ((ρ a).restrictScalars ℝ) }
  continuous_toFun := (ρ a).continuous
  continuous_invFun := (ρ a⁻¹).continuous

omit [NormedAlgebra ℝ A] in
@[simp] theorem unitActionEquiv_apply (a : Aˣ) (x : E) :
    unitActionEquiv ρ a x=ρ a x := rfl

/-- The exact translation formula in the real matrix chart. -/
theorem unitOrbit_translate_eq (x : E) (a b : Aˣ) :
    unitOrbit ρ (ρ b x)=
      unitActionEquiv ρ (a*b) ∘ unitOrbit ρ x ∘ unitSandwich (a*b)⁻¹ b := by
  funext y
  change unitOrbit ρ (ρ b x) y=ρ (a*b)
    (unitOrbit ρ x (((((a*b)⁻¹):Aˣ):A)*y*(b:A)))
  rw [unitOrbit_mul_right,←unitOrbit_mul_left]
  congr 1
  rw [←mul_assoc]
  simp only [←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]

/-- Every iterated derivative of a translated actual orbit is obtained
from its identity jet by a real linear matrix sandwich. -/
theorem iteratedFDeriv_unitOrbit_translate (x : E) (a b : Aˣ) (m : ℕ) :
    iteratedFDeriv ℝ m (unitOrbit ρ (ρ b x)) (a:A) =
      (unitActionEquiv ρ (a*b) : E→L[ℝ]E).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m (unitOrbit ρ x) 1).compContinuousLinearMap
          fun _=> (unitSandwich (a*b)⁻¹ b : A→L[ℝ]A)) := by
  let C := unitSandwich (a*b)⁻¹ b
  have hc : C (a:A)=1 := by
    change (((a*b)⁻¹:Aˣ):A)*(a:A)*(b:A)=1
    rw [mul_assoc,←Units.val_mul,←Units.val_mul,inv_mul_cancel,Units.val_one]
  rw [unitOrbit_translate_eq ρ x a b,
    ContinuousLinearEquiv.iteratedFDeriv_comp_left]
  have he := C.iteratedFDerivWithin_comp_right (unitOrbit ρ x) uniqueDiffOn_univ
    (x:=(a:A)) (mem_univ _) m
  simpa only [preimage_univ,iteratedFDerivWithin_univ,hc] using congrArg
    (fun z=>(unitActionEquiv ρ (a*b):E→L[ℝ]E).compContinuousMultilinearMap z) he

/-- Smooth vectors are stable under the actual unit action. -/
theorem smoothUnitVector_translate (x : E) (hx : SmoothUnitVector ρ x) (b : Aˣ) :
    SmoothUnitVector ρ (ρ b x) := by
  unfold SmoothUnitVector at hx ⊢
  rw [unitOrbit_translate_eq ρ x 1 b]
  apply (unitActionEquiv ρ (1*b)).contDiff.contDiffOn.comp
    (hx.comp (unitSandwich (1*b)⁻¹ b).contDiff.contDiffOn ?_)
  · intro a ha; exact mem_univ _
  · intro a ha
    change IsUnit (((((1*b)⁻¹):Aˣ):A)*a*(b:A))
    exact (((1*b)⁻¹).isUnit.mul ha).mul b.isUnit

/-- The translated genuine orbit jet is bounded by a polynomial of
the unit norms. For a column unipotent the latter are linear in its
coordinates, which supplies the required Schwartz-weighted estimates. -/
theorem norm_iteratedFDeriv_unitOrbit_translate_le
    (hnorm : ∀ a x,‖ρ a x‖=‖x‖)
    (x : E) (a b : Aˣ) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (unitOrbit ρ (ρ b x)) (a:A)‖≤
      ‖iteratedFDeriv ℝ m (unitOrbit ρ x) 1‖*
        (‖(((a*b)⁻¹:Aˣ):A)‖*‖(b:A)‖)^m := by
  let C := (unitSandwich (a*b)⁻¹ b : A→L[ℝ]A)
  let L := (unitActionEquiv ρ (a*b) : E→L[ℝ]E)
  let D := iteratedFDeriv ℝ m (unitOrbit ρ x) 1
  have hL : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound L (by norm_num) fun y=>by
    change ‖ρ (a*b) y‖≤1*‖y‖
    rw [hnorm,one_mul]
  rw [iteratedFDeriv_unitOrbit_translate]
  change ‖L.compContinuousMultilinearMap (D.compContinuousLinearMap fun _=>C)‖≤_
  calc
    _ ≤ ‖L‖*‖D.compContinuousLinearMap fun _=>C‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1*(‖D‖*∏ _ : Fin m,‖C‖) := by
      gcongr
      exact D.norm_compContinuousLinearMap_le _
    _ = ‖D‖*‖C‖^m := by simp
    _ ≤ _ := by
      gcongr
      exact norm_unitSandwich_le _ _

end TruthMines.Core.NumberTheory.Automorphic.Global
end
