/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.AdjointFixedLie
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.RationalTorus
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The rational torus as an actual unit algebra, and its local power chart

The ordinary torus group used by the orbit integral is identified with
the units of the actual matrix centralizer algebra. Its Lie algebra is
the same fixed subspace already used to compute the discriminant.
The local degree power map is a strict analytic chart even when the
residue characteristic divides the cyclic degree.
-/

@[expose] public section
noncomputable section

open Matrix Module Set
open scoped Matrix.Norms.Operator

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F : Type*} [Field F] {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "M" => Matrix (Fin n) (Fin n) F

/-- The actual rational matrix centralizer subalgebra. -/
def torusAlgebra (u : B) : Subalgebra F M := Subalgebra.centralizer F {u.val}

theorem mem_torusAlgebra_iff (u : B) (X : M) :
    X ∈ torusAlgebra u ↔ Commute X u.val := by
  rw [torusAlgebra,Subalgebra.mem_centralizer_iff]
  exact ⟨fun h => (h u.val rfl).symm,fun h g hg => by rw [Set.mem_singleton_iff.mp hg]; exact h.eq.symm⟩

/-- The additive subspace is exactly the rational Lie torus. -/
theorem torusAlgebra_toSubmodule (u : B) : (torusAlgebra u).toSubmodule = lieTorus u := by
  ext X
  exact (mem_torusAlgebra_iff u X).trans (mem_lieTorus_iff u X).symm

/-- The faithful identification of units of the centralizer algebra with
the actual centralizer subgroup of the general linear group. -/
def torusAlgebraUnitsEquiv (u : B) : (torusAlgebra u)ˣ ≃* rationalTorus u := by
  let A := torusAlgebra u
  let f : Aˣ →* rationalTorus u :=
    (Units.map A.val.toMonoidHom).codRestrict _ (fun x => by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      apply Units.ext
      exact ((mem_torusAlgebra_iff u x.val.val).mp x.val.prop).eq)
  apply MulEquiv.ofBijective f
  constructor
  · intro x y h
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun g : rationalTorus u => g.val.val) h
  · intro g
    let x : Aˣ := {
      val := ⟨g.val.val,(mem_torusAlgebra_iff u _).mpr
        (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp g.prop))⟩
      inv := ⟨g.val⁻¹.val,(mem_torusAlgebra_iff u _).mpr
        (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp g⁻¹.prop))⟩
      val_inv := Subtype.ext (Units.mul_inv g.val)
      inv_val := Subtype.ext (Units.inv_mul g.val) }
    exact ⟨x,Subtype.ext (Units.ext rfl)⟩

@[simp] theorem torusAlgebraUnitsEquiv_apply (u : B) (x : (torusAlgebra u)ˣ) :
    (torusAlgebraUnitsEquiv u x).val.val = x.val.val := rfl

@[simp] theorem torusAlgebraUnitsEquiv_symm_apply (u : B) (g : rationalTorus u) :
    ((torusAlgebraUnitsEquiv u).symm g).val.val = g.val.val := by
  rw [← torusAlgebraUnitsEquiv_apply,(torusAlgebraUnitsEquiv u).apply_symm_apply]

section Topological

variable {K : Type*} [NontriviallyNormedField K]

/-- The same unit identification is a continuous group isomorphism
for the native topologies (not just a finite-dimensional algebraic model). -/
def torusAlgebraUnitsHomeomorph (u : GeneralLinearGroup (Fin n) K) : (torusAlgebra u)ˣ ≃ₜ* rationalTorus u where
  toMulEquiv := torusAlgebraUnitsEquiv u
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have hv : Continuous (fun x : (torusAlgebra u)ˣ => (torusAlgebraUnitsEquiv u x).val.val) :=
      continuous_subtype_val.comp Units.continuous_val
    apply Units.continuous_iff.mpr
    refine ⟨hv,?_⟩
    change Continuous (fun x : (torusAlgebra u)ˣ => ((torusAlgebraUnitsEquiv u x).val⁻¹).val)
    simpa only [Function.comp_def,map_inv,Subgroup.coe_inv] using hv.comp continuous_inv
  continuous_invFun := by
    have hv : Continuous (fun g : rationalTorus u => ((torusAlgebraUnitsEquiv u).symm g).val) := by
      apply continuous_induced_rng.mpr
      simpa only [Function.comp_def,torusAlgebraUnitsEquiv_symm_apply] using
        (Units.continuous_val.comp (continuous_subtype_val : Continuous (fun g : rationalTorus u => g.val)))
    apply Units.continuous_iff.mpr
    refine ⟨hv,?_⟩
    change Continuous (fun g : rationalTorus u => (((torusAlgebraUnitsEquiv u).symm g)⁻¹).val)
    simpa only [Function.comp_def,map_inv] using hv.comp continuous_inv

end Topological

section Power

variable {k A : Type*} [NontriviallyNormedField k] [CharZero k] [CompleteSpace k]
variable [NormedRing A] [NormedAlgebra k A] [FiniteDimensional k A]

omit [CharZero k] [CompleteSpace k] [FiniteDimensional k A] in
/-- The strict derivative of the genuine degree power map at the
identity of a normed algebra is multiplication by that degree. -/
theorem strictDerivative_pow_one (d : ℕ) :
    HasStrictFDerivAt (fun x : A => x^d) ((d : k) • ContinuousLinearMap.id k A) 1 := by
  refine (hasStrictFDerivAt_pow' (𝕜:=k) (𝔸:=A) d (x:=1)).congr_fderiv ?_
  ext x
  simp [Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]

variable (k A)

/-- The differential of the degree power map at identity, as an actual
invertible linear map. -/
def powerScale (d : ℕ) (hd : d ≠ 0) : A ≃L[k] A :=
  (LinearEquiv.smulOfNeZero k A (d : k) (Nat.cast_ne_zero.mpr hd)).toContinuousLinearEquiv

theorem powerScale_derivative (d : ℕ) (hd : d ≠ 0) :
    HasStrictFDerivAt (fun x : A => x^d) (powerScale k A d hd).toContinuousLinearMap 1 := by
  have he : (powerScale k A d hd).toContinuousLinearMap = (d : k) • ContinuousLinearMap.id k A := by
    ext x
    rfl
  rw [he]
  exact strictDerivative_pow_one d

include k in
/-- The power map admits a genuine open local chart through the identity
in characteristic zero, for every positive degree. -/
def powerChart (d : ℕ) (hd : d ≠ 0) : OpenPartialHomeomorph A A := by
  let : CompleteSpace A := FiniteDimensional.complete k A
  exact (powerScale_derivative k A d hd).toOpenPartialHomeomorph _

@[simp] theorem powerChart_apply (d : ℕ) (hd : d ≠ 0) (x : A) :
    powerChart k A d hd x = x^d := rfl

theorem one_mem_powerChart_source (d : ℕ) (hd : d ≠ 0) :
    (1:A) ∈ (powerChart k A d hd).source := by
  let : CompleteSpace A := FiniteDimensional.complete k A
  exact (powerScale_derivative k A d hd).mem_toOpenPartialHomeomorph_source

theorem one_mem_powerChart_target (d : ℕ) (hd : d ≠ 0) :
    (1:A) ∈ (powerChart k A d hd).target := by
  let : CompleteSpace A := FiniteDimensional.complete k A
  simpa only [powerChart,one_pow] using (powerScale_derivative k A d hd).image_mem_toOpenPartialHomeomorph_target

include k in
/-- The degree power map on actual units has a continuous local right
inverse on an open neighborhood of one. -/
theorem exists_local_unit_power_chart (d : ℕ) (hd : d ≠ 0) :
    ∃ S U : Set Aˣ, IsOpen S ∧ IsOpen U ∧ 1 ∈ S ∧ 1 ∈ U ∧ ∃ r : U → Aˣ,
      Continuous r ∧ (∀ a : U, r a ∈ S ∧ r a ^ d = a.val) ∧
      (∀ b : Aˣ, b ∈ S → ∃ h : b^d ∈ U, r ⟨b^d,h⟩ = b) := by
  let : CompleteSpace A := FiniteDimensional.complete k A
  let e := powerChart k A d hd
  let S := e.source ∩ {a : A | IsUnit a}
  let W := e '' S
  let U : Set Aˣ := Units.val ⁻¹' W
  let S' : Set Aˣ := Units.val ⁻¹' S
  have hS : IsOpen S := e.open_source.inter Units.isOpen
  have hW : IsOpen W := e.isOpen_image_of_subset_source hS inter_subset_left
  have hU : IsOpen U := hW.preimage Units.continuous_val
  have h1 : (1 : Aˣ) ∈ U := by
    refine ⟨1,⟨one_mem_powerChart_source k A d hd,isUnit_one⟩,?_⟩
    simp [e]
  have ht (a : U) : a.val.val ∈ e.target := by
    obtain ⟨x,hx,he⟩ := a.prop
    rw [← he]
    exact e.map_source hx.1
  have hm (a : U) : e.symm a.val.val ∈ S := by
    obtain ⟨x,hx,he⟩ := a.prop
    rwa [← he,e.left_inv hx.1]
  have hu (a : U) : IsUnit (e.symm a.val.val) := (hm a).2
  let r : U → Aˣ := fun a => (hu a).unit
  have hr (a : U) : (r a).val = e.symm a.val.val := (hu a).unit_spec
  refine ⟨S',U,hS.preimage Units.continuous_val,hU,
    ⟨one_mem_powerChart_source k A d hd,isUnit_one⟩,h1,r,?_,?_,?_⟩
  · apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    let z : U → e.target := fun a => ⟨a.val.val,ht a⟩
    have hz : Continuous z := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
    have hcont := (continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm).comp hz
    exact hcont.congr (fun a => (hr a).symm)
  · intro a
    refine ⟨?_,?_⟩
    · change (r a).val ∈ S
      rw [hr]
      exact hm a
    · apply Units.ext
      change (r a).val^d = a.val.val
      rw [hr,← powerChart_apply k A d hd]
      exact e.right_inv (ht a)
  · intro b hb
    have h : b^d ∈ U := ⟨b.val,hb,by change e b.val = b.val^d; rfl⟩
    refine ⟨h,Units.ext ?_⟩
    rw [hr]
    change e.symm (b.val^d) = b.val
    change e.symm (e b.val) = b.val
    exact e.left_inv hb.1

end Power

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
