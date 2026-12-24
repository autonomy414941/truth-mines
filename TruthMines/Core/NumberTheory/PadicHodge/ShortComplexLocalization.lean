module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localization of the homology of a short complex

A scalar-compatible map of short complexes which is injective
in the middle and right and permits denominators in the left
and middle induces a localization of the actual homology.
The proof is on the native kernel / boundary quotient, and the
canonical ModuleCat homology isomorphism transports it to homology.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory
open scoped nonZeroDivisors TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R F : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]
variable (C : ShortComplex (ModuleCat R)) (D : ShortComplex (ModuleCat F))
variable (φ : C ⟶ D.map (ModuleCat.restrictScalars (algebraMap R F)))

local instance : Module R (D.g.hom.ker : Type) := Module.restrictScalars R F _
local instance : IsScalarTower R F (D.g.hom.ker : Type) := IsScalarTower.restrictScalars R F _
local instance : Module R (D.g.hom.ker ⧸ D.moduleCatToCycles.range) :=
  Module.restrictScalars R F _
local instance : IsScalarTower R F (D.g.hom.ker ⧸ D.moduleCatToCycles.range) :=
  IsScalarTower.restrictScalars R F _

theorem scalarShortComplex_comm₁ (x : C.X₁) :
    D.f (φ.τ₁ x) = φ.τ₂ (C.f x) := congr($φ.comm₁₂ x)

theorem scalarShortComplex_comm₂ (x : C.X₂) :
    D.g (φ.τ₂ x) = φ.τ₃ (C.g x) := congr($φ.comm₂₃ x)

/-- The induced scalar-restricted map on the actual kernel of the second map. -/
def scalarCycleMap : C.g.hom.ker →ₗ[R] D.g.hom.ker where
  toFun x := ⟨φ.τ₂ x.val, by
    change D.g (φ.τ₂ x.val) = 0
    rw [scalarShortComplex_comm₂ C D φ]
    have h : C.g x.val = 0 := x.prop
    rw [h, map_zero]⟩
  map_add' x y := Subtype.ext (map_add φ.τ₂.hom x.val y.val)
  map_smul' a x := Subtype.ext (map_smul φ.τ₂.hom a x.val)

@[simp] theorem scalarCycleMap_apply (x : C.g.hom.ker) :
    (scalarCycleMap C D φ x).val = φ.τ₂ x.val := rfl

theorem scalarCycleMap_boundary (x : C.X₁) :
    scalarCycleMap C D φ (C.moduleCatToCycles x) = D.moduleCatToCycles (φ.τ₁ x) :=
  Subtype.ext (scalarShortComplex_comm₁ C D φ x).symm

/-- The map of the canonical kernel/boundary quotient induced by the
map of short complexes. -/
def scalarHomologyQuotientMap : (C.g.hom.ker ⧸ C.moduleCatToCycles.range) →ₗ[R]
    (D.g.hom.ker ⧸ D.moduleCatToCycles.range) :=
  C.moduleCatToCycles.range.liftQ
    ((D.moduleCatToCycles.range.mkQ.restrictScalars R).comp (scalarCycleMap C D φ))
    (by
      rintro _ ⟨x,rfl⟩
      change D.moduleCatToCycles.range.mkQ (scalarCycleMap C D φ (C.moduleCatToCycles x)) = 0
      rw [scalarCycleMap_boundary, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨φ.τ₁ x,rfl⟩)

@[simp] theorem scalarHomologyQuotientMap_mk (x : C.g.hom.ker) :
    scalarHomologyQuotientMap C D φ (C.moduleCatToCycles.range.mkQ x) =
      D.moduleCatToCycles.range.mkQ (scalarCycleMap C D φ x) := rfl

variable (hi₂ : Function.Injective φ.τ₂) (hi₃ : Function.Injective φ.τ₃)
variable (hd₁ : ∀ y : D.X₁, ∃ (s : R⁰) (x : C.X₁),
  φ.τ₁ x = (algebraMap R F (s : R)) • y)
variable (hd₂ : ∀ y : D.X₂, ∃ (s : R⁰) (x : C.X₂),
  φ.τ₂ x = (algebraMap R F (s : R)) • y)

include hi₃ hd₂ in
theorem scalarCycleMap_denominator (y : D.g.hom.ker) :
    ∃ (s : R⁰) (x : C.g.hom.ker),
      scalarCycleMap C D φ x = (algebraMap R F (s : R)) • y := by
  obtain ⟨s,x,hx⟩ := hd₂ y.val
  have h : C.g x = 0 := by
    apply hi₃
    rw [← scalarShortComplex_comm₂ C D φ x, hx, map_smul, map_zero]
    have hy : D.g y.val = 0 := y.prop
    rw [hy, smul_zero]
  exact ⟨s,⟨x,h⟩,Subtype.ext hx⟩

include hi₂ hi₃ hd₁ hd₂ in
/-- Localization commutes with homology of the short complex by explicit
lifting of cycles and clearing denominators of boundary witnesses. -/
theorem scalarHomologyQuotientMap_isLocalized :
    IsLocalizedModule R⁰ (scalarHomologyQuotientMap C D φ) := by
  constructor
  · intro s
    rw [← (Algebra.lsmul R (A := F) R (D.g.hom.ker ⧸ D.moduleCatToCycles.range)).commutes]
    exact (IsLocalization.map_units F s).map _
  · intro y
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨s,x,hx⟩ := scalarCycleMap_denominator C D φ hi₃ hd₂ z
    refine ⟨⟨C.moduleCatToCycles.range.mkQ x,s⟩, ?_⟩
    rw [scalarHomologyQuotientMap_mk, hx, map_smul]
    rfl
  · intro x y hxy
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change scalarHomologyQuotientMap C D φ (C.moduleCatToCycles.range.mkQ u) =
      scalarHomologyQuotientMap C D φ (C.moduleCatToCycles.range.mkQ v) at hxy
    rw [scalarHomologyQuotientMap_mk, scalarHomologyQuotientMap_mk,
      Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hxy
    obtain ⟨b,hb⟩ := hxy
    obtain ⟨s,a,ha⟩ := hd₁ b
    refine ⟨s, ?_⟩
    change (s : R) • C.moduleCatToCycles.range.mkQ u =
      (s : R) • C.moduleCatToCycles.range.mkQ v
    rw [← map_smul, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨a,Subtype.ext (hi₂ ?_)⟩
    change φ.τ₂ (C.f a) = φ.τ₂ ((s : R) • u.val - (s : R) • v.val)
    rw [← scalarShortComplex_comm₁ C D φ a, ha, map_smul, map_sub, map_smul, map_smul]
    let pu : D.X₂ := φ.τ₂ u.val
    let pv : D.X₂ := φ.τ₂ v.val
    change (algebraMap R F (s : R)) • D.f b =
      (algebraMap R F (s : R)) • pu - (algebraMap R F (s : R)) • pv
    have hb' : D.f b = pu - pv := congrArg Subtype.val hb
    rw [hb', smul_sub]

/-- The induced localization isomorphism on the actual homology
objects, obtained through the existing kernel/boundary quotient iso. -/
def scalarShortComplexHomologyEquiv :
    F ⊗[R] (C.homology : Type) ≃ₗ[F] D.homology :=
  (C.moduleCatHomologyIso.toLinearEquiv.baseChange R F _ _).trans
    (((isLocalizedModule_iff_isBaseChange R⁰ F (scalarHomologyQuotientMap C D φ)).1
      (scalarHomologyQuotientMap_isLocalized C D φ hi₂ hi₃ hd₁ hd₂)).equiv.trans
      D.moduleCatHomologyIso.toLinearEquiv.symm)

/-- The isomorphism sends pure tensors to the class induced by the
actual short-complex map, described in the canonical homology quotient. -/
theorem scalarShortComplexHomologyEquiv_tmul (a : F) (x : C.homology) :
    scalarShortComplexHomologyEquiv C D φ hi₂ hi₃ hd₁ hd₂ (a ⊗ₜ x) =
      a • D.moduleCatHomologyIso.toLinearEquiv.symm
        (scalarHomologyQuotientMap C D φ (C.moduleCatHomologyIso.toLinearEquiv x)) := by
  let hbc := (isLocalizedModule_iff_isBaseChange R⁰ F (scalarHomologyQuotientMap C D φ)).1
    (scalarHomologyQuotientMap_isLocalized C D φ hi₂ hi₃ hd₁ hd₂)
  simp only [scalarShortComplexHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  change D.moduleCatHomologyIso.toLinearEquiv.symm
      (hbc.equiv (a ⊗ₜ C.moduleCatHomologyIso.toLinearEquiv x)) = _
  rw [IsBaseChange.equiv_tmul hbc, map_smul]

end TruthMines.Core.NumberTheory.PadicHodge
