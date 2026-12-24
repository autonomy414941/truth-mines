/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.LocalNormReciprocity
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.FieldTransport
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Elliptic matrix norm criterion over p-adic fields

Arthur–Clozel, Simple Algebras, Base Change, I §1 Lemma 1.4. The
norm subgroup of the cyclic étale tensor algebra is the norm subgroup
of the actual p-adic compositum, so local norm compatibility equates
the exact ordered matrix norm condition with the scalar determinant
norm condition. The final theorem uses arbitrary abstract finite
extensions of the p-adic field, not a selected polynomial model or
residue-field approximation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 400000

open scoped TensorProduct
open Matrix Module Algebra Polynomial
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

namespace PadicTensorNorm

open IntermediateField TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith.Local
open TensorCompositum

variable {p : ℕ} [Fact p.Prime]
variable (F E T : IntermediateField ℚ_[p] (Qpbar p)) [Fact (F ≤ E)] [Fact (F ≤ T)]
variable [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] T]

local notation "Compositum" => (T ⊔ E : IntermediateField ℚ_[p] (Qpbar p))
local instance : Algebra F E := (IntermediateField.inclusion (Fact.out : F ≤ E)).toRingHom.toAlgebra
local instance : Algebra F T := (IntermediateField.inclusion (Fact.out : F ≤ T)).toRingHom.toAlgebra
local instance : Algebra F Compositum := (IntermediateField.inclusion ((Fact.out : F ≤ T).trans le_sup_left)).toRingHom.toAlgebra
local instance : Algebra E Compositum := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
local instance : Algebra T Compositum := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
local instance : IsScalarTower ℚ_[p] F E := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower ℚ_[p] F Compositum := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower ℚ_[p] E Compositum := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower ℚ_[p] T Compositum := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower F E Compositum := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower F T Compositum := IsScalarTower.of_algebraMap_eq' rfl

-- Work with the exact field ranges of the native embeddings.
omit [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] T] in
private theorem compositum_sup :
    (IsScalarTower.toAlgHom F E Compositum).fieldRange ⊔ (IsScalarTower.toAlgHom F T Compositum).fieldRange = ⊤ := by
  apply IntermediateField.restrictScalars_injective ℚ_[p]
  rw [← IntermediateField.restrictScalars_sup]
  change IntermediateField.restrict (le_sup_right : E ≤ Compositum) ⊔
    IntermediateField.restrict (le_sup_left : T ≤ Compositum) = ⊤
  apply IntermediateField.lift_injective (T ⊔ E)
  rw [IntermediateField.lift_sup, IntermediateField.lift_restrict,
    IntermediateField.lift_restrict,IntermediateField.lift_top,sup_comm]

private theorem compositum_generated :
    Algebra.adjoin T (Set.range (algebraMap E Compositum)) = ⊤ := by
  let : FiniteDimensional T Compositum := FiniteDimensional.right ℚ_[p] T Compositum
  rw [← IntermediateField.adjoin_toSubalgebra, ← IntermediateField.top_toSubalgebra]
  apply congrArg IntermediateField.toSubalgebra
  let D := IntermediateField.adjoin T (Set.range (algebraMap E Compositum))
  have hD₁ : IntermediateField.restrict (le_sup_right : E ≤ Compositum) ≤ D.restrictScalars ℚ_[p] := by
    intro x hx
    change x ∈ D
    exact subset_adjoin _ _ hx
  have hD₂ : IntermediateField.restrict (le_sup_left : T ≤ Compositum) ≤ D.restrictScalars ℚ_[p] := by
    intro x hx
    change x ∈ D
    obtain ⟨y,rfl⟩ := hx
    exact D.algebraMap_mem y
  have he : IntermediateField.restrict (le_sup_right : E ≤ Compositum) ⊔
      IntermediateField.restrict (le_sup_left : T ≤ Compositum) = ⊤ := by
    apply IntermediateField.lift_injective (T ⊔ E)
    rw [IntermediateField.lift_sup, IntermediateField.lift_restrict,
      IntermediateField.lift_restrict,IntermediateField.lift_top,sup_comm]
  apply IntermediateField.restrictScalars_injective ℚ_[p]
  exact top_unique (he ▸ sup_le hD₁ hD₂)

omit [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] T] in
set_option synthInstance.maxHeartbeats 80000 in
private theorem compositum_galois [IsGalois F E] : IsGalois T Compositum := by
  let E' := (IsScalarTower.toAlgHom F E Compositum).fieldRange
  let T' := (IsScalarTower.toAlgHom F T Compositum).fieldRange
  let e : E ≃ₐ[F] E' := (IsScalarTower.toAlgHom F E Compositum).equivFieldRange
  let t : T ≃ₐ[F] T' := (IsScalarTower.toAlgHom F T Compositum).equivFieldRange
  let : IsGalois F E' := IsGalois.of_algEquiv e
  let : FiniteDimensional F E := FiniteDimensional.right ℚ_[p] F E
  let : FiniteDimensional F E' := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  let : IsGalois T' Compositum := IsGalois.sup_right E' T' (compositum_sup F E T)
  let t₀ : T' ≃+* T := t.symm.toRingEquiv
  refine IsGalois.of_equiv_equiv (F:=T') (E:=Compositum) (M:=T) (N:=Compositum)
    (f:=t₀) (g:=RingEquiv.refl Compositum) ?_
  apply RingHom.ext
  intro x
  change algebraMap T Compositum (t.symm x) = x.val
  exact congrArg Subtype.val (t.apply_symm_apply x)

omit [FiniteDimensional ℚ_[p] F] in
/-- The norm subgroup of the cyclic tensor algebra is the norm subgroup
of the actual finite p-adic compositum. -/
theorem tensorNorm_iff [IsGalois F E] [IsCyclic Gal(E/F)]
    (x : Tˣ) :
    x ∈ (Units.map (Algebra.norm T (S:=T ⊗[F] E))).range ↔
      x ∈ (LocalNormTransport.localNorm (le_sup_left : T ≤ Compositum)).range := by
  let : FiniteDimensional F E := FiniteDimensional.right ℚ_[p] F E
  let : FiniteDimensional T Compositum := FiniteDimensional.right ℚ_[p] T Compositum
  let : IsGalois T Compositum := compositum_galois F E T
  change x ∈ (Units.map (Algebra.norm T (S:=T ⊗[F] E))).range ↔
    x ∈ (Units.map (Algebra.norm T (S:=Compositum))).range
  rw [TensorCompositum.tensorNorm_range_eq_compositum
    (F:=F) (E:=E) (T:=T) (M:=Compositum) (compositum_generated E T)]

/-- Norm compatibility for the actual cyclic tensor product over finite
p-adic fields, including ramified and non-disjoint extensions. -/
theorem tensorNorm_baseChange_iff (ι : qbar →+* Qpbar p)
    [IsGalois F E] [IsCyclic Gal(E/F)] (x : Tˣ) :
    x ∈ (Units.map (Algebra.norm T (S:=T ⊗[F] E))).range ↔
      LocalNormTransport.localNorm (Fact.out : F ≤ T) x ∈
        (LocalNormTransport.localNorm (Fact.out : F ≤ E)).range :=
  (tensorNorm_iff F E T x).trans
    (LocalNormTransport.norm_compositum_iff ι F E T (Fact.out : F ≤ E) (Fact.out : F ≤ T) x)

end PadicTensorNorm

namespace PadicSubfieldEllipticNorm

open IntermediateField TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open EllipticNorm

variable {F₀ : Type*} [Field F₀] {n : ℕ}

variable {p : ℕ} [Fact p.Prime]
variable (F E : IntermediateField ℚ_[p] (Qpbar p)) [Fact (F ≤ E)]
variable [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
local instance : Algebra F E := (IntermediateField.inclusion (Fact.out : F ≤ E)).toRingHom.toAlgebra
local instance : IsScalarTower ℚ_[p] F E := IsScalarTower.of_algebraMap_eq' rfl
local instance : FiniteDimensional F E := FiniteDimensional.right ℚ_[p] F E

-- The third field may be given as an abstract finite-dimensional field
-- extension of F, not as a preselected subfield of the fixed closure.
theorem norm_tensor_abstractThird (ι : qbar →+* Qpbar p)
    [IsGalois F E] [IsCyclic Gal(E/F)] (D : Type*) [Field D] [Algebra F D]
    [FiniteDimensional F D] (z : Dˣ) :
    (∃ x : (D ⊗[F] E)ˣ, Algebra.norm D x.val = z.val) ↔
      ∃ y : Eˣ, Algebra.norm F y.val = Algebra.norm F z.val := by
  let : Algebra ℚ_[p] D := ((algebraMap F D).comp (algebraMap ℚ_[p] F)).toAlgebra
  let : IsScalarTower ℚ_[p] F D := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional ℚ_[p] D := FiniteDimensional.trans ℚ_[p] F D
  let j : D →ₐ[F] Qpbar p := IsAlgClosed.lift
  let j₀ := j.restrictScalars ℚ_[p]
  let T := j₀.fieldRange
  let e₀ : D ≃ₐ[ℚ_[p]] T := j₀.equivFieldRange
  have hFT : F ≤ T := by
    intro x hx
    exact ⟨algebraMap F D ⟨x,hx⟩,j.commutes ⟨x,hx⟩⟩
  let : FiniteDimensional ℚ_[p] T := FiniteDimensional.of_surjective e₀.toLinearMap e₀.surjective
  let : Fact (F ≤ T) := ⟨hFT⟩
  let : Algebra F T := (IntermediateField.inclusion hFT).toRingHom.toAlgebra
  let e : D ≃ₐ[F] T :=
    { e₀.toRingEquiv with commutes' := fun a => Subtype.ext (j.commutes a) }
  let g := Algebra.TensorProduct.congr (S:=F) e (AlgEquiv.refl : E ≃ₐ[F] E)
  let z' : Tˣ := Units.map e.toMonoidHom z
  have hnorm (x : D ⊗[F] E) : e (Algebra.norm D x) = Algebra.norm T (g x) := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact Algebra.norm_eq_of_equiv_equiv e.toRingEquiv g.toRingEquiv (by ext a; rfl) x
  have hscalar : Algebra.norm F z'.val = Algebra.norm F z.val :=
    Algebra.norm_eq_of_algEquiv e z.val
  have h := PadicTensorNorm.tensorNorm_baseChange_iff F E T ι z'
  change z' ∈ (Units.map (Algebra.norm T (S:=T ⊗[F] E))).range ↔
    Units.map (Algebra.norm F) z' ∈ (Units.map (Algebra.norm F (S:=E))).range at h
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := h.mp ⟨Units.map g.toMonoidHom x,Units.ext ((hnorm x.val).symm.trans (congrArg e hx))⟩
    exact ⟨y,(congrArg Units.val hy).trans hscalar⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := h.mpr ⟨y,Units.ext (hy.trans hscalar.symm)⟩
    let x' := Units.map g.symm.toMonoidHom x
    refine ⟨x',e.injective ?_⟩
    rw [hnorm]
    change Algebra.norm T (g (g.symm x.val)) = e z.val
    rw [g.apply_symm_apply]
    exact congrArg Units.val hx

/-- Arthur–Clozel I §1 Lemma 1.4 (finite extensions of the p-adic field):
an actual regular elliptic matrix is a cyclic norm exactly when its
determinant is a field norm. No primeness or unramified restriction on
the field extension. -/
theorem elliptic_exact_norm_iff_det (ι : qbar →+* Qpbar p)
    [IsGalois F E] [IsCyclic Gal(E/F)]
    (u : GeneralLinearGroup (Fin n) F) [Fact (Irreducible u.val.charpoly)]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) :
    (∃ a : GeneralLinearGroup (Fin n) E, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u) ↔
    ∃ y : Eˣ, Algebra.norm F y.val = u.val.det := by
  let : FiniteDimensional F (AdjoinRoot u.val.charpoly) :=
    (AdjoinRoot.powerBasis' u.val.charpoly_monic).finite
  let z := ellipticRootUnit u
  rw [EllipticNorm.elliptic_exact_norm_iff u σ hσ]
  exact (norm_tensor_abstractThird F E ι (AdjoinRoot u.val.charpoly) z).trans (by
    rw [show z.val = AdjoinRoot.root u.val.charpoly from rfl,norm_root_charpoly])


/-- The norm-class criterion does not require choosing a global
embedding into the p-adic algebraic closure as an input. -/
theorem elliptic_norm_class_iff_det
    [IsGalois F E] [IsCyclic Gal(E/F)]
    (u : GeneralLinearGroup (Fin n) F) [Fact (Irreducible u.val.charpoly)]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) :
    ConjClasses.mk u ∈ Set.range (rationalNormClasses σ hσ n) ↔
    ∃ y : Eˣ, Algebra.norm F y.val = u.val.det := by
  rw [rationalNormClasses_mem_range_iff_exactRepresentative,
    ← elliptic_exact_norm_iff_det F E (IsAlgClosed.lift (R:=ℚ)).toRingHom u σ hσ]
  exact ⟨fun ⟨a,ha⟩ => ⟨a.val,ha⟩,
    fun ⟨a,ha⟩ => ⟨⟨a,mem_rationalNorm_centralizer ha⟩,ha⟩⟩

end PadicSubfieldEllipticNorm

namespace PadicEllipticNorm
open IntermediateField TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open FieldTransport
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]
variable {F E : Type*} [Field F] [Field E]
  [aF : Algebra ℚ_[p] F] [aE : Algebra ℚ_[p] E] [Algebra F E] [tw : IsScalarTower ℚ_[p] F E]
  [dF : FiniteDimensional ℚ_[p] F] [dE : FiniteDimensional ℚ_[p] E]
  [IsGalois F E] [IsCyclic Gal(E/F)]

include hp aF aE tw dF dE in
/-- Arthur–Clozel I §1 Lemma 1.4 for all abstract finite extensions of
the p-adic field, with no chosen realization in its algebraic closure. -/
theorem elliptic_exact_norm_iff_det {n : ℕ}
    (u : GeneralLinearGroup (Fin n) F) [Fact (Irreducible u.val.charpoly)]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) :
    (∃ a : GeneralLinearGroup (Fin n) E, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u) ↔
    ∃ y : Eˣ, Algebra.norm F y.val = u.val.det := by
  let j : E →ₐ[ℚ_[p]] Qpbar p := IsAlgClosed.lift
  let i : F →ₐ[ℚ_[p]] Qpbar p := j.comp (IsScalarTower.toAlgHom ℚ_[p] F E)
  let F' := i.fieldRange
  let E' := j.fieldRange
  let f : F ≃ₐ[ℚ_[p]] F' := i.equivFieldRange
  let e : E ≃ₐ[ℚ_[p]] E' := j.equivFieldRange
  have hFE : F' ≤ E' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨algebraMap F E a,rfl⟩
  let : Fact (F' ≤ E') := ⟨hFE⟩
  let : FiniteDimensional ℚ_[p] F' := FiniteDimensional.of_surjective f.toLinearMap f.surjective
  let : FiniteDimensional ℚ_[p] E' := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  let : Algebra F' E' := (IntermediateField.inclusion hFE).toRingHom.toAlgebra
  have he (a : F) : e (algebraMap F E a) = algebraMap F' E' (f a) := Subtype.ext rfl
  let : IsGalois F' E' := IsGalois.of_equiv_equiv (f:=f.toRingEquiv) (g:=e.toRingEquiv)
    (RingHom.ext fun a => (he a).symm)
  let t := galTransport f.toRingEquiv e.toRingEquiv he
  let : IsCyclic Gal(E'/F') := isCyclic_of_surjective t t.surjective
  have ht := galTransport_generator f.toRingEquiv e.toRingEquiv he σ hσ
  let u' := GeneralLinearGroup.map f.toRingEquiv.toRingHom u
  have hu' : Irreducible u'.val.charpoly :=
    irreducible_charpoly_of_ringEquiv f.toRingEquiv u Fact.out
  let : Fact (Irreducible u'.val.charpoly) := ⟨hu'⟩
  exact (exactNorm_transport_iff f.toRingEquiv e.toRingEquiv he σ u).trans
    ((PadicSubfieldEllipticNorm.elliptic_exact_norm_iff_det F' E'
      (IsAlgClosed.lift (R:=ℚ)).toRingHom u' (t σ) ht).trans
      (determinantNorm_transport_iff f.toRingEquiv e.toRingEquiv he u).symm)

end PadicEllipticNorm

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
