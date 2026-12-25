/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierSequence
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Artin–Schreier with arbitrary prime-torsion coefficients

Tensor the prime-field exact sequence with the given representation and
use the semilinear diagonal Galois action on its scalar extension.
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
variable (p : ℕ) [Fact p.Prime] [CharP L p]

local instance tensorPrimeFieldAlgebra : Algebra (ZMod p) L := ZMod.algebra L p

def primeLinearGaloisAction : Representation (ZMod p) (L ≃ₐ[K] L) L where
  toFun g := g.toRingHom.toAddMonoidHom.toZModLinearMap p
  map_one' := by ext x; rfl
  map_mul' g h := by ext x; rfl

variable (A : Rep.{0,0,0} ℤ (L ≃ₐ[K] L)) (ht : ∀ a : A, p • a = 0)

/-- The actual scalar extension of the coefficient module and the diagonal
Galois action, viewed as an integer-linear representation. -/
abbrev artinSchreierTensorRep (A : Rep.{0,0,0} ℤ (L ≃ₐ[K] L)) (ht : ∀ a : A, p • a = 0) : Rep.{0,0,0} ℤ (L ≃ₐ[K] L) := by
  letI : Module (ZMod p) (A : Type) := AddCommGroup.zmodModule (n := p) ht
  let r : Representation (ZMod p) (L ≃ₐ[K] L) (A : Type) :=
    { toFun := fun g => (A.ρ g).toAddMonoidHom.toZModLinearMap p
      map_one' := by
        ext a
        change A.ρ 1 a = a
        rw [map_one]; rfl
      map_mul' := fun g h => by
        ext a
        change A.ρ (g*h) a = A.ρ g (A.ρ h a)
        rw [map_mul]; rfl }
  let s := Representation.tprod (primeLinearGaloisAction (K := K) (L := L) p) r
  exact Rep.of
    { toFun := fun g => (s g).restrictScalars ℤ
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }

private def artinSchreierTensorModule :
    Module L (artinSchreierTensorRep p A ht).V := by
  letI : Module (ZMod p) (A : Type) := AddCommGroup.zmodModule (n := p) ht
  change Module L (L ⊗[ZMod p] (A : Type))
  infer_instance

/-- Scalar extension carries the genuine semilinear Galois action. -/
theorem artinSchreierTensor_acyclic (n : ℕ) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep (artinSchreierTensorRep p A ht))) := by
  letI : Module (ZMod p) (A : Type) := AddCommGroup.zmodModule (n := p) ht
  letI := artinSchreierTensorModule p A ht
  apply semilinearGaloisCohomology_succ_subsingleton (artinSchreierTensorRep p A ht) _ n
  intro g x a
  change L ⊗[ZMod p] (A : Type) at a
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul y b =>
    rw [TensorProduct.smul_tmul']
    simp [artinSchreierTensorRep, Representation.tprod, primeLinearGaloisAction, map_mul,
      TensorProduct.smul_tmul']
  | add u v hu hv =>
    calc
      _ = (artinSchreierTensorRep p A ht).ρ g (x • u) +
        (artinSchreierTensorRep p A ht).ρ g (x • v) := by rw [smul_add,map_add]
      _ = _ := by rw [hu,hv,map_add,smul_add]

/-- The tensor representation is discrete continuous when the original
module has locally constant orbits. -/
theorem artinSchreierTensor_orbit_locallyConstant
    (hA : ∀ a : A, IsLocallyConstant (fun g : L ≃ₐ[K] L => A.ρ g a)) :
    ∀ a : artinSchreierTensorRep p A ht, IsLocallyConstant
      (fun g : L ≃ₐ[K] L => (artinSchreierTensorRep p A ht).ρ g a) := by
  letI : Module (ZMod p) (A : Type) := AddCommGroup.zmodModule (n := p) ht
  intro a
  change L ⊗[ZMod p] (A : Type) at a
  induction a using TensorProduct.induction_on with
  | zero =>
    have h : (fun g : L ≃ₐ[K] L => (artinSchreierTensorRep p A ht).ρ g (0 : L ⊗[ZMod p] (A : Type))) =
        fun _ => 0 := funext fun _ => map_zero _
    rw [h]
    exact IsLocallyConstant.const _
  | tmul x b =>
    have hx := additiveGaloisOrbit_locallyConstant K L (show (Rep.ofAlgebraAut K L).V from x)
    change IsLocallyConstant (fun g : L ≃ₐ[K] L => g x) at hx
    have h := hx.comp₂ (hA b) (fun y z => y ⊗ₜ[ZMod p] z)
    have he : (fun g : L ≃ₐ[K] L => (artinSchreierTensorRep p A ht).ρ g
        (x ⊗ₜ[ZMod p] b)) = (fun g => (g x) ⊗ₜ[ZMod p] (A.ρ g b)) := by
      funext g
      simp [artinSchreierTensorRep, Representation.tprod, primeLinearGaloisAction]
    rw [he]
    exact h
  | add u v hu hv =>
    have h := hu.comp₂ hv (·+·)
    have he : (fun g : L ≃ₐ[K] L => (artinSchreierTensorRep p A ht).ρ g (u+v)) =
      fun g => (artinSchreierTensorRep p A ht).ρ g u +
        (artinSchreierTensorRep p A ht).ρ g v := funext fun g => map_add _ _ _
    rw [he]
    exact h

/-- The original prime-torsion module maps into its scalar extension by
the tensor of the prime-field unit. -/
def artinSchreierTensorInclusion : A ⟶ artinSchreierTensorRep p A ht := by
  letI : Module (ZMod p) (A : Type) := AddCommGroup.zmodModule (n := p) ht
  let f := ((TensorProduct.mk (ZMod p) L (A : Type)) 1).toAddMonoidHom
  refine Rep.ofHom {
    toLinearMap := {
      toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro r a
        change f (A.hV2.smul r a) = _
        rw [int_smul_eq_zsmul A.hV2]
        exact f.map_zsmul _ _ }
    isIntertwining' := fun g => by
      ext a
      simp [f, artinSchreierTensorRep, Representation.tprod, primeLinearGaloisAction] }

/-- Frobenius minus identity tensored with the actual original coefficient
module. -/
def artinSchreierTensorDifference :
    artinSchreierTensorRep p A ht ⟶ artinSchreierTensorRep p A ht := by
  letI : Module (ZMod p) (A : Type) := AddCommGroup.zmodModule (n := p) ht
  refine Rep.ofHom {
    toLinearMap := ((artinSchreierDifference p L).rTensor (A : Type)).restrictScalars ℤ
    isIntertwining' := fun g => ?_ }
  apply LinearMap.ext
  intro a
  change L ⊗[ZMod p] (A : Type) at a
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x b =>
    simp [artinSchreierTensorRep, Representation.tprod, primeLinearGaloisAction,
      LinearMap.rTensor_def, TensorProduct.map_tmul, artinSchreierDifference_apply,
      map_sub,map_pow]
  | add u v hu hv =>
    simp only [LinearMap.comp_apply,map_add] at hu hv ⊢
    rw [hu,hv]

/-- The Artin–Schreier complex after tensoring with the given prime-torsion
module, on native Galois representations. -/
def artinSchreierTensorSequence : ShortComplex (Rep ℤ (L ≃ₐ[K] L)) :=
  ShortComplex.mk (artinSchreierTensorInclusion p A ht) (artinSchreierTensorDifference p A ht) (by
    letI : Module (ZMod p) (A : Type) := AddCommGroup.zmodModule (n := p) ht
    apply Rep.hom_ext
    apply DFunLike.ext
    intro a
    simp [artinSchreierTensorInclusion, artinSchreierTensorDifference, LinearMap.rTensor_def])

variable [IsSepClosed L]

/-- A vector space over the prime field is flat. Tensoring the actual
Artin–Schreier sequence therefore gives a short exact sequence of native
discrete Galois coefficient modules. -/
theorem artinSchreierTensorSequence_shortExact :
    (artinSchreierTensorSequence p A ht).ShortExact := by
  letI : Module (ZMod p) (A : Type) := AddCommGroup.zmodModule (n := p) ht
  let S := artinSchreierTensorSequence p A ht
  let f := (artinSchreierInclusion p L).rTensor (A : Type)
  let g := (artinSchreierDifference p L).rTensor (A : Type)
  let e := TensorProduct.lid (ZMod p) (A : Type)
  have hfg : Function.Exact f g := Module.Flat.rTensor_exact (A : Type) (artinSchreier_exact p L)
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (artinSchreierInclusion_injective p L)
  have hg : Function.Surjective g :=
    LinearMap.rTensor_surjective _ (artinSchreierDifference_surjective p L)
  have hcomp (a : A) : S.f.hom a = f (e.symm a) := by
    simp [S, artinSchreierTensorSequence,artinSchreierTensorInclusion,f,e,
      LinearMap.rTensor_def,TensorProduct.lid_symm_apply]
  refine ShortComplex.ShortExact.mk' ((forget₂ (Rep ℤ (L ≃ₐ[K] L)) (ModuleCat ℤ)).reflects_exact_of_faithful S ?_) ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    intro y
    change g y = 0 ↔ ∃ a : A, S.f.hom a = y
    constructor
    · intro hy
      obtain ⟨z,hz⟩ := (hfg y).1 hy
      exact ⟨e z,by rw [hcomp,LinearEquiv.symm_apply_apply,hz]⟩
    · rintro ⟨a,rfl⟩
      exact (hfg _).2 ⟨e.symm a,(hcomp a).symm⟩
  · apply (Rep.mono_iff_injective _).2
    intro a b hab
    apply e.symm.injective
    apply hf
    rwa [← hcomp,← hcomp]
  · exact (Rep.epi_iff_surjective _).2 hg

include ht in
/-- For a separably closed Galois extension in characteristic p, every
discrete representation killed by p has zero cohomology in all degrees
greater than one, without finiteness or trivial-action assumptions. -/
theorem primeTorsionGaloisCohomology_succ_succ_subsingleton
    (hA : ∀ a : A, IsLocallyConstant (fun g : L ≃ₐ[K] L => A.ρ g a))
    (n : ℕ) : Subsingleton (continuousCohomology (n+2) (discreteTopRep A)) := by
  let S := artinSchreierTensorSequence p A ht
  let hS := artinSchreierTensorSequence_shortExact p A ht
  have hT := artinSchreierTensor_orbit_locallyConstant p A ht hA
  have he := (nativeContinuousLongExact hS hT (n+1)).2.2
  have h₁ := artinSchreierTensor_acyclic p A ht n
  have h₂ := artinSchreierTensor_acyclic p A ht (n+1)
  have hz (x : continuousCohomology (n+2) (discreteTopRep A)) : x = 0 := by
    have hx : nativeDiscreteCohomologyMap S.f (n+2) x = 0 := h₂.elim _ _
    obtain ⟨y,hy⟩ := (he x).1 hx
    have hy0 : y = 0 := h₁.elim _ _
    rw [hy0,map_zero] at hy
    exact hy.symm
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
