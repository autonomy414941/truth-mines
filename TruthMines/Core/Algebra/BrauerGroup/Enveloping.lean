/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Azumaya.Basic
public import Mathlib.Algebra.BrauerGroup.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The enveloping representation of a central simple algebra

Over a field the native enveloping map to linear endomorphisms is
bijective for every finite-dimensional central simple algebra.
The proof uses the actual bimodule, Schur's centrality argument, and
the existing Jacobson density theorem.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct MulOpposite Module

namespace TruthMines.Core.Algebra.BrauerGroup

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]

local notation "E" => A ⊗[K] Aᵐᵒᵖ
local instance envelopingModule : Module E A := instModuleTensorProductMop K A

theorem enveloping_smul_tmul (a b x : A) :
    (a ⊗ₜ[K] op b) • x = a*x*b := by
  change AlgHom.mulLeftRight K A (a ⊗ₜ[K] op b) x = _
  exact AlgHom.mulLeftRight_apply _ _ _ _ _

/-- Simplicity of the ring means simplicity of its native enveloping
bimodule. -/
theorem centralSimple_enveloping_isSimpleModule [IsSimpleRing A] :
    IsSimpleModule E A := by
  rw [isSimpleModule_iff]
  apply IsSimpleOrder.of_forall_eq_top
  intro P hP
  let I := TwoSidedIdeal.mk' (P : Set A) P.zero_mem (fun ha hb => P.add_mem ha hb)
    (fun ha => P.neg_mem ha)
    (fun {a b} hb => by
      have h := P.smul_mem (a ⊗ₜ[K] op (1 : A)) hb
      rw [enveloping_smul_tmul,mul_one] at h
      exact h)
    (fun {a b} ha => by
      have h := P.smul_mem ((1 : A) ⊗ₜ[K] op b) ha
      rw [enveloping_smul_tmul,one_mul] at h
      exact h)
  have hI : (I : Set A) = P := by
    simp [I]
  have hne : I ≠ ⊥ := by
    intro hb
    apply hP
    ext x
    change x ∈ (P : Set A) ↔ x ∈ ((⊥ : Submodule E A) : Set A)
    rw [← hI,hb]
    simp
  have ht : I = ⊤ := (eq_bot_or_eq_top I).resolve_left hne
  ext x
  change x ∈ (P : Set A) ↔ x ∈ ((⊤ : Submodule E A) : Set A)
  rw [← hI,ht]
  simp

/-- Every endomorphism of the actual enveloping bimodule is scalar
multiplication when the algebra is central. -/
theorem central_enveloping_endomorphism_scalar [Algebra.IsCentral K A]
    (f : Module.End E A) : ∃ c : K, ∀ x : A, f x = c • x := by
  have hL (x : A) : f x = x*f 1 := by
    have h := f.map_smul (x ⊗ₜ[K] op (1 : A)) (1 : A)
    rw [enveloping_smul_tmul,enveloping_smul_tmul,mul_one,mul_one,mul_one] at h
    exact h
  have hR (x : A) : f x = f 1*x := by
    have h := f.map_smul ((1 : A) ⊗ₜ[K] op x) (1 : A)
    rw [enveloping_smul_tmul,enveloping_smul_tmul,one_mul,one_mul,one_mul] at h
    exact h
  have hc : f 1 ∈ Subalgebra.center K A :=
    (Subalgebra.mem_center_iff).2 (fun x => (hL x).symm.trans (hR x))
  have hc' : f 1 ∈ (⊥ : Subalgebra K A) := Algebra.IsCentral.out hc
  change f 1 ∈ Set.range (algebraMap K A) at hc'
  obtain ⟨c,hc⟩ := hc'
  exact ⟨c,fun x => by rw [hR,← hc,Algebra.smul_def]⟩

/-- Jacobson density on the actual enveloping bimodule yields
surjectivity onto all linear endomorphisms over the central field. -/
theorem centralSimple_mulLeftRight_surjective [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    Function.Surjective (AlgHom.mulLeftRight K A) := by
  classical
  letI : IsSimpleModule E A := centralSimple_enveloping_isSimpleModule K A
  intro f
  let g : Module.End (Module.End E A) A :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro h x
        change f (h x) = h (f x)
        obtain ⟨c,hc⟩ := central_enveloping_endomorphism_scalar K A h
        rw [hc,hc,map_smul] }
  let b := Module.finBasis K A
  obtain ⟨r,hr⟩ := jacobson_density g (Finset.univ.image b)
  refine ⟨r,b.ext ?_⟩
  intro i
  have hi := hr (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
  exact hi.symm

/-- The genuine Azumaya defining map is bijective over a field for a
finite-dimensional central simple algebra. -/
theorem centralSimple_mulLeftRight_bijective [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    Function.Bijective (AlgHom.mulLeftRight K A) := by
  have hs := centralSimple_mulLeftRight_surjective K A
  have hd : Module.finrank K E = Module.finrank K (Module.End K A) := by
    rw [Module.finrank_tensorProduct,Module.finrank_linearMap,
      ← (MulOpposite.opLinearEquiv K (M := A)).finrank_eq]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (AlgHom.mulLeftRight K A).toLinearMap)).2 hs
  exact ⟨hi,hs⟩

/-- A finite-dimensional central simple algebra over a field is an
Azumaya algebra for the native enveloping representation. -/
theorem centralSimple_isAzumaya [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] : IsAzumaya K A where
  bij := centralSimple_mulLeftRight_bijective K A

end TruthMines.Core.Algebra.BrauerGroup
