/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Bimodules from algebra embeddings

An algebra homomorphism from B to A gives the genuine B-left,
A-right action on the additive group of A. An isomorphism of two
such bimodules is left multiplication by a unit of A, and hence
conjugates the two homomorphisms.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct MulOpposite Module

namespace TruthMines.Core.Algebra.CentralSimple

variable {K A B : Type*} [Field K] [Ring A] [Ring B]
  [Algebra K A] [Algebra K B]

/-- The left/right multiplication representation determined by an
algebra homomorphism. -/
def embeddingBimoduleRep (f : B →ₐ[K] A) :
    B ⊗[K] Aᵐᵒᵖ →ₐ[K] Module.End K A :=
  (AlgHom.mulLeftRight K A).comp
    (Algebra.TensorProduct.map f (AlgHom.id K Aᵐᵒᵖ))

/-- The underlying vector space of A, tagged by its left B-action. -/
def EmbeddingBimodule (_f : B →ₐ[K] A) := A

instance (f : B →ₐ[K] A) : AddCommGroup (EmbeddingBimodule f) :=
  inferInstanceAs (AddCommGroup A)

instance (f : B →ₐ[K] A) : Module K (EmbeddingBimodule f) :=
  inferInstanceAs (Module K A)

instance (f : B →ₐ[K] A) [FiniteDimensional K A] :
    FiniteDimensional K (EmbeddingBimodule f) :=
  inferInstanceAs (FiniteDimensional K A)

instance (f : B →ₐ[K] A) : Module (B ⊗[K] Aᵐᵒᵖ) (EmbeddingBimodule f) :=
  Module.compHom A (embeddingBimoduleRep f).toRingHom

instance (f : B →ₐ[K] A) :
    IsScalarTower K (B ⊗[K] Aᵐᵒᵖ) (EmbeddingBimodule f) where
  smul_assoc := by
    intro k r a
    change embeddingBimoduleRep f (k • r) a = k • embeddingBimoduleRep f r a
    rw [map_smul]
    rfl

theorem embeddingBimodule_tmul_smul (f : B →ₐ[K] A)
    (b : B) (a : Aᵐᵒᵖ) (x : EmbeddingBimodule f) :
    (b ⊗ₜ[K] a) • x = (show EmbeddingBimodule f from f b * (show A from x) * unop a) := by
  change embeddingBimoduleRep f (b ⊗ₜ[K] a) (show A from x) = _
  simp only [embeddingBimoduleRep, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]
  exact AlgHom.mulLeftRight_apply K A (f b) a (show A from x)

/-- A linear equivalence of the actual embedding bimodules
is implemented by a conjugating unit. -/
theorem exists_unit_conj_of_embeddingBimodule_equiv
    (f g : B →ₐ[K] A)
    (e : EmbeddingBimodule f ≃ₗ[B ⊗[K] Aᵐᵒᵖ] EmbeddingBimodule g) :
    ∃ u : Aˣ, ∀ b, g b = (u : A) * f b * (↑u⁻¹ : A) := by
  let eA (x : A) : A := e (show EmbeddingBimodule f from x)
  let eB (x : A) : A := e.symm (show EmbeddingBimodule g from x)
  have hright (x y : A) : eA (x*y) = eA x * y := by
    have hh := e.map_smul ((1 : B) ⊗ₜ[K] op y) (show EmbeddingBimodule f from x)
    rw [embeddingBimodule_tmul_smul f, embeddingBimodule_tmul_smul g] at hh
    change eA (f 1 * x * unop (op y)) = g 1 * eA x * unop (op y) at hh
    simpa using hh
  have hright' (x y : A) : eB (x*y) = eB x * y := by
    have hh := e.symm.map_smul ((1 : B) ⊗ₜ[K] op y) (show EmbeddingBimodule g from x)
    rw [embeddingBimodule_tmul_smul g, embeddingBimodule_tmul_smul f] at hh
    change eB (g 1 * x * unop (op y)) = f 1 * eB x * unop (op y) at hh
    simpa using hh
  have eA_mul (x : A) : eA x = eA 1 * x := by simpa using hright 1 x
  have eB_mul (x : A) : eB x = eB 1 * x := by simpa using hright' 1 x
  have huv : eA 1 * eB 1 = 1 := by
    rw [← eA_mul]
    exact e.apply_symm_apply (show EmbeddingBimodule g from (1 : A))
  have hvu : eB 1 * eA 1 = 1 := by
    rw [← eB_mul]
    exact e.symm_apply_apply (show EmbeddingBimodule f from (1 : A))
  let u : Aˣ := ⟨eA 1,eB 1,huv,hvu⟩
  refine ⟨u,fun b => ?_⟩
  have hleft : eA (f b) = g b * eA 1 := by
    have hh := e.map_smul (b ⊗ₜ[K] (1 : Aᵐᵒᵖ)) (show EmbeddingBimodule f from (1 : A))
    rw [embeddingBimodule_tmul_smul f, embeddingBimodule_tmul_smul g] at hh
    change eA (f b * 1 * unop (1 : Aᵐᵒᵖ)) = g b * eA 1 * unop (1 : Aᵐᵒᵖ) at hh
    simpa using hh
  change g b = eA 1 * f b * eB 1
  rw [← eA_mul, hleft, mul_assoc,huv,mul_one]

end TruthMines.Core.Algebra.CentralSimple
