/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.SimpleArtinianModules
public import TruthMines.Core.Algebra.CentralSimple.EmbeddingBimodule
public import TruthMines.Core.Algebra.CentralSimple.TensorSimple
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.Algebra.Central.Basic

/-!
# The Skolem–Noether conjugacy argument

The actual embedding bimodules over the tensor product of the
domain with the opposite of the codomain have equal dimension.
Simplicity of the tensor algebra and the Artinian representation
comparison give an isomorphism. Its value on one is the conjugating
unit.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct MulOpposite Module

namespace TruthMines.Core.Algebra.CentralSimple

section Mechanism

variable {K A B : Type*} [Field K] [Ring A] [Ring B]
  [Algebra K A] [Algebra K B] [Nontrivial A]
  [IsSimpleRing B] [FiniteDimensional K A]

/-- The conjugacy mechanism given a surjective opposite-enveloping
action of the finite-dimensional codomain. -/
private theorem exists_unit_conj_of_opposite_enveloping_surjective
    (h : Function.Surjective (AlgHom.mulLeftRight K Aᵐᵒᵖ))
    (f g : B →ₐ[K] A) :
    ∃ u : Aˣ, ∀ b, g b = (u : A) * f b * (↑u⁻¹ : A) := by
  let : FiniteDimensional K B :=
    Module.Finite.of_injective f.toLinearMap f.toRingHom.injective
  let E := B ⊗[K] Aᵐᵒᵖ
  let : IsSimpleRing (Aᵐᵒᵖ ⊗[K] B) :=
    tensor_isSimple_of_enveloping_surjective K Aᵐᵒᵖ B h
  let : IsSimpleRing E :=
    IsSimpleRing.of_ringEquiv (Algebra.TensorProduct.comm K Aᵐᵒᵖ B).toRingEquiv inferInstance
  have hdim : Module.finrank K (EmbeddingBimodule f) =
      Module.finrank K (EmbeddingBimodule g) := rfl
  obtain ⟨e⟩ := simpleArtinian_exists_linearEquiv_of_finrank_eq
    K E (EmbeddingBimodule f) (EmbeddingBimodule g) hdim
  exact exists_unit_conj_of_embeddingBimodule_equiv f g e

omit [FiniteDimensional K A] in
/-- Two units implementing the same conjugation on a central algebra
differ by multiplication by a nonzero scalar. -/
theorem conjugatingUnit_eq_scalar_mul [Algebra.IsCentral K A]
    (u v : Aˣ)
    (h : ∀ a : A, (u : A) * a * (↑u⁻¹ : A) = (v : A) * a * (↑v⁻¹ : A)) :
    ∃ k : K, k ≠ 0 ∧ (u : A) = algebraMap K A k * (v : A) := by
  let w : A := (↑v⁻¹ : A) * (u : A)
  have hc : w ∈ Subalgebra.center K A := by
    apply (Subalgebra.mem_center_iff).2
    intro a
    have hh := congrArg (fun z : A => (↑v⁻¹ : A) * z * (u : A)) (h a)
    simp only [mul_assoc, Units.inv_mul, mul_one] at hh
    simpa [w, mul_assoc] using hh.symm
  have hw : w ∈ (⊥ : Subalgebra K A) := Algebra.IsCentral.out hc
  change w ∈ Set.range (algebraMap K A) at hw
  obtain ⟨k,hk⟩ := hw
  have hkn : k ≠ 0 := by
    intro hz
    have hz' : w = 0 := by simpa [hz] using hk.symm
    exact (Units.ne_zero (v⁻¹ * u)) hz'
  refine ⟨k,hkn,?_⟩
  calc
    (u : A) = (v : A) * w := by simp [w]
    _ = (v : A) * algebraMap K A k := by rw [hk]
    _ = algebraMap K A k * (v : A) := (Algebra.commutes k (v : A)).symm

end Mechanism

variable {K A B : Type*} [Field K] [Ring A] [Ring B]
  [Algebra K A] [Algebra K B] [Algebra.IsCentral K A]
  [IsSimpleRing A] [IsSimpleRing B] [FiniteDimensional K A]

/-- The Skolem–Noether theorem: any two algebra homomorphisms from a
simple algebra into a finite-dimensional central simple algebra
are conjugate by a unit of the codomain. The domain need not be
central or assumed finite-dimensional. -/
theorem skolemNoether (f g : B →ₐ[K] A) :
    ∃ u : Aˣ, ∀ b, g b = (u : A) * f b * (↑u⁻¹ : A) :=
  exists_unit_conj_of_opposite_enveloping_surjective
    (TruthMines.Core.Algebra.BrauerGroup.centralSimple_mulLeftRight_surjective K Aᵐᵒᵖ) f g

/-- In particular, every algebra automorphism of a finite-dimensional
central simple algebra is inner. -/
theorem skolemNoether_algEquiv (e : A ≃ₐ[K] A) :
    ∃ u : Aˣ, ∀ a, e a = (u : A) * a * (↑u⁻¹ : A) :=
  skolemNoether (AlgHom.id K A) e.toAlgHom

end TruthMines.Core.Algebra.CentralSimple
