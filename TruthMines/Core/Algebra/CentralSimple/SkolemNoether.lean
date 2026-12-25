/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.SimpleArtinianModules
public import TruthMines.Core.Algebra.CentralSimple.EmbeddingBimodule
public import TruthMines.Core.Algebra.CentralSimple.TensorSimple
public import Mathlib.RingTheory.SimpleRing.Congr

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

variable {K A B : Type*} [Field K] [Ring A] [Ring B]
  [Algebra K A] [Algebra K B] [Nontrivial A]
  [IsSimpleRing B] [FiniteDimensional K A]

/-- The conjugacy mechanism given a surjective opposite-enveloping
action of the finite-dimensional codomain. -/
theorem exists_unit_conj_of_opposite_enveloping_surjective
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

end TruthMines.Core.Algebra.CentralSimple
