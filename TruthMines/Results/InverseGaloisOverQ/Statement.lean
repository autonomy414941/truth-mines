module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Statement for Realization of $\mathrm{SL}_2(\mathbb{F}_{17})$ as a Galois Group over $\mathbb{Q}$

States the unconditional realization of `Matrix.SpecialLinearGroup (Fin 2) (ZMod 17)` as the
Galois group `Gal(M / ℚ)` of a finite Galois extension `M / ℚ`, purely in standard Mathlib types
with no project-specific definitions.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

/-- **Realization of $\mathrm{SL}_2(\mathbb{F}_{17})$ as a Galois Group over $\mathbb{Q}$**:
There exists a finite Galois extension $M / \mathbb{Q}$ (of degree $4896$) whose Galois group
$\mathrm{Gal}(M / \mathbb{Q}) = (M \simeq_{\mathbb{Q}} M)$ is isomorphic to
$\mathrm{SL}_2(\mathbb{F}_{17})$. -/
def Claim.exists_galois_extension_rat_sl2f17 : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : Algebra ℚ M) (_ : FiniteDimensional ℚ M),
    IsGalois ℚ M ∧
    Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))

end TruthMines.Results.InverseGaloisOverQ
