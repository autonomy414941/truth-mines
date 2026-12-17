module

public import TruthMines.InverseGaloisOverQ.SteinbergVerify

/-!
# Realization of $\mathrm{SL}_2(\mathbb{F}_{17})$ as a Galois Group over $\mathbb{Q}$

This module exports the unconditional realization of the finite quasisimple group
$\mathrm{SL}_2(\mathbb{F}_{17})$ of order $4896$ as the Galois group of an explicit degree-$4896$
number field `M4896` over $\mathbb{Q}$.

## Main Results

* `TruthMines.InverseGaloisOverQ.m4896_isGalois`: `IsGalois ℚ M4896`.
* `TruthMines.InverseGaloisOverQ.m4896_galoisGroup_mulEquiv_sl2f17`:
  `Nonempty ((M4896 ≃ₐ[ℚ] M4896) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`.
* `TruthMines.InverseGaloisOverQ.exists_galois_extension_rat_sl2f17`:
  existential realization of `Matrix.SpecialLinearGroup (Fin 2) (ZMod 17)` as `Gal(M / ℚ)`
  stated purely in standard Mathlib types without referencing any project-specific definitions.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.InverseGaloisOverQ

/-- **Realization of $\mathrm{SL}_2(\mathbb{F}_{17})$ as a Galois Group over $\mathbb{Q}$**:
There exists a finite Galois extension $M / \mathbb{Q}$ (of degree $4896$) whose Galois group
$\mathrm{Gal}(M / \mathbb{Q}) = (M \simeq_{\mathbb{Q}} M)$ is isomorphic to
$\mathrm{SL}_2(\mathbb{F}_{17})$. -/
theorem exists_galois_extension_rat_sl2f17 :
    ∃ (M : Type) (_ : Field M) (_ : Algebra ℚ M) (_ : FiniteDimensional ℚ M),
      IsGalois ℚ M ∧
      Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17)) :=
  ⟨M4896, inferInstance, inferInstance, inferInstance,
    m4896_isGalois, m4896_galoisGroup_mulEquiv_sl2f17⟩

end TruthMines.InverseGaloisOverQ
