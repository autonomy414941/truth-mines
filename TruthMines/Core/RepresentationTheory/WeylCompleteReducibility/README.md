# Weyl's Complete Reducibility Theorem, the Casimir Operator, and Whitehead's First Lemma

This package provides an unconditional Lean 4 formalization of **Weyl's Complete Reducibility Theorem** for finite-dimensional representations of finite-dimensional semisimple Lie algebras over arbitrary fields of characteristic zero, together with the **Casimir operator**, **Whitehead's First Lemma** ($H^1(L, M) = 0$ for arbitrary finite-dimensional $L$-modules $M$), and the canonical **invariants–coinvariants decomposition** $M = M^L \oplus [L, M]$.

## Textbook References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Springer (1972), §§6.2–6.3, Theorem 6.3.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, GTM 129, Springer (1991), §9.3, Theorem 9.23.
* J.-P. Serre, *Complex Semisimple Lie Algebras*, Springer Monographs in Mathematics (1987/2001), Ch. I, §6, Theorem 2.
* A. W. Knapp, *Lie Groups Beyond an Introduction* (2nd ed.), Progress in Mathematics 140, Birkhäuser (2002), Ch. I, §4, Theorem 1.79.

## Mathlib Reuse and Non-Duplication

This formalization builds directly on Mathlib's existing Lie-algebra infrastructure without re-proving any existing declarations:

* **Cartan's Criterion** (`Mathlib.Algebra.Lie.CartanCriterion`): `LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero` and `LieAlgebra.HasTrivialRadical.instIsKilling` are used directly to prove nondegeneracy of the representation trace form `LieModule.traceForm K L M` for faithful representations.
* **Killing Form & Ideal Complements** (`Mathlib.Algebra.Lie.Killing`, `Mathlib.Algebra.Lie.InvariantForm`): `LieIdeal.isCompl_killingCompl`, `LieIdeal.killingForm_eq`, and `LieAlgebra.IsKilling.instSemisimple` provide semisimplicity of ideals, quotients, and the effective ideal `effectiveIdeal K L M = (LieModule.ker K L M).killingCompl`.
* **Trace Forms & Dual Bases** (`Mathlib.Algebra.Lie.TraceForm`, `Mathlib.LinearAlgebra.BilinearForm.Properties`): `LieModule.traceForm`, `LieModule.traceForm_lieInvariant`, and `LinearMap.BilinForm.dualBasis` are reused directly to construct the Casimir operator.
* **Derivations & Low-Degree Cohomology** (`Mathlib.Algebra.Lie.Derivation.Basic`, `Mathlib.Algebra.Lie.Cochain`): `LieDerivation`, `LieDerivation.inner`, `LieModule.Cohomology.oneCochain`, and `LieModule.Cohomology.d₁₂` are reused directly.
  - *Note on `Mathlib.Algebra.Lie.Derivation.Killing`*: Mathlib already proves `LieDerivation.IsKilling.exists_eq_ad` for the special adjoint case $M = L$. Here `Whitehead.lean` establishes the general module-valued theorem $H^1(L, M) = 0$ for arbitrary finite-dimensional $L$-modules $M$ (via Weyl's Complete Reducibility applied to the split-extension module $M \times K$).

## Module Layout & Main Theorems

| Module | Declaration | Mathematical Statement |
|---|---|---|
| `Casimir.lean` | `derivedSeries_one_eq_top_of_isSemisimple` | $[L, L] = L$ for semisimple $L$. |
| `Casimir.lean` | `trace_toEnd_eq_zero_of_isSemisimple` | $\operatorname{Tr}_M(\rho(x)) = 0$ for every $x \in L$. |
| `Casimir.lean` | `isTrivial_of_finrank_eq_one` | Every 1-dimensional representation of a semisimple Lie algebra is trivial. |
| `Casimir.lean` | `isKilling_of_ideal`, `isKilling_quotient`, `isSemisimple_quotient` | Ideals and quotients of finite-dimensional Killing (char-0 semisimple) Lie algebras are Killing and semisimple. |
| `Casimir.lean` | `traceForm_nondegenerate` | For any faithful finite-dimensional representation $M$ of a char-0 semisimple Lie algebra $L$, $\beta_M(x, y) = \operatorname{Tr}(\rho(x)\rho(y))$ is nondegenerate. |
| `Casimir.lean` | `casimir`, `casimirOfBasis_eq`, `casimirHom` | Basis-independent, $L$-equivariant Casimir endomorphism $c_\beta = \sum_i \rho(e_i) \circ \rho(e^i) \in \operatorname{End}_L(M)$ for any nondegenerate symmetric invariant form $\beta$. |
| `Casimir.lean` | `trace_casimir_traceForm` | $\operatorname{Tr}_M(c_{\beta_M}) = \dim_K L$. |
| `Casimir.lean` | `casimir_bijective_of_isIrreducible_of_isFaithful`, `effectiveCasimirHom_bijective_of_isIrreducible` | On any nontrivial irreducible finite-dimensional $L$-module $M$, the Casimir operator of the effective semisimple ideal is bijective. |
| `WeylTheorem.lean` | `exists_isCompl_of_codim_one_of_isIrreducible`, `exists_isCompl_of_codim_one` | Every codimension-1 $L$-submodule admits a complementary $L$-submodule. |
| `WeylTheorem.lean` | `weyl_complete_reducibility`, `instComplementedLattice` | **Weyl's Complete Reducibility Theorem**: every $L$-submodule of a finite-dimensional $L$-module admits a complementary $L$-submodule (`ComplementedLattice (LieSubmodule K L M)`). |
| `WeylTheorem.lean` | `instIsAtomistic` | `IsAtomistic (LieSubmodule K L M)`. |
| `WeylTheorem.lean` | `exists_section_of_surjective`, `exists_retraction_of_injective` | Every short exact sequence of finite-dimensional $L$-modules splits. |
| `WeylTheorem.lean` | `exists_directSum_isIrreducible`, `exists_lieModuleEquiv_directSum_isIrreducible` | Every finite-dimensional $L$-module decomposes as a finite internal (and external) direct sum of irreducible $L$-submodules. |
| `Whitehead.lean` | `whitehead_first_lemma`, `exists_eq_bracket_of_lieDerivation`, `surjective_inner_of_isSemisimple` | **Whitehead's First Lemma**: every module-valued Lie derivation $D \in \operatorname{Der}(L, M)$ is inner ($D(x) = [x, m]$). |
| `Whitehead.lean` | `ker_d₁₂_eq_range_d₀₁` | Cochain form of Whitehead's First Lemma: $\ker(d_{12}) = \operatorname{im}(d_{01})$, i.e. $H^1(L, M) = 0$. |
| `Whitehead.lean` | `isCompl_maxTrivSubmodule_lowerCentralSeries`, `isCompl_maxTrivSubmodule_lieSpan` | Canonical invariants–coinvariants splitting $M = M^L \oplus [L, M]$ (with uniqueness of both complements). |
| `Whitehead.lean` | `lowerCentralSeries_one_eq_top_iff_maxTrivSubmodule_eq_bot` | $[L, M] = M \iff M^L = 0$. |
