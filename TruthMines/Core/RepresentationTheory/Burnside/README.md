# Finite-Group Complex Character Theory and Burnside's $p^a q^b$ Theorem

This package develops complex character theory of finite groups on top of Mathlib's
`FDRep ℂ G` and proves Burnside's $p^a q^b$ solvability theorem unconditionally
(all declarations are universe-polymorphic in `{G : Type*}` and licensed under MIT).

## Modules

- [`ClassFunctions.lean`](ClassFunctions.lean):
  Constructs a finite complete system `CompleteIrrSystem G` of pairwise non-isomorphic
  simple representations in `FDRep ℂ G` (via Maschke's theorem and the Wedderburn–Artin
  decomposition `IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed`), identifies
  the multiplicity of each simple representation in the left regular representation with its
  dimension, proves the sum-of-squares formula, shows that the irreducible characters form a
  basis of class functions (`#Irr(G) = #ConjClasses(G)`), proves character conjugation
  $\overline{\chi(g)} = \chi(g^{-1})$, and establishes the second (column) orthogonality
  relations.
- [`CentralCharacters.lean`](CentralCharacters.lean):
  Defines conjugacy class sums `classSum c` in the center of `MonoidAlgebra ℂ G` together
  with their nonnegative integer structure constants `classMulCoeff c d e`, defines the
  central character `centralCharacter V c` via Schur's lemma, proves algebraic integrality
  of central characters over `ℤ`, and deduces the Frobenius–Schur / Burnside character
  degree divisibility theorem (`Module.finrank ℂ V ∣ Nat.card G`).
- [`BurnsidePaQb.lean`](BurnsidePaQb.lean):
  Proves Burnside's coprime conjugacy class lemma (combining algebraic integrality with the
  norm product over embeddings of a cyclotomic field and the strict triangle inequality on
  roots of unity), Burnside's prime-power non-simplicity criterion, and Burnside's
  $p^a q^b$ solvability theorem.

## Theorem Map

| Lean declaration (`TruthMines.Core.RepresentationTheory.Burnside.*`) | Mathematical statement | Literature locator |
| --- | --- | --- |
| `CompleteIrrSystem`, `completeIrrSystem` | Finite complete set of pairwise non-isomorphic simple `FDRep ℂ G` | Isaacs Ch. 2; Serre §2.4 |
| `char_leftRegular_eq_sum` | $\chi_{\mathrm{reg}}(g) = \sum_{\chi \in \mathrm{Irr}(G)} \chi(1)\,\chi(g)$ | Isaacs Lemma 2.11; Serre §2.4 Prop. 5 |
| `sum_sq_finrank_eq_card` | $\sum_i (\dim_{\mathbb{C}} V_i)^2 = \lvert G \rvert$ | Isaacs Cor. 1.17(d), Lemma 2.11; Serre §2.4 Cor. 2 |
| `sum_deg_mul_character_eq_zero` | For $g \neq 1$, $\sum_i (\dim_{\mathbb{C}} V_i)\,\chi_i(g) = 0$ | Isaacs Lemma 2.10–2.11; Serre §2.4 Cor. 2 |
| `numIrr_eq_card_conjClasses` | $\lvert \mathrm{Irr}(G) \rvert = \lvert \mathrm{ConjClasses}(G) \rvert$ | Isaacs Cor. 2.7; Serre §2.5 Thm. 7 |
| `CompleteIrrSystem.irrCharBasis`, `CompleteIrrSystem.classFunction_expansion` | Irreducible characters form a basis of complex class functions with Fourier expansion | Isaacs Thm. 2.8; Serre §2.5 Thm. 6 |
| `star_character_eq_character_inv` | $\overline{\chi(g)} = \chi(g^{-1})$ | Isaacs Lemma 2.15(d); Serre §2.1 Prop. 1 |
| `second_orthogonality`, `second_orthogonality_star` | $\sum_i \chi_i(g)\,\chi_i(h^{-1}) = \sum_i \chi_i(g)\,\overline{\chi_i(h)} = \delta_{g \sim h}\,\lvert C_G(g) \rvert$ | Isaacs Thm. 2.18 |
| `classSum_mem_center`, `classSum_mul` | Class sums lie in $Z(\mathbb{C}[G])$ with nonnegative integer structure constants | Isaacs Thm. 2.4, §3 |
| `asAlgebraHom_classSum_eq_smul`, `centralCharacter_mul` | Class sum acts as scalar $\omega_\chi(C) = \lvert C \rvert \chi(g) / \chi(1)$ on simple $V$ | Isaacs §3, pp. 34–35; Serre §6.5 |
| `isIntegral_centralCharacter` | $\omega_\chi(C)$ is an algebraic integer (`IsIntegral ℤ`) | Isaacs Thm. 3.7; Serre §6.5 Prop. 18 |
| `finrank_dvd_card_group` | $\dim_{\mathbb{C}} V \mid \lvert G \rvert$ for every simple $V : \mathrm{FDRep}\;\mathbb{C}\;G$ | Isaacs Thm. 3.11; Serre §6.5 Thm. 12 |
| `isIntegral_div_finrank_of_coprime` | $\gcd(\lvert \mathrm{cl}(g) \rvert, \dim V) = 1 \implies \chi(g)/\dim V$ is an algebraic integer | Isaacs Thm. 3.8 (step 1) |
| `character_eq_zero_or_eq_smul_id_of_coprime`, `character_eq_zero_or_norm_eq_finrank_of_coprime` | $\gcd(\lvert \mathrm{cl}(g) \rvert, \dim V) = 1 \implies \chi(g) = 0$ or $\rho(g) = c \cdot \mathrm{id}$ ($\lvert \chi(g) \rvert = \dim V$) | Isaacs Thm. 3.8; Burnside (1904) |
| `comm_of_isSimpleGroup_of_card_conjClass_eq_prime_pow`, `exists_normal_ne_bot_ne_top_of_card_conjClass_eq_prime_pow` | No nonabelian simple finite group has a nontrivial conjugacy class of prime-power size $p^k$ | Isaacs Thm. 3.9; Burnside (1904) |
| `isSolvable_of_card_eq_prime_pow_mul_prime_pow` | $\lvert G \rvert = p^a q^b \implies \mathrm{Group.IsSolvable}\;G$ | Burnside (1904); Isaacs Thm. 3.10 |

## Mathlib Reuse

All results build directly on Mathlib's native types without duplicating existing
character-theory or group-theory definitions:

- `FDRep ℂ G`, `FDRep.character`, `FDRep.char_orthonormal`, `FDRep.isIntegral_character`,
  `FDRep.finrank_hom_simple_simple`, `FDRep.char_one`, `FDRep.char_iso`, `FDRep.char_conj`
- `Representation.leftRegular`, `Representation.asAlgebraHom`, `Representation.asAlgebraHom_mem_of_forall_mem`,
  and Maschke's semisimplicity (`IsSemisimpleRing (MonoidAlgebra ℂ G)`)
- Wedderburn–Artin over algebraically closed fields
  (`IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed`)
- `ConjClasses`, `Subgroup.centralizer`, `Sylow`, `IsPGroup.center_nontrivial`,
  `IsSimpleGroup`, and `Group.IsSolvable`
- `IsIntegral`, `IsIntegrallyClosed ℤ`, `Algebra.isIntegral_norm`, and
  `Algebra.norm_eq_prod_embeddings`

## License

All files in this directory are licensed under the MIT License (`SPDX-License-Identifier: MIT`).

## References

- I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea Publishing, 2006
  (originally Academic Press, 1976), Chapters 1–3 (Cor. 1.17(d), Thm. 2.4, Cor. 2.7, Thm. 2.8,
  Lemmas 2.10–2.11, Lemma 2.15(d), Thm. 2.18, Thms. 3.7–3.11).
- J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics **42**,
  Springer, 1977, §§2.1, 2.4–2.5, 6.5.
- W. Burnside, "On groups of order $p^\alpha q^\beta$",
  *Proc. London Math. Soc.* (2) **1** (1904), 388–392.
