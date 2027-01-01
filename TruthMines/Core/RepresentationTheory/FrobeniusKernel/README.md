# Frobenius's Theorem on Frobenius Groups

This directory formalizes **Frobenius's Theorem** (1901) on the existence, normality,
complementarity, and uniqueness of the Frobenius kernel of a finite Frobenius group—together
with the Frobenius Isometry Lemma, Frobenius Reciprocity, the Induced Character Formula, the
Character Extension Theorem, the Character Kernel Lemma, and the permutation-group formulation—in
Lean 4 / Mathlib without axioms or `sorry`.

No character-free proof of Frobenius's theorem is known; the formalization follows the classical
character-theoretic proof of J.-P. Serre (*Linear Representations of Finite Groups*, §8.5,
Thm. 17), I. M. Isaacs (*Character Theory of Finite Groups*, Ch. 5 & Ch. 7, Lemma 7.1, Thm. 7.2),
and D. J. S. Robinson (*A Course in the Theory of Groups*, §8.5.5).

## Module Overview

- [`FrobeniusGroup.lean`](FrobeniusGroup.lean):
  Defines `IsFrobeniusComplement H`, `frobeniusKernelSet H`, and `IsFrobeniusAction G X`. Proves
  equivalence of the intersection and pointwise malnormality characterizations, self-normalization
  (`Subgroup.normalizer (H : Set G) = H`), disjointness of conjugates across distinct left cosets,
  exact kernel-set cardinality (`Nat.card (frobeniusKernelSet H) = H.index`), fixed-point-free
  conjugation of `H \ {1}` on `frobeniusKernelSet H \ {1}`, the divisibility and coprimality
  relations `|H| ∣ [G : H] - 1` and `Nat.Coprime [G : H] |H|`, and the equivalence between
  Frobenius complements and transitive Frobenius permutation groups.
- [`InducedCharacter.lean`](InducedCharacter.lean):
  Defines the Hermitian character inner product `charInner`, class-function restriction and
  induction (`resClassFun`, `indClassFun`), and finite-dimensional representation restriction and
  induction (`resFDRep`, `indFDRep`, universe-polymorphic in `G`, built on Mathlib's
  `Representation.coind`). Proves Frobenius Reciprocity for class functions
  (`frobenius_reciprocity_classFun`) and for finite-dimensional representations
  (`resIndHomEquiv`), the Induced Character Formula (`character_indFDRep`), and the Irreducible
  Character Recognition Theorem for virtual characters
  (`IsVirtualCharacter.exists_simple_character_eq`).
- [`FrobeniusTheorem.lean`](FrobeniusTheorem.lean):
  Proves the Character Kernel Lemma (`character_eq_character_one_iff`, `characterKernel`), the
  Frobenius Isometry Lemma (`indClassFun_isometry`), the Frobenius Character Extension Theorem
  (`exists_simple_character_extend`), **Frobenius's Theorem** (`frobeniusKernel`,
  `frobeniusKernel_normal`, `frobeniusKernel_inf_eq_bot`, `frobeniusKernel_sup_eq_top`,
  `frobeniusKernel_unique`, `frobeniusComplementMulEquivQuotient`,
  `frobeniusKernel_le_characterKernel_iff`, `frobenius_theorem`), and the permutation-group form
  (`frobenius_theorem_perm`).

## Theorem Map

| Lean declaration (`TruthMines.Core.RepresentationTheory.FrobeniusKernel.*`) | Mathematical statement | Literature locator |
| --- | --- | --- |
| `IsFrobeniusComplement`, `isFrobeniusComplement_iff` | Proper nontrivial $H \le G$ with $H \cap gHg^{-1} = \{1\}$ for all $g \notin H$ | Serre §8.5; Isaacs Ch. 7; Robinson §8.5.5 |
| `IsFrobeniusComplement.normalizer_eq_self` | $N_G(H) = H$ | Serre §8.5; Isaacs Ch. 7 |
| `IsFrobeniusComplement.card_frobeniusKernelSet` | $\lvert K \rvert = [G : H]$ for $K = \{1\} \cup (G \setminus \bigcup_g gHg^{-1})$ | Serre §8.5; Isaacs Ch. 7 |
| `IsFrobeniusComplement.card_dvd_index_sub_one`, `IsFrobeniusComplement.coprime_index_card` | $\lvert H \rvert \mid [G : H] - 1$ and $\gcd([G : H], \lvert H \rvert) = 1$ | Isaacs Ch. 7; Robinson §8.5.5 |
| `IsFrobeniusAction.isFrobeniusComplement_stabilizer`, `IsFrobeniusComplement.isFrobeniusAction_quotient` | Equivalence between Frobenius complements and transitive Frobenius permutation groups | Serre §8.5; Robinson §8.5.5 |
| `frobenius_reciprocity_classFun`, `resIndHomEquiv` | $\langle \mathrm{Ind}_H^G(\varphi), \psi \rangle_G = \langle \varphi, \mathrm{Res}_H^G(\psi) \rangle_H$ and $\mathrm{Hom}_G(V, \mathrm{Ind}_H^G W) \simeq \mathrm{Hom}_H(\mathrm{Res}_H^G V, W)$ | Serre §7.2 Thm. 13; Isaacs Lemma 5.2 |
| `character_indFDRep` | $\chi_{\mathrm{Ind}_H^G W}(g) = \lvert H \rvert^{-1} \sum_{x \in G,\, x^{-1}gx \in H} \chi_W(x^{-1}gx)$ | Serre §7.2 Thm. 12; Isaacs §5.1 |
| `IsVirtualCharacter.exists_simple_character_eq` | A virtual character $f$ with $\langle f, f \rangle_G = 1$ and $\operatorname{Re}(f(1)) > 0$ is irreducible | Serre §2.5; Isaacs Ch. 2 & 7 |
| `character_eq_character_one_iff`, `characterKernel` | $\chi_V(g) = \chi_V(1) \iff \rho_V(g) = 1$, so $\ker \chi_V = \ker \rho_V \trianglelefteq G$ | Isaacs Lemma 2.21, Cor. 2.22 |
| `indClassFun_isometry` | For $\varphi, \psi \in \mathrm{cf}(H)$ with $\varphi(1) = \psi(1) = 0$, $\langle \mathrm{Ind}_H^G \varphi, \mathrm{Ind}_H^G \psi \rangle_G = \langle \varphi, \psi \rangle_H$ | Serre §8.5 Lemma 4; Isaacs Lemma 7.1 |
| `exists_simple_character_extend`, `frobeniusKernel_le_characterKernel_iff` | Every $\psi \in \mathrm{Irr}(H)$ extends to $\psi^* \in \mathrm{Irr}(G)$ constant on $K$; these are precisely $\mathrm{Irr}(G)$ trivial on $K$ | Serre §8.5; Isaacs Thm. 7.2 |
| `frobeniusKernel`, `frobeniusKernel_normal`, `frobeniusKernel_unique`, `frobeniusComplementMulEquivQuotient`, `frobenius_theorem` | $K = \mathrm{frobeniusKernel}\;hH$ is the unique normal complement of $H$ in $G$, with $G / K \cong H$, $\lvert K \rvert = [G : H]$, $\gcd(\lvert K \rvert, \lvert H \rvert) = 1$, and $\lvert H \rvert \mid \lvert K \rvert - 1$ | Frobenius (1901); Serre §8.5 Thm. 17; Isaacs Thm. 7.2; Robinson §8.5.5 |
| `frobenius_theorem_perm` | For a finite Frobenius permutation action on $X$, $\{1\} \cup \{\text{fixed-point-free elements}\}$ is a unique regular normal subgroup $K \trianglelefteq G$ with $\lvert K \rvert = \lvert X \rvert$ | Frobenius (1901); Serre §8.5 Thm. 17; Robinson §8.5.5 |

## Mathlib and Core Reuse

This package builds directly on Mathlib and `TruthMines.Core.RepresentationTheory.Burnside`
without duplicating character-theory or group-theory foundations:

- **Mathlib:** `FDRep ℂ G`, `FDRep.character`, `FDRep.char_orthonormal`,
  `FDRep.scalar_product_char_eq_finrank_equivariant`, `FDRep.char_one`, `FDRep.char_conj`,
  `FDRep.char_iso`, `Representation.coind`, `Representation.coindV`, `LinearMap.trace_prodMap'`,
  `Module.End.trace_eq_sum_roots_charpoly_of_splits`, `Subgroup.index_mul_card`, `MulAction.stabilizer`,
  `MulAction.orbitEquivQuotientStabilizer`, and `QuotientGroup`.
- **`TruthMines.Core.RepresentationTheory.Burnside.ClassFunctions` (MIT):**
  `CompleteIrrSystem`, `completeIrrSystem`, `classFunctions`, `CompleteIrrSystem.classFunction_expansion`,
  `star_character_eq_character_inv`, `trivialRep`, `character_trivialRep`, `homOfEquivariant`,
  `simple_iff_forall_invariant_submodule`, `nontrivial_of_simple`, `finrank_pos_of_simple`,
  `sum_sq_finrank_eq_card`, and `sum_deg_mul_character_eq_zero`.

## License

All files in this directory are licensed under the MIT License (`SPDX-License-Identifier: MIT`).

## References

- F. G. Frobenius, "Über auflösbare Gruppen. IV", *Sitzungsber. Königl. Preuss. Akad. Wiss.
  Berlin* (1901), 1216–1230.
- J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics **42**,
  Springer, 1977, §§2.3, 2.5, 7.2 (Thms. 12–13), 8.5 (Lemma 4, Thm. 17).
- I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea Publishing, 2006
  (originally Academic Press, 1976), Lemma 2.21, Cor. 2.22, Ch. 5 (Def. 5.1, Lemma 5.2),
  Ch. 7 (Lemma 7.1, Thm. 7.2).
- D. J. S. Robinson, *A Course in the Theory of Groups* (2nd ed.), Graduate Texts in Mathematics
  **80**, Springer, 1996, §8.5.5.
