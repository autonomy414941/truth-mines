# Mackey Theory, Clifford Theory, Itô's Theorem, and Little Groups

This directory formalizes the core structural theory of induced and restricted complex
representations of finite groups—**Mackey's Restriction–Induction, Intertwining, Irreducibility,
and Tensor-Product Theorems**, **Clifford's Theorem and the Clifford Correspondence**, **Schur's
Degree Divisibility Theorem**, **Itô's Degree Theorem**, and the **Wigner–Mackey Little-Group
Classification** for semidirect products by a normal abelian subgroup—in Lean 4 / Mathlib without
axioms or `sorry`.

The development follows J.-P. Serre (*Linear Representations of Finite Groups*, §§6.5, 7.3–7.4,
8.2), I. M. Isaacs (*Character Theory of Finite Groups*, Ch. 3 & Ch. 6), and C. W. Curtis &
I. Reiner (*Methods of Representation Theory*, Vol. I, §§10–11).

## Module Overview

- [`Mackey.lean`](Mackey.lean):
  Builds general `FDRep ℂ G` utilities (pullback along group homomorphisms, finite direct sums
  `piFDRep`, Maschke invariant complements, character determination of isomorphism classes)
  alongside subgroup conjugation (`conjSubgroup`, `conjClassFun`, `conjFDRep`) and double-coset
  decompositions via Mathlib's `DoubleCoset.Quotient`. Proves **Mackey's Restriction–Induction
  Formula** at both the class-function level (`mackey_restriction_classFun`) and the
  representation level (`mackey_restriction_iso`), **Mackey's Intertwining Number Formula**
  (`mackey_intertwining_classFun`, `mackey_intertwining_finrank`), **Mackey's Irreducibility
  Criterion** (`mackey_irreducibility_criterion`, `mackey_irreducibility_criterion_disjoint`), and
  **Mackey's Tensor-Product Formula** (`mackey_tensor_classFun`, `mackey_tensor_iso`).
- [`Clifford.lean`](Clifford.lean):
  Formalizes the $G$-conjugation action on representations and class functions of a normal
  subgroup $N \trianglelefteq G$, the **inertia subgroup** $I_G(W) = \{g \in G \mid {}^g W \cong W\}$
  (`inertiaSubgroup`, `le_inertiaSubgroup`), the lying-over relation (`LiesOver`), and isotypic
  components (`isotypicSubmodule`, `isotypicFDRep`). Proves **Clifford's Theorem**—direct-sum
  isotypic decomposition (`clifford_isotypic_decomposition`), conjugacy of constituents
  (`clifford_constituents_conjugate`), equality of multiplicities (`clifford_multiplicity_eq`),
  character restriction formula (`clifford_character_formula`), degree identity and divisibilities
  (`clifford_finrank_eq`, `clifford_index_mul_finrank_dvd`, `clifford_index_dvd_index`), and
  induction from the simple isotypic component (`clifford_isotypic_iso_indFDRep`,
  `clifford_isotypic_simple`)—and the **Clifford Correspondence**
  (`clifford_correspondence_simple`, `clifford_correspondence_multiplicity`,
  `clifford_correspondence_liesOver`, `clifford_correspondence_injective`,
  `clifford_correspondence_surjective`, and the explicit equivalence `cliffordCorrespondenceEquiv`
  on simple isomorphism classes `SimpleRepClass`).
- [`ItoAndLittleGroups.lean`](ItoAndLittleGroups.lean):
  Constructs external tensor products (`extTensorFDRep`) and quotient-group descent
  (`descendFDRep`) to prove **Schur's Degree Divisibility Theorem** (`schur_finrank_dvd_index`,
  `schur_finrank_dvd_center_index`) via the Tate–Isaacs external tensor-power reduction to
  `Burnside.finrank_dvd_card_group`. Combines Schur's theorem with the Clifford Correspondence and
  strong induction on $|G|$ to prove **Itô's Degree Theorem** (`ito_finrank_dvd_index`). For a
  finite group $G = A \rtimes H$ with normal abelian $A \trianglelefteq G$ and complement $H \le G$,
  constructs the little group $H_\lambda$ (`littleGroup`), inertia subgroup $T_\lambda = A \cdot H_\lambda$,
  canonical linear extension $\tilde{\lambda}$ (`extLinearChar`), and induced representations
  $\theta_{\lambda, \rho} = \operatorname{Ind}^G_{T_\lambda}(\tilde{\lambda} \otimes \operatorname{Inf}(\rho))$
  (`littleGroupIndRep`), proving all parts of the **Wigner–Mackey Little-Group Classification**:
  irreducibility (`simple_littleGroupIndRep`), completeness (`exists_iso_littleGroupIndRep`),
  orbit necessary condition (`exists_conjLinearChar_eq_of_iso_littleGroupIndRep`), fixed-character
  uniqueness (`nonempty_iso_littleGroupIndRep_same_iff`), and full isomorphism classification
  (`nonempty_iso_littleGroupIndRep_iff`).

## Theorem Map

| Lean declaration (`TruthMines.Core.RepresentationTheory.MackeyClifford.*`) | Mathematical statement | Literature locator |
| --- | --- | --- |
| `mackey_restriction_classFun`, `mackey_restriction_iso` | $\operatorname{Res}^G_K \operatorname{Ind}^G_H W \cong \bigoplus_{s \in K \backslash G / H} \operatorname{Ind}^K_{K \cap sHs^{-1}} \operatorname{Res}({}^s W)$ (class-function & `FDRep` forms) | Serre §7.3 Prop. 22; Isaacs Problem 5.6; Curtis–Reiner Vol. I §10B |
| `mackey_intertwining_classFun`, `mackey_intertwining_finrank` | $\langle \operatorname{Ind}^G_H \varphi, \operatorname{Ind}^G_K \psi \rangle_G = \sum_{s \in K \backslash G / H} \langle \operatorname{Res}_{K \cap sHs^{-1}}({}^s \varphi), \operatorname{Res}_{K \cap sHs^{-1}}(\psi) \rangle$ | Mackey (1951); Serre §7.3; Curtis–Reiner Vol. I §10B |
| `mackey_irreducibility_criterion`, `mackey_irreducibility_criterion_disjoint` | $\operatorname{Ind}^G_H W$ is simple iff $W$ is simple and for all $g \notin H$, $\operatorname{Res}_{H \cap gHg^{-1}} W$ and $\operatorname{Res}_{H \cap gHg^{-1}}({}^g W)$ are disjoint | Mackey (1951); Serre §7.4 Prop. 23 |
| `mackey_tensor_classFun`, `mackey_tensor_iso` | $\operatorname{Ind}^G_H V \otimes \operatorname{Ind}^G_K W \cong \bigoplus_{s \in K \backslash G / H} \operatorname{Ind}^G_{K \cap sHs^{-1}}(\operatorname{Res}({}^s V) \otimes \operatorname{Res}(W))$ | Curtis–Reiner Vol. I §10B |
| `inertiaSubgroup`, `le_inertiaSubgroup`, `mem_inertiaSubgroup_iff_character_eq` | Inertia subgroup $I_G(W) = \{g \in G \mid {}^g W \cong W\}$ contains $N \trianglelefteq G$ | Clifford (1937); Isaacs Ch. 6 Thm. 6.2; Curtis–Reiner Vol. I §11 |
| `clifford_isotypic_decomposition`, `clifford_constituents_conjugate`, `clifford_multiplicity_eq` | $\operatorname{Res}^G_N V = \bigoplus_{t \in G / I_G(W)} V_{{}^t W}$; all simple $N$-constituents are $G$-conjugate to $W$ with equal multiplicity $e$ | Clifford (1937); Isaacs Ch. 6 Thm. 6.2; Curtis–Reiner Vol. I §11 |
| `clifford_character_formula`, `clifford_finrank_eq`, `clifford_index_mul_finrank_dvd`, `clifford_index_dvd_index` | $\operatorname{Res}^G_N \chi_V = e \sum_{t \in G / I_G(W)} {}^t \chi_W$, $\dim V = e \cdot [G : I_G(W)] \cdot \dim W$, $[G : I_G(W)] \cdot \dim W \mid \dim V$ | Clifford (1937); Isaacs Ch. 6 Thm. 6.2; Curtis–Reiner Vol. I §11 |
| `clifford_isotypic_iso_indFDRep`, `clifford_isotypic_simple` | The $W$-isotypic component $V_W$ is simple over $I_G(W)$ and $V \cong \operatorname{Ind}^G_{I_G(W)} V_W$ | Clifford (1937); Isaacs Ch. 6 Thm. 6.2; Curtis–Reiner Vol. I §11 |
| `clifford_correspondence_simple`, `clifford_correspondence_multiplicity`, `clifford_correspondence_injective`, `clifford_correspondence_surjective`, `cliffordCorrespondenceEquiv` | $\operatorname{Ind}^G_{I_G(W)}$ gives a bijection between simple $I_G(W)$-representations lying over $W$ and simple $G$-representations lying over $W$, preserving $W$-multiplicity | Isaacs Ch. 6 Thm. 6.11 |
| `schur_finrank_dvd_index`, `schur_finrank_dvd_center_index` | $\dim_{\mathbb{C}} V \mid [G : Z]$ for every central subgroup $Z \le Z(G)$ (in particular $\dim_{\mathbb{C}} V \mid [G : Z(G)]$) | Serre §6.5 Prop. 17; Isaacs Ch. 3 Thm. 3.12 |
| `ito_finrank_dvd_index` | $\dim_{\mathbb{C}} V \mid [G : A]$ for every normal abelian subgroup $A \trianglelefteq G$ | Itô (1951); Serre §8.1 (cor. to Prop. 24); Isaacs Ch. 6 Thm. 6.15 |
| `simple_littleGroupIndRep`, `exists_iso_littleGroupIndRep`, `exists_conjLinearChar_eq_of_iso_littleGroupIndRep`, `nonempty_iso_littleGroupIndRep_same_iff`, `nonempty_iso_littleGroupIndRep_iff` | Wigner–Mackey little-group classification of $\operatorname{Irr}(A \rtimes H)$ via $\theta_{\lambda, \rho} = \operatorname{Ind}^G_{T_\lambda}(\tilde{\lambda} \otimes \operatorname{Inf}(\rho))$ | Serre §8.2 Prop. 25; Curtis–Reiner Vol. I §11 |

## Mathlib and Core Reuse

This package builds directly on Mathlib and existing pure-MIT `TruthMines.Core.RepresentationTheory`
packages without duplicating character-theory or induction foundations:

- **Mathlib:** `FDRep ℂ G`, `FDRep.isoToLinearEquiv`, `FDRep.simple_iff_end_is_rank_one`,
  `Representation.subrepresentation`, `FDRep.character`, `FDRep.char_tensor`, `FDRep.char_one`,
  `FDRep.char_iso`, `FDRep.scalar_product_char_eq_finrank_equivariant`, `MulAut.conjNormal`,
  `MulEquiv.subgroupMap`, `Subgroup.subgroupOfEquivOfLe`, `Subgroup.normal_subgroupOf`,
  `Subgroup.normal_mul`, `Subgroup.IsComplement'`, `Subgroup.IsComplement.equiv`,
  `DoubleCoset.Quotient`, `QuotientGroup`, `Subgroup.center`, `Subgroup.index`,
  `Subgroup.index_mul_card`, `Submodule`, and `TensorProduct`.
- **`TruthMines.Core.RepresentationTheory.Burnside.ClassFunctions` (MIT):**
  `CompleteIrrSystem`, `completeIrrSystem`, `classFunctions`, `trivialRep`, `homOfEquivariant`,
  `isoOfEquivariant`, `simple_iff_forall_invariant_submodule`, `exists_eq_smul_id_of_comm`,
  `nontrivial_of_simple`, `finrank_pos_of_simple`, and `star_character_eq_character_inv`.
- **`TruthMines.Core.RepresentationTheory.Burnside.CentralCharacters` (MIT):**
  `finrank_dvd_card_group` (used in the tensor-power proof of Schur's degree divisibility theorem).
- **`TruthMines.Core.RepresentationTheory.FrobeniusKernel.InducedCharacter` (MIT):**
  `charInner`, `charInner_character`, `charInner_self_of_simple`, `charInner_conj_symm`,
  `charInner_add_left`, `charInner_smul_left`, `charInner_irr_orthonormal`, `resClassFun`,
  `indClassFun`, `resFDRep`, `indFDRep`, `character_resFDRep`, `character_indFDRep`,
  `frobenius_reciprocity_classFun`, and `resIndHomEquiv`.

## License

All files in this directory are licensed under the MIT License (`SPDX-License-Identifier: MIT`).

## References

- A. H. Clifford, "Representations induced in an invariant subgroup", *Annals of Mathematics*
  **38** (1937), 533–550.
- G. W. Mackey, "On induced representations of groups", *American Journal of Mathematics* **73**
  (1951), 576–592.
- N. Itô, "On the degrees of irreducible representations of a finite group", *Nagoya Mathematical
  Journal* **3** (1951), 5–6.
- J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics **42**,
  Springer, 1977, §§6.5 (Prop. 17), 7.3–7.4 (Props. 22–23), 8.1 (cor. to Prop. 24), 8.2 (Prop. 25).
- I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea Publishing, 2006
  (originally Academic Press, 1976), Ch. 3 (Thm. 3.12), Ch. 5 (Problem 5.6), Ch. 6 (Thms. 6.2,
  6.11, 6.15).
- C. W. Curtis and I. Reiner, *Methods of Representation Theory: With Applications to Finite Groups
  and Orders*, Vol. I, Wiley-Interscience, 1981, §§10–11.
