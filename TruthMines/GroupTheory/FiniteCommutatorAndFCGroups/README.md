# Finite Commutator Subgroups and FC-Groups

Formalization of five classical finiteness theorems linking central series, commutator subgroups,
and finite conjugacy classes (FC- and BFC-groups), following Derek J. S. Robinson, *A Course in
the Theory of Groups* (2nd ed., GTM 80, Springer, 1996), §14.5.

## Overview

This concept formalizes five foundational theorems in infinite group theory missing from Mathlib:

1. **Baer's Theorem** (`Proof/SchurBaer.lean`): for every `k : ℕ`, if the `k`-th upper central
   term `Z_k(G)` has finite index in `G`, then the `(k + 1)`-th lower central term `γ_{k+1}(G)`
   is finite.
2. **Dietzmann's Lemma** (`Proof/DietzmannFC.lean`): any finite conjugation-invariant subset `S`
   of a group `G` consisting of elements of finite order generates a finite (automatically normal)
   subgroup.
3. **FC-Group Structure Theorem** (`Proof/DietzmannFC.lean`): in any FC-group `G`, `G / Z(G)` is
   periodic (Baer; Robinson 14.5.6), and the elements of finite order form a locally finite
   characteristic subgroup `T` containing `[G, G]` such that `G / T` is torsion-free abelian
   (B. H. Neumann; Robinson 14.5.8–14.5.9).
4. **B. H. Neumann's BFC Theorem** (`Proof/NeumannBFC.lean`): a group `G` has finite commutator
   subgroup `[G, G]` if and only if its conjugacy classes have uniformly bounded finite size.
5. **P. Hall's Converse Theorem** (`Proof/HallConverse.lean`): for every `k : ℕ`, if the
   `(k + 1)`-th lower central term `γ_{k+1}(G)` is finite, then the `2k`-th upper central term
   `Z_{2k}(G)` has finite index in `G`.

Schur's theorem (`[G : Z(G)] < ∞ → |[G, G]| < ∞`) is not advertised as a standalone claim here
because it follows directly from Mathlib's `Mathlib.GroupTheory.Schreier`
(`[Finite (commutatorSet G)] : Finite (_root_.commutator G)`) and is also the `k = 1` case of
Baer's theorem; it is retained only as an internal proof helper in `Proof/SchurBaer.lean`.

## Conventions and Edge Cases

- **Central series indexing**: Mathlib's `Subgroup.upperCentralSeries G k` starts at
  `Z_0(G) = ⊥` and `Z_1(G) = Subgroup.center G`, matching textbook notation. Mathlib's
  `Subgroup.lowerCentralSeries (⊤ : Subgroup G) k` is 0-indexed, starting at
  `lowerCentralSeries ⊤ 0 = ⊤` (`γ_1(G)`) and `lowerCentralSeries ⊤ 1 = commutator G`
  (`γ_2(G)`), so `Subgroup.lowerCentralSeries (⊤ : Subgroup G) k` represents textbook
  `γ_{k+1}(G)`.
- **Boundary cases (`k = 0`, `k = 1`, `S = ∅`)**:
  - At `k = 0`, `Z_0(G) = ⊥` and `lowerCentralSeries ⊤ 0 = ⊤`, so both Baer's and Hall's theorems
    reduce to finiteness of `G`.
  - At `k = 1`, Baer's theorem yields `[G : Z(G)] < ∞ → |[G, G]| < ∞`, and Hall's theorem yields
    `|[G, G]| < ∞ → [G : Z_2(G)] < ∞`.
  - In Dietzmann's lemma, when `S = ∅`, `Subgroup.closure ∅ = ⊥` is trivially finite and normal.
- **Index convention**: Mathlib's `Subgroup.index` returns `0` for infinite index, so
  `Claim.neumann_bfc_theorem` explicitly requires both `(Subgroup.centralizer {g}).FiniteIndex`
  and `(Subgroup.centralizer {g}).index ≤ n` for every `g : G`.

## Claims (`Statement.lean` / `Theorem.lean`)

| Claim | Mathematical Content | Literature Locator |
|---|---|---|
| `Claim.baer_finite_lower_central_of_finite_upper_central_index` | `[G : Z_k(G)] < ∞ → \|γ_{k+1}(G)\| < ∞` | Baer (1952); Robinson (1996), Theorem 14.5.1 |
| `Claim.dietzmann_finite_closure_of_finite_normal_periodic_subset` | Finite conjugation-invariant periodic subset generates a finite (automatically normal) subgroup | Dietzmann (1937); Robinson (1996), Lemma 14.5.7 |
| `Claim.fc_group_torsion_and_commutator_structure` | In an FC-group, `G/Z(G)` is periodic and the torsion elements form a locally finite characteristic subgroup `T ≥ [G, G]` with `G/T` torsion-free abelian | Baer (1952) and B. H. Neumann (1951); Robinson (1996), 14.5.6, 14.5.8, and 14.5.9 |
| `Claim.neumann_bfc_theorem` | `\|[G, G]\| < ∞ ↔ ∃ n, ∀ g, [G : C_G(g)] < ∞ ∧ [G : C_G(g)] ≤ n` | B. H. Neumann (1954); Robinson (1996), Theorem 14.5.11 |
| `Claim.hall_finite_upper_central_index_of_finite_lower_central` | `\|γ_{k+1}(G)\| < ∞ → [G : Z_{2k}(G)] < ∞` | P. Hall (1956); Robinson (1996), Theorem 14.5.3 |

## Sources

- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  **80**, Springer, 1996. DOI: `https://doi.org/10.1007/978-1-4419-8594-1` (Theorem 14.5.1,
  Theorem 14.5.3, 14.5.6, Lemma 14.5.7, 14.5.8, Theorem 14.5.9, and Theorem 14.5.11).
- A. P. Dietzmann, *Über p-Gruppen*, C. R. (Doklady) Acad. Sci. URSS (N.S.) **15** (1937), 71–76.
- R. Baer, *Endlichkeitskriterien für Kommutatorgruppen*, Mathematische Annalen **124** (1952),
  161–177. DOI: `https://doi.org/10.1007/BF01343558`.
- P. Hall, *Finite-by-nilpotent groups*, Mathematical Proceedings of the Cambridge Philosophical
  Society **52** (1956), no. 4, 611–616. DOI: `https://doi.org/10.1017/S0305004100031662`.
- B. H. Neumann, *Groups with finite classes of conjugate elements*, Proceedings of the London
  Mathematical Society (3) **1** (1951), 178–187. DOI: `https://doi.org/10.1112/plms/s3-1.1.178`.
- B. H. Neumann, *Groups covered by permutable subsets*, Journal of the London Mathematical
  Society **s1-29** (1954), no. 2, 236–248. DOI: `https://doi.org/10.1112/jlms/s1-29.2.236`.

## Mathlib Reuse

- `Mathlib.GroupTheory.Commutator.Basic`: reuses `_root_.commutator` and subgroup commutators
  `⁅H, K⁆`. Note that `Mathlib.GroupTheory.Schreier` already provides
  `[Finite (commutatorSet G)] : Finite (_root_.commutator G)` (which directly yields Schur's
  theorem), so Schur's theorem is not claimed here.
- `Mathlib.GroupTheory.Nilpotent`: reuses `Subgroup.lowerCentralSeries`,
  `Subgroup.upperCentralSeries`, and central series normality/monotonicity lemmas.
- `Mathlib.GroupTheory.Index` and `Mathlib.GroupTheory.Finiteness`: reuses `Subgroup.center`,
  `Subgroup.centralizer`, `Subgroup.FiniteIndex`, `Subgroup.index`, `Group.FG`, and
  `Subgroup.Characteristic`.
- `Mathlib.GroupTheory.Torsion`: reuses `IsOfFinOrder`, `IsMulTorsion`, `IsMulTorsionFree`, and
  `IsMulCommutative`.
- Only `IsFCGroup` and `IsLocallyFinite`, which have no Mathlib counterparts, are defined locally
  in `Statement.lean`.

## Files

- `Statement.lean`: transparent definitions (`IsFCGroup`, `IsLocallyFinite`) and the five closed
  `Claim.*` propositions.
- `Proof/SchurBaer.lean`: Three Subgroups Lemma modulo a normal subgroup, central series
  commutator bounds, transfer-style finiteness reduction, internal Schur helper, and proof of
  Baer's theorem.
- `Proof/DietzmannFC.lean`: word-sliding induction proof of Dietzmann's lemma and proof of the
  FC-group structure theorem.
- `Proof/NeumannBFC.lean`: proof of B. H. Neumann's BFC theorem via maximal-class coset
  representatives, Dietzmann's lemma, and the internal Schur helper on the quotient.
- `Proof/HallConverse.lean`: three-stage proof of P. Hall's converse theorem via centralizer
  intersections `N_a = γ_{a+1}(G) ∩ C_G(γ_{k+1}(G))`, the commutator filtration in
  `G / Z_k(G)`, and downward induction on `a`.
- `Theorem.lean`: public gateway exporting the five theorems matching `Claim.*`.

## Verification

```sh
lake build TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/GroupTheory/FiniteCommutatorAndFCGroups/Statement.lean \
  TruthMines/GroupTheory/FiniteCommutatorAndFCGroups/Theorem.lean \
  TruthMines/GroupTheory/FiniteCommutatorAndFCGroups/Proof/*.lean
python3 tools/check_concepts.py
```

## License

MIT (`SPDX-License-Identifier: MIT`).
