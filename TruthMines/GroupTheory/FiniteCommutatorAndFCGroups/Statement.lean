/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Torsion

set_option autoImplicit false

/-!
# Finite Commutator Subgroups and FC-Groups — Statement

Formal statements of five classical finiteness theorems linking central series,
commutator subgroups, and finite conjugacy classes (FC- and BFC-groups) missing
from Mathlib, following Derek J. S. Robinson, *A Course in the Theory of Groups*
(2nd ed., GTM 80, Springer, 1996), §14.5:

1. **Baer's Theorem** (Baer 1952; Robinson 1996, Theorem 14.5.1):
   `[G : Z_k(G)] < ∞ → |γ_{k+1}(G)| < ∞` for all `k : ℕ`.
2. **Dietzmann's Lemma** (Dietzmann 1937; Robinson 1996, Lemma 14.5.7):
   a finite conjugation-invariant subset of periodic elements generates a finite
   normal subgroup.
3. **FC-Group Structure Theorem** (Baer 1952 and B. H. Neumann 1951; Robinson
   1996, 14.5.6, 14.5.8, and 14.5.9): in any FC-group `G`, `G / Z(G)` is
   periodic (Baer; Robinson 14.5.6), and the periodic elements form a locally
   finite characteristic subgroup `T` containing `[G, G]` with `G / T`
   torsion-free abelian (B. H. Neumann; Robinson 14.5.8–14.5.9).
4. **B. H. Neumann's BFC Theorem** (B. H. Neumann 1954; Robinson 1996,
   Theorem 14.5.11): `[G, G]` is finite if and only if conjugacy class sizes
   `[G : C_G(g)]` are uniformly bounded.
5. **P. Hall's Converse Theorem** (P. Hall 1956; Robinson 1996, Theorem 14.5.3):
   `|γ_{k+1}(G)| < ∞ → [G : Z_{2k}(G)] < ∞` for all `k : ℕ`.

Note that Schur's theorem (`[G : Z(G)] < ∞ → |[G, G]| < ∞`) follows directly
from Mathlib's `Mathlib.GroupTheory.Schreier` (`[Finite (commutatorSet G)] :
Finite (_root_.commutator G)`) and is also the `k = 1` case of Baer's theorem;
it is therefore kept only as an internal proof helper rather than advertised as
a standalone claim.

## Conventions and Mathlib comparison

- **Central series indexing**: Mathlib's `Subgroup.upperCentralSeries G k`
  starts at `Z_0(G) = ⊥` and `Z_1(G) = Subgroup.center G`, matching standard
  textbook notation. Mathlib's `Subgroup.lowerCentralSeries (⊤ : Subgroup G) k`
  is 0-indexed, starting at `lowerCentralSeries ⊤ 0 = ⊤` (`γ_1(G)`) and
  `lowerCentralSeries ⊤ 1 = commutator G` (`γ_2(G)`), so
  `Subgroup.lowerCentralSeries (⊤ : Subgroup G) k` represents textbook
  `γ_{k+1}(G)`. At `k = 0`, both Baer's and Hall's theorems reduce to
  finiteness of `G`; at `k = 1`, Baer's theorem recovers Schur's theorem and
  Hall's theorem yields `[G : Z_2(G)] < ∞` from finiteness of `[G, G]`.
- **Index convention**: `Subgroup.index` returns `0` when the index is infinite,
  so `Claim.neumann_bfc_theorem` explicitly conjoins `.FiniteIndex` with
  `.index ≤ n` for every `g : G`.
- **Local definitions**: `IsMulTorsion`, `IsMulTorsionFree`, `IsMulCommutative`,
  `IsOfFinOrder`, `Group.FG`, `Subgroup.Characteristic`, `Subgroup.FiniteIndex`,
  `Subgroup.center`, `Subgroup.centralizer`, `commutator`,
  `Subgroup.lowerCentralSeries`, and `Subgroup.upperCentralSeries` are reused
  directly from Mathlib. Only `IsFCGroup` and `IsLocallyFinite`, which have no
  Mathlib counterparts, are defined locally below.
-/

@[expose] public section

namespace TruthMines.GroupTheory.FiniteCommutatorAndFCGroups

universe u

/-- A group `G` is an **FC-group** if every element has finitely many conjugates,
equivalently every element's centralizer has finite index in `G`. -/
def IsFCGroup (G : Type u) [Group G] : Prop :=
  ∀ g : G, (Subgroup.centralizer ({g} : Set G)).FiniteIndex

/-- A group `G` is **locally finite** if every finitely generated subgroup of `G`
is finite. -/
def IsLocallyFinite (G : Type u) [Group G] : Prop :=
  ∀ H : Subgroup G, Group.FG H → Finite H

namespace Claim

/-- **Baer's Theorem** (Baer 1952; Robinson 1996, Theorem 14.5.1):
for every `k : ℕ`, if the `k`-th upper central term `Z_k(G)` has finite index
in `G`, then the `(k + 1)`-th lower central term `γ_{k+1}(G)` (Mathlib's
0-indexed `Subgroup.lowerCentralSeries ⊤ k`) is finite. -/
def baer_finite_lower_central_of_finite_upper_central_index : Prop :=
  ∀ (G : Type u) [Group G] (k : ℕ),
    (Subgroup.upperCentralSeries G k).FiniteIndex →
      Finite (Subgroup.lowerCentralSeries (⊤ : Subgroup G) k)

/-- **Dietzmann's Lemma** (Dietzmann 1937; Robinson 1996, Lemma 14.5.7):
any finite conjugation-invariant subset `S` of a group `G` consisting of elements
of finite order generates a finite subgroup (which is normal in `G`). -/
def dietzmann_finite_closure_of_finite_normal_periodic_subset : Prop :=
  ∀ (G : Type u) [Group G] (S : Set G),
    S.Finite →
    (∀ x ∈ S, ∀ g : G, g * x * g⁻¹ ∈ S) →
    (∀ x ∈ S, IsOfFinOrder x) →
    Finite (Subgroup.closure S)

/-- **FC-Group Structure Theorem** (Baer 1952 and B. H. Neumann 1951; Robinson
1996, 14.5.6, 14.5.8, and 14.5.9): in any FC-group `G`, the central quotient
`G / Z(G)` is periodic (Baer; Robinson 14.5.6), and the elements of finite order
form a locally finite characteristic subgroup `T` containing `[G, G]` such that
`G / T` is torsion-free abelian (B. H. Neumann; Robinson 14.5.8–14.5.9). -/
def fc_group_torsion_and_commutator_structure : Prop :=
  ∀ (G : Type u) [Group G],
    IsFCGroup G →
      IsMulTorsion (G ⧸ Subgroup.center G) ∧
      ∃ (T : Subgroup G) (_ : T.Characteristic),
        (∀ g : G, g ∈ T ↔ IsOfFinOrder g) ∧
        IsLocallyFinite T ∧
        _root_.commutator G ≤ T ∧
        IsMulTorsionFree (G ⧸ T) ∧
        IsMulCommutative (G ⧸ T)

/-- **B. H. Neumann's BFC Theorem** (B. H. Neumann 1954; Robinson 1996,
Theorem 14.5.11): a group `G` has finite commutator subgroup `[G, G]` if and
only if its conjugacy classes have uniformly bounded finite size, i.e., there
exists `n : ℕ` such that `[G : C_G(g)]` is finite and at most `n` for all
`g : G`. -/
def neumann_bfc_theorem : Prop :=
  ∀ (G : Type u) [Group G],
    Finite (_root_.commutator G) ↔
      ∃ n : ℕ, ∀ g : G,
        (Subgroup.centralizer ({g} : Set G)).FiniteIndex ∧
        (Subgroup.centralizer ({g} : Set G)).index ≤ n

/-- **P. Hall's Converse Theorem** (P. Hall 1956; Robinson 1996, Theorem 14.5.3):
for every `k : ℕ`, if the `(k + 1)`-th lower central term `γ_{k+1}(G)` (Mathlib's
0-indexed `Subgroup.lowerCentralSeries ⊤ k`) is finite, then the `2k`-th upper
central term `Z_{2k}(G)` has finite index in `G`. -/
def hall_finite_upper_central_index_of_finite_lower_central : Prop :=
  ∀ (G : Type u) [Group G] (k : ℕ),
    Finite (Subgroup.lowerCentralSeries (⊤ : Subgroup G) k) →
      (Subgroup.upperCentralSeries G (2 * k)).FiniteIndex

end Claim

end TruthMines.GroupTheory.FiniteCommutatorAndFCGroups
