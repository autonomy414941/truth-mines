/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Combinatorics.MatroidIntersection.ExchangeGraph
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Edmonds's Matroid Intersection Theorem

This module proves **Edmonds's Matroid Intersection Theorem** (Edmonds 1970; Oxley Ch. 11, §11.3;
Schrijver Thm. 41.1) for matroids sharing a ground set where at least one matroid has finite rank
(`[M₁.RankFinite]` or `[M₂.RankFinite]`, which holds in particular for finite matroids
`[M₁.Finite]`):

- **Augmenting-path optimality (`hasAugmentingPath_of_encard_lt`,
  `isMaxCommonIndep_iff_not_hasAugmentingPath`)**: a common independent set `I` is of maximum
  cardinality if and only if no augmenting path exists in `D(M₁, M₂, I)`.
- **Min-Max Existence (`edmonds_matroid_intersection`, `edmonds_matroid_intersection_right`,
  `edmonds_matroid_intersection_ncard`)**: there exist a common independent set `I` and a subset
  `A ⊆ M₁.E` such that `I.encard = M₁.eRk A + M₂.eRk (M₁.E \ A)`.
- **Lattice Min-Max Equations (`iSup_commonIndep_encard_eq_iInf_eRk`,
  `sSup_commonIndep_encard_eq_sInf_eRk`, `sSup_commonIndep_ncard_eq_sInf_toNat`)**:
  `max {I.encard | M₁.Indep I ∧ M₂.Indep I} = min {M₁.eRk A + M₂.eRk (M₁.E \ A) | A ⊆ M₁.E}`.
- **Common Base Existence Criterion (`exists_common_isBase_iff`,
  `exists_common_isBase_of_eRank_eq_iff`)**: `M₁` and `M₂` share a common base iff
  `M₁.eRank = M₂.eRank` and `∀ A ⊆ M₁.E, M₁.eRank ≤ M₁.eRk A + M₂.eRk (M₁.E \ A)`.

## References

- J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, in Combinatorial Structures
  and Their Applications, Gordon and Breach (1970), 69–87.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011), Chapter 11 (§11.3).
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003),
  Chapter 41 (Theorem 41.1, Corollary 41.1a).
-/

@[expose] public section

set_option autoImplicit false

open Set Matroid

namespace TruthMines.Core.Combinatorics.MatroidIntersection

section Optimality

variable {α : Type*} {M₁ M₂ : Matroid α} {I J : Set α}

/-- If there is a strictly larger common independent set `J` than `I`, then `D(M₁, M₂, I)`
contains an augmenting path. -/
theorem hasAugmentingPath_of_encard_lt
    (hE : M₁.E = M₂.E) (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I)
    (hJ₁ : M₁.Indep J) (hJ₂ : M₂.Indep J) (hlt : I.encard < J.encard) :
    HasAugmentingPath M₁ M₂ I := by
  by_contra hno
  obtain ⟨A, _, hAeq⟩ := exists_dual_certificate_of_not_hasAugmentingPath hE hI₁ hI₂ hno
  have hle : J.encard ≤ M₁.eRk A + M₂.eRk (M₁.E \ A) :=
    commonIndep_encard_le_eRk_add_eRk hJ₁ hJ₂ A
  exact (not_le_of_gt hlt) (hAeq ▸ hle)

/-- A finite common independent set `I` has maximum cardinality among all common independent sets
of `M₁` and `M₂` if and only if there is no augmenting path in `D(M₁, M₂, I)`. -/
theorem isMaxCommonIndep_iff_not_hasAugmentingPath
    (hE : M₁.E = M₂.E) (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I) (hIfin : I.Finite) :
    (∀ J, M₁.Indep J → M₂.Indep J → J.encard ≤ I.encard) ↔ ¬ HasAugmentingPath M₁ M₂ I := by
  constructor
  · intro hmax hpath
    obtain ⟨p, hp⟩ := exists_shortestAugmentingPath_of_hasAugmentingPath hpath
    obtain ⟨h1, h2, hcard⟩ := hp.augment hE hI₁ hI₂
    have hle := hmax _ h1 h2
    rw [hcard] at hle
    have hlt : I.encard < I.encard + 1 := by
      rw [← ENat.natCast_toNat hIfin.encard_lt_top.ne]
      exact_mod_cast Nat.lt_succ_self _
    exact (not_le_of_gt hlt) hle
  · intro hno J hJ₁ hJ₂
    by_contra hlt
    exact hno (hasAugmentingPath_of_encard_lt hE hI₁ hI₂ hJ₁ hJ₂ (lt_of_not_ge hlt))

end Optimality

section MinMax

variable {α : Type*} {M₁ M₂ : Matroid α}

private lemma exists_max_commonIndep [M₁.RankFinite] :
    ∃ I, M₁.Indep I ∧ M₂.Indep I ∧ ∀ J, M₁.Indep J → M₂.Indep J → J.encard ≤ I.encard := by
  classical
  set S : Set ℕ := {n : ℕ | ∃ I, M₁.Indep I ∧ M₂.Indep I ∧ I.ncard = n}
  have hne : S.Nonempty := ⟨0, ∅, M₁.empty_indep, M₂.empty_indep, by simp⟩
  have hbdd : BddAbove S := by
    refine ⟨M₁.eRank.toNat, ?_⟩
    rintro n ⟨I, hI₁, _, rfl⟩
    have hfin : I.encard ≠ ⊤ := hI₁.finite.encard_lt_top.ne
    have hle : I.encard ≤ M₁.eRank := hI₁.encard_le_eRank
    have hrk : M₁.eRank ≠ ⊤ := M₁.eRank_ne_top_iff.mpr inferInstance
    rw [← ENat.natCast_le_natCast, Set.ncard_def, ENat.natCast_toNat hfin,
      ENat.natCast_toNat hrk]
    exact hle
  obtain ⟨I, hI₁, hI₂, hIcard⟩ : sSup S ∈ S := Nat.sSup_mem hne hbdd
  refine ⟨I, hI₁, hI₂, fun J hJ₁ hJ₂ => ?_⟩
  have hJfin : J.encard ≠ ⊤ := hJ₁.finite.encard_lt_top.ne
  have hIfin : I.encard ≠ ⊤ := hI₁.finite.encard_lt_top.ne
  have hle_nat : J.ncard ≤ I.ncard := by
    rw [hIcard]
    exact le_csSup hbdd ⟨J, hJ₁, hJ₂, rfl⟩
  rw [← ENat.natCast_toNat hJfin, ← ENat.natCast_toNat hIfin, ← Set.ncard_def, ← Set.ncard_def]
  exact ENat.natCast_le_natCast.mpr hle_nat

/-- **Edmonds's Matroid Intersection Theorem** (min-max existence):
if `M₁, M₂ : Matroid α` share a ground set `M₁.E = M₂.E` and `M₁` has finite rank
(in particular, if `M₁` is finite), then there exist a common independent set `I` and a subset
`A ⊆ M₁.E` such that `I.encard = M₁.eRk A + M₂.eRk (M₁.E \ A)`. -/
theorem edmonds_matroid_intersection [M₁.RankFinite] (hE : M₁.E = M₂.E) :
    ∃ I A, M₁.Indep I ∧ M₂.Indep I ∧ A ⊆ M₁.E ∧ I.encard = M₁.eRk A + M₂.eRk (M₁.E \ A) := by
  obtain ⟨I, hI₁, hI₂, hmax⟩ := exists_max_commonIndep (M₁ := M₁) (M₂ := M₂)
  have hno : ¬ HasAugmentingPath M₁ M₂ I :=
    (isMaxCommonIndep_iff_not_hasAugmentingPath hE hI₁ hI₂ hI₁.finite).mp hmax
  obtain ⟨A, hAsub, hAeq⟩ := exists_dual_certificate_of_not_hasAugmentingPath hE hI₁ hI₂ hno
  exact ⟨I, A, hI₁, hI₂, hAsub, hAeq⟩

/-- Symmetric form of **Edmonds's Matroid Intersection Theorem** assuming `[M₂.RankFinite]`
instead of `[M₁.RankFinite]`. -/
theorem edmonds_matroid_intersection_right [M₂.RankFinite] (hE : M₁.E = M₂.E) :
    ∃ I A, M₁.Indep I ∧ M₂.Indep I ∧ A ⊆ M₁.E ∧ I.encard = M₁.eRk A + M₂.eRk (M₁.E \ A) := by
  obtain ⟨I, B, hI₂, hI₁, hBsub, hBeq⟩ := edmonds_matroid_intersection (M₁ := M₂) (M₂ := M₁) hE.symm
  have hBsub₁ : B ⊆ M₁.E := hE ▸ hBsub
  refine ⟨I, M₁.E \ B, hI₁, hI₂, Set.sdiff_subset, ?_⟩
  rw [Set.sdiff_sdiff_cancel_left hBsub₁, add_comm, hE]
  exact hBeq

/-- Finite `ℕ`-valued form of **Edmonds's Matroid Intersection Theorem**. -/
theorem edmonds_matroid_intersection_ncard [M₁.RankFinite] (hE : M₁.E = M₂.E) :
    ∃ I A, M₁.Indep I ∧ M₂.Indep I ∧ A ⊆ M₁.E ∧
      M₁.eRk A ≠ ⊤ ∧ M₂.eRk (M₁.E \ A) ≠ ⊤ ∧
      I.ncard = (M₁.eRk A).toNat + (M₂.eRk (M₁.E \ A)).toNat := by
  obtain ⟨I, A, hI₁, hI₂, hAsub, hAeq⟩ := edmonds_matroid_intersection (M₁ := M₁) (M₂ := M₂) hE
  have hIfin : I.encard ≠ ⊤ := hI₁.finite.encard_lt_top.ne
  have hsum : M₁.eRk A + M₂.eRk (M₁.E \ A) ≠ ⊤ := hAeq ▸ hIfin
  obtain ⟨h1, h2⟩ := WithTop.add_ne_top.mp hsum
  refine ⟨I, A, hI₁, hI₂, hAsub, h1, h2, ?_⟩
  rw [Set.ncard_def, hAeq, ENat.toNat_add h1 h2]

/-- **Edmonds's Matroid Intersection Theorem** in `iSup = iInf` form over `ℕ∞`. -/
theorem iSup_commonIndep_encard_eq_iInf_eRk [M₁.RankFinite] (hE : M₁.E = M₂.E) :
    (⨆ I : {I : Set α // M₁.Indep I ∧ M₂.Indep I}, I.1.encard) =
      ⨅ A : {A : Set α // A ⊆ M₁.E}, (M₁.eRk A.1 + M₂.eRk (M₁.E \ A.1)) := by
  apply le_antisymm
  · refine iSup_le fun I => le_iInf fun A => ?_
    exact commonIndep_encard_le_eRk_add_eRk I.2.1 I.2.2 A.1
  · obtain ⟨I, A, hI₁, hI₂, hAsub, hAeq⟩ := edmonds_matroid_intersection (M₁ := M₁) (M₂ := M₂) hE
    calc
      (⨅ B : {B : Set α // B ⊆ M₁.E}, (M₁.eRk B.1 + M₂.eRk (M₁.E \ B.1)))
          ≤ M₁.eRk A + M₂.eRk (M₁.E \ A) :=
            iInf_le (fun B : {B : Set α // B ⊆ M₁.E} => M₁.eRk B.1 + M₂.eRk (M₁.E \ B.1)) ⟨A, hAsub⟩
      _ = I.encard := hAeq.symm
      _ ≤ ⨆ J : {J : Set α // M₁.Indep J ∧ M₂.Indep J}, J.1.encard :=
            le_iSup (fun J : {J : Set α // M₁.Indep J ∧ M₂.Indep J} => J.1.encard) ⟨I, hI₁, hI₂⟩

/-- **Edmonds's Matroid Intersection Theorem** in `sSup = sInf` form over `ℕ∞`. -/
theorem sSup_commonIndep_encard_eq_sInf_eRk [M₁.RankFinite] (hE : M₁.E = M₂.E) :
    sSup {n : ℕ∞ | ∃ I, M₁.Indep I ∧ M₂.Indep I ∧ I.encard = n} =
      sInf {n : ℕ∞ | ∃ A ⊆ M₁.E, M₁.eRk A + M₂.eRk (M₁.E \ A) = n} := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨I, hI₁, hI₂, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨A, _, rfl⟩
    exact commonIndep_encard_le_eRk_add_eRk hI₁ hI₂ A
  · obtain ⟨I, A, hI₁, hI₂, hAsub, hAeq⟩ := edmonds_matroid_intersection (M₁ := M₁) (M₂ := M₂) hE
    calc
      sInf {n : ℕ∞ | ∃ B ⊆ M₁.E, M₁.eRk B + M₂.eRk (M₁.E \ B) = n}
          ≤ M₁.eRk A + M₂.eRk (M₁.E \ A) := sInf_le ⟨A, hAsub, rfl⟩
      _ = I.encard := hAeq.symm
      _ ≤ sSup {n : ℕ∞ | ∃ J, M₁.Indep J ∧ M₂.Indep J ∧ J.encard = n} :=
          le_sSup ⟨I, hI₁, hI₂, rfl⟩

/-- **Edmonds's Matroid Intersection Theorem** in `sSup = sInf` form over `ℕ`. -/
theorem sSup_commonIndep_ncard_eq_sInf_toNat [M₁.RankFinite] [M₂.RankFinite] (hE : M₁.E = M₂.E) :
    sSup {n : ℕ | ∃ I, M₁.Indep I ∧ M₂.Indep I ∧ I.ncard = n} =
      sInf {n : ℕ | ∃ A ⊆ M₁.E, (M₁.eRk A).toNat + (M₂.eRk (M₁.E \ A)).toNat = n} := by
  obtain ⟨I, A, hI₁, hI₂, hAsub, _, _, hcard⟩ :=
    edmonds_matroid_intersection_ncard (M₁ := M₁) (M₂ := M₂) hE
  have hS_ne : ({n : ℕ | ∃ J, M₁.Indep J ∧ M₂.Indep J ∧ J.ncard = n}).Nonempty :=
    ⟨I.ncard, I, hI₁, hI₂, rfl⟩
  have hS_bdd : BddAbove {n : ℕ | ∃ J, M₁.Indep J ∧ M₂.Indep J ∧ J.ncard = n} := by
    refine ⟨(M₁.eRk A).toNat + (M₂.eRk (M₁.E \ A)).toNat, ?_⟩
    rintro _ ⟨J, hJ₁, hJ₂, rfl⟩
    exact commonIndep_ncard_le_toNat_eRk_add_toNat_eRk hJ₁ hJ₂ A
      (M₁.eRk_ne_top_iff.mpr (M₁.isRkFinite_set A))
      (M₂.eRk_ne_top_iff.mpr (M₂.isRkFinite_set (M₁.E \ A)))
  have hT_ne : ({n : ℕ | ∃ B ⊆ M₁.E, (M₁.eRk B).toNat + (M₂.eRk (M₁.E \ B)).toNat = n}).Nonempty :=
    ⟨_, A, hAsub, rfl⟩
  apply le_antisymm
  · refine csSup_le hS_ne ?_
    rintro _ ⟨J, hJ₁, hJ₂, rfl⟩
    refine le_csInf hT_ne ?_
    rintro _ ⟨B, _, rfl⟩
    exact commonIndep_ncard_le_toNat_eRk_add_toNat_eRk hJ₁ hJ₂ B
      (M₁.eRk_ne_top_iff.mpr (M₁.isRkFinite_set B))
      (M₂.eRk_ne_top_iff.mpr (M₂.isRkFinite_set (M₁.E \ B)))
  · calc
      sInf {n : ℕ | ∃ B ⊆ M₁.E, (M₁.eRk B).toNat + (M₂.eRk (M₁.E \ B)).toNat = n}
          ≤ (M₁.eRk A).toNat + (M₂.eRk (M₁.E \ A)).toNat :=
            Nat.sInf_le ⟨A, hAsub, rfl⟩
      _ = I.ncard := hcard.symm
      _ ≤ sSup {n : ℕ | ∃ J, M₁.Indep J ∧ M₂.Indep J ∧ J.ncard = n} :=
            le_csSup hS_bdd ⟨I, hI₁, hI₂, rfl⟩

/-- Criterion for the existence of a common independent set of size at least `r`. -/
theorem exists_commonIndep_ge_iff [M₁.RankFinite] (hE : M₁.E = M₂.E) (r : ℕ∞) :
    (∃ I, M₁.Indep I ∧ M₂.Indep I ∧ r ≤ I.encard) ↔
      ∀ A ⊆ M₁.E, r ≤ M₁.eRk A + M₂.eRk (M₁.E \ A) := by
  constructor
  · rintro ⟨I, hI₁, hI₂, hr⟩ A _
    exact hr.trans (commonIndep_encard_le_eRk_add_eRk hI₁ hI₂ A)
  · intro h
    obtain ⟨I, A, hI₁, hI₂, hAsub, hAeq⟩ := edmonds_matroid_intersection (M₁ := M₁) (M₂ := M₂) hE
    exact ⟨I, hI₁, hI₂, (h A hAsub).trans_eq hAeq.symm⟩

/-- Symmetric criterion for the existence of a common independent set of size at least `r`,
assuming `[M₂.RankFinite]` instead of `[M₁.RankFinite]`. -/
theorem exists_commonIndep_ge_iff_right [M₂.RankFinite] (hE : M₁.E = M₂.E) (r : ℕ∞) :
    (∃ I, M₁.Indep I ∧ M₂.Indep I ∧ r ≤ I.encard) ↔
      ∀ A ⊆ M₁.E, r ≤ M₁.eRk A + M₂.eRk (M₁.E \ A) := by
  constructor
  · rintro ⟨I, hI₁, hI₂, hr⟩ A _
    exact hr.trans (commonIndep_encard_le_eRk_add_eRk hI₁ hI₂ A)
  · intro h
    obtain ⟨I, A, hI₁, hI₂, hAsub, hAeq⟩ :=
      edmonds_matroid_intersection_right (M₁ := M₁) (M₂ := M₂) hE
    exact ⟨I, hI₁, hI₂, (h A hAsub).trans_eq hAeq.symm⟩

end MinMax

section CommonBase

variable {α : Type*} {M₁ M₂ : Matroid α}

private lemma indep_isBase_of_eRank_le {M : Matroid α} [M.RankFinite] {I : Set α}
    (hI : M.Indep I) (h : M.eRank ≤ I.encard) : M.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have heq : B.encard ≤ I.encard := hB.encard_eq_eRank.trans_le h
  have hIB_eq : I = B := hI.finite.eq_of_subset_of_encard_le hIB heq
  rwa [hIB_eq]

/-- **Common Base Existence Criterion** (Edmonds; Schrijver Cor. 41.1a):
two matroids `M₁, M₂` with `M₁.E = M₂.E` and `[M₁.RankFinite]` share a common base if and only if
`M₁.eRank = M₂.eRank` and `∀ A ⊆ M₁.E, M₁.eRank ≤ M₁.eRk A + M₂.eRk (M₁.E \ A)`. -/
theorem exists_common_isBase_iff [M₁.RankFinite] (hE : M₁.E = M₂.E) :
    (∃ B, M₁.IsBase B ∧ M₂.IsBase B) ↔
      M₁.eRank = M₂.eRank ∧ ∀ A ⊆ M₁.E, M₁.eRank ≤ M₁.eRk A + M₂.eRk (M₁.E \ A) := by
  constructor
  · rintro ⟨B, hB₁, hB₂⟩
    refine ⟨hB₁.encard_eq_eRank.symm.trans hB₂.encard_eq_eRank, fun A _ => ?_⟩
    rw [← hB₁.encard_eq_eRank]
    exact commonIndep_encard_le_eRk_add_eRk hB₁.indep hB₂.indep A
  · rintro ⟨hrk, hmin⟩
    have hM₂_rf : M₂.RankFinite := by
      rw [← Matroid.eRank_ne_top_iff, ← hrk]
      exact M₁.eRank_ne_top_iff.mpr inferInstance
    obtain ⟨I, hI₁, hI₂, hle⟩ :=
      (exists_commonIndep_ge_iff (M₁ := M₁) (M₂ := M₂) hE M₁.eRank).mpr hmin
    exact ⟨I, indep_isBase_of_eRank_le hI₁ hle, indep_isBase_of_eRank_le hI₂ (hrk ▸ hle)⟩

/-- Common base existence criterion for two finite-rank matroids of given common rank `r : ℕ`. -/
theorem exists_common_isBase_of_eRank_eq_iff (hE : M₁.E = M₂.E) {r : ℕ}
    (hr₁ : M₁.eRank = r) (hr₂ : M₂.eRank = r) :
    (∃ B, M₁.IsBase B ∧ M₂.IsBase B) ↔
      ∀ A ⊆ M₁.E, (r : ℕ∞) ≤ M₁.eRk A + M₂.eRk (M₁.E \ A) := by
  have : M₁.RankFinite := M₁.eRank_ne_top_iff.mp (by rw [hr₁]; exact ENat.natCast_ne_top r)
  rw [exists_common_isBase_iff hE, hr₁, hr₂]
  simp

end CommonBase

end TruthMines.Core.Combinatorics.MatroidIntersection
