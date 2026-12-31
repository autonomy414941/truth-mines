/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Combinatorics.MatroidIntersection.MatroidUnion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Edmonds's Matroid Partitioning Theorems and Rado's Theorem on Independent Transversals

This module derives three classical combinatorial theorems from Edmonds's Matroid Intersection and
Matroid Union Theorems:

1. **Edmonds's Matroid Covering Theorem (`exists_covering_indep_iff`,
   `exists_covering_indep_iff_ncard`)**: a finite-rank matroid `M` can be covered by `k`
   independent sets iff `∀ A ⊆ M.E, A.encard ≤ k * M.eRk A`.
2. **Edmonds's Matroid Base-Packing Theorem (`exists_disjoint_bases_iff`,
   `exists_disjoint_bases_iff_ncard`)**: a finite-rank matroid `M` admits `k` pairwise disjoint
   bases iff `∀ A ⊆ M.E, k * M.eRank ≤ k * M.eRk A + (M.E \ A).encard`
   (equivalently `k * (M.eRank.toNat - (M.eRk A).toNat) ≤ (M.E \ A).ncard` for `[M.Finite]`).
3. **Rado's Theorem on Independent Transversals (`rado_independent_transversal`,
   `rado_independent_transversal_nat`)**: for an arbitrary matroid `M : Matroid α` and a finite
   family `S : ι → Set α` (`[Fintype ι]`), there exists an injective transversal `t : ι → α` with
   `∀ i, t i ∈ S i` and `M.Indep (Set.range t)` iff
   `∀ J : Finset ι, (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ J, S i)`.

## References

- R. Rado, *A theorem on independence relations*, Quart. J. Math. Oxford Ser. 13 (1942), 83–89.
- J. Edmonds, *Minimum partition of a matroid into independent subsets*, J. Res. Nat. Bur.
  Standards Sect. B 69B (1965), 67–72.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011), Chapter 11 (§11.2,
  Theorem 11.2.2; §11.3).
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003),
  Chapter 42 (Corollaries 42.1a–42.1b).
-/

@[expose] public section

set_option autoImplicit false

open Set Matroid BigOperators
open scoped Function

namespace TruthMines.Core.Combinatorics.MatroidIntersection

section Covering

variable {α : Type*} {M : Matroid α}

/-- **Edmonds's Matroid Covering Theorem** (Edmonds 1965; Schrijver Ch. 42; Oxley §11.3):
a finite-rank matroid `M` can be covered by `k` independent sets if and only if every subset
`A ⊆ M.E` satisfies `A.encard ≤ k * M.eRk A`. -/
theorem exists_covering_indep_iff [M.RankFinite] (k : ℕ) :
    (∃ I : Fin k → Set α, (∀ i, M.Indep (I i)) ∧ M.E = ⋃ i, I i) ↔
      ∀ A ⊆ M.E, A.encard ≤ (k : ℕ∞) * M.eRk A := by
  let N : Matroid α := matroidUnion (fun _ : Fin k => M)
  constructor
  · rintro ⟨I, hI, hcov⟩ A hAE
    have hA_eq : A = ⋃ i ∈ (Finset.univ : Finset (Fin k)), (A ∩ I i) := by
      rw [← Set.inter_iUnion₂]
      simp [← hcov, Set.inter_eq_left.mpr hAE]
    have hle : ∀ s : Finset (Fin k), (⋃ i ∈ s, (A ∩ I i)).encard ≤ ∑ _i ∈ s, M.eRk A := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have ha_le : (A ∩ I a).encard ≤ M.eRk A := by
          rw [← ((hI a).subset Set.inter_subset_right).eRk_eq_encard]
          exact M.eRk_mono Set.inter_subset_left
        exact (Set.encard_union_le _ _).trans (add_le_add ha_le ih)
    calc
      A.encard = (⋃ i ∈ (Finset.univ : Finset (Fin k)), (A ∩ I i)).encard :=
        congrArg Set.encard hA_eq
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin k)), M.eRk A := hle Finset.univ
      _ = (k : ℕ∞) * M.eRk A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro h
    have hrk_eq : N.eRk M.E = M.E.encard := by
      apply le_antisymm (N.eRk_le_encard M.E)
      obtain ⟨A, hAE, hAeq⟩ := exists_eRk_matroidUnion_eq (fun _ : Fin k => M) M.E
      have hsplit : M.E.encard = A.encard + (M.E \ A).encard := by
        rw [← Set.encard_union_eq Set.disjoint_sdiff_right, Set.union_sdiff_cancel hAE]
      rw [hAeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsplit]
      exact add_le_add (h A hAE) le_rfl
    have hNind : N.Indep M.E := (Matroid.indep_iff_eRk_eq_encard (M := N)).mpr hrk_eq
    exact (matroidUnion_indep_iff (fun _ : Fin k => M)).mp hNind

/-- Finite `ℕ`-valued form of **Edmonds's Matroid Covering Theorem**. -/
theorem exists_covering_indep_iff_ncard [M.Finite] (k : ℕ) :
    (∃ I : Fin k → Set α, (∀ i, M.Indep (I i)) ∧ M.E = ⋃ i, I i) ↔
      ∀ A ⊆ M.E, A.ncard ≤ k * (M.eRk A).toNat := by
  rw [exists_covering_indep_iff]
  refine forall_congr' fun A => imp_congr_right fun hAE => ?_
  have hAfin : A.encard ≠ ⊤ := (M.set_finite A hAE).encard_lt_top.ne
  have hrk : M.eRk A ≠ ⊤ := M.eRk_ne_top_iff.mpr (M.isRkFinite_set A)
  rw [← ENat.natCast_le_natCast, Nat.cast_mul, Set.ncard_def, ENat.natCast_toNat hAfin,
    ENat.natCast_toNat hrk]

end Covering

section BasePacking

variable {α : Type*} {M : Matroid α}

private lemma indep_isBase_of_eRank_le' [M.RankFinite] {I : Set α}
    (hI : M.Indep I) (h : M.eRank ≤ I.encard) : M.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have heq : B.encard ≤ I.encard := hB.encard_eq_eRank.trans_le h
  have hIB_eq : I = B := hI.finite.eq_of_subset_of_encard_le hIB heq
  rwa [hIB_eq]

/-- **Edmonds's Matroid Base-Packing Theorem** (Edmonds 1965; Schrijver Ch. 42; Oxley §11.3):
a finite-rank matroid `M` has `k` pairwise disjoint bases if and only if every subset `A ⊆ M.E`
satisfies `k * M.eRank ≤ k * M.eRk A + (M.E \ A).encard`. -/
theorem exists_disjoint_bases_iff [M.RankFinite] (k : ℕ) :
    (∃ B : Fin k → Set α, (∀ i, M.IsBase (B i)) ∧ Pairwise (Disjoint on B)) ↔
      ∀ A ⊆ M.E, (k : ℕ∞) * M.eRank ≤ (k : ℕ∞) * M.eRk A + (M.E \ A).encard := by
  let fam : Fin k → Matroid α := fun _ => M
  let N : Matroid α := matroidUnion fam
  constructor
  · rintro ⟨B, hB, hdisj⟩ A _
    let I : Set α := ⋃ i : Fin k, B i
    have hI_ind : N.Indep I :=
      (matroidUnion_indep_iff fam).mpr ⟨B, fun i => (hB i).indep, rfl⟩
    have hI_sub : I ⊆ M.E := Set.iUnion_subset fun i => (hB i).subset_ground
    have hI_card : I.encard = (k : ℕ∞) * M.eRank := by
      have hU : I = ⋃ i ∈ (Finset.univ : Finset (Fin k)), B i := by simp [I]
      rw [hU]
      have hsum : ∀ s : Finset (Fin k), (⋃ i ∈ s, B i).encard = ∑ i ∈ s, (B i).encard := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          have hd : Disjoint (B a) (⋃ i ∈ s, B i) :=
            Set.disjoint_iUnion₂_right.mpr fun j hj => hdisj (fun h => ha (h ▸ hj))
          rw [Set.encard_union_eq hd, ih]
      rw [hsum Finset.univ]
      have hconst : ∀ i ∈ (Finset.univ : Finset (Fin k)), (B i).encard = M.eRank :=
        fun i _ => (hB i).encard_eq_eRank
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    calc
      (k : ℕ∞) * M.eRank = I.encard := hI_card.symm
      _ = N.eRk I := hI_ind.eRk_eq_encard.symm
      _ ≤ N.eRk M.E := N.eRk_mono hI_sub
      _ ≤ (∑ _i : Fin k, M.eRk A) + (M.E \ A).encard := eRk_matroidUnion_le fam M.E A
      _ = (k : ℕ∞) * M.eRk A + (M.E \ A).encard := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro h
    obtain ⟨A, hAE, hAeq⟩ := exists_eRk_matroidUnion_eq fam M.E
    have hge_rk : (k : ℕ∞) * M.eRank ≤ N.eRk M.E := by
      dsimp only [N]
      rw [hAeq]
      simp only [fam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact h A hAE
    obtain ⟨I, hIbasis⟩ := N.exists_isBasis' M.E
    obtain ⟨J, hJ_sum, hJ_part, hJ_img⟩ :=
      unionIndep_iff_exists_commonIndep.mp ((matroidUnion_indep_iff fam).mp hIbasis.indep)
    let B : Fin k → Set α := fun i => Prod.mk i ⁻¹' J
    have hB_ind : ∀ i : Fin k, M.Indep (B i) := fun i => Matroid.sum'_indep_iff.mp hJ_sum i
    have hB_disj : Pairwise (Disjoint on B) := by
      intro i j hij
      have hinj := (unionPartitionMatroid_indep_iff.mp hJ_part).2
      refine Set.disjoint_left.mpr fun x hxi hxj => ?_
      have heq := hinj hxi hxj rfl
      exact hij (Prod.mk.inj heq).1
    have hI_eq : I = ⋃ i : Fin k, B i := by
      rw [← hJ_img]
      ext x
      simp only [B, Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Prod.exists]
      exact ⟨fun ⟨i, y, h, hy⟩ => ⟨i, hy ▸ h⟩, fun ⟨i, h⟩ => ⟨i, x, h, rfl⟩⟩
    have hI_sum : I.encard = ∑ i : Fin k, (B i).encard := by
      have hU : I = ⋃ i ∈ (Finset.univ : Finset (Fin k)), B i := by rw [hI_eq]; simp
      rw [hU]
      have hsum : ∀ s : Finset (Fin k), (⋃ i ∈ s, B i).encard = ∑ i ∈ s, (B i).encard := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          have hd : Disjoint (B a) (⋃ i ∈ s, B i) :=
            Set.disjoint_iUnion₂_right.mpr fun j hj => hB_disj (fun h => ha (h ▸ hj))
          rw [Set.encard_union_eq hd, ih]
      exact hsum Finset.univ
    have hrk_ne : M.eRank ≠ ⊤ := M.eRank_ne_top_iff.mpr inferInstance
    have hsum_ge : ∑ _i : Fin k, M.eRank.toNat ≤ ∑ i : Fin k, (B i).ncard := by
      have h1 : (∑ _i : Fin k, M.eRank) ≤ ∑ i : Fin k, (B i).encard := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hI_sum,
          hIbasis.encard_eq_eRk]
        exact hge_rk
      have hcast1 : ((∑ _i : Fin k, M.eRank.toNat : ℕ) : ℕ∞) = ∑ _i : Fin k, M.eRank := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun _ _ => ENat.natCast_toNat hrk_ne
      have hcast2 : ((∑ i : Fin k, (B i).ncard : ℕ) : ℕ∞) = ∑ i : Fin k, (B i).encard := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Set.ncard_def, ENat.natCast_toNat (hB_ind i).finite.encard_lt_top.ne]
      rw [← ENat.natCast_le_natCast, hcast1, hcast2]
      exact h1
    have hle_each : ∀ i : Fin k, (B i).ncard ≤ M.eRank.toNat := by
      intro i
      rw [← ENat.natCast_le_natCast, Set.ncard_def,
        ENat.natCast_toNat (hB_ind i).finite.encard_lt_top.ne, ENat.natCast_toNat hrk_ne]
      exact (hB_ind i).encard_le_eRank
    have heq_each : ∀ i : Fin k, M.eRank ≤ (B i).encard := by
      intro i
      by_contra hlt
      have hlt_nat : (B i).ncard < M.eRank.toNat := by
        have hlt' : (B i).encard < M.eRank := lt_of_not_ge hlt
        rw [← ENat.natCast_lt_natCast, Set.ncard_def,
          ENat.natCast_toNat (hB_ind i).finite.encard_lt_top.ne, ENat.natCast_toNat hrk_ne]
        exact hlt'
      have hstrict : ∑ j : Fin k, (B j).ncard < ∑ _j : Fin k, M.eRank.toNat :=
        Finset.sum_lt_sum (fun j _ => hle_each j) ⟨i, Finset.mem_univ i, hlt_nat⟩
      exact (not_le_of_gt hstrict) hsum_ge
    exact ⟨B, fun i => indep_isBase_of_eRank_le' (hB_ind i) (heq_each i), hB_disj⟩

/-- Finite `ℕ`-valued subtraction form of **Edmonds's Matroid Base-Packing Theorem**. -/
theorem exists_disjoint_bases_iff_ncard [M.Finite] (k : ℕ) :
    (∃ B : Fin k → Set α, (∀ i, M.IsBase (B i)) ∧ Pairwise (Disjoint on B)) ↔
      ∀ A ⊆ M.E, k * (M.eRank.toNat - (M.eRk A).toNat) ≤ (M.E \ A).ncard := by
  rw [exists_disjoint_bases_iff]
  refine forall_congr' fun A => imp_congr_right fun _ => ?_
  have hrk : M.eRank ≠ ⊤ := M.eRank_ne_top_iff.mpr inferInstance
  have hrkA : M.eRk A ≠ ⊤ := M.eRk_ne_top_iff.mpr (M.isRkFinite_set A)
  have hdiff : (M.E \ A).encard ≠ ⊤ := (M.ground_finite.sdiff).encard_lt_top.ne
  have hle_rk : (M.eRk A).toNat ≤ M.eRank.toNat := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hrkA, ENat.natCast_toNat hrk]
    exact M.eRk_le_eRank A
  have hiff : ((k : ℕ∞) * M.eRank ≤ (k : ℕ∞) * M.eRk A + (M.E \ A).encard) ↔
      k * M.eRank.toNat ≤ k * (M.eRk A).toNat + (M.E \ A).ncard := by
    rw [← ENat.natCast_le_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Set.ncard_def, ENat.natCast_toNat hrk, ENat.natCast_toNat hrkA, ENat.natCast_toNat hdiff]
  rw [hiff, Nat.mul_sub]
  have hmul : k * (M.eRk A).toNat ≤ k * M.eRank.toNat := Nat.mul_le_mul_left k hle_rk
  omega

end BasePacking

section Rado

variable {α ι : Type*}

/-- **Rado's Theorem on Independent Transversals** (Rado 1942; Oxley Thm. 11.2.2; Schrijver
§41.1): for an arbitrary matroid `M : Matroid α` and a finite family `S : ι → Set α`
(`[Fintype ι]`), there exists an injective transversal `t : ι → α` with `∀ i, t i ∈ S i` and
`M.Indep (Set.range t)` if and only if every `J : Finset ι` satisfies
`(J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ J, S i)`. -/
theorem rado_independent_transversal [Fintype ι] (M : Matroid α) (S : ι → Set α) :
    (∃ t : ι → α, Function.Injective t ∧ (∀ i, t i ∈ S i) ∧ M.Indep (Set.range t)) ↔
      ∀ J : Finset ι, (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ J, S i) := by
  classical
  constructor
  · rintro ⟨t, hinj, hmem, hind⟩ J
    have hsub : t '' (J : Set ι) ⊆ ⋃ i ∈ J, S i := by
      rintro _ ⟨i, hi, rfl⟩
      exact Set.mem_biUnion hi (hmem i)
    have hindJ : M.Indep (t '' (J : Set ι)) := hind.subset (Set.image_subset_range t _)
    calc
      (J.card : ℕ∞) = (J : Set ι).encard := (Set.encard_coe_eq_coe_finsetCard J).symm
      _ = (t '' (J : Set ι)).encard := (hinj.injOn.encard_image).symm
      _ = M.eRk (t '' (J : Set ι)) := hindJ.eRk_eq_encard.symm
      _ ≤ M.eRk (⋃ i ∈ J, S i) := M.eRk_mono hsub
  · intro hRado
    set G : Set (ι × α) := {p : ι × α | p.2 ∈ S p.1}
    let N₁ : Matroid (ι × α) := M.comapOn G Prod.snd
    let N₂ : Matroid (ι × α) := (Matroid.freeOn (Set.univ : Set ι)).comapOn G Prod.fst
    have hNE : N₁.E = N₂.E := rfl
    have hN₂_rf : N₂.RankFinite := by
      have : (Matroid.freeOn (Set.univ : Set ι)).Finite := ⟨Set.finite_univ⟩
      dsimp only [N₂, Matroid.comapOn]
      infer_instance
    have hcond : ∀ B ⊆ N₁.E, (Fintype.card ι : ℕ∞) ≤ N₁.eRk B + N₂.eRk (N₁.E \ B) := by
      intro B hBG
      have hBG' : B ⊆ G := hBG
      have hN₁_rk : N₁.eRk B = M.eRk (Prod.snd '' B) := by
        dsimp only [N₁]
        rw [eRk_comapOn, Set.inter_eq_left.mpr hBG']
      have hN₂_rk : N₂.eRk (G \ B) = (Prod.fst '' (G \ B)).encard := by
        dsimp only [N₂]
        rw [eRk_comapOn, Set.inter_eq_left.mpr Set.sdiff_subset,
          Matroid.eRk_freeOn (Set.subset_univ _)]
      set K : Set ι := Prod.fst '' (G \ B)
      let J : Finset ι := Finset.univ.filter (fun i => i ∉ K)
      have hJ_disj : Disjoint (J : Set ι) K := by
        refine Set.disjoint_left.mpr fun i hiJ hiK => ?_
        simp only [J, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hiJ
        exact hiJ hiK
      have hJ_union : (J : Set ι) ∪ K = Set.univ := by
        ext i
        simp only [J, Set.mem_union, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_univ, iff_true]
        tauto
      have hcard_split : (J.card : ℕ∞) + K.encard = (Fintype.card ι : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard J, ← Set.encard_union_eq hJ_disj, hJ_union,
          Set.encard_univ, ENat.card_eq_coe_fintype_card]
      have hUnion_sub : (⋃ i ∈ J, S i) ⊆ Prod.snd '' B := by
        intro x hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨i, hiJ, hxS⟩ := hx
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hiJ
        have hpG : (i, x) ∈ G := hxS
        have hpB : (i, x) ∈ B := by
          by_contra hpnotB
          exact hiJ ⟨(i, x), ⟨hpG, hpnotB⟩, rfl⟩
        exact ⟨(i, x), hpB, rfl⟩
      rw [hN₁_rk, show N₁.E \ B = G \ B from rfl, hN₂_rk, ← hcard_split]
      exact add_le_add ((hRado J).trans (M.eRk_mono hUnion_sub)) le_rfl
    obtain ⟨I, hI₁, hI₂, hIcard⟩ :=
      (exists_commonIndep_ge_iff_right (M₁ := N₁) (M₂ := N₂) hNE (Fintype.card ι : ℕ∞)).mpr hcond
    obtain ⟨hM_ind, hI_inj_snd, hI_sub⟩ := Matroid.comapOn_indep_iff.mp hI₁
    obtain ⟨_, hI_inj_fst, _⟩ := Matroid.comapOn_indep_iff.mp hI₂
    have hfst_univ : Prod.fst '' I = Set.univ := by
      have hle : (Set.univ : Set ι).encard ≤ (Prod.fst '' I).encard := by
        rw [hI_inj_fst.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
        exact hIcard
      exact (Set.finite_univ.subset (Set.subset_univ _)).eq_of_subset_of_encard_le
        (Set.subset_univ _) hle
    have hex : ∀ i : ι, ∃ x : α, (i, x) ∈ I := by
      intro i
      have hi : i ∈ Prod.fst '' I := hfst_univ ▸ Set.mem_univ i
      obtain ⟨⟨j, x⟩, hjx, rfl⟩ := hi
      exact ⟨x, hjx⟩
    let t : ι → α := fun i => Classical.choose (hex i)
    have ht_mem_I : ∀ i : ι, (i, t i) ∈ I := fun i => Classical.choose_spec (hex i)
    refine ⟨t, ?_, ?_, ?_⟩
    · intro i j hij
      have heq := hI_inj_snd (ht_mem_I i) (ht_mem_I j) hij
      exact (Prod.mk.inj heq).1
    · intro i
      exact hI_sub (ht_mem_I i)
    · refine hM_ind.subset ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨(i, t i), ht_mem_I i, rfl⟩

/-- Finite `ℕ`-valued form of **Rado's Theorem on Independent Transversals** for a finite-rank
matroid `M`. -/
theorem rado_independent_transversal_nat [Fintype ι] (M : Matroid α) [M.RankFinite]
    (S : ι → Set α) :
    (∃ t : ι → α, Function.Injective t ∧ (∀ i, t i ∈ S i) ∧ M.Indep (Set.range t)) ↔
      ∀ J : Finset ι, J.card ≤ (M.eRk (⋃ i ∈ J, S i)).toNat := by
  rw [rado_independent_transversal]
  refine forall_congr' fun J => ?_
  have hrk : M.eRk (⋃ i ∈ J, S i) ≠ ⊤ := M.eRk_ne_top_iff.mpr (M.isRkFinite_set _)
  rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hrk]

end Rado

end TruthMines.Core.Combinatorics.MatroidIntersection
