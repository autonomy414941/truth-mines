/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Sum
public import TruthMines.Core.Combinatorics.MatroidIntersection.Intersection
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Edmonds's Matroid Union Theorem

This module constructs the **Matroid Union** `matroidUnion M : Matroid α` of a finite family
`M : ι → Matroid α` of finite-rank matroids (`[Fintype ι]`, `[∀ i, (M i).RankFinite]`) and proves
**Edmonds's Matroid Union Theorem** (Edmonds 1965; Oxley Thm. 11.3.1; Schrijver
Thm. 42.1, Cor. 42.1a):

- `UnionIndep M I`: `I` is the union of independent sets `f i` of `M i`.
- `matroidUnion M : Matroid α`: the matroid on `⋃ i, (M i).E` whose independent sets are
  precisely the sets satisfying `UnionIndep M I`. The finite augmentation axiom is proved by
  applying `IsShortestAugmentingPath.augment` to the intersection of `Matroid.sum' M` with the
  partition matroid `(freeOn (⋃ i, (M i).E)).comapOn (Matroid.sum' M).E Prod.snd`.
- **Rank Formula (`eRk_matroidUnion_le`, `exists_eRk_matroidUnion_eq`,
  `eRk_matroidUnion_eq_iInf`, `eRk_matroidUnion_eq_sInf`, `exists_toNat_eRk_matroidUnion_eq`)**:
  for every `X : Set α`,
  `(matroidUnion M).eRk X = ⨅ A ⊆ X, ((∑ i, (M i).eRk A) + (X \ A).encard)`,
  and the minimum is attained by some `A ⊆ X`.

## References

- J. Edmonds, *Minimum partition of a matroid into independent subsets*, J. Res. Nat. Bur.
  Standards Sect. B 69B (1965), 67–72.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011), Chapter 11 (§11.3,
  Theorem 11.3.1).
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003),
  Chapter 42 (Theorem 42.1, Corollary 42.1a).
-/

@[expose] public section

set_option autoImplicit false

open Set Matroid BigOperators

namespace TruthMines.Core.Combinatorics.MatroidIntersection

section RankHelpers

variable {α β ι : Type*}

private lemma enat_finset_sum_ne_top {s : Finset ι} {f : ι → ℕ∞}
    (hf : ∀ i ∈ s, f i ≠ ⊤) : (∑ i ∈ s, f i) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact WithTop.add_ne_top.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)⟩

private lemma enat_toNat_finset_sum {s : Finset ι} {f : ι → ℕ∞}
    (hf : ∀ i ∈ s, f i ≠ ⊤) : (∑ i ∈ s, f i).toNat = ∑ i ∈ s, (f i).toNat := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ENat.toNat_add (hf a (Finset.mem_insert_self a s))
        (enat_finset_sum_ne_top fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Rank of a set in a restricted pullback `N.comapOn E f`. -/
theorem eRk_comapOn (N : Matroid β) (E : Set α) (f : α → β) (X : Set α) :
    (N.comapOn E f).eRk X = N.eRk (f '' (X ∩ E)) := by
  obtain ⟨I, hI⟩ := (N.comapOn E f).exists_isBasis' X
  have hI' : (N.comap f).IsBasis' I (X ∩ E) := (Matroid.isBasis'_restrict_iff.mp hI).1
  obtain ⟨hbasis, hinj, _⟩ := Matroid.comap_isBasis'_iff.mp hI'
  rw [← hI.encard_eq_eRk, ← hbasis.encard_eq_eRk, hinj.encard_image]

/-- Rank of a set in a finite disjoint sum `Matroid.sum' M`. -/
theorem eRk_sum' [Fintype ι] (M : ι → Matroid α) (X : Set (ι × α)) :
    (Matroid.sum' M).eRk X = ∑ i : ι, (M i).eRk (Prod.mk i ⁻¹' X) := by
  classical
  choose I hI using fun i : ι => (M i).exists_isBasis' (Prod.mk i ⁻¹' X)
  let J : Set (ι × α) := ⋃ i : ι, Prod.mk i '' I i
  have hpre : ∀ i : ι, Prod.mk i ⁻¹' J = I i := by
    intro i
    ext x
    simp only [J, Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨j, y, hy, rfl, rfl⟩; exact hy
    · intro hx; exact ⟨i, x, hx, rfl, rfl⟩
  have hpre_ground : ∀ i : ι,
      Prod.mk i ⁻¹' (X ∩ (Matroid.sum' M).E) = (Prod.mk i ⁻¹' X) ∩ (M i).E := by
    intro i
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Matroid.sum'_ground_eq, Set.mem_iUnion,
      Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, j, y, hy, rfl, rfl⟩; exact ⟨hx, hy⟩
    · rintro ⟨hx, hxE⟩; exact ⟨hx, i, x, hxE, rfl, rfl⟩
  have hJbasis : (Matroid.sum' M).IsBasis' J X := by
    rw [Matroid.isBasis'_iff_isBasis_inter_ground, Matroid.sum'_isBasis_iff]
    intro i
    rw [hpre i, hpre_ground i]
    exact (hI i).isBasis_inter_ground
  have hdisj : ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (Prod.mk i '' I i) (Prod.mk j '' I j) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro ⟨a, b⟩ ⟨x, _, h1⟩ ⟨y, _, h2⟩
    have h1' : i = a := (Prod.mk.inj h1).1
    have h2' : j = a := (Prod.mk.inj h2).1
    exact hij (h1'.trans h2'.symm)
  have hcard_J : J.encard = ∑ i : ι, (I i).encard := by
    have hUnion : J = ⋃ i ∈ (Finset.univ : Finset ι), Prod.mk i '' I i := by simp [J]
    rw [hUnion]
    have hsum : ∀ s : Finset ι,
        (⋃ i ∈ s, Prod.mk i '' I i).encard = ∑ i ∈ s, (I i).encard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have hd : Disjoint (Prod.mk a '' I a) (⋃ i ∈ s, Prod.mk i '' I i) :=
          Set.disjoint_iUnion₂_right.mpr fun j hj => hdisj (fun h => ha (h ▸ hj))
        rw [Set.encard_union_eq hd, ih, (Prod.mk_right_injective a).injOn.encard_image]
    exact hsum Finset.univ
  rw [← hJbasis.encard_eq_eRk, hcard_J]
  refine Finset.sum_congr rfl fun i _ => (hI i).encard_eq_eRk

/-- A finite sum of finite-rank matroids has finite rank. -/
instance rankFinite_sum' [Fintype ι] (M : ι → Matroid α) [∀ i, (M i).RankFinite] :
    (Matroid.sum' M).RankFinite := by
  rw [← Matroid.eRank_ne_top_iff, Matroid.eRank_def, eRk_sum']
  refine enat_finset_sum_ne_top fun i _ => ?_
  have hle : (M i).eRk (Prod.mk i ⁻¹' (Matroid.sum' M).E) ≤ (M i).eRank := Matroid.eRk_le_eRank _ _
  exact ne_top_of_le_ne_top ((M i).eRank_ne_top_iff.mpr inferInstance) hle

end RankHelpers

section UnionConstruction

variable {α ι : Type*}

/-- A set `I : Set α` is union-independent for a family `M : ι → Matroid α` if it can be expressed
as `⋃ i, f i` with `(M i).Indep (f i)` for each `i`. -/
def UnionIndep (M : ι → Matroid α) (I : Set α) : Prop :=
  ∃ f : ι → Set α, (∀ i, (M i).Indep (f i)) ∧ I = ⋃ i, f i

/-- Auxiliary partition matroid on `(Matroid.sum' M).E` whose independent sets pick at most one
copy `(i, x)` for each `x : α`. -/
def unionPartitionMatroid (M : ι → Matroid α) : Matroid (ι × α) :=
  (Matroid.freeOn (⋃ i, (M i).E)).comapOn (Matroid.sum' M).E Prod.snd

lemma unionPartitionMatroid_ground (M : ι → Matroid α) :
    (unionPartitionMatroid M).E = (Matroid.sum' M).E := rfl

lemma unionPartitionMatroid_indep_iff {M : ι → Matroid α} {J : Set (ι × α)} :
    (unionPartitionMatroid M).Indep J ↔ J ⊆ (Matroid.sum' M).E ∧ Set.InjOn Prod.snd J := by
  simp only [unionPartitionMatroid, Matroid.comapOn_indep_iff, Matroid.freeOn_indep_iff]
  constructor
  · rintro ⟨_, hinj, hsub⟩; exact ⟨hsub, hinj⟩
  · rintro ⟨hsub, hinj⟩
    refine ⟨?_, hinj, hsub⟩
    rintro _ ⟨⟨i, x⟩, hp, rfl⟩
    have hmem := hsub hp
    rw [Matroid.sum'_ground_eq] at hmem
    simp only [Set.mem_iUnion, Set.mem_image, Prod.mk.injEq] at hmem ⊢
    obtain ⟨j, y, hy, _, rfl⟩ := hmem
    exact ⟨j, hy⟩

lemma unionPartitionMatroid_eRk (M : ι → Matroid α) (B : Set (ι × α)) :
    (unionPartitionMatroid M).eRk B = (Prod.snd '' (B ∩ (Matroid.sum' M).E)).encard := by
  rw [unionPartitionMatroid, eRk_comapOn, Matroid.eRk_freeOn]
  rintro _ ⟨⟨i, x⟩, ⟨_, hE⟩, rfl⟩
  rw [Matroid.sum'_ground_eq] at hE
  simp only [Set.mem_iUnion, Set.mem_image, Prod.mk.injEq] at hE ⊢
  obtain ⟨j, y, hy, _, rfl⟩ := hE
  exact ⟨j, hy⟩

/-- `I` is union-independent for `M` iff it is the projection `Prod.snd '' J` of a common
independent set `J` of `Matroid.sum' M` and `unionPartitionMatroid M`. -/
lemma unionIndep_iff_exists_commonIndep {M : ι → Matroid α} {I : Set α} :
    UnionIndep M I ↔
      ∃ J : Set (ι × α), (Matroid.sum' M).Indep J ∧ (unionPartitionMatroid M).Indep J ∧
        Prod.snd '' J = I := by
  classical
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hmem : ∀ x : ⋃ i, f i, ∃ i : ι, x.1 ∈ f i := fun x => Set.mem_iUnion.mp x.2
    let idx : (⋃ i, f i) → ι := fun x => Classical.choose (hmem x)
    let J : Set (ι × α) := Set.range fun x : ⋃ i, f i => (idx x, x.1)
    have hJ_sum : (Matroid.sum' M).Indep J := by
      rw [Matroid.sum'_indep_iff]
      intro i
      refine (hf i).subset fun y hy => ?_
      simp only [J, Set.mem_preimage, Set.mem_range, Prod.mk.injEq] at hy
      obtain ⟨x, hidx, rfl⟩ := hy
      have hspec : x.1 ∈ f (idx x) := Classical.choose_spec (hmem x)
      rwa [hidx] at hspec
    have hJ_inj : Set.InjOn Prod.snd J := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      dsimp only at hxy
      have hxy' : x = y := Subtype.ext hxy
      rw [hxy']
    have hJ_part : (unionPartitionMatroid M).Indep J :=
      unionPartitionMatroid_indep_iff.mpr ⟨hJ_sum.subset_ground, hJ_inj⟩
    have hJ_img : Prod.snd '' J = ⋃ i, f i := by
      ext y
      simp only [J, Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact x.2
      · intro hy; exact ⟨(idx ⟨y, hy⟩, y), ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    exact ⟨J, hJ_sum, hJ_part, hJ_img⟩
  · rintro ⟨J, hJ_sum, _, rfl⟩
    refine ⟨fun i => Prod.mk i ⁻¹' J, fun i => Matroid.sum'_indep_iff.mp hJ_sum i, ?_⟩
    ext x
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Prod.exists]
    exact ⟨fun ⟨i, y, h, hy⟩ => ⟨i, hy ▸ h⟩, fun ⟨i, h⟩ => ⟨i, x, h, rfl⟩⟩

/-- Finite augmentation property for `UnionIndep M`, proved directly via the shortest augmenting
path theorem on `Matroid.sum' M` and `unionPartitionMatroid M`. -/
theorem unionIndep_aug {M : ι → Matroid α} {I J : Set α}
    (hI : UnionIndep M I) (hIfin : I.Finite) (hJ : UnionIndep M J) (hJfin : J.Finite)
    (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ UnionIndep M (insert e I) := by
  obtain ⟨Iu, hIu₁, hIu₂, hIuimg⟩ := unionIndep_iff_exists_commonIndep.mp hI
  obtain ⟨Ju, hJu₁, hJu₂, hJuimg⟩ := unionIndep_iff_exists_commonIndep.mp hJ
  have hIuinj : Set.InjOn Prod.snd Iu := (unionPartitionMatroid_indep_iff.mp hIu₂).2
  have hJuinj : Set.InjOn Prod.snd Ju := (unionPartitionMatroid_indep_iff.mp hJu₂).2
  set S : Set (ι × α) := (Matroid.sum' M).E ∩ Prod.snd ⁻¹' (I ∪ J)
  let N₁ : Matroid (ι × α) := (Matroid.sum' M) ↾ S
  let N₂ : Matroid (ι × α) := (unionPartitionMatroid M) ↾ S
  have hNE : N₁.E = N₂.E := rfl
  have hIuS : Iu ⊆ S := fun p hp =>
    ⟨hIu₁.subset_ground hp, Or.inl (hIuimg ▸ ⟨p, hp, rfl⟩)⟩
  have hJuS : Ju ⊆ S := fun p hp =>
    ⟨hJu₁.subset_ground hp, Or.inr (hJuimg ▸ ⟨p, hp, rfl⟩)⟩
  have hIuN₁ : N₁.Indep Iu := Matroid.restrict_indep_iff.mpr ⟨hIu₁, hIuS⟩
  have hIuN₂ : N₂.Indep Iu := Matroid.restrict_indep_iff.mpr ⟨hIu₂, hIuS⟩
  have hJuN₁ : N₁.Indep Ju := Matroid.restrict_indep_iff.mpr ⟨hJu₁, hJuS⟩
  have hJuN₂ : N₂.Indep Ju := Matroid.restrict_indep_iff.mpr ⟨hJu₂, hJuS⟩
  have hlt_encard : Iu.encard < Ju.encard := by
    rw [← hIuinj.encard_image, hIuimg, ← hJuinj.encard_image, hJuimg]
    rw [← ENat.natCast_toNat hIfin.encard_lt_top.ne, ← ENat.natCast_toNat hJfin.encard_lt_top.ne,
      ← Set.ncard_def, ← Set.ncard_def]
    exact ENat.natCast_lt_natCast.mpr hlt
  have hpath : HasAugmentingPath N₁ N₂ Iu :=
    hasAugmentingPath_of_encard_lt hNE hIuN₁ hIuN₂ hJuN₁ hJuN₂ hlt_encard
  obtain ⟨p, hp⟩ := exists_shortestAugmentingPath_of_hasAugmentingPath hpath
  obtain ⟨hIu'N₁, hIu'N₂, _⟩ := hp.augment hNE hIuN₁ hIuN₂
  obtain ⟨k, hlen⟩ := hp.odd_length hNE
  obtain ⟨hne, _, hlast, hchain⟩ := hp.1
  have hchain' := (List.isChain_iff_getElem).mp hchain
  let x : Fin (k + 1) → ι × α := fun i => p[2 * i.1]'(by omega)
  let y : Fin k → ι × α := fun i => p[2 * i.1 + 1]'(by omega)
  have hx_mem : ∀ i : Fin (k + 1), x i ∈ S \ Iu := fun i =>
    (hp.parity_mem (2 * i.1) (by omega)).1 ⟨i.1, by omega⟩
  have hy_mem : ∀ i : Fin k, y i ∈ Iu := fun i =>
    (hp.parity_mem (2 * i.1 + 1) (by omega)).2 ⟨i.1, rfl⟩
  have hsymm : symmDiff Iu {a | a ∈ p} = (Iu \ Set.range y) ∪ Set.range x := by
    ext z
    simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, Set.mem_range]
    constructor
    · rintro (⟨hzI, hzp⟩ | ⟨hzp, hzI⟩)
      · refine Or.inl ⟨hzI, ?_⟩
        rintro ⟨i, rfl⟩
        exact hzp (List.getElem_mem _)
      · rw [List.mem_iff_getElem] at hzp
        obtain ⟨idx, hidx, rfl⟩ := hzp
        rcases Nat.even_or_odd idx with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact Or.inr ⟨⟨m, by omega⟩, by simp [x, hm, two_mul]⟩
        · exact absurd ((hp.parity_mem idx hidx).2 ⟨m, hm⟩) hzI
    · rintro (⟨hzI, hnoty⟩ | ⟨i, rfl⟩)
      · refine Or.inl ⟨hzI, fun hzp => ?_⟩
        rw [List.mem_iff_getElem] at hzp
        obtain ⟨idx, hidx, rfl⟩ := hzp
        rcases Nat.even_or_odd idx with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ((hp.parity_mem idx hidx).1 ⟨m, hm⟩).2 hzI
        · exact hnoty ⟨⟨m, by omega⟩, by simp [y, hm]⟩
      · exact Or.inr ⟨List.getElem_mem _, (hx_mem i).2⟩
  -- Last vertex projects to an element e ∈ J \ I
  have hxk_last : x (Fin.last k) = p.getLast hne := by
    rw [List.getLast_eq_getElem]
    simp only [x, Fin.val_last]
    congr 1; omega
  have hxk_target : x (Fin.last k) ∈ augmentableSet N₂ Iu := hxk_last ▸ hlast
  set e : α := (x (Fin.last k)).2
  have he_notI : e ∉ I := by
    rw [← hIuimg]
    rintro ⟨w, hwIu, hwe⟩
    have hpart_ins : (unionPartitionMatroid M).Indep (insert (x (Fin.last k)) Iu) :=
      (Matroid.restrict_indep_iff.mp hxk_target.2).1
    have hinj_ins := (unionPartitionMatroid_indep_iff.mp hpart_ins).2
    have heq := hinj_ins (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hwIu) hwe.symm
    exact hxk_target.1.2 (heq ▸ hwIu)
  have he_J : e ∈ J := by
    have hmemS : (x (Fin.last k)).2 ∈ I ∪ J := (hx_mem (Fin.last k)).1.2
    exact hmemS.resolve_left he_notI
  -- Every earlier even vertex shares its second coordinate with the immediately following odd vertex
  have hpair_snd : ∀ i : Fin k, (x i.castSucc).2 = (y i).2 := by
    intro i
    have hnot_target : x i.castSucc ∉ augmentableSet N₂ Iu :=
      hp.notMem_target_of_lt (i := 2 * i.1) (by omega)
    have hnot_ind : ¬ N₂.Indep (insert (x i.castSucc) Iu) := fun hind =>
      hnot_target ⟨hx_mem i.castSucc, hind⟩
    have hsub_ins : insert (x i.castSucc) Iu ⊆ S :=
      Set.insert_subset (hx_mem i.castSucc).1 hIuS
    have hnot_inj : ¬ Set.InjOn Prod.snd (insert (x i.castSucc) Iu) := fun hinj =>
      hnot_ind (Matroid.restrict_indep_iff.mpr
        ⟨unionPartitionMatroid_indep_iff.mpr ⟨hsub_ins.trans Set.inter_subset_left, hinj⟩, hsub_ins⟩)
    -- So (x i.castSucc).2 ∈ Prod.snd '' Iu
    have hmem_img : (x i.castSucc).2 ∈ Prod.snd '' Iu := by
      by_contra hnot
      apply hnot_inj
      rintro a (rfl | ha) b (rfl | hb) hab
      · rfl
      · exact absurd ⟨b, hb, hab.symm⟩ hnot
      · exact absurd ⟨a, ha, hab⟩ hnot
      · exact hIuinj ha hb hab
    obtain ⟨w, hwIu, hwsnd⟩ := hmem_img
    -- From the N₂-arc x i.castSucc → y i, insert (x i.castSucc) (Iu \ {y i}) is InjOn Prod.snd
    have harc := hchain' (2 * i.1) (by omega)
    have hind_exch : N₂.Indep (insert (x i.castSucc) (Iu \ {y i})) := by
      rcases harc with ⟨hu, _, _⟩ | ⟨_, _, hind⟩
      · exact absurd hu (hx_mem i.castSucc).2
      · exact hind
    have hinj_exch : Set.InjOn Prod.snd (insert (x i.castSucc) (Iu \ {y i})) :=
      (unionPartitionMatroid_indep_iff.mp (Matroid.restrict_indep_iff.mp hind_exch).1).2
    have hwy : w = y i := by
      by_contra hne_w
      have hw_diff : w ∈ Iu \ {y i} := ⟨hwIu, hne_w⟩
      have heq := hinj_exch (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hw_diff) hwsnd.symm
      exact (hx_mem i.castSucc).2 (heq ▸ hwIu)
    exact (hwy ▸ hwsnd).symm
  -- Compute Prod.snd '' (symmDiff Iu {a | a ∈ p}) = insert e I
  have himg' : Prod.snd '' (symmDiff Iu {a | a ∈ p}) = insert e I := by
    rw [hsymm]
    ext a
    simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨w, (⟨hwIu, _⟩ | ⟨i, rfl⟩), rfl⟩
      · exact Or.inr (hIuimg ▸ ⟨w, hwIu, rfl⟩)
      · refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ?_) i
        rw [hpair_snd j, ← hIuimg]
        exact ⟨y j, hy_mem j, rfl⟩
    · rintro (rfl | haI)
      · exact ⟨x (Fin.last k), Or.inr ⟨Fin.last k, rfl⟩, rfl⟩
      · rw [← hIuimg] at haI
        obtain ⟨w, hwIu, rfl⟩ := haI
        by_cases hwy : ∃ i : Fin k, y i = w
        · obtain ⟨i, rfl⟩ := hwy
          exact ⟨x i.castSucc, Or.inr ⟨i.castSucc, rfl⟩, hpair_snd i⟩
        · exact ⟨w, Or.inl ⟨hwIu, hwy⟩, rfl⟩
  refine ⟨e, he_J, he_notI, ?_⟩
  rw [← himg']
  exact unionIndep_iff_exists_commonIndep.mpr
    ⟨symmDiff Iu {a | a ∈ p}, (Matroid.restrict_indep_iff.mp hIu'N₁).1,
      (Matroid.restrict_indep_iff.mp hIu'N₂).1, rfl⟩

lemma unionIndep_encard_le [Fintype ι] {M : ι → Matroid α} {I : Set α}
    (hI : UnionIndep M I) : I.encard ≤ ∑ i : ι, (M i).eRank := by
  obtain ⟨f, hf, rfl⟩ := hI
  have hUnion : (⋃ i : ι, f i) = ⋃ i ∈ (Finset.univ : Finset ι), f i := by simp
  rw [hUnion]
  have hle : ∀ s : Finset ι, (⋃ i ∈ s, f i).encard ≤ ∑ i ∈ s, (M i).eRank := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.encard_union_le _ _).trans (add_le_add (hf a).encard_le_eRank ih)
  exact hle Finset.univ

/-- **Matroid Union**: given a finite family `M : ι → Matroid α` of finite-rank matroids,
`matroidUnion M` is the matroid on `⋃ i, (M i).E` whose independent sets are precisely the unions
`⋃ i, f i` of independent sets `f i` of `M i`. -/
noncomputable def matroidUnion [Fintype ι] (M : ι → Matroid α) [∀ i, (M i).RankFinite] :
    Matroid α :=
  (IndepMatroid.ofFinitaryCardAugment
    (E := ⋃ i, (M i).E)
    (Indep := UnionIndep M)
    (indep_empty := ⟨fun _ => ∅, fun i => (M i).empty_indep, by simp⟩)
    (indep_subset := by
      rintro I J ⟨f, hf, rfl⟩ hIJ
      refine ⟨fun i => I ∩ f i, fun i => (hf i).subset Set.inter_subset_right, ?_⟩
      rw [← Set.inter_iUnion, Set.inter_eq_left.mpr hIJ])
    (indep_aug := fun _ _ hI hIfin hJ hJfin hlt => unionIndep_aug hI hIfin hJ hJfin hlt)
    (indep_compact := by
      intro I hfin
      have hbound_ne : (∑ i : ι, (M i).eRank) ≠ ⊤ :=
        enat_finset_sum_ne_top fun i _ => (M i).eRank_ne_top_iff.mpr inferInstance
      have hIfin : I.Finite := by
        by_contra hinf
        obtain ⟨J, hJI, hJfin, hJcard⟩ :=
          (Set.Infinite.exists_subset_ncard_eq hinf ((∑ i : ι, (M i).eRank).toNat + 1))
        have hJind : UnionIndep M J := hfin J hJI hJfin
        have hle := unionIndep_encard_le hJind
        rw [← ENat.natCast_toNat hJfin.encard_lt_top.ne, ← Set.ncard_def, hJcard,
          ← ENat.natCast_toNat hbound_ne] at hle
        exact Nat.not_succ_le_self _ (ENat.natCast_le_natCast.mp hle)
      exact hfin I Subset.rfl hIfin)
    (subset_ground := by
      rintro I ⟨f, hf, rfl⟩
      exact Set.iUnion_mono fun i => (hf i).subset_ground)).matroid

@[simp]
theorem matroidUnion_ground [Fintype ι] (M : ι → Matroid α) [∀ i, (M i).RankFinite] :
    (matroidUnion M).E = ⋃ i, (M i).E := rfl

@[simp]
theorem matroidUnion_indep_iff [Fintype ι] (M : ι → Matroid α) [∀ i, (M i).RankFinite]
    {I : Set α} :
    (matroidUnion M).Indep I ↔ UnionIndep M I := Iff.rfl

instance matroidUnion_rankFinite [Fintype ι] (M : ι → Matroid α) [∀ i, (M i).RankFinite] :
    (matroidUnion M).RankFinite := by
  obtain ⟨B, hB⟩ := (matroidUnion M).exists_isBase
  have hbound_ne : (∑ i : ι, (M i).eRank) ≠ ⊤ :=
    enat_finset_sum_ne_top fun i _ => (M i).eRank_ne_top_iff.mpr inferInstance
  have hBfin : B.Finite :=
    Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top hbound_ne (unionIndep_encard_le hB.indep))
  exact hB.rankFinite_of_finite hBfin

instance matroidUnion_finite [Fintype ι] (M : ι → Matroid α) [∀ i, (M i).Finite] :
    (matroidUnion M).Finite :=
  ⟨Set.finite_iUnion fun i => (M i).ground_finite⟩

end UnionConstruction

section RankFormula

variable {α ι : Type*}

/-- Upper bound in **Edmonds's Matroid Union Rank Formula**: for every `X : Set α` and every
`A ⊆ X`, `(matroidUnion M).eRk X ≤ (∑ i, (M i).eRk A) + (X \ A).encard`. -/
theorem eRk_matroidUnion_le [Fintype ι] (M : ι → Matroid α) [∀ i, (M i).RankFinite]
    (X A : Set α) :
    (matroidUnion M).eRk X ≤ (∑ i : ι, (M i).eRk A) + (X \ A).encard := by
  obtain ⟨I, hI⟩ := (matroidUnion M).exists_isBasis' X
  obtain ⟨f, hf, hIf⟩ := (matroidUnion_indep_iff M).mp hI.indep
  have hsplit : I = (I ∩ A) ∪ (I \ A) := (Set.inter_union_sdiff I A).symm
  have hdisj : Disjoint (I ∩ A) (I \ A) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have hIA : (I ∩ A).encard ≤ ∑ i : ι, (M i).eRk A := by
    have hIA_eq : I ∩ A = ⋃ i ∈ (Finset.univ : Finset ι), (f i ∩ A) := by
      rw [hIf, Set.iUnion_inter]; simp
    rw [hIA_eq]
    have hle : ∀ s : Finset ι, (⋃ i ∈ s, (f i ∩ A)).encard ≤ ∑ i ∈ s, (M i).eRk A := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have hfa : (f a ∩ A).encard ≤ (M a).eRk A := by
          rw [← ((hf a).subset Set.inter_subset_left).eRk_eq_encard]
          exact (M a).eRk_mono Set.inter_subset_right
        exact (Set.encard_union_le _ _).trans (add_le_add hfa ih)
    exact hle Finset.univ
  have hIdiff : (I \ A).encard ≤ (X \ A).encard :=
    Set.encard_mono (Set.sdiff_subset_sdiff_left hI.subset)
  rw [← hI.encard_eq_eRk, hsplit, Set.encard_union_eq hdisj]
  exact add_le_add hIA hIdiff

/-- **Edmonds's Matroid Union Rank Formula (Attainment)**: for every `X : Set α`, there exists
`A ⊆ X` such that `(matroidUnion M).eRk X = (∑ i, (M i).eRk A) + (X \ A).encard`. -/
theorem exists_eRk_matroidUnion_eq [Fintype ι] (M : ι → Matroid α) [∀ i, (M i).RankFinite]
    (X : Set α) :
    ∃ A ⊆ X, (matroidUnion M).eRk X = (∑ i : ι, (M i).eRk A) + (X \ A).encard := by
  set S_X : Set (ι × α) := (Matroid.sum' M).E ∩ Prod.snd ⁻¹' X
  let N₁ : Matroid (ι × α) := (Matroid.sum' M) ↾ S_X
  let N₂ : Matroid (ι × α) := (unionPartitionMatroid M) ↾ S_X
  have hNE : N₁.E = N₂.E := rfl
  obtain ⟨J, B, hJ₁, hJ₂, hBsub, hJeq⟩ :=
    edmonds_matroid_intersection (M₁ := N₁) (M₂ := N₂) hNE
  have hJ_sum : (Matroid.sum' M).Indep J := (Matroid.restrict_indep_iff.mp hJ₁).1
  have hJ_part : (unionPartitionMatroid M).Indep J := (Matroid.restrict_indep_iff.mp hJ₂).1
  have hJ_sub : J ⊆ S_X := (Matroid.restrict_indep_iff.mp hJ₁).2
  have hJ_inj : Set.InjOn Prod.snd J := (unionPartitionMatroid_indep_iff.mp hJ_part).2
  have hJ_img_ind : (matroidUnion M).Indep (Prod.snd '' J) :=
    (matroidUnion_indep_iff M).mpr (unionIndep_iff_exists_commonIndep.mpr ⟨J, hJ_sum, hJ_part, rfl⟩)
  have hJ_img_sub : Prod.snd '' J ⊆ X := by
    rintro _ ⟨p, hp, rfl⟩; exact (hJ_sub hp).2
  have hJ_le_rk : J.encard ≤ (matroidUnion M).eRk X := by
    rw [← hJ_inj.encard_image, ← hJ_img_ind.eRk_eq_encard]
    exact (matroidUnion M).eRk_mono hJ_img_sub
  -- Construct optimal A ⊆ X from B ⊆ S_X
  set C : Set α := Prod.snd '' (S_X \ B)
  have hCsub : C ⊆ X := by
    rintro _ ⟨p, hp, rfl⟩; exact hp.1.2
  set A : Set α := X \ C
  have hAsub : A ⊆ X := Set.sdiff_subset
  have hXA : X \ A = C := Set.sdiff_sdiff_cancel_left hCsub
  have hN₂_rk : N₂.eRk (S_X \ B) = (X \ A).encard := by
    dsimp only [N₂]
    rw [Matroid.restrict_eRk_eq _ Set.sdiff_subset, unionPartitionMatroid_eRk, hXA]
    congr 2
    exact Set.inter_eq_left.mpr (Set.sdiff_subset.trans Set.inter_subset_left)
  have hN₁_rk : ∑ i : ι, (M i).eRk A ≤ N₁.eRk B := by
    have hBsub' : B ⊆ S_X := hBsub
    dsimp only [N₁]
    rw [Matroid.restrict_eRk_eq _ hBsub', eRk_sum']
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← (M i).eRk_inter_ground A]
    refine (M i).eRk_mono fun x hx => ?_
    have hmem_sum : (i, x) ∈ (Matroid.sum' M).E := by
      rw [Matroid.sum'_ground_eq]
      exact Set.mem_iUnion.mpr ⟨i, x, hx.2, rfl⟩
    have hmem_SX : (i, x) ∈ S_X := ⟨hmem_sum, hx.1.1⟩
    by_contra hnotB
    exact hx.1.2 ⟨(i, x), ⟨hmem_SX, hnotB⟩, rfl⟩
  have hge : (∑ i : ι, (M i).eRk A) + (X \ A).encard ≤ (matroidUnion M).eRk X := by
    calc
      (∑ i : ι, (M i).eRk A) + (X \ A).encard
          ≤ N₁.eRk B + N₂.eRk (S_X \ B) := by
            rw [← hN₂_rk]; exact add_le_add hN₁_rk le_rfl
      _ = J.encard := hJeq.symm
      _ ≤ (matroidUnion M).eRk X := hJ_le_rk
  exact ⟨A, hAsub, le_antisymm (eRk_matroidUnion_le M X A) hge⟩

/-- **Edmonds's Matroid Union Rank Formula** in `iInf` form over `ℕ∞`. -/
theorem eRk_matroidUnion_eq_iInf [Fintype ι] (M : ι → Matroid α) [∀ i, (M i).RankFinite]
    (X : Set α) :
    (matroidUnion M).eRk X =
      ⨅ A : {A : Set α // A ⊆ X}, ((∑ i : ι, (M i).eRk A.1) + (X \ A.1).encard) := by
  apply le_antisymm
  · refine le_iInf fun A => eRk_matroidUnion_le M X A.1
  · obtain ⟨A, hAsub, hAeq⟩ := exists_eRk_matroidUnion_eq M X
    rw [hAeq]
    exact iInf_le (fun B : {B : Set α // B ⊆ X} => (∑ i : ι, (M i).eRk B.1) + (X \ B.1).encard)
      ⟨A, hAsub⟩

/-- **Edmonds's Matroid Union Rank Formula** in `sInf` form over `ℕ∞`. -/
theorem eRk_matroidUnion_eq_sInf [Fintype ι] (M : ι → Matroid α) [∀ i, (M i).RankFinite]
    (X : Set α) :
    (matroidUnion M).eRk X =
      sInf {n : ℕ∞ | ∃ A ⊆ X, (∑ i : ι, (M i).eRk A) + (X \ A).encard = n} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨A, hAsub, rfl⟩
    exact eRk_matroidUnion_le M X A
  · obtain ⟨A, hAsub, hAeq⟩ := exists_eRk_matroidUnion_eq M X
    rw [hAeq]
    exact sInf_le ⟨A, hAsub, rfl⟩

/-- Finite `ℕ`-valued form of **Edmonds's Matroid Union Rank Formula**. -/
theorem exists_toNat_eRk_matroidUnion_eq [Fintype ι] (M : ι → Matroid α) [∀ i, (M i).RankFinite]
    (X : Set α) :
    ∃ A ⊆ X, (X \ A).Finite ∧
      ((matroidUnion M).eRk X).toNat = (∑ i : ι, ((M i).eRk A).toNat) + (X \ A).ncard := by
  obtain ⟨A, hAsub, hAeq⟩ := exists_eRk_matroidUnion_eq M X
  have hrk_ne : (matroidUnion M).eRk X ≠ ⊤ :=
    (matroidUnion M).eRk_ne_top_iff.mpr ((matroidUnion M).isRkFinite_set X)
  have hsum_ne : (∑ i : ι, (M i).eRk A) + (X \ A).encard ≠ ⊤ := hAeq ▸ hrk_ne
  obtain ⟨h1, h2⟩ := WithTop.add_ne_top.mp hsum_ne
  refine ⟨A, hAsub, Set.encard_ne_top_iff.mp h2, ?_⟩
  rw [hAeq, ENat.toNat_add h1 h2, Set.ncard_def]
  congr 1
  exact enat_toNat_finset_sum fun i _ => (M i).eRk_ne_top_iff.mpr ((M i).isRkFinite_set A)

end RankFormula

end TruthMines.Core.Combinatorics.MatroidIntersection
