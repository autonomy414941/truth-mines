/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Auxiliary Exchange Graph and Shortest Augmenting Paths for Matroid Intersection

This module builds the directed auxiliary exchange graph `D(M₁, M₂, I)` associated with two
matroids `M₁, M₂ : Matroid α` sharing a ground set `E` and a common independent set `I`, and proves
the foundational lemmas underlying Edmonds's Matroid Intersection Theorem:

1. **Weak Duality (`commonIndep_encard_le_eRk_add_eRk`)**: for every common independent set `I`
   and every subset `A : Set α`, `I.encard ≤ M₁.eRk A + M₂.eRk (M₁.E \ A)`.
2. **Triangular Exchange & Shortest Augmenting Path Lemma (`indep_triangular_exchange`,
   `IsShortestAugmentingPath.augment`)**: along a chordless (shortest) directed path `p`
   from `augmentableSet M₁ I` to `augmentableSet M₂ I`, the symmetric difference
   `symmDiff I {a | a ∈ p}` is a common independent set of cardinality `I.encard + 1`.
3. **Dual Certificate Lemma (`exists_dual_certificate_of_not_hasAugmentingPath`)**: if no
   augmenting path exists from `augmentableSet M₁ I` to `augmentableSet M₂ I`, then letting `R` be
   the set of vertices reachable from `augmentableSet M₁ I`, the complement `A = M₁.E \ R`
   satisfies `I.encard = M₁.eRk A + M₂.eRk (M₁.E \ A)`.

## References

- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011), Chapter 11 (§11.3).
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003),
  Chapters 39 & 41 (Theorem 39.13, Theorem 41.1).
-/

@[expose] public section

set_option autoImplicit false

open Set Matroid

namespace TruthMines.Core.Combinatorics.MatroidIntersection

section Definitions

variable {α : Type*}

/-- Elements outside `I` in `M.E` that can be added to `I` while preserving independence in `M`. -/
def augmentableSet (M : Matroid α) (I : Set α) : Set α :=
  {x ∈ M.E \ I | M.Indep (insert x I)}

/-- Directed arcs of the auxiliary exchange graph `D(M₁, M₂, I)`:
- `u → v` for `u ∈ I`, `v ∈ M₁.E \ I` when `insert v (I \ {u})` is independent in `M₁`;
- `u → v` for `u ∈ M₂.E \ I`, `v ∈ I` when `insert u (I \ {v})` is independent in `M₂`. -/
def exchangeArc (M₁ M₂ : Matroid α) (I : Set α) (u v : α) : Prop :=
  (u ∈ I ∧ v ∈ M₁.E \ I ∧ M₁.Indep (insert v (I \ {u}))) ∨
  (u ∈ M₂.E \ I ∧ v ∈ I ∧ M₂.Indep (insert u (I \ {v})))

/-- A directed path in `D(M₁, M₂, I)` starting in `augmentableSet M₁ I` and ending in
`augmentableSet M₂ I`. -/
def IsAugmentingPath (M₁ M₂ : Matroid α) (I : Set α) (p : List α) : Prop :=
  ∃ hne : p ≠ [],
    p.head hne ∈ augmentableSet M₁ I ∧
    p.getLast hne ∈ augmentableSet M₂ I ∧
    p.IsChain (exchangeArc M₁ M₂ I)

/-- Existence of at least one augmenting path in `D(M₁, M₂, I)`. -/
def HasAugmentingPath (M₁ M₂ : Matroid α) (I : Set α) : Prop :=
  ∃ p : List α, IsAugmentingPath M₁ M₂ I p

/-- A shortest (minimum-length) augmenting path in `D(M₁, M₂, I)`. -/
def IsShortestAugmentingPath (M₁ M₂ : Matroid α) (I : Set α) (p : List α) : Prop :=
  IsAugmentingPath M₁ M₂ I p ∧ ∀ q, IsAugmentingPath M₁ M₂ I q → p.length ≤ q.length

end Definitions

section WeakDuality

variable {α : Type*} {M₁ M₂ : Matroid α} {I A : Set α}

/-- **Weak Duality for Matroid Intersection**: for any common independent set `I` of `M₁` and `M₂`
and any subset `A : Set α`, `I.encard ≤ M₁.eRk A + M₂.eRk (M₁.E \ A)`. -/
theorem commonIndep_encard_le_eRk_add_eRk
    (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I) (A : Set α) :
    I.encard ≤ M₁.eRk A + M₂.eRk (M₁.E \ A) := by
  have hsplit : I = (I ∩ A) ∪ (I ∩ (M₁.E \ A)) := by
    ext x
    constructor
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨hx, hxA⟩
      · exact Or.inr ⟨hx, hI₁.subset_ground hx, hxA⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint (I ∩ A) (I ∩ (M₁.E \ A)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2.2 h₁.2
  have h1 : (I ∩ A).encard ≤ M₁.eRk A := by
    rw [← (hI₁.subset Set.inter_subset_left).eRk_eq_encard]
    exact M₁.eRk_mono Set.inter_subset_right
  have h2 : (I ∩ (M₁.E \ A)).encard ≤ M₂.eRk (M₁.E \ A) := by
    rw [← (hI₂.subset Set.inter_subset_left).eRk_eq_encard]
    exact M₂.eRk_mono Set.inter_subset_right
  calc
    I.encard = ((I ∩ A) ∪ (I ∩ (M₁.E \ A))).encard := by rw [← hsplit]
    _ = (I ∩ A).encard + (I ∩ (M₁.E \ A)).encard := Set.encard_union_eq hdisj
    _ ≤ M₁.eRk A + M₂.eRk (M₁.E \ A) := add_le_add h1 h2

/-- Finite `ℕ`-valued weak duality for matroid intersection. -/
theorem commonIndep_ncard_le_toNat_eRk_add_toNat_eRk
    (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I) (A : Set α)
    (h1 : M₁.eRk A ≠ ⊤) (h2 : M₂.eRk (M₁.E \ A) ≠ ⊤) :
    I.ncard ≤ (M₁.eRk A).toNat + (M₂.eRk (M₁.E \ A)).toNat := by
  have hle := commonIndep_encard_le_eRk_add_eRk hI₁ hI₂ A
  have hfin : I.encard ≠ ⊤ := ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨h1, h2⟩) hle
  rw [← ENat.natCast_le_natCast, Nat.cast_add, ENat.natCast_toNat h1, ENat.natCast_toNat h2,
    Set.ncard_def, ENat.natCast_toNat hfin]
  exact hle

end WeakDuality

section TriangularExchange

variable {α : Type*} {M : Matroid α}

private lemma closure_inter_of_indep {I A B : Set α} (hI : M.Indep I) (hA : A ⊆ I) (hB : B ⊆ I) :
    M.closure (A ∩ B) = M.closure A ∩ M.closure B := by
  have h := hI.closure_sInter_eq_biInter_closure_of_forall_subset (Js := {A, B})
    (Set.insert_nonempty A {B}) (by
      rintro J (rfl | rfl)
      · exact hA
      · exact hB)
  simpa [Set.sInter_pair, Set.biInter_pair] using h

/-- **Single-Matroid Triangular Exchange Lemma** (Krogdahl / Schrijver Thm. 39.13):
if `I` is independent in `M` and `(y i, x i)` (`i : Fin k`) are `k` pairs with `y i ∈ I`,
`x i ∈ M.E \ I`, `x i ∈ M.closure I`, `M.Indep (insert (x i) (I \ {y i}))`, and no forward
exchanges `i < j → ¬ M.Indep (insert (x j) (I \ {y i}))`, then
`I' = (I \ Set.range y) ∪ Set.range x` is independent in `M` and has the same closure as `I`. -/
theorem indep_triangular_exchange :
    ∀ {k : ℕ} {I : Set α} (_hI : M.Indep I) {y x : Fin k → α}
      (_hy_mem : ∀ i, y i ∈ I) (_hy_inj : Function.Injective y)
      (_hx_mem : ∀ i, x i ∈ M.E \ I) (_hx_inj : Function.Injective x)
      (_hx_cl : ∀ i, x i ∈ M.closure I)
      (_h_exch : ∀ i, M.Indep (insert (x i) (I \ {y i})))
      (_h_no_chord : ∀ i j : Fin k, i < j → ¬ M.Indep (insert (x j) (I \ {y i}))),
      M.Indep ((I \ Set.range y) ∪ Set.range x) ∧
      M.closure ((I \ Set.range y) ∪ Set.range x) = M.closure I
  | 0, I, hI, y, x, _, _, _, _, _, _, _ => by
      have hry : Set.range y = ∅ := Set.range_eq_empty y
      have hrx : Set.range x = ∅ := Set.range_eq_empty x
      simp [hry, hrx, hI]
  | k + 1, I, hI, y, x, hy_mem, hy_inj, hx_mem, hx_inj, hx_cl, h_exch, h_no_chord => by
      set I₁ : Set α := insert (x 0) (I \ {y 0})
      have hI₁ : M.Indep I₁ := h_exch 0
      have hI_sdiff0 : M.Indep (I \ {y 0}) := hI.subset Set.sdiff_subset
      have hx0_notMem : x 0 ∉ I \ {y 0} := fun h => (hx_mem 0).2 h.1
      have hx0_notCl0 : x 0 ∉ M.closure (I \ {y 0}) :=
        (hI_sdiff0.insert_indep_iff_of_notMem hx0_notMem).mp hI₁ |>.2
      have hcl_I₁ : M.closure I₁ = M.closure I := by
        have hI_eq : insert (y 0) (I \ {y 0}) = I := by
          ext z; by_cases h : z = y 0 <;> simp [h, hy_mem 0]
        have hcl_sub : x 0 ∈ M.closure (insert (y 0) (I \ {y 0})) \ M.closure (I \ {y 0}) := by
          rw [hI_eq]
          exact ⟨hx_cl 0, hx0_notCl0⟩
        simpa [I₁, hI_eq] using M.closure_insert_congr hcl_sub
      let y' : Fin k → α := fun i => y i.succ
      let x' : Fin k → α := fun i => x i.succ
      have hy'_mem : ∀ i, y' i ∈ I₁ := fun i =>
        Set.mem_insert_of_mem _ ⟨hy_mem i.succ, fun h => Fin.succ_ne_zero i (hy_inj h)⟩
      have hy'_inj : Function.Injective y' := fun _ _ h => Fin.succ_injective _ (hy_inj h)
      have hx'_mem : ∀ i, x' i ∈ M.E \ I₁ := by
        intro i
        refine ⟨(hx_mem i.succ).1, ?_⟩
        rintro (h | h)
        · exact Fin.succ_ne_zero i (hx_inj h)
        · exact (hx_mem i.succ).2 h.1
      have hx'_inj : Function.Injective x' := fun _ _ h => Fin.succ_injective _ (hx_inj h)
      have hx'_cl : ∀ i, x' i ∈ M.closure I₁ := fun i => by
        rw [hcl_I₁]; exact hx_cl i.succ
      have hx'_cl0 : ∀ i : Fin k, x' i ∈ M.closure (I \ {y 0}) := by
        intro i
        have hnot := h_no_chord 0 i.succ (Fin.succ_pos i)
        have hnotMem : x' i ∉ I \ {y 0} := fun h => (hx_mem i.succ).2 h.1
        rw [hI_sdiff0.insert_indep_iff_of_notMem hnotMem, Set.mem_sdiff, not_and, not_not] at hnot
        exact hnot (hx_mem i.succ).1
      have h_I₁_sdiff : ∀ i : Fin k, I₁ \ {y' i} = insert (x 0) (I \ {y 0, y' i}) := by
        intro i
        ext z
        simp only [I₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | ⟨hzI, hzy0⟩, hzyi⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzI, by rintro (rfl | rfl) <;> contradiction⟩
        · rintro (rfl | ⟨hzI, hz⟩)
          · refine ⟨Or.inl rfl, fun h => (hx_mem 0).2 (h ▸ hy_mem i.succ)⟩
          · exact ⟨Or.inr ⟨hzI, fun h => hz (Or.inl h)⟩, fun h => hz (Or.inr h)⟩
      have h_exch' : ∀ i : Fin k, M.Indep (insert (x' i) (I₁ \ {y' i})) := by
        intro i
        have hI₁s : M.Indep (I₁ \ {y' i}) := hI₁.subset Set.sdiff_subset
        have hnotMem : x' i ∉ I₁ \ {y' i} := fun h => (hx'_mem i).2 h.1
        rw [hI₁s.insert_indep_iff_of_notMem hnotMem]
        refine ⟨(hx_mem i.succ).1, fun hcl => ?_⟩
        rw [h_I₁_sdiff i] at hcl
        set J : Set α := I \ {y 0, y' i}
        have hJ_sub_yi : J ⊆ I \ {y' i} := fun z hz => ⟨hz.1, fun h => hz.2 (Or.inr h)⟩
        have hJ_sub_y0 : J ⊆ I \ {y 0} := fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
        have hx'_notCl_yi : x' i ∉ M.closure (I \ {y' i}) := by
          have hIs := hI.subset (Set.sdiff_subset (t := {y' i}))
          have hnm : x' i ∉ I \ {y' i} := fun h => (hx_mem i.succ).2 h.1
          exact ((hIs.insert_indep_iff_of_notMem hnm).mp (h_exch i.succ)).2
        have hx'_notCl_J : x' i ∉ M.closure J := fun h =>
          hx'_notCl_yi (M.closure_subset_closure hJ_sub_yi h)
        have hx0_cl_J : x 0 ∈ M.closure (insert (x' i) J) :=
          (M.closure_exchange ⟨hcl, hx'_notCl_J⟩).1
        have hsub : insert (x' i) J ⊆ M.closure (I \ {y 0}) :=
          Set.insert_subset (hx'_cl0 i) (hJ_sub_y0.trans (M.subset_closure _ hI_sdiff0.subset_ground))
        exact hx0_notCl0 (M.closure_subset_closure_of_subset_closure hsub hx0_cl_J)
      have h_no_chord' : ∀ i j : Fin k, i < j → ¬ M.Indep (insert (x' j) (I₁ \ {y' i})) := by
        intro i j hij hdep
        have hI₁s : M.Indep (I₁ \ {y' i}) := hI₁.subset Set.sdiff_subset
        have hnotMem : x' j ∉ I₁ \ {y' i} := fun h => (hx'_mem j).2 h.1
        have hx'_notCl : x' j ∉ M.closure (I₁ \ {y' i}) :=
          ((hI₁s.insert_indep_iff_of_notMem hnotMem).mp hdep).2
        have hx'_cl_yi : x' j ∈ M.closure (I \ {y' i}) := by
          have hnot := h_no_chord i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
          have hIs := hI.subset (Set.sdiff_subset (t := {y' i}))
          have hnm : x' j ∉ I \ {y' i} := fun h => (hx_mem j.succ).2 h.1
          rw [hIs.insert_indep_iff_of_notMem hnm, Set.mem_sdiff, not_and, not_not] at hnot
          exact hnot (hx_mem j.succ).1
        have hJ_eq : (I \ {y 0}) ∩ (I \ {y' i}) = I \ {y 0, y' i} := by
          ext z; simp [not_or]; tauto
        have hx'_cl_J : x' j ∈ M.closure (I \ {y 0, y' i}) := by
          rw [← hJ_eq, closure_inter_of_indep hI Set.sdiff_subset Set.sdiff_subset]
          exact ⟨hx'_cl0 j, hx'_cl_yi⟩
        rw [h_I₁_sdiff i] at hx'_notCl
        exact hx'_notCl (M.closure_subset_closure (Set.subset_insert _ _) hx'_cl_J)
      have ih := indep_triangular_exchange hI₁ hy'_mem hy'_inj hx'_mem hx'_inj hx'_cl
        h_exch' h_no_chord'
      have hset : (I₁ \ Set.range y') ∪ Set.range x' = (I \ Set.range y) ∪ Set.range x := by
        ext z
        simp only [I₁, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_range]
        constructor
        · rintro (⟨rfl | ⟨hzI, hzy0⟩, hnoty'⟩ | ⟨i, rfl⟩)
          · exact Or.inr ⟨0, rfl⟩
          · refine Or.inl ⟨hzI, ?_⟩
            rintro ⟨j, hj⟩
            exact Fin.cases (fun h => hzy0 h.symm) (fun j' h => hnoty' ⟨j', h⟩) j hj
          · exact Or.inr ⟨i.succ, rfl⟩
        · rintro (⟨hzI, hnoty⟩ | ⟨j, rfl⟩)
          · refine Or.inl ⟨Or.inr ⟨hzI, fun h => hnoty ⟨0, h.symm⟩⟩, ?_⟩
            rintro ⟨i, rfl⟩
            exact hnoty ⟨i.succ, rfl⟩
          · refine Fin.cases ?_ ?_ j
            · refine Or.inl ⟨Or.inl rfl, ?_⟩
              rintro ⟨i, hi⟩
              exact (hx_mem 0).2 (hi ▸ hy_mem i.succ)
            · intro i; exact Or.inr ⟨i, rfl⟩
      rw [hset] at ih
      exact ⟨ih.1, ih.2.trans hcl_I₁⟩

/-- Corollary of `indep_triangular_exchange`: inserting one additional element `x₀` satisfying
`M.Indep (insert x₀ I)` into `(I \ Set.range y) ∪ Set.range x` preserves independence. -/
theorem indep_triangular_exchange_insert
    {k : ℕ} {I : Set α} (hI : M.Indep I) {y x : Fin k → α} {x₀ : α}
    (hy_mem : ∀ i, y i ∈ I) (hy_inj : Function.Injective y)
    (hx_mem : ∀ i, x i ∈ M.E \ I) (hx_inj : Function.Injective x)
    (hx_cl : ∀ i, x i ∈ M.closure I)
    (h_exch : ∀ i, M.Indep (insert (x i) (I \ {y i})))
    (h_no_chord : ∀ i j : Fin k, i < j → ¬ M.Indep (insert (x j) (I \ {y i})))
    (hx₀_notMem : x₀ ∉ I) (hx₀_indep : M.Indep (insert x₀ I)) :
    M.Indep (insert x₀ ((I \ Set.range y) ∪ Set.range x)) := by
  obtain ⟨hI', hcl'⟩ := indep_triangular_exchange hI hy_mem hy_inj hx_mem hx_inj hx_cl
    h_exch h_no_chord
  have hx₀_diff : x₀ ∈ M.E \ M.closure I :=
    (hI.insert_indep_iff_of_notMem hx₀_notMem).mp hx₀_indep
  rw [← hcl'] at hx₀_diff
  exact hI'.insert_indep_iff.mpr (Or.inl hx₀_diff)

end TriangularExchange

section ShortestAugmentingPath

variable {α : Type*} {M₁ M₂ : Matroid α} {I : Set α}

/-- If any augmenting path exists, then a shortest augmenting path exists. -/
theorem exists_shortestAugmentingPath_of_hasAugmentingPath
    (h : HasAugmentingPath M₁ M₂ I) :
    ∃ p : List α, IsShortestAugmentingPath M₁ M₂ I p := by
  classical
  have hex : ∃ n : ℕ, ∃ p : List α, IsAugmentingPath M₁ M₂ I p ∧ p.length = n := by
    obtain ⟨p, hp⟩ := h
    exact ⟨p.length, p, hp, rfl⟩
  obtain ⟨p, hp, hlen⟩ := Nat.find_spec hex
  refine ⟨p, hp, fun q hq => ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨q, hq, rfl⟩

private lemma isChain_take_append_drop {R : α → α → Prop} {p : List α}
    (hchain : p.IsChain R) {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
    (harc : R p[i] p[j]) :
    (p.take (i + 1) ++ p.drop j).IsChain R := by
  rw [List.isChain_iff_getElem] at hchain ⊢
  intro k hk
  have hlen_take : (p.take (i + 1)).length = i + 1 := List.length_take_of_le hi
  have hlen_all : (p.take (i + 1) ++ p.drop j).length = i + 1 + (p.length - j) := by
    simp [hlen_take]
  by_cases hk1 : k + 1 < i + 1
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_take, List.getElem_take]
    exact hchain k (by omega)
  · by_cases hk2 : k = i
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
        List.getElem_take, List.getElem_drop]
      simp only [hlen_take, hk2, Nat.sub_self, Nat.add_zero]
      exact harc
    · have hk_ge : i + 1 ≤ k := by omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        List.getElem_drop, List.getElem_drop]
      simp only [hlen_take]
      convert hchain (j + (k - (i + 1))) (by omega) using 2
      omega

private lemma isChain_drop {R : α → α → Prop} {p : List α}
    (hchain : p.IsChain R) (i : ℕ) : (p.drop i).IsChain R := by
  rw [List.isChain_iff_getElem] at hchain ⊢
  intro k hk
  rw [List.getElem_drop, List.getElem_drop]
  have h1 : i + (k + 1) = i + k + 1 := by omega
  simpa [h1] using hchain (i + k) (by simp at hk; omega)

private lemma isChain_take {R : α → α → Prop} {p : List α}
    (hchain : p.IsChain R) (i : ℕ) : (p.take i).IsChain R := by
  rw [List.isChain_iff_getElem] at hchain ⊢
  intro k hk
  rw [List.getElem_take, List.getElem_take]
  exact hchain k (by simp at hk; omega)

/-- Along a shortest augmenting path, even-indexed vertices lie in `M₁.E \ I` and odd-indexed
vertices lie in `I`. -/
lemma IsShortestAugmentingPath.parity_mem
    {p : List α} (hp : IsShortestAugmentingPath M₁ M₂ I p) :
    ∀ (i : ℕ) (hi : i < p.length),
      (Even i → p[i] ∈ M₁.E \ I) ∧ (Odd i → p[i] ∈ I) := by
  obtain ⟨⟨hne, hhead, _, hchain⟩, _⟩ := hp
  rw [List.isChain_iff_getElem] at hchain
  intro i
  induction i with
  | zero =>
    intro hi
    refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
    have h0 : p[0] = p.head hne := (List.head_eq_getElem hne).symm
    rw [h0]
    exact hhead.1
  | succ n ih =>
    intro hi
    have hn : n < p.length := Nat.lt_of_succ_lt hi
    have harc := hchain n hi
    constructor
    · intro heven
      have hodd : Odd n := by
        rcases heven with ⟨m, hm⟩
        exact ⟨m - 1, by omega⟩
      have hprev : p[n] ∈ I := (ih hn).2 hodd
      rcases harc with ⟨_, hv, _⟩ | ⟨hu, _, _⟩
      · exact hv
      · exact absurd hprev hu.2
    · intro hodd
      have heven : Even n := by
        rcases hodd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      have hprev : p[n] ∈ M₁.E \ I := (ih hn).1 heven
      rcases harc with ⟨hu, _, _⟩ | ⟨_, hv, _⟩
      · exact absurd hu hprev.2
      · exact hv

/-- Every shortest augmenting path has odd length `2 * k + 1`. -/
lemma IsShortestAugmentingPath.odd_length
    (hE : M₁.E = M₂.E) {p : List α} (hp : IsShortestAugmentingPath M₁ M₂ I p) :
    Odd p.length := by
  obtain ⟨hne, _, hlast, _⟩ := hp.1
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hne
  have hlast_eq : p[p.length - 1] = p.getLast hne := (List.getLast_eq_getElem hne).symm
  have hlast_mem : p[p.length - 1] ∈ M₁.E \ I := by
    rw [hlast_eq, hE]; exact hlast.1
  rcases Nat.even_or_odd (p.length - 1) with ⟨m, hm⟩ | hodd
  · exact ⟨m, by omega⟩
  · exact absurd ((hp.parity_mem (p.length - 1) (by omega)).2 hodd) hlast_mem.2

/-- A shortest augmenting path has no forward shortcuts (`i + 1 < j`). -/
lemma IsShortestAugmentingPath.no_chord
    {p : List α} (hp : IsShortestAugmentingPath M₁ M₂ I p)
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (hij : i + 1 < j) :
    ¬ exchangeArc M₁ M₂ I p[i] p[j] := by
  intro harc
  obtain ⟨⟨hne, hhead, hlast, hchain⟩, hmin⟩ := hp
  set q := p.take (i + 1) ++ p.drop j
  have hq_ne : q ≠ [] := by
    simp [q, List.take_eq_nil_iff, hne]
  have hq_head : q.head hq_ne = p.head hne := by
    rw [List.head_eq_getElem, List.head_eq_getElem]
    have hlen : 0 < (p.take (i + 1)).length := by simp [List.length_pos_of_ne_nil hne]
    rw [List.getElem_append_left hlen, List.getElem_take]
  have hq_last : q.getLast hq_ne = p.getLast hne := by
    have hdrop_ne : p.drop j ≠ [] := by
      simp [List.drop_eq_nil_iff]; omega
    rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]
  have hq_aug : IsAugmentingPath M₁ M₂ I q :=
    ⟨hq_ne, hq_head ▸ hhead, hq_last ▸ hlast, isChain_take_append_drop hchain hi hj harc⟩
  have hq_len : q.length < p.length := by
    simp [q, List.length_take_of_le hi]
    omega
  exact absurd (hmin q hq_aug) (Nat.not_le_of_lt hq_len)

/-- No non-initial vertex of a shortest augmenting path belongs to `augmentableSet M₁ I`. -/
lemma IsShortestAugmentingPath.notMem_source_of_pos
    {p : List α} (hp : IsShortestAugmentingPath M₁ M₂ I p)
    {i : ℕ} (hi : i < p.length) (hpos : 0 < i) :
    p[i] ∉ augmentableSet M₁ I := by
  intro hmem
  obtain ⟨⟨hne, _, hlast, hchain⟩, hmin⟩ := hp
  set q := p.drop i
  have hq_ne : q ≠ [] := by simp [q, List.drop_eq_nil_iff]; omega
  have hq_head : q.head hq_ne = p[i] := by
    rw [List.head_eq_getElem]; simp [q]
  have hq_last : q.getLast hq_ne = p.getLast hne := List.getLast_drop hq_ne
  have hq_aug : IsAugmentingPath M₁ M₂ I q :=
    ⟨hq_ne, hq_head ▸ hmem, hq_last ▸ hlast, isChain_drop hchain i⟩
  have hq_len : q.length < p.length := by simp [q]; omega
  exact absurd (hmin q hq_aug) (Nat.not_le_of_lt hq_len)

/-- No non-final vertex of a shortest augmenting path belongs to `augmentableSet M₂ I`. -/
lemma IsShortestAugmentingPath.notMem_target_of_lt
    {p : List α} (hp : IsShortestAugmentingPath M₁ M₂ I p)
    {i : ℕ} (hi : i + 1 < p.length) :
    p[i] ∉ augmentableSet M₂ I := by
  intro hmem
  obtain ⟨⟨hne, hhead, _, hchain⟩, hmin⟩ := hp
  set q := p.take (i + 1)
  have hq_ne : q ≠ [] := by simp [q, List.take_eq_nil_iff, hne]
  have hq_head : q.head hq_ne = p.head hne := by
    rw [List.head_eq_getElem, List.head_eq_getElem]
    simp [q]
  have hq_len_eq : q.length = i + 1 := List.length_take_of_le (by omega)
  have hq_last : q.getLast hq_ne = p[i] := by
    rw [List.getLast_eq_getElem]
    simp [q, hq_len_eq]
  have hq_aug : IsAugmentingPath M₁ M₂ I q :=
    ⟨hq_ne, hq_head ▸ hhead, hq_last ▸ hmem, isChain_take hchain (i + 1)⟩
  have hq_len : q.length < p.length := by omega
  exact absurd (hmin q hq_aug) (Nat.not_le_of_lt hq_len)

/-- A shortest augmenting path visits no vertex twice (`p.Nodup`). -/
lemma IsShortestAugmentingPath.nodup
    {p : List α} (hp : IsShortestAugmentingPath M₁ M₂ I p) :
    p.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  suffices i = j by exact Fin.ext this
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
  have hp_i := hp.parity_mem i hi
  have hp_j := hp.parity_mem j hj
  -- Note i + 1 ≠ j because parity differs (one is in I, the other in M₁.E \ I)
  have hij2 : i + 1 < j := by
    by_contra hle
    have hsucc : j = i + 1 := by omega
    subst hsucc
    rcases Nat.even_or_odd i with hev | hod
    · exact (hp_i.1 hev).2 (heq ▸ hp_j.2 hev.add_one)
    · exact (hp_j.1 hod.add_one).2 (heq ▸ hp_i.2 hod)
  have ⟨⟨hpne, _, hlast, hchain⟩, _⟩ := hp
  have hchain' := (List.isChain_iff_getElem).mp hchain
  by_cases hj1 : j + 1 < p.length
  · have harc : exchangeArc M₁ M₂ I p[i] p[j + 1] := heq ▸ hchain' j hj1
    exact hp.no_chord hi hj1 (by omega) harc
  · have hj_last : j = p.length - 1 := by omega
    have hlast_eq : p[j] = p.getLast hpne := by
      rw [List.getLast_eq_getElem]
      congr 1
    have hi_target : p[i] ∈ augmentableSet M₂ I := by
      rw [heq, hlast_eq]; exact hlast
    exact hp.notMem_target_of_lt (by omega) hi_target

/-- **Shortest Augmenting Path Theorem**: for a shortest augmenting path `p` in `D(M₁, M₂, I)`,
the symmetric difference `I' := symmDiff I {a | a ∈ p}` is a common independent set of `M₁` and
`M₂` with `I'.encard = I.encard + 1`. -/
theorem IsShortestAugmentingPath.augment
    (hE : M₁.E = M₂.E) (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I)
    {p : List α} (hp : IsShortestAugmentingPath M₁ M₂ I p) :
    M₁.Indep (symmDiff I {a | a ∈ p}) ∧
    M₂.Indep (symmDiff I {a | a ∈ p}) ∧
    (symmDiff I {a | a ∈ p}).encard = I.encard + 1 := by
  obtain ⟨k, hlen⟩ := hp.odd_length hE
  obtain ⟨hne, hhead, hlast, hchain⟩ := hp.1
  have hchain' := (List.isChain_iff_getElem).mp hchain
  have hnodup := List.nodup_iff_injective_getElem.mp hp.nodup
  let x : Fin (k + 1) → α := fun i => p[2 * i.1]'(by omega)
  let y : Fin k → α := fun i => p[2 * i.1 + 1]'(by omega)
  have hx_mem : ∀ i : Fin (k + 1), x i ∈ M₁.E \ I := fun i =>
    (hp.parity_mem (2 * i.1) (by omega)).1 ⟨i.1, by omega⟩
  have hy_mem : ∀ i : Fin k, y i ∈ I := fun i =>
    (hp.parity_mem (2 * i.1 + 1) (by omega)).2 ⟨i.1, rfl⟩
  have hx_inj : Function.Injective x := by
    intro i j hij
    have h := hnodup (a₁ := ⟨2 * i.1, by omega⟩) (a₂ := ⟨2 * j.1, by omega⟩) hij
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  have hy_inj : Function.Injective y := by
    intro i j hij
    have h := hnodup (a₁ := ⟨2 * i.1 + 1, by omega⟩) (a₂ := ⟨2 * j.1 + 1, by omega⟩) hij
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  -- Express `symmDiff I {a | a ∈ p}` as `(I \ Set.range y) ∪ Set.range x`
  have hsymm : symmDiff I {a | a ∈ p} = (I \ Set.range y) ∪ Set.range x := by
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
  -- 1. Independence in M₁
  have hM₁ : M₁.Indep ((I \ Set.range y) ∪ Set.range x) := by
    let x₁ : Fin k → α := fun i => x i.succ
    have hx₁_mem : ∀ i, x₁ i ∈ M₁.E \ I := fun i => hx_mem i.succ
    have hx₁_inj : Function.Injective x₁ := fun _ _ h => Fin.succ_injective _ (hx_inj h)
    have hx₁_cl : ∀ i : Fin k, x₁ i ∈ M₁.closure I := by
      intro i
      have hnot := hp.notMem_source_of_pos (i := 2 * i.succ.1) (by omega) (by simp)
      simp only [augmentableSet, Set.mem_ofPred_eq, not_and] at hnot
      have hnotind : ¬ M₁.Indep (insert (x₁ i) I) := hnot (hx₁_mem i)
      rw [hI₁.insert_indep_iff_of_notMem (hx₁_mem i).2, Set.mem_sdiff, not_and, not_not] at hnotind
      exact hnotind (hx₁_mem i).1
    have h_exch₁ : ∀ i : Fin k, M₁.Indep (insert (x₁ i) (I \ {y i})) := by
      intro i
      have harc := hchain' (2 * i.1 + 1) (by omega)
      have h2 : 2 * i.1 + 1 + 1 = 2 * i.succ.1 := by simp; omega
      simp only [h2] at harc
      rcases harc with ⟨_, _, hind⟩ | ⟨hu, _, _⟩
      · exact hind
      · exact absurd (hy_mem i) hu.2
    have h_no_chord₁ : ∀ i j : Fin k, i < j → ¬ M₁.Indep (insert (x₁ j) (I \ {y i})) := by
      intro i j hij hind
      have hij' : i.1 < j.1 := hij
      have hno := hp.no_chord (i := 2 * i.1 + 1) (j := 2 * j.succ.1) (by omega) (by omega)
        (by simp; omega)
      exact hno (Or.inl ⟨hy_mem i, hx₁_mem j, hind⟩)
    have hx0_head : x 0 = p.head hne := (List.head_eq_getElem hne).symm
    have hx0_indep : M₁.Indep (insert (x 0) I) := hx0_head ▸ hhead.2
    have hres := indep_triangular_exchange_insert hI₁ hy_mem hy_inj hx₁_mem hx₁_inj hx₁_cl
      h_exch₁ h_no_chord₁ (hx_mem 0).2 hx0_indep
    have hrange : insert (x 0) ((I \ Set.range y) ∪ Set.range x₁) =
        (I \ Set.range y) ∪ Set.range x := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_range, x₁]
      constructor
      · rintro (rfl | h | ⟨i, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨i.succ, rfl⟩
      · rintro (h | ⟨i, rfl⟩)
        · exact Or.inr (Or.inl h)
        · refine Fin.cases (Or.inl rfl) (fun j => Or.inr (Or.inr ⟨j, rfl⟩)) i
    rwa [hrange] at hres
  -- 2. Independence in M₂ (reverse indices)
  have hM₂ : M₂.Indep ((I \ Set.range y) ∪ Set.range x) := by
    let y₂ : Fin k → α := fun i => y i.rev
    let x₂ : Fin k → α := fun i => x i.rev.castSucc
    have hy₂_mem : ∀ i, y₂ i ∈ I := fun i => hy_mem i.rev
    have hy₂_inj : Function.Injective y₂ := fun _ _ h => Fin.rev_injective (hy_inj h)
    have hx₂_mem : ∀ i, x₂ i ∈ M₂.E \ I := fun i => hE ▸ hx_mem i.rev.castSucc
    have hx₂_inj : Function.Injective x₂ := fun _ _ h =>
      Fin.rev_injective (Fin.castSucc_injective _ (hx_inj h))
    have hx₂_cl : ∀ i : Fin k, x₂ i ∈ M₂.closure I := by
      intro i
      have hnot := hp.notMem_target_of_lt (i := 2 * i.rev.1) (by omega)
      simp only [augmentableSet, Set.mem_ofPred_eq, not_and] at hnot
      have hnotind : ¬ M₂.Indep (insert (x₂ i) I) := hnot (hx₂_mem i)
      rw [hI₂.insert_indep_iff_of_notMem (hx₂_mem i).2, Set.mem_sdiff, not_and, not_not] at hnotind
      exact hnotind (hx₂_mem i).1
    have h_exch₂ : ∀ i : Fin k, M₂.Indep (insert (x₂ i) (I \ {y₂ i})) := by
      intro i
      have harc := hchain' (2 * i.rev.1) (by omega)
      rcases harc with ⟨hu, _, _⟩ | ⟨_, _, hind⟩
      · exact absurd hu (hx₂_mem i).2
      · exact hind
    have h_no_chord₂ : ∀ i j : Fin k, i < j → ¬ M₂.Indep (insert (x₂ j) (I \ {y₂ i})) := by
      intro i j hij hind
      have hij' : i.1 < j.1 := hij
      have hrev : j.rev.1 < i.rev.1 := by simp [Fin.rev]; omega
      have hno := hp.no_chord (i := 2 * j.rev.1) (j := 2 * i.rev.1 + 1) (by omega) (by omega)
        (by omega)
      exact hno (Or.inr ⟨hx₂_mem j, hy₂_mem i, hind⟩)
    have hxk_last : x (Fin.last k) = p.getLast hne := by
      rw [List.getLast_eq_getElem]
      simp only [x, Fin.val_last]
      congr 1; omega
    have hxk_indep : M₂.Indep (insert (x (Fin.last k)) I) := hxk_last ▸ hlast.2
    have hres := indep_triangular_exchange_insert hI₂ hy₂_mem hy₂_inj hx₂_mem hx₂_inj hx₂_cl
      h_exch₂ h_no_chord₂ (hx_mem (Fin.last k)).2 hxk_indep
    have hrange_y : Set.range y₂ = Set.range y := by
      ext z; simp only [Set.mem_range, y₂]
      exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩, fun ⟨i, hi⟩ => ⟨i.rev, by simpa using hi⟩⟩
    have hrange : insert (x (Fin.last k)) ((I \ Set.range y₂) ∪ Set.range x₂) =
        (I \ Set.range y) ∪ Set.range x := by
      rw [hrange_y]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_range, x₂]
      constructor
      · rintro (rfl | h | ⟨i, rfl⟩)
        · exact Or.inr ⟨Fin.last k, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨i.rev.castSucc, rfl⟩
      · rintro (h | ⟨i, rfl⟩)
        · exact Or.inr (Or.inl h)
        · refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr (Or.inr ⟨j.rev, by simp⟩)) i
    rwa [hrange] at hres
  -- 3. Cardinality increases by 1
  have hcard : ((I \ Set.range y) ∪ Set.range x).encard = I.encard + 1 := by
    have hdisj : Disjoint (I \ Set.range y) (Set.range x) :=
      Set.disjoint_left.mpr fun z hz₁ ⟨i, hi⟩ => (hx_mem i).2 (hi ▸ hz₁.1)
    have hsub_y : Set.range y ⊆ I := Set.range_subset_iff.mpr hy_mem
    have hy_card : (Set.range y).encard = k := by
      rw [hy_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hx_card : (Set.range x).encard = (k + 1 : ℕ) := by
      rw [hx_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hI_split : (I \ Set.range y).encard + (Set.range y).encard = I.encard := by
      rw [← Set.encard_union_eq Set.disjoint_sdiff_left, Set.sdiff_union_of_subset hsub_y]
    rw [Set.encard_union_eq hdisj, hx_card, Nat.cast_add, Nat.cast_one, ← add_assoc,
      ← hy_card, hI_split]
  rw [hsymm]
  exact ⟨hM₁, hM₂, hcard⟩

/-- Finite `ncard` version of `IsShortestAugmentingPath.augment`. -/
theorem IsShortestAugmentingPath.ncard_symmDiff
    (hE : M₁.E = M₂.E) (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I) (hIfin : I.Finite)
    {p : List α} (hp : IsShortestAugmentingPath M₁ M₂ I p) :
    (symmDiff I {a | a ∈ p}).ncard = I.ncard + 1 := by
  have hcard := (hp.augment hE hI₁ hI₂).2.2
  rw [Set.ncard_def, Set.ncard_def, hcard, ENat.toNat_add hIfin.encard_lt_top.ne (by simp),
    ENat.toNat_one]

end ShortestAugmentingPath

section DualCertificate

variable {α : Type*} {M₁ M₂ : Matroid α} {I : Set α}

private lemma mem_closure_sdiff_of_forall_mem_closure_sdiff_singleton
    {M : Matroid α} {I S : Set α} (hI : M.Indep I) {x : α}
    (hx : x ∈ M.closure I) (hS : ∀ y ∈ S, x ∈ M.closure (I \ {y})) :
    x ∈ M.closure (I \ S) := by
  set Js : Set (Set α) := insert I ((fun y => I \ {y}) '' S)
  have hJs_ne : Js.Nonempty := Set.insert_nonempty _ _
  have hJs_sub : ∀ J ∈ Js, J ⊆ I := by
    rintro J (rfl | ⟨y, _, rfl⟩)
    · exact Subset.rfl
    · exact Set.sdiff_subset
  have hsInter : ⋂₀ Js = I \ S := by
    ext z
    simp only [Js, Set.mem_sInter, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff]
    constructor
    · intro h
      refine ⟨h I (Or.inl rfl), fun hzS => ?_⟩
      exact (h (I \ {z}) (Or.inr ⟨z, hzS, rfl⟩)).2 rfl
    · rintro ⟨hzI, hzS⟩ J (rfl | ⟨y, hyS, rfl⟩)
      · exact hzI
      · exact ⟨hzI, fun h => hzS (h ▸ hyS)⟩
  rw [← hsInter, hI.closure_sInter_eq_biInter_closure_of_forall_subset hJs_ne hJs_sub]
  simp only [Set.mem_iInter]
  rintro J (rfl | ⟨y, hyS, rfl⟩)
  · exact hx
  · exact hS y hyS

private lemma exists_list_of_reflTransGen {R : α → α → Prop} {u v : α}
    (h : Relation.ReflTransGen R u v) :
    ∃ p : List α, ∃ hne : p ≠ [], p.head hne = u ∧ p.getLast hne = v ∧ p.IsChain R := by
  induction h with
  | refl =>
    exact ⟨[u], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton u⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, hne, hhead, hlast, hchain⟩ := ih
    refine ⟨p ++ [c], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_, ?_⟩
    · rw [List.head_append_of_ne_nil hne, hhead]
    · simp
    · rw [List.isChain_append]
      refine ⟨hchain, List.isChain_singleton c, ?_⟩
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some_inj] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hy
      rw [← hx, ← hy, hlast]
      exact hbc

/-- **Dual Certificate Lemma**: if there is no augmenting path in `D(M₁, M₂, I)`, then there exists
a subset `A ⊆ M₁.E` attaining equality in weak duality:
`I.encard = M₁.eRk A + M₂.eRk (M₁.E \ A)`. -/
theorem exists_dual_certificate_of_not_hasAugmentingPath
    (hE : M₁.E = M₂.E) (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I)
    (hno : ¬ HasAugmentingPath M₁ M₂ I) :
    ∃ A ⊆ M₁.E, I.encard = M₁.eRk A + M₂.eRk (M₁.E \ A) := by
  set R : Set α :=
    {v ∈ M₁.E | ∃ u ∈ augmentableSet M₁ I, Relation.ReflTransGen (exchangeArc M₁ M₂ I) u v}
  have hR_sub : R ⊆ M₁.E := fun _ hv => hv.1
  have hX₁_sub : augmentableSet M₁ I ⊆ R := fun u hu =>
    ⟨hu.1.1, u, hu, Relation.ReflTransGen.refl⟩
  have hR_disj_X₂ : Disjoint R (augmentableSet M₂ I) := by
    refine Set.disjoint_left.mpr fun v hvR hvX₂ => hno ?_
    obtain ⟨_, u, huX₁, hreach⟩ := hvR
    obtain ⟨p, hne, hhead, hlast, hchain⟩ := exists_list_of_reflTransGen hreach
    exact ⟨p, hne, hhead ▸ huX₁, hlast ▸ hvX₂, hchain⟩
  have hR_closed : ∀ {u v}, u ∈ R → exchangeArc M₁ M₂ I u v → v ∈ R := by
    intro u v huR harc
    have hvE : v ∈ M₁.E := by
      rcases harc with ⟨_, hv, _⟩ | ⟨_, hv, _⟩
      · exact hv.1
      · exact hI₁.subset_ground hv
    obtain ⟨_, w, hwX₁, hreach⟩ := huR
    exact ⟨hvE, w, hwX₁, hreach.tail harc⟩
  set A : Set α := M₁.E \ R
  have hA_sub : A ⊆ M₁.E := Set.sdiff_subset
  have hEA : M₁.E \ A = R := Set.sdiff_sdiff_cancel_left hR_sub
  -- Show I ∩ A is an M₁-basis of A
  have hB₁ : M₁.IsBasis (I ∩ A) A := by
    refine (hI₁.subset Set.inter_subset_left).isBasis_of_subset_of_subset_closure
      Set.inter_subset_right fun x hxA => ?_
    by_cases hxI : x ∈ I
    · exact M₁.subset_closure (I ∩ A) (Set.inter_subset_left.trans hI₁.subset_ground) ⟨hxI, hxA⟩
    · have hx_notX₁ : x ∉ augmentableSet M₁ I := fun h => hxA.2 (hX₁_sub h)
      have hx_clI : x ∈ M₁.closure I := by
        simp only [augmentableSet, Set.mem_ofPred_eq, not_and] at hx_notX₁
        have hnotind : ¬ M₁.Indep (insert x I) := hx_notX₁ ⟨hxA.1, hxI⟩
        rw [hI₁.insert_indep_iff_of_notMem hxI, Set.mem_sdiff, not_and, not_not] at hnotind
        exact hnotind hxA.1
      have hS : ∀ y ∈ I ∩ R, x ∈ M₁.closure (I \ {y}) := by
        intro y hy
        have hno_arc : ¬ exchangeArc M₁ M₂ I y x := fun harc => hxA.2 (hR_closed hy.2 harc)
        have hnotind : ¬ M₁.Indep (insert x (I \ {y})) := fun hind =>
          hno_arc (Or.inl ⟨hy.1, ⟨hxA.1, hxI⟩, hind⟩)
        have hIs : M₁.Indep (I \ {y}) := hI₁.subset Set.sdiff_subset
        have hnm : x ∉ I \ {y} := fun h => hxI h.1
        rw [hIs.insert_indep_iff_of_notMem hnm, Set.mem_sdiff, not_and, not_not] at hnotind
        exact hnotind hxA.1
      have hcl := mem_closure_sdiff_of_forall_mem_closure_sdiff_singleton hI₁ hx_clI hS
      have hIA_eq : I \ (I ∩ R) = I ∩ A := by
        ext z
        constructor
        · rintro ⟨hzI, hzn⟩
          exact ⟨hzI, hI₁.subset_ground hzI, fun hzR => hzn ⟨hzI, hzR⟩⟩
        · rintro ⟨hzI, _, hzR⟩
          exact ⟨hzI, fun h => hzR h.2⟩
      rwa [hIA_eq] at hcl
  -- Show I ∩ R is an M₂-basis of R
  have hB₂ : M₂.IsBasis (I ∩ R) R := by
    refine (hI₂.subset Set.inter_subset_left).isBasis_of_subset_of_subset_closure
      Set.inter_subset_right fun x hxR => ?_
    by_cases hxI : x ∈ I
    · exact M₂.subset_closure (I ∩ R) (Set.inter_subset_left.trans hI₂.subset_ground) ⟨hxI, hxR⟩
    · have hx_notX₂ : x ∉ augmentableSet M₂ I := Set.disjoint_left.mp hR_disj_X₂ hxR
      have hx_clI : x ∈ M₂.closure I := by
        simp only [augmentableSet, Set.mem_ofPred_eq, not_and] at hx_notX₂
        have hxE₂ : x ∈ M₂.E := hE ▸ hxR.1
        have hnotind : ¬ M₂.Indep (insert x I) := hx_notX₂ ⟨hxE₂, hxI⟩
        rw [hI₂.insert_indep_iff_of_notMem hxI, Set.mem_sdiff, not_and, not_not] at hnotind
        exact hnotind hxE₂
      have hS : ∀ y ∈ I \ R, x ∈ M₂.closure (I \ {y}) := by
        intro y hy
        have hno_arc : ¬ exchangeArc M₁ M₂ I x y := fun harc => hy.2 (hR_closed hxR harc)
        have hnotind : ¬ M₂.Indep (insert x (I \ {y})) := fun hind =>
          hno_arc (Or.inr ⟨⟨hE ▸ hxR.1, hxI⟩, hy.1, hind⟩)
        have hIs : M₂.Indep (I \ {y}) := hI₂.subset Set.sdiff_subset
        have hnm : x ∉ I \ {y} := fun h => hxI h.1
        rw [hIs.insert_indep_iff_of_notMem hnm, Set.mem_sdiff, not_and, not_not] at hnotind
        exact hnotind (hE ▸ hxR.1)
      have hcl := mem_closure_sdiff_of_forall_mem_closure_sdiff_singleton hI₂ hx_clI hS
      have hIR_eq : I \ (I \ R) = I ∩ R := Set.sdiff_sdiff_right_self I R
      rwa [hIR_eq] at hcl
  refine ⟨A, hA_sub, ?_⟩
  rw [hEA, ← hB₁.encard_eq_eRk, ← hB₂.encard_eq_eRk]
  have hdisj : Disjoint (I ∩ A) (I ∩ R) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.2 h₂.2
  rw [← Set.encard_union_eq hdisj]
  congr 1
  ext z
  constructor
  · intro hzI
    by_cases hzR : z ∈ R
    · exact Or.inr ⟨hzI, hzR⟩
    · exact Or.inl ⟨hzI, hI₁.subset_ground hzI, hzR⟩
  · rintro (⟨hzI, _⟩ | ⟨hzI, _⟩) <;> exact hzI

end DualCertificate

end TruthMines.Core.Combinatorics.MatroidIntersection
