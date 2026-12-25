module

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Minor.Restrict
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import TruthMines.Results.RotasBasisConjecture.PavingCirculantBands

/-!
# Unbounded-Increment Offline Common-Flag Rota Basis Theorem and Non-Paving Vámos–Fano Witnesses

`CommonFlagCirculantBands.lean` proved the offline all-bases-adapted common-flag Rota theorem
`common_flag_rank_increment_le3_rotas_basis` for arbitrary abstract matroids `M : Matroid α` under
bounded flag quotient rank increments `1 ≤ r_s ≤ 3`.

Combining `paving_disjoint_circulant_band_rota` (`PavingCirculantBands.lean`) with
`circulant_rank_le3_rectangular_rota` and multi-step flag minor-quotient gluing
(`isBase_iUnion_of_quotient_bases`), this module lifts the offline common-flag theorem to
**arbitrary unbounded flag quotient rank increments `r_s ≥ 1`** whenever each step `s` either has
`r_s ≤ 3` (allowing overlapping row slices) or has a paving minor quotient
`IsPaving ((M ↾ F_{s+1}) ／ F_s)` with pairwise disjoint step-`s` row slices (automatic when the
full bases `B i` are pairwise disjoint):

1. **Unbounded-Increment Offline Common-Flag Rota Basis Theorems**
   (`common_flag_paving_or_le3_rotas_basis`, `common_flag_paving_or_le3_disjoint_rotas_basis`),
   assembled via the shared gluing lemma `common_flag_rotas_basis_of_step_circulant_bands`.
2. **Sparse Paving Matroid Constructor & Hypothesis-Satisfiability Witnesses**
   (`sparsePavingOnUniv`, `vamosMatroid`, `extendedVamosMatroid`, `extendedFanoMatroid`,
   `extendedVamosFanoSumMatroid`, `vamosFano_nonPaving_commonFlag_witness`): constructs the
   rank-4 Vámos sparse paving matroid `V_8` (machine-checking `IsPaving vamosMatroid` together with
   an explicit `4`-element base and `4`-element circuit) and a concrete rank-7 direct-sum witness
   `extendedVamosFanoSumMatroid` satisfying `¬IsPaving extendedVamosFanoSumMatroid` with step
   increments `(4, 3)`, certifying joint non-vacuity of the hypotheses of
   `common_flag_paving_or_le3_disjoint_rotas_basis` beyond both `IsPaving` and increment-`≤ 3` flags.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RotasBasisConjecture

open Matroid

/-! ## Section 1: Unbounded-Increment Offline Common-Flag Rota Basis Theorem -/

/-- **Unbounded-Increment Offline Common-Flag Rota's Basis Theorem**:
Let `M : Matroid α` be equipped with a `k`-step flag `∅ = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_k`, a contiguous
block decomposition `D : ContiguousBlockDecomp k r n` of `Fin (n + 1)` into positive rank
increments `1 ≤ r s`, and `n + 1` flag-adapted bases `B : Fin (n + 1) → Fin (n + 1) → α` of `M`.
Suppose that at each flag step `s : Fin k`, either:
- `r s ≤ 3` (unrestricted abstract matroid quotient, overlapping slices permitted), or
- `IsPaving ((M ↾ F s.succ) ／ F s.castSucc)` and the step-`s` row slices
  `u ↦ B i (D.equiv ⟨s, u⟩)` are pairwise disjoint across `i : Fin (n + 1)`.

Then `B` admits a full `(n + 1) × (n + 1)` Rota transversal basis decomposition in `M`, partitioned
into `k` offset-shifted circulant diagonal bands. -/
theorem common_flag_paving_or_le3_rotas_basis {α : Type*} (M : Matroid α)
    {k n : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r n)
    (hr_pos : ∀ s : Fin k, 1 ≤ r s)
    {F : Fin (k + 1) → Set α} (hF0 : F 0 = ∅)
    (hF_mono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ)
    (B : Fin (n + 1) → Fin (n + 1) → α)
    (hB0 : M.IsBase (Set.range (B 0)))
    (hB0_sub : Set.range (B 0) ⊆ F (Fin.last k))
    (hAdapt : ∀ (i : Fin (n + 1)) (s : Fin k),
      Function.Injective (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩))))
    (hStep : ∀ s : Fin k,
      r s ≤ 3 ∨
        (IsPaving ((M ↾ F s.succ) ／ F s.castSucc) ∧
          Pairwise fun i₁ i₂ : Fin (n + 1) =>
            Disjoint (Set.range (fun u : Fin (r s) => B i₁ (D.equiv ⟨s, u⟩)))
              (Set.range (fun u : Fin (r s) => B i₂ (D.equiv ⟨s, u⟩))))) :
    ∃ σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)),
      ∀ j : Fin (n + 1),
        Function.Injective (fun i : Fin (n + 1) => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin (n + 1) => B i (σ i j))) :=
  common_flag_rotas_basis_of_step_circulant_bands M D hF0 hF_mono B hB0 hB0_sub fun s => by
    rcases hStep s with hle3 | ⟨hPav, hDisj_s⟩
    · exact circulant_rank_le3_rectangular_rota ((M ↾ F s.succ) ／ F s.castSucc)
        (hr_pos s) hle3 n (fun i u => B i (D.equiv ⟨s, u⟩)) (fun i => hAdapt i s)
    · exact paving_disjoint_circulant_band_rota hPav (hr_pos s) n
        (fun i u => B i (D.equiv ⟨s, u⟩)) (fun i => hAdapt i s) hDisj_s

/-- **Disjoint-Bases Common-Flag Rota's Basis Theorem for Paving and Rank-`≤ 3` Quotients**:
For `n + 1` pairwise disjoint bases `B` of `M` adapted to a common `k`-step flag whose minor
quotients `(M ↾ F_{s+1}) ／ F_s` each satisfy either `r_s ≤ 3` or `IsPaving`, `B` admits a full
`(n + 1) × (n + 1)` Rota transversal basis decomposition in `M`. -/
theorem common_flag_paving_or_le3_disjoint_rotas_basis {α : Type*} (M : Matroid α)
    {k n : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r n)
    (hr_pos : ∀ s : Fin k, 1 ≤ r s)
    {F : Fin (k + 1) → Set α} (hF0 : F 0 = ∅)
    (hF_mono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ)
    (B : Fin (n + 1) → Fin (n + 1) → α)
    (hB0 : M.IsBase (Set.range (B 0)))
    (hB0_sub : Set.range (B 0) ⊆ F (Fin.last k))
    (hDisj : Pairwise fun i₁ i₂ : Fin (n + 1) => Disjoint (Set.range (B i₁)) (Set.range (B i₂)))
    (hAdapt : ∀ (i : Fin (n + 1)) (s : Fin k),
      Function.Injective (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩))))
    (hQuot : ∀ s : Fin k, r s ≤ 3 ∨ IsPaving ((M ↾ F s.succ) ／ F s.castSucc)) :
    ∃ σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)),
      ∀ j : Fin (n + 1),
        Function.Injective (fun i : Fin (n + 1) => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin (n + 1) => B i (σ i j))) := by
  refine common_flag_paving_or_le3_rotas_basis M D hr_pos hF0 hF_mono B hB0 hB0_sub hAdapt
    (fun s => ?_)
  rcases hQuot s with hle3 | hPav
  · exact Or.inl hle3
  · refine Or.inr ⟨hPav, fun i₁ i₂ hne => (hDisj hne).mono ?_ ?_⟩
    · rintro _ ⟨u, rfl⟩; exact ⟨D.equiv ⟨s, u⟩, rfl⟩
    · rintro _ ⟨u, rfl⟩; exact ⟨D.equiv ⟨s, u⟩, rfl⟩

/-! ## Section 2: General Sparse Paving Matroids and Non-Paving Vámos–Fano Witnesses -/

/-- A `Finset α` matches a circuit-hyperplane list in `ℋ : List (List α)` if every element of some
`L ∈ ℋ` lies in `F`. When `L.Nodup`, `L.length = r`, and `F.card = r`, this is equivalent to
`L.toFinset = F` without requiring `Quotient`-based `Finset` equality reduction. -/
def MatchesHypList {α : Type*} (ℋ : List (List α)) (F : Finset α) : Prop :=
  ∃ L ∈ ℋ, ∀ x ∈ L, x ∈ F

/-- Predicate defining the `r`-element bases of a sparse paving matroid on a finite type `α` with
circuit-hyperplane lists `ℋ : List (List α)`. -/
def IsSparsePavingBase {α : Type*} (r : ℕ) (ℋ : List (List α)) (B : Set α) : Prop :=
  ∃ F : Finset α, (F : Set α) = B ∧ F.card = r ∧ ¬MatchesHypList ℋ F

lemma isSparsePavingBase_coe_iff {α : Type*} {r : ℕ} {ℋ : List (List α)} (G : Finset α) :
    IsSparsePavingBase r ℋ (G : Set α) ↔ G.card = r ∧ ¬MatchesHypList ℋ G := by
  dsimp [IsSparsePavingBase]
  constructor
  · rintro ⟨F, hFG, hcard, hnot⟩
    have heq : F = G := Finset.coe_inj.mp hFG
    subst heq
    exact ⟨hcard, hnot⟩
  · rintro ⟨hcard, hnot⟩
    exact ⟨G, rfl, hcard, hnot⟩

private lemma not_both_matchesHypList {α : Type*} [DecidableEq α] {r : ℕ}
    {ℋ : List (List α)} (hNodup : ∀ L ∈ ℋ, L.Nodup) (hLen : ∀ L ∈ ℋ, L.length = r)
    (hSep : ∀ L₁ ∈ ℋ, ∀ L₂ ∈ ℋ, L₁ ≠ L₂ →
      (L₁.filter (fun x => decide (x ∈ L₂))).length + 2 ≤ r)
    {H₁ H₂ : Finset α} (hH₁ : H₁.card = r) (hH₂ : H₂.card = r) (hNe : H₁ ≠ H₂)
    (hInter : r - 1 ≤ (H₁ ∩ H₂).card) (hr_pos : 1 ≤ r) :
    ¬(MatchesHypList ℋ H₁ ∧ MatchesHypList ℋ H₂) := by
  rintro ⟨⟨L₁, hL₁_mem, hL₁_sub⟩, ⟨L₂, hL₂_mem, hL₂_sub⟩⟩
  have hL₁_eq : L₁.toFinset = H₁ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; exact hL₁_sub x (List.mem_toFinset.mp hx)
    · rw [hH₁, List.toFinset_card_of_nodup (hNodup L₁ hL₁_mem), hLen L₁ hL₁_mem]
  have hL₂_eq : L₂.toFinset = H₂ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; exact hL₂_sub x (List.mem_toFinset.mp hx)
    · rw [hH₂, List.toFinset_card_of_nodup (hNodup L₂ hL₂_mem), hLen L₂ hL₂_mem]
  have hL_ne : L₁ ≠ L₂ := fun h => hNe (hL₁_eq.symm.trans ((congrArg List.toFinset h).trans hL₂_eq))
  have hSub_filt : H₁ ∩ H₂ ⊆ (L₁.filter (fun x => decide (x ∈ L₂))).toFinset := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨List.mem_toFinset.mp (hL₁_eq.symm ▸ hx1),
      decide_eq_true (List.mem_toFinset.mp (hL₂_eq.symm ▸ hx2))⟩
  have hCard_le : (H₁ ∩ H₂).card ≤ (L₁.filter (fun x => decide (x ∈ L₂))).length :=
    (Finset.card_le_card hSub_filt).trans (List.toFinset_card_le _)
  have hsep := hSep L₁ hL₁_mem L₂ hL₂_mem hL_ne
  omega

/-- **General Sparse Paving Matroid Constructor**:
Given a finite type `α`, rank `r : ℕ`, a list `ℋ : List (List α)` of nodup `r`-element lists whose
pairwise intersections satisfy `(L₁.filter (x ∈ L₂)).length + 2 ≤ r` for `L₁ ≠ L₂`, and at least
one nodup `r`-element list `b₀ : List α` not matching `ℋ`, the `r`-subsets outside `ℋ` define a
matroid on `Set.univ : Set α`. -/
def sparsePavingOnUniv {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (ℋ : List (List α))
    (hNodup : ∀ L ∈ ℋ, L.Nodup) (hLen : ∀ L ∈ ℋ, L.length = r)
    (hSep : ∀ L₁ ∈ ℋ, ∀ L₂ ∈ ℋ, L₁ ≠ L₂ →
      (L₁.filter (fun x => decide (x ∈ L₂))).length + 2 ≤ r)
    (b₀ : List α) (hb₀_nodup : b₀.Nodup) (hb₀_len : b₀.length = r)
    (hb₀_not : ¬∃ L ∈ ℋ, ∀ x ∈ L, x ∈ b₀) : Matroid α :=
  Matroid.ofIsBaseOfFinite (E := (Set.univ : Set α)) Set.finite_univ
    (IsSparsePavingBase r ℋ)
    ⟨(b₀.toFinset : Set α), ⟨b₀.toFinset, rfl,
      by rw [List.toFinset_card_of_nodup hb₀_nodup, hb₀_len],
      by simpa [MatchesHypList] using hb₀_not⟩⟩
    (by
      rintro B₁ B₂ ⟨F₁, rfl, hF₁_card, hF₁_not⟩ ⟨F₂, rfl, hF₂_card, hF₂_not⟩ x ⟨hx1, hx2⟩
      have hxF₁ : x ∈ F₁ := Finset.mem_coe.mp hx1
      have hxF₂ : x ∉ F₂ := fun h => hx2 (Finset.mem_coe.mpr h)
      have hpos_sdiff : 0 < (F₂ \ F₁).card := by
        rw [Finset.card_pos]
        by_contra hemp
        have hsub : F₂ ⊆ F₁ := Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.not_nonempty_iff_eq_empty.mp hemp)
        have heq : F₂ = F₁ := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hxF₂ (heq ▸ hxF₁)
      by_cases hcard1 : (F₂ \ F₁).card = 1
      · obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard1
        have hy_mem : y ∈ F₂ \ F₁ := by rw [hy_eq]; exact Finset.mem_singleton_self y
        obtain ⟨hyF₂, hyF₁⟩ := Finset.mem_sdiff.mp hy_mem
        refine ⟨y, ⟨Finset.mem_coe.mpr hyF₂, fun h => hyF₁ (Finset.mem_coe.mp h)⟩, ?_⟩
        have hinter_sub : F₂ ∩ F₁ ⊆ F₁.erase x := by
          intro z hz
          obtain ⟨hz2, hz1⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_erase.mpr ⟨fun hzx => hxF₂ (hzx ▸ hz2), hz1⟩
        have hinter_card : (F₂ ∩ F₁).card = r - 1 := by
          have hadd := Finset.card_sdiff_add_card_inter F₂ F₁
          omega
        have herase_card : (F₁.erase x).card = r - 1 := by
          rw [Finset.card_erase_of_mem hxF₁, hF₁_card]
        have hinter_eq : F₂ ∩ F₁ = F₁.erase x :=
          Finset.eq_of_subset_of_card_le hinter_sub (by omega)
        have hins_eq : insert y (F₁.erase x) = F₂ := by
          rw [← hinter_eq, ← Finset.singleton_union, ← hy_eq, Finset.sdiff_union_inter]
        have hcoe : insert y ((F₁ : Set α) \ {x}) = ((insert y (F₁.erase x) : Finset α) : Set α) := by
          rw [Finset.coe_insert, Finset.coe_erase]
        rw [hcoe, hins_eq]
        exact (isSparsePavingBase_coe_iff F₂).mpr ⟨hF₂_card, hF₂_not⟩
      · have hgt1 : 1 < (F₂ \ F₁).card := by omega
        obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := Finset.one_lt_card.mp hgt1
        obtain ⟨hy₁F₂, hy₁F₁⟩ := Finset.mem_sdiff.mp hy₁
        obtain ⟨hy₂F₂, hy₂F₁⟩ := Finset.mem_sdiff.mp hy₂
        let I : Finset α := F₁.erase x
        have hr_pos : 1 ≤ r := by
          have := Finset.card_pos.mpr ⟨x, hxF₁⟩
          omega
        have hI_card : I.card = r - 1 := by rw [Finset.card_erase_of_mem hxF₁, hF₁_card]
        have hy₁_notI : y₁ ∉ I := fun h => hy₁F₁ (Finset.mem_of_mem_erase h)
        have hy₂_notI : y₂ ∉ I := fun h => hy₂F₁ (Finset.mem_of_mem_erase h)
        let H₁ : Finset α := insert y₁ I
        let H₂ : Finset α := insert y₂ I
        have hH₁_card : H₁.card = r := by rw [Finset.card_insert_of_notMem hy₁_notI, hI_card]; omega
        have hH₂_card : H₂.card = r := by rw [Finset.card_insert_of_notMem hy₂_notI, hI_card]; omega
        have hH_ne : H₁ ≠ H₂ := by
          intro heq
          have hy₁H₂ : y₁ ∈ H₂ := heq ▸ Finset.mem_insert_self y₁ I
          rcases Finset.mem_insert.mp hy₁H₂ with h12 | hI
          · exact hy_ne h12
          · exact hy₁_notI hI
        have hI_sub_inter : I ⊆ H₁ ∩ H₂ :=
          Finset.subset_inter (Finset.subset_insert y₁ I) (Finset.subset_insert y₂ I)
        have hinter_ge : r - 1 ≤ (H₁ ∩ H₂).card := by
          rw [← hI_card]; exact Finset.card_le_card hI_sub_inter
        have hnot_both :=
          not_both_matchesHypList hNodup hLen hSep hH₁_card hH₂_card hH_ne hinter_ge hr_pos
        by_cases hm1 : MatchesHypList ℋ H₁
        · have hm2 : ¬MatchesHypList ℋ H₂ := fun hm2 => hnot_both ⟨hm1, hm2⟩
          refine ⟨y₂, ⟨Finset.mem_coe.mpr hy₂F₂, fun h => hy₂F₁ (Finset.mem_coe.mp h)⟩, ?_⟩
          have hcoe : insert y₂ ((F₁ : Set α) \ {x}) = (H₂ : Set α) := by
            dsimp [H₂, I]; rw [Finset.coe_insert, Finset.coe_erase]
          rw [hcoe]
          exact (isSparsePavingBase_coe_iff H₂).mpr ⟨hH₂_card, hm2⟩
        · refine ⟨y₁, ⟨Finset.mem_coe.mpr hy₁F₂, fun h => hy₁F₁ (Finset.mem_coe.mp h)⟩, ?_⟩
          have hcoe : insert y₁ ((F₁ : Set α) \ {x}) = (H₁ : Set α) := by
            dsimp [H₁, I]; rw [Finset.coe_insert, Finset.coe_erase]
          rw [hcoe]
          exact (isSparsePavingBase_coe_iff H₁).mpr ⟨hH₁_card, hm1⟩)
    (fun _ _ => Set.subset_univ _)

@[simp] lemma sparsePavingOnUniv_E {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (ℋ : List (List α))
    (hNodup : ∀ L ∈ ℋ, L.Nodup) (hLen : ∀ L ∈ ℋ, L.length = r)
    (hSep : ∀ L₁ ∈ ℋ, ∀ L₂ ∈ ℋ, L₁ ≠ L₂ →
      (L₁.filter (fun x => decide (x ∈ L₂))).length + 2 ≤ r)
    (b₀ : List α) (hb₀_nodup : b₀.Nodup) (hb₀_len : b₀.length = r)
    (hb₀_not : ¬∃ L ∈ ℋ, ∀ x ∈ L, x ∈ b₀) :
    (sparsePavingOnUniv r ℋ hNodup hLen hSep b₀ hb₀_nodup hb₀_len hb₀_not).E = Set.univ := rfl

lemma sparsePavingOnUniv_isBase_toFinset {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (ℋ : List (List α))
    (hNodup : ∀ L ∈ ℋ, L.Nodup) (hLen : ∀ L ∈ ℋ, L.length = r)
    (hSep : ∀ L₁ ∈ ℋ, ∀ L₂ ∈ ℋ, L₁ ≠ L₂ →
      (L₁.filter (fun x => decide (x ∈ L₂))).length + 2 ≤ r)
    (b₀ : List α) (hb₀_nodup : b₀.Nodup) (hb₀_len : b₀.length = r)
    (hb₀_not : ¬∃ L ∈ ℋ, ∀ x ∈ L, x ∈ b₀)
    (g : List α) (hg_nodup : g.Nodup) (hg_len : g.length = r)
    (hg_not : ¬∃ L ∈ ℋ, ∀ x ∈ L, x ∈ g) :
    (sparsePavingOnUniv r ℋ hNodup hLen hSep b₀ hb₀_nodup hb₀_len hb₀_not).IsBase
      (g.toFinset : Set α) := by
  change IsSparsePavingBase r ℋ (g.toFinset : Set α)
  rw [isSparsePavingBase_coe_iff]
  exact ⟨by rw [List.toFinset_card_of_nodup hg_nodup, hg_len],
    by simpa [MatchesHypList] using hg_not⟩

/-- When `r < Fintype.card α`, `sparsePavingOnUniv` is a paving matroid. -/
theorem isPaving_sparsePavingOnUniv {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (ℋ : List (List α))
    (hNodup : ∀ L ∈ ℋ, L.Nodup) (hLen : ∀ L ∈ ℋ, L.length = r)
    (hSep : ∀ L₁ ∈ ℋ, ∀ L₂ ∈ ℋ, L₁ ≠ L₂ →
      (L₁.filter (fun x => decide (x ∈ L₂))).length + 2 ≤ r)
    (b₀ : List α) (hb₀_nodup : b₀.Nodup) (hb₀_len : b₀.length = r)
    (hb₀_not : ¬∃ L ∈ ℋ, ∀ x ∈ L, x ∈ b₀)
    (hr_lt : r < Fintype.card α) :
    IsPaving (sparsePavingOnUniv r ℋ hNodup hLen hSep b₀ hb₀_nodup hb₀_len hb₀_not) := by
  let M := sparsePavingOnUniv r ℋ hNodup hLen hSep b₀ hb₀_nodup hb₀_len hb₀_not
  have hB₀_base : M.IsBase (b₀.toFinset : Set α) :=
    sparsePavingOnUniv_isBase_toFinset r ℋ hNodup hLen hSep b₀ hb₀_nodup hb₀_len hb₀_not
      b₀ hb₀_nodup hb₀_len hb₀_not
  have hB₀_ncard : (b₀.toFinset : Set α).ncard = r := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hb₀_nodup, hb₀_len]
  rw [isPaving_iff_indep_of_isBase hB₀_base b₀.toFinset.finite_toSet hB₀_ncard]
  intro I _ hIfin hIlt
  have hr_pos : 1 ≤ r := by omega
  let F : Finset α := hIfin.toFinset
  have hF_coe : (F : Set α) = I := hIfin.coe_toFinset
  have hF_card : F.card < r := by
    have hc : (F : Set α).ncard = I.ncard := congrArg Set.ncard hF_coe
    rw [Set.ncard_coe_finset] at hc
    omega
  obtain ⟨J, hFJ, hJ_card⟩ :=
    Finset.exists_superset_card_eq (s := F) (n := r - 1) (by omega) (by omega)
  have hsdiff_gt1 : 1 < (Finset.univ \ J).card := by
    have hadd := Finset.card_sdiff_add_card_inter (Finset.univ : Finset α) J
    rw [Finset.univ_inter J, hJ_card, Finset.card_univ] at hadd
    omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := Finset.one_lt_card.mp hsdiff_gt1
  have hy₁J : y₁ ∉ J := (Finset.mem_sdiff.mp hy₁).2
  have hy₂J : y₂ ∉ J := (Finset.mem_sdiff.mp hy₂).2
  let H₁ : Finset α := insert y₁ J
  let H₂ : Finset α := insert y₂ J
  have hH₁_card : H₁.card = r := by rw [Finset.card_insert_of_notMem hy₁J, hJ_card]; omega
  have hH₂_card : H₂.card = r := by rw [Finset.card_insert_of_notMem hy₂J, hJ_card]; omega
  have hH_ne : H₁ ≠ H₂ := by
    intro heq
    have hy₁H₂ : y₁ ∈ H₂ := heq ▸ Finset.mem_insert_self y₁ J
    rcases Finset.mem_insert.mp hy₁H₂ with h12 | hJ
    · exact hy_ne h12
    · exact hy₁J hJ
  have hJ_sub : J ⊆ H₁ ∩ H₂ :=
    Finset.subset_inter (Finset.subset_insert y₁ J) (Finset.subset_insert y₂ J)
  have hinter_ge : r - 1 ≤ (H₁ ∩ H₂).card := by rw [← hJ_card]; exact Finset.card_le_card hJ_sub
  have hnot_both :=
    not_both_matchesHypList hNodup hLen hSep hH₁_card hH₂_card hH_ne hinter_ge hr_pos
  by_cases hm1 : MatchesHypList ℋ H₁
  · have hm2 : ¬MatchesHypList ℋ H₂ := fun hm2 => hnot_both ⟨hm1, hm2⟩
    have hBase₂ : M.IsBase (H₂ : Set α) := by
      change IsSparsePavingBase r ℋ (H₂ : Set α)
      exact (isSparsePavingBase_coe_iff H₂).mpr ⟨hH₂_card, hm2⟩
    refine hBase₂.indep.subset ?_
    rw [← hF_coe, Finset.coe_subset]
    exact hFJ.trans (Finset.subset_insert y₂ J)
  · have hBase₁ : M.IsBase (H₁ : Set α) := by
      change IsSparsePavingBase r ℋ (H₁ : Set α)
      exact (isSparsePavingBase_coe_iff H₁).mpr ⟨hH₁_card, hm1⟩
    refine hBase₁.indep.subset ?_
    rw [← hF_coe, Finset.coe_subset]
    exact hFJ.trans (Finset.subset_insert y₁ J)

theorem isCircuit_of_mem_sparsePavingOnUniv {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (ℋ : List (List α))
    (hNodup : ∀ L ∈ ℋ, L.Nodup) (hLen : ∀ L ∈ ℋ, L.length = r)
    (hSep : ∀ L₁ ∈ ℋ, ∀ L₂ ∈ ℋ, L₁ ≠ L₂ →
      (L₁.filter (fun x => decide (x ∈ L₂))).length + 2 ≤ r)
    (b₀ : List α) (hb₀_nodup : b₀.Nodup) (hb₀_len : b₀.length = r)
    (hb₀_not : ¬∃ L ∈ ℋ, ∀ x ∈ L, x ∈ b₀)
    (hr_lt : r < Fintype.card α) {L : List α} (hL : L ∈ ℋ) :
    (sparsePavingOnUniv r ℋ hNodup hLen hSep b₀ hb₀_nodup hb₀_len hb₀_not).IsCircuit
      (L.toFinset : Set α) := by
  let M := sparsePavingOnUniv r ℋ hNodup hLen hSep b₀ hb₀_nodup hb₀_len hb₀_not
  have hPav : IsPaving M :=
    isPaving_sparsePavingOnUniv r ℋ hNodup hLen hSep b₀ hb₀_nodup hb₀_len hb₀_not hr_lt
  have hB₀_base : M.IsBase (b₀.toFinset : Set α) :=
    sparsePavingOnUniv_isBase_toFinset r ℋ hNodup hLen hSep b₀ hb₀_nodup hb₀_len hb₀_not
      b₀ hb₀_nodup hb₀_len hb₀_not
  have hB₀_ncard : (b₀.toFinset : Set α).ncard = r := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hb₀_nodup, hb₀_len]
  have hL_card : L.toFinset.card = r := by
    rw [List.toFinset_card_of_nodup (hNodup L hL), hLen L hL]
  have hnot_ind : ¬M.Indep (L.toFinset : Set α) := by
    intro hI
    obtain ⟨B, hB, hLB⟩ := hI.exists_isBase_superset
    rcases hB with ⟨G, rfl, hG_card, hG_not⟩
    have hsub : L.toFinset ⊆ G := Finset.coe_subset.mp hLB
    exact hG_not ⟨L, hL, fun x hx => hsub (List.mem_toFinset.mpr hx)⟩
  rw [Matroid.isCircuit_iff]
  refine ⟨Matroid.dep_iff.mpr ⟨hnot_ind, Set.subset_univ _⟩, fun D hD hDL => ?_⟩
  by_contra hne
  have hD_fin : D.Finite := L.toFinset.finite_toSet.subset hDL
  have hD_lt : D.ncard < r := by
    have hss : D ⊂ (L.toFinset : Set α) := Set.ssubset_iff_subset_ne.mpr ⟨hDL, hne⟩
    have hlt := Set.ncard_lt_ncard hss L.toFinset.finite_toSet
    rwa [Set.ncard_coe_finset, hL_card] at hlt
  have hD_ind : M.Indep D :=
    (isPaving_iff_indep_of_isBase hB₀_base b₀.toFinset.finite_toSet hB₀_ncard).mp hPav
      (Set.subset_univ _) hD_fin hD_lt
  exact (Matroid.dep_iff.mp hD).1 hD_ind

/-- The five `4`-element circuit-hyperplanes of the classical Vámos matroid `V_8` on `Fin 8`. -/
def vamosCircuits8 : List (List (Fin 8)) :=
  [[0, 1, 2, 3], [0, 1, 4, 5], [2, 3, 4, 5], [0, 1, 6, 7], [2, 3, 6, 7]]

/-- **The Vámos Matroid `V_8`** (Vámos 1968; Oxley 1992): the rank-4 sparse paving matroid on
`Fin 8` defined by the five `4`-element circuit-hyperplanes `vamosCircuits8`. (In the matroid
literature, `V_8` is classically non-representable over every field while being strongly
base-orderable as a sparse paving matroid — see J. E. Bonin and T. J. Savitsky, *Linear Algebra
Appl.* **488** (2016), 396–429, p. 398; here we formalize and machine-check only its paving
property and explicit base and circuit witnesses.) -/
def vamosMatroid : Matroid (Fin 8) :=
  sparsePavingOnUniv 4 vamosCircuits8 (by decide) (by decide) (by decide)
    [0, 2, 4, 6] (by decide) (by decide) (by decide)

/-- Machine-checked non-vacuity of `IsPaving` on `vamosMatroid`: `vamosMatroid` satisfies
`IsPaving vamosMatroid` while possessing both the `4`-element base `{0, 2, 4, 6}` and the
`4`-element circuit `{0, 1, 2, 3}` (so it is strictly non-uniform). -/
theorem vamosMatroid_isPaving_and_nonUniform :
    IsPaving vamosMatroid ∧
      vamosMatroid.IsBase (([0, 2, 4, 6] : List (Fin 8)).toFinset : Set (Fin 8)) ∧
      vamosMatroid.IsCircuit (([0, 1, 2, 3] : List (Fin 8)).toFinset : Set (Fin 8)) :=
  ⟨isPaving_sparsePavingOnUniv 4 vamosCircuits8 (by decide) (by decide) (by decide)
      [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide),
   sparsePavingOnUniv_isBase_toFinset 4 vamosCircuits8 (by decide) (by decide) (by decide)
      [0, 2, 4, 6] (by decide) (by decide) (by decide)
      [0, 2, 4, 6] (by decide) (by decide) (by decide),
   isCircuit_of_mem_sparsePavingOnUniv 4 vamosCircuits8 (by decide) (by decide) (by decide)
      [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide)
      (show ([0, 1, 2, 3] : List (Fin 8)) ∈ vamosCircuits8 by decide)⟩

/-- The five Vámos `4`-element circuit-hyperplanes embedded in `{0, …, 7} ⊂ Fin 28`. -/
def vamosCircuits28 : List (List (Fin 28)) :=
  [[0, 1, 2, 3], [0, 1, 4, 5], [2, 3, 4, 5], [0, 1, 6, 7], [2, 3, 6, 7]]

/-- **28-Element Rank-4 Sparse Paving Matroid**: rank-4 sparse paving matroid on `Fin 28` with
circuit-hyperplanes `vamosCircuits28`, accommodating `7` pairwise disjoint `4`-element bases. -/
def extendedVamosMatroid : Matroid (Fin 28) :=
  sparsePavingOnUniv 4 vamosCircuits28 (by decide) (by decide) (by decide)
    [0, 7, 14, 21] (by decide) (by decide) (by decide)

/-- The seven `3`-element Fano plane lines embedded in `{0, …, 6} ⊂ Fin 21`. -/
def fanoCircuits21 : List (List (Fin 21)) :=
  [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]]

/-- **21-Element Rank-3 Sparse Paving Matroid**: rank-3 sparse paving matroid on `Fin 21` with
circuit-hyperplanes `fanoCircuits21`, accommodating `7` pairwise disjoint `3`-element bases. -/
def extendedFanoMatroid : Matroid (Fin 21) :=
  sparsePavingOnUniv 3 fanoCircuits21 (by decide) (by decide) (by decide)
    [0, 7, 14] (by decide) (by decide) (by decide)

/-- **Rank-7 Direct Sum `extendedVamosMatroid ⊕ extendedFanoMatroid`** on `Fin 28 ⊕ Fin 21`. -/
def extendedVamosFanoSumMatroid : Matroid (Fin 28 ⊕ Fin 21) :=
  extendedVamosMatroid.sum extendedFanoMatroid

/-- Two-step rank increment vector `(4, 3)` for `7 = 4 + 3`. -/
def r7_4_3 : Fin 2 → ℕ
  | 0 => 4
  | 1 => 3

/-- Direct contiguous block decomposition `7 = 4 + 3` (`Fin 7 ≃ Fin 4 ⊕ Fin 3`). -/
def blockDecomp7_4_3 : ContiguousBlockDecomp 2 r7_4_3 6 where
  offset := ![0, 4]
  equiv :=
    { toFun := fun p =>
        match p.1, p.2 with
        | ⟨0, _⟩, u => ⟨u.1, by have hu : u.1 < 4 := u.2; omega⟩
        | ⟨1, _⟩, u => ⟨4 + u.1, by have hu : u.1 < 3 := u.2; omega⟩
      invFun := fun c =>
        if hc : c.1 < 4 then ⟨0, ⟨c.1, hc⟩⟩ else ⟨1, ⟨c.1 - 4, by change c.1 - 4 < 3; omega⟩⟩
      left_inv := fun ⟨s, u⟩ => by
        fin_cases s <;> fin_cases u <;> rfl
      right_inv := fun c => by
        fin_cases c <;> rfl }
  val_equiv := fun s u => by
    fin_cases s <;> fin_cases u <;> rfl

/-- Canonical `2`-step flag `∅ ⊂ range(Sum.inl) ⊂ univ` on `Fin 28 ⊕ Fin 21`. -/
def vamosFanoFlag : Fin 3 → Set (Fin 28 ⊕ Fin 21)
  | 0 => ∅
  | 1 => Set.range Sum.inl
  | 2 => Set.univ

/-- Seven concrete pairwise disjoint `7`-element `(4, 3)`-flag-adapted bases of
`extendedVamosFanoSumMatroid`. -/
def vamosFanoDisjointBases (i : Fin 7) (c : Fin 7) : Fin 28 ⊕ Fin 21 :=
  if hc : c.1 < 4 then
    Sum.inl ⟨7 * c.1 + i.1, by omega⟩
  else
    Sum.inr ⟨7 * (c.1 - 4) + i.1, by omega⟩

private def vamosSliceList (i : Fin 7) : List (Fin 28) :=
  [⟨7 * 0 + i.1, by omega⟩, ⟨7 * 1 + i.1, by omega⟩,
   ⟨7 * 2 + i.1, by omega⟩, ⟨7 * 3 + i.1, by omega⟩]

private def fanoSliceList (i : Fin 7) : List (Fin 21) :=
  [⟨7 * 0 + i.1, by omega⟩, ⟨7 * 1 + i.1, by omega⟩, ⟨7 * 2 + i.1, by omega⟩]

private lemma vamosSliceList_nodup : ∀ i : Fin 7, (vamosSliceList i).Nodup := by decide
private lemma vamosSliceList_len : ∀ i : Fin 7, (vamosSliceList i).length = 4 := by decide
private lemma vamosSliceList_not_mem : ∀ i : Fin 7,
    ¬∃ L ∈ vamosCircuits28, ∀ x ∈ L, x ∈ vamosSliceList i := by decide

private lemma fanoSliceList_nodup : ∀ i : Fin 7, (fanoSliceList i).Nodup := by decide
private lemma fanoSliceList_len : ∀ i : Fin 7, (fanoSliceList i).length = 3 := by decide
private lemma fanoSliceList_not_mem : ∀ i : Fin 7,
    ¬∃ L ∈ fanoCircuits21, ∀ x ∈ L, x ∈ fanoSliceList i := by decide

private lemma extendedVamosSlice_isBase (i : Fin 7) :
    extendedVamosMatroid.IsBase ((vamosSliceList i).toFinset : Set (Fin 28)) :=
  sparsePavingOnUniv_isBase_toFinset 4 vamosCircuits28 (by decide) (by decide) (by decide)
    [0, 7, 14, 21] (by decide) (by decide) (by decide)
    (vamosSliceList i) (vamosSliceList_nodup i) (vamosSliceList_len i) (vamosSliceList_not_mem i)

private lemma extendedFanoSlice_isBase (i : Fin 7) :
    extendedFanoMatroid.IsBase ((fanoSliceList i).toFinset : Set (Fin 21)) :=
  sparsePavingOnUniv_isBase_toFinset 3 fanoCircuits21 (by decide) (by decide) (by decide)
    [0, 7, 14] (by decide) (by decide) (by decide)
    (fanoSliceList i) (fanoSliceList_nodup i) (fanoSliceList_len i) (fanoSliceList_not_mem i)

/-- `extendedVamosFanoSumMatroid` is **not paving**: it has rank `7`, whereas the Fano line
`Sum.inr '' {0, 1, 3}` is a dependent set of cardinality `3 < 7`. -/
theorem not_isPaving_extendedVamosFanoSumMatroid :
    ¬IsPaving extendedVamosFanoSumMatroid := by
  intro hPav
  let B_inl : Finset (Fin 28) := (vamosSliceList 0).toFinset
  let B_inr : Finset (Fin 21) := (fanoSliceList 0).toFinset
  let B₀ : Set (Fin 28 ⊕ Fin 21) :=
    Sum.inl '' (B_inl : Set (Fin 28)) ∪ Sum.inr '' (B_inr : Set (Fin 21))
  have hB_inl_card : B_inl.card = 4 := by
    rw [List.toFinset_card_of_nodup (vamosSliceList_nodup 0), vamosSliceList_len 0]
  have hB_inr_card : B_inr.card = 3 := by
    rw [List.toFinset_card_of_nodup (fanoSliceList_nodup 0), fanoSliceList_len 0]
  have hB₀_base : extendedVamosFanoSumMatroid.IsBase B₀ := by
    rw [extendedVamosFanoSumMatroid, Matroid.sum_isBase_iff]
    have hpre1 : Sum.inl ⁻¹' B₀ = (B_inl : Set (Fin 28)) := by ext x; simp [B₀]
    have hpre2 : Sum.inr ⁻¹' B₀ = (B_inr : Set (Fin 21)) := by ext x; simp [B₀]
    rw [hpre1, hpre2]
    exact ⟨extendedVamosSlice_isBase 0, extendedFanoSlice_isBase 0⟩
  have hB₀_fin : B₀.Finite :=
    (B_inl.finite_toSet.image Sum.inl).union (B_inr.finite_toSet.image Sum.inr)
  have hB₀_card : B₀.ncard = 7 := by
    have hdj : Disjoint (Sum.inl '' (B_inl : Set (Fin 28))) (Sum.inr '' (B_inr : Set (Fin 21))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, _, rfl⟩ ⟨y, _, hxy⟩
      cases hxy
    rw [Set.ncard_union_eq hdj (B_inl.finite_toSet.image Sum.inl) (B_inr.finite_toSet.image Sum.inr),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_coe_finset, Set.ncard_coe_finset, hB_inl_card, hB_inr_card]
  let L_fano : List (Fin 21) := [0, 1, 3]
  have hL_circ : extendedFanoMatroid.IsCircuit (L_fano.toFinset : Set (Fin 21)) :=
    isCircuit_of_mem_sparsePavingOnUniv 3 fanoCircuits21 (by decide) (by decide) (by decide)
      [0, 7, 14] (by decide) (by decide) (by decide) (by decide)
      (show L_fano ∈ fanoCircuits21 by decide)
  let D : Set (Fin 28 ⊕ Fin 21) := Sum.inr '' (L_fano.toFinset : Set (Fin 21))
  have hD_fin : D.Finite := L_fano.toFinset.finite_toSet.image Sum.inr
  have hD_card : D.ncard = 3 := by
    rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup (show L_fano.Nodup by decide)]
    rfl
  have hD_sub : D ⊆ extendedVamosFanoSumMatroid.E := by
    rw [extendedVamosFanoSumMatroid, Matroid.sum_ground]
    have hE2 : extendedFanoMatroid.E = Set.univ := rfl
    rw [hE2]
    exact (Set.image_mono (Set.subset_univ _)).trans Set.subset_union_right
  have hD_not_ind : ¬extendedVamosFanoSumMatroid.Indep D := by
    rw [extendedVamosFanoSumMatroid, Matroid.sum_indep_iff]
    rintro ⟨_, h2⟩
    have hpre : Sum.inr ⁻¹' D = (L_fano.toFinset : Set (Fin 21)) := by ext x; simp [D]
    rw [hpre] at h2
    exact (Matroid.dep_iff.mp hL_circ.dep).1 h2
  have hD_ind : extendedVamosFanoSumMatroid.Indep D :=
    (isPaving_iff_indep_of_isBase hB₀_base hB₀_fin hB₀_card).mp hPav hD_sub hD_fin (by omega)
  exact hD_not_ind hD_ind

/-- **Joint Hypothesis-Satisfiability Witness Beyond `IsPaving` and Increment-`≤ 3` Flags**:
The direct-sum matroid `extendedVamosFanoSumMatroid` satisfies
`¬IsPaving extendedVamosFanoSumMatroid` and has first flag increment `r 0 = 4 > 3`, while its `7`
pairwise disjoint `(4, 3)`-flag-adapted bases `vamosFanoDisjointBases` satisfy all hypotheses of
`common_flag_paving_or_le3_disjoint_rotas_basis` and admit a full `7 × 7` Rota transversal basis
decomposition (serving as a concrete non-vacuity check on the combined hypotheses). -/
theorem vamosFano_nonPaving_commonFlag_witness :
    ¬IsPaving extendedVamosFanoSumMatroid ∧
      (∃ σ : Fin 7 → Equiv.Perm (Fin 7),
        ∀ j : Fin 7,
          Function.Injective (fun i : Fin 7 => vamosFanoDisjointBases i (σ i j)) ∧
          extendedVamosFanoSumMatroid.IsBase
            (Set.range (fun i : Fin 7 => vamosFanoDisjointBases i (σ i j)))) := by
  refine ⟨not_isPaving_extendedVamosFanoSumMatroid, ?_⟩
  let M := extendedVamosFanoSumMatroid
  have hE_M : M.E = Set.univ := by
    dsimp [M, extendedVamosFanoSumMatroid]
    rw [Matroid.sum_ground]
    have hE1 : extendedVamosMatroid.E = Set.univ := rfl
    have hE2 : extendedFanoMatroid.E = Set.univ := rfl
    rw [hE1, hE2]
    ext x
    cases x <;> simp
  have hF_mono : ∀ s : Fin 2, vamosFanoFlag s.castSucc ⊆ vamosFanoFlag s.succ := by
    intro s
    fin_cases s
    · exact Set.empty_subset _
    · exact Set.subset_univ _
  have hSlice0_range : ∀ i : Fin 7,
      Set.range (fun u : Fin 4 => vamosFanoDisjointBases i (blockDecomp7_4_3.equiv ⟨0, u⟩)) =
        Sum.inl '' ((vamosSliceList i).toFinset : Set (Fin 28)) := by
    intro i
    ext x
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨u, rfl⟩
      fin_cases u
      · exact ⟨⟨7 * 0 + i.1, by omega⟩, by simp [vamosSliceList], rfl⟩
      · exact ⟨⟨7 * 1 + i.1, by omega⟩, by simp [vamosSliceList], rfl⟩
      · exact ⟨⟨7 * 2 + i.1, by omega⟩, by simp [vamosSliceList], rfl⟩
      · exact ⟨⟨7 * 3 + i.1, by omega⟩, by simp [vamosSliceList], rfl⟩
    · rintro ⟨y, hy, rfl⟩
      simp only [vamosSliceList, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hSlice1_range : ∀ i : Fin 7,
      Set.range (fun u : Fin 3 => vamosFanoDisjointBases i (blockDecomp7_4_3.equiv ⟨1, u⟩)) =
        Sum.inr '' ((fanoSliceList i).toFinset : Set (Fin 21)) := by
    intro i
    ext x
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨u, rfl⟩
      fin_cases u
      · exact ⟨⟨7 * 0 + i.1, by omega⟩, by simp [fanoSliceList], rfl⟩
      · exact ⟨⟨7 * 1 + i.1, by omega⟩, by simp [fanoSliceList], rfl⟩
      · exact ⟨⟨7 * 2 + i.1, by omega⟩, by simp [fanoSliceList], rfl⟩
    · rintro ⟨y, hy, rfl⟩
      simp only [fanoSliceList, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hRest1_indep : ∀ I : Set (Fin 28 ⊕ Fin 21),
      (M ↾ Set.range Sum.inl).Indep I ↔
        I ⊆ Set.range Sum.inl ∧ extendedVamosMatroid.Indep (Sum.inl ⁻¹' I) := by
    intro I
    rw [Matroid.restrict_indep_iff, show M = extendedVamosMatroid.sum extendedFanoMatroid from rfl,
      Matroid.sum_indep_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, hsub⟩
      exact ⟨hsub, h1⟩
    · rintro ⟨hsub, h1⟩
      have hpre_empty : Sum.inr ⁻¹' I = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hy
        rcases hsub hy with ⟨x, hx⟩
        cases hx
      refine ⟨⟨h1, ?_⟩, hsub⟩
      rw [hpre_empty]
      exact Matroid.empty_indep _
  have hQ0_indep : ∀ I : Set (Fin 28 ⊕ Fin 21),
      ((M ↾ vamosFanoFlag 1) ／ vamosFanoFlag 0).Indep I ↔
        I ⊆ Set.range Sum.inl ∧ extendedVamosMatroid.Indep (Sum.inl ⁻¹' I) := by
    intro I
    dsimp [vamosFanoFlag]
    rw [(Matroid.empty_indep (M ↾ Set.range Sum.inl)).contract_indep_iff,
      Set.union_empty, hRest1_indep]
    exact ⟨fun h => h.2, fun h => ⟨Set.disjoint_empty I, h⟩⟩
  have hRest1_base : ∀ S : Set (Fin 28),
      extendedVamosMatroid.IsBase S →
        (M ↾ Set.range Sum.inl).IsBase (Sum.inl '' S) := by
    intro S hBS
    have hpreS : (Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) ⁻¹'
        ((Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) '' S) = S :=
      Set.preimage_image_eq S Sum.inl_injective
    have hind : (M ↾ Set.range Sum.inl).Indep (Sum.inl '' S) :=
      (hRest1_indep _).mpr ⟨Set.image_subset_range _ _, by rw [hpreS]; exact hBS.indep⟩
    refine hind.isBase_of_maximal (fun K hK hSK => ?_)
    obtain ⟨hK_sub, hK_ind⟩ := (hRest1_indep K).mp hK
    have hS_sub : S ⊆ Sum.inl ⁻¹' K := by
      rw [← hpreS]; exact Set.preimage_mono hSK
    have hEq : S = Sum.inl ⁻¹' K := hBS.eq_of_subset_indep hK_ind hS_sub
    ext z
    refine ⟨fun hz => hSK hz, fun hzK => ?_⟩
    rcases hK_sub hzK with ⟨x, rfl⟩
    exact ⟨x, hEq.symm ▸ hzK, rfl⟩
  have hQ0_base : ∀ i : Fin 7,
      ((M ↾ vamosFanoFlag 1) ／ vamosFanoFlag 0).IsBase
        (Sum.inl '' ((vamosSliceList i).toFinset : Set (Fin 28))) := by
    intro i
    dsimp [vamosFanoFlag]
    rw [minor_quotient_isBase_iff (restrict_isBase_of_eq_empty (M ↾ Set.range Sum.inl) rfl),
      Set.union_empty]
    exact ⟨hRest1_base _ (extendedVamosSlice_isBase i), Set.empty_disjoint _⟩
  have hB0_vam_card : ((vamosSliceList 0).toFinset : Set (Fin 28)).ncard = 4 := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (vamosSliceList_nodup 0),
      vamosSliceList_len 0]
  have hQ0_paving : IsPaving ((M ↾ vamosFanoFlag 1) ／ vamosFanoFlag 0) := by
    let B₀_img : Set (Fin 28 ⊕ Fin 21) :=
      (Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) '' ((vamosSliceList 0).toFinset : Set (Fin 28))
    have hB₀_fin : B₀_img.Finite :=
      (vamosSliceList 0).toFinset.finite_toSet.image (Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21)
    have hB₀_card : B₀_img.ncard = 4 := by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective, hB0_vam_card]
    rw [isPaving_iff_indep_of_isBase (hQ0_base 0) hB₀_fin hB₀_card]
    intro I hIE hIfin hIlt
    have hI_sub : I ⊆ Set.range (Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) := by
      simpa [vamosFanoFlag, Matroid.contract_ground, Matroid.restrict_ground_eq] using hIE
    rw [hQ0_indep]
    refine ⟨hI_sub, ?_⟩
    have hPavV : IsPaving extendedVamosMatroid :=
      isPaving_sparsePavingOnUniv 4 vamosCircuits28 (by decide) (by decide) (by decide)
        [0, 7, 14, 21] (by decide) (by decide) (by decide) (by decide)
    have hpre_fin : ((Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) ⁻¹' I).Finite :=
      hIfin.preimage Sum.inl_injective.injOn
    have himg_pre : (Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) ''
        ((Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) ⁻¹' I) = I :=
      Set.image_preimage_eq_of_subset hI_sub
    have hpre_card : ((Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) ⁻¹' I).ncard < 4 := by
      have hc : ((Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) ''
          ((Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) ⁻¹' I)).ncard =
          ((Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) ⁻¹' I).ncard :=
        Set.ncard_image_of_injective _ Sum.inl_injective
      rw [himg_pre] at hc
      omega
    exact (isPaving_iff_indep_of_isBase (extendedVamosSlice_isBase 0)
      (vamosSliceList 0).toFinset.finite_toSet hB0_vam_card).mp hPavV
      (Set.subset_univ _) hpre_fin hpre_card
  have hQ1_base : ∀ i : Fin 7,
      ((M ↾ vamosFanoFlag 2) ／ vamosFanoFlag 1).IsBase
        (Sum.inr '' ((fanoSliceList i).toFinset : Set (Fin 21))) := by
    intro i
    dsimp [vamosFanoFlag]
    have hRest_univ : M ↾ (Set.univ : Set (Fin 28 ⊕ Fin 21)) = M := by
      rw [← hE_M, Matroid.restrict_ground_eq_self]
    rw [hRest_univ]
    let I₀ : Set (Fin 28 ⊕ Fin 21) :=
      (Sum.inl : Fin 28 → Fin 28 ⊕ Fin 21) '' ((vamosSliceList 0).toFinset : Set (Fin 28))
    rw [minor_quotient_isBase_iff (hRest1_base _ (extendedVamosSlice_isBase 0))]
    refine ⟨?_, ?_⟩
    · rw [show M = extendedVamosMatroid.sum extendedFanoMatroid from rfl, Matroid.sum_isBase_iff]
      have hpre1 : Sum.inl ⁻¹'
          (Sum.inr '' ((fanoSliceList i).toFinset : Set (Fin 21)) ∪ I₀) =
          ((vamosSliceList 0).toFinset : Set (Fin 28)) := by ext x; simp [I₀]
      have hpre2 : Sum.inr ⁻¹'
          (Sum.inr '' ((fanoSliceList i).toFinset : Set (Fin 21)) ∪ I₀) =
          ((fanoSliceList i).toFinset : Set (Fin 21)) := by ext y; simp [I₀]
      rw [hpre1, hpre2]
      exact ⟨extendedVamosSlice_isBase 0, extendedFanoSlice_isBase i⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, _, hxy⟩
      cases hxy
  have hB0_base : M.IsBase (Set.range (vamosFanoDisjointBases 0)) := by
    have hEq : Set.range (vamosFanoDisjointBases 0) =
        Sum.inl '' ((vamosSliceList 0).toFinset : Set (Fin 28)) ∪
          Sum.inr '' ((fanoSliceList 0).toFinset : Set (Fin 21)) := by
      rw [← hSlice0_range 0, ← hSlice1_range 0]
      ext z
      simp only [Set.mem_range, Set.mem_union]
      constructor
      · rintro ⟨c, rfl⟩
        let p := blockDecomp7_4_3.equiv.symm c
        have hp : blockDecomp7_4_3.equiv p = c := blockDecomp7_4_3.equiv.apply_symm_apply c
        rcases p with ⟨s, u⟩
        fin_cases s
        · exact Or.inl ⟨u, by simpa using congrArg (vamosFanoDisjointBases 0) hp⟩
        · exact Or.inr ⟨u, by simpa using congrArg (vamosFanoDisjointBases 0) hp⟩
      · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    rw [hEq, show M = extendedVamosFanoSumMatroid from rfl, extendedVamosFanoSumMatroid,
      Matroid.sum_isBase_iff]
    have hpre1 : Sum.inl ⁻¹'
        (Sum.inl '' ((vamosSliceList 0).toFinset : Set (Fin 28)) ∪
          Sum.inr '' ((fanoSliceList 0).toFinset : Set (Fin 21))) =
        ((vamosSliceList 0).toFinset : Set (Fin 28)) := by ext x; simp
    have hpre2 : Sum.inr ⁻¹'
        (Sum.inl '' ((vamosSliceList 0).toFinset : Set (Fin 28)) ∪
          Sum.inr '' ((fanoSliceList 0).toFinset : Set (Fin 21))) =
        ((fanoSliceList 0).toFinset : Set (Fin 21)) := by ext y; simp
    rw [hpre1, hpre2]
    exact ⟨extendedVamosSlice_isBase 0, extendedFanoSlice_isBase 0⟩
  have hDisj : Pairwise fun i₁ i₂ : Fin 7 =>
      Disjoint (Set.range (vamosFanoDisjointBases i₁))
        (Set.range (vamosFanoDisjointBases i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨c₁, rfl⟩ ⟨c₂, heq⟩
    dsimp [vamosFanoDisjointBases] at heq
    by_cases hc1 : c₁.1 < 4 <;> by_cases hc2 : c₂.1 < 4
    · simp only [hc1, hc2, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at heq
      exact hne (Fin.ext (by omega))
    · simp only [hc1, hc2, ↓reduceDIte] at heq; cases heq
    · simp only [hc1, hc2, ↓reduceDIte] at heq; cases heq
    · simp only [hc1, hc2, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq] at heq
      exact hne (Fin.ext (by omega))
  have hAdapt : ∀ (i : Fin 7) (s : Fin 2),
      Function.Injective (fun u => vamosFanoDisjointBases i (blockDecomp7_4_3.equiv ⟨s, u⟩)) ∧
      ((M ↾ vamosFanoFlag s.succ) ／ vamosFanoFlag s.castSucc).IsBase
        (Set.range (fun u => vamosFanoDisjointBases i (blockDecomp7_4_3.equiv ⟨s, u⟩))) := by
    intro i s
    have hRow_inj : Function.Injective (vamosFanoDisjointBases i) := by
      intro c₁ c₂ heq
      dsimp [vamosFanoDisjointBases] at heq
      by_cases hc1 : c₁.1 < 4 <;> by_cases hc2 : c₂.1 < 4
      · simp only [hc1, hc2, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at heq
        exact Fin.ext (by omega)
      · simp only [hc1, hc2, ↓reduceDIte] at heq; cases heq
      · simp only [hc1, hc2, ↓reduceDIte] at heq; cases heq
      · simp only [hc1, hc2, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq] at heq
        exact Fin.ext (by omega)
    refine ⟨fun u₁ u₂ h => ?_, ?_⟩
    · have heq := blockDecomp7_4_3.equiv.injective (hRow_inj h)
      exact eq_of_heq (Sigma.mk.inj heq).2
    · fin_cases s
      · change ((M ↾ vamosFanoFlag 1) ／ vamosFanoFlag 0).IsBase
          (Set.range (fun u : Fin 4 => vamosFanoDisjointBases i (blockDecomp7_4_3.equiv ⟨0, u⟩)))
        rw [hSlice0_range i]
        exact hQ0_base i
      · change ((M ↾ vamosFanoFlag 2) ／ vamosFanoFlag 1).IsBase
          (Set.range (fun u : Fin 3 => vamosFanoDisjointBases i (blockDecomp7_4_3.equiv ⟨1, u⟩)))
        rw [hSlice1_range i]
        exact hQ1_base i
  exact common_flag_paving_or_le3_disjoint_rotas_basis M blockDecomp7_4_3
    (by decide) rfl hF_mono vamosFanoDisjointBases hB0_base (Set.subset_univ _) hDisj hAdapt
    (fun s => by
      fin_cases s
      · exact Or.inr hQ0_paving
      · exact Or.inl (by decide))

end TruthMines.Results.RotasBasisConjecture
