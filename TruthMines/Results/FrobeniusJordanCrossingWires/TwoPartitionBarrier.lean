/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FrobeniusJordanCrossingWires.Statement
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight Balanced Two-Partition `C₄`-Incidence Barrier (`Claim.balancedTwoPartitionRectangleBarrier`)

Proves:
1. Universal upper bound `4 * 𝓜.card ≤ N * (s - 1) ^ 2` for every pairwise edge-disjoint family `𝓜`
   of locally evaluable `(P_A, P_C)`-crossing rectangles under balanced `k`-partitions of part size
   `s` (`N = k * s`).
2. Exact extremal equality `4 * 𝓜.card = N * (s - 1) ^ 2` whenever `s ∣ k`, realized by `k / s`
   disjoint `s × s` complete subgrids.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.FrobeniusJordanCrossingWires

open scoped BigOperators

/-! ## Basic Properties of `mkCliqueEdge` -/

lemma mkCliqueEdge_comm {N : ℕ} (u v : Fin N) (h : u ≠ v) :
    mkCliqueEdge u v h = mkCliqueEdge v u h.symm := by
  unfold mkCliqueEdge
  by_cases huv : u < v
  · have hvu : ¬ v < u := not_lt.mpr (le_of_lt huv)
    simp [huv, hvu]
  · have hvu : v < u := lt_of_le_of_ne (not_lt.mp huv) h.symm
    simp [huv, hvu]

lemma endpoints_of_mkCliqueEdge_eq {N : ℕ} {u v a b : Fin N}
    (h1 : u ≠ v) (h2 : a ≠ b)
    (hEq : mkCliqueEdge u v h1 = mkCliqueEdge a b h2) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  unfold mkCliqueEdge at hEq
  by_cases huv : u < v <;> by_cases hab : a < b
  · simp only [huv, hab, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hEq
    exact Or.inl hEq
  · simp only [huv, hab, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hEq
    exact Or.inr ⟨hEq.1, hEq.2⟩
  · simp only [huv, hab, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hEq
    exact Or.inr ⟨hEq.2, hEq.1⟩
  · simp only [huv, hab, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hEq
    exact Or.inl ⟨hEq.2, hEq.1⟩

/-! ## Part 1: Universal Upper Bound `4 * 𝓜.card ≤ N * (s - 1) ^ 2` -/

private def validPartners {N k : ℕ} (P_A P_C : Fin N → Fin k) (x : Fin N) :
    Finset (Fin N) :=
  Finset.univ.filter fun y =>
    P_A y ≠ P_A x ∧ P_C y ≠ P_C x ∧ ∃ w : Fin N, P_A w = P_A x ∧ P_C w = P_C y

private def validCols {N k : ℕ} (P_A P_C : Fin N → Fin k) (x : Fin N) :
    Finset (Fin k) :=
  Finset.univ.filter fun c' =>
    c' ≠ P_C x ∧ ∃ w : Fin N, P_A w = P_A x ∧ P_C w = c'

private lemma card_validCols_le {N k s : ℕ} {P_A P_C : Fin N → Fin k}
    (hA : IsBalancedPartition s P_A) (x : Fin N) :
    (validCols P_A P_C x).card ≤ s - 1 := by
  let rowRest : Finset (Fin N) :=
    (Finset.univ.filter fun w : Fin N => P_A w = P_A x).erase x
  have hrow_card : rowRest.card = s - 1 := by
    have hx_mem : x ∈ Finset.univ.filter (fun w : Fin N => P_A w = P_A x) := by simp
    rw [Finset.card_erase_of_mem hx_mem, hA (P_A x)]
  have hinj : ∃ f : Fin k → Fin N,
      (∀ c' ∈ validCols P_A P_C x, f c' ∈ rowRest) ∧
      Set.InjOn f (validCols P_A P_C x : Set (Fin k)) := by
    classical
    let f : Fin k → Fin N := fun c' =>
      if h : ∃ w : Fin N, P_A w = P_A x ∧ P_C w = c' then Classical.choose h else x
    refine ⟨f, ?_, ?_⟩
    · intro c' hc'
      simp only [validCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      rcases hc' with ⟨hc'_ne, hex⟩
      have hf_spec : P_A (f c') = P_A x ∧ P_C (f c') = c' := by
        dsimp [f]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
      have hne_x : f c' ≠ x := fun hEq => hc'_ne (by rw [← hf_spec.2, hEq])
      exact Finset.mem_erase.mpr ⟨hne_x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_spec.1⟩⟩
    · intro c₁ hc₁ c₂ hc₂ hfEq
      simp only [Finset.mem_coe, validCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      have hf₁ : P_C (f c₁) = c₁ := by
        dsimp [f]; simp only [hc₁.2, ↓reduceDIte]; exact (Classical.choose_spec hc₁.2).2
      have hf₂ : P_C (f c₂) = c₂ := by
        dsimp [f]; simp only [hc₂.2, ↓reduceDIte]; exact (Classical.choose_spec hc₂.2).2
      rw [← hf₁, ← hf₂, hfEq]
  rcases hinj with ⟨f, hmaps, hinjOn⟩
  calc
    (validCols P_A P_C x).card = ((validCols P_A P_C x).image f).card :=
      (Finset.card_image_of_injOn hinjOn).symm
    _ ≤ rowRest.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ = s - 1 := hrow_card

private lemma card_validPartners_le {N k s : ℕ} {P_A P_C : Fin N → Fin k}
    (hA : IsBalancedPartition s P_A) (hC : IsBalancedPartition s P_C) (x : Fin N) :
    (validPartners P_A P_C x).card ≤ (s - 1) ^ 2 := by
  let colFiber (c' : Fin k) : Finset (Fin N) :=
    Finset.univ.filter fun y : Fin N => P_C y = c' ∧ P_A y ≠ P_A x
  have hsub : validPartners P_A P_C x ⊆ (validCols P_A P_C x).biUnion colFiber := by
    intro y hy
    simp only [validPartners, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨hAy, hCy, hex⟩
    refine Finset.mem_biUnion.mpr ⟨P_C y, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCy, hex⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hAy⟩
  have hfiber_le : ∀ c' ∈ validCols P_A P_C x, (colFiber c').card ≤ s - 1 := by
    intro c' hc'
    simp only [validCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
    rcases hc'.2 with ⟨w, hwA, hwC⟩
    have hw_col : w ∈ Finset.univ.filter (fun y : Fin N => P_C y = c') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwC⟩
    have hsub_erase : colFiber c' ⊆ (Finset.univ.filter (fun y : Fin N => P_C y = c')).erase w := by
      intro y hy
      simp only [colFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1⟩⟩
      intro hyw
      exact hy.2 (by rw [hyw, hwA])
    calc
      (colFiber c').card ≤ ((Finset.univ.filter (fun y : Fin N => P_C y = c')).erase w).card :=
        Finset.card_le_card hsub_erase
      _ = s - 1 := by rw [Finset.card_erase_of_mem hw_col, hC c']
  calc
    (validPartners P_A P_C x).card ≤ ((validCols P_A P_C x).biUnion colFiber).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ c' ∈ validCols P_A P_C x, (colFiber c').card := Finset.card_biUnion_le
    _ ≤ ∑ _c' ∈ validCols P_A P_C x, (s - 1) := Finset.sum_le_sum hfiber_le
    _ = (validCols P_A P_C x).card * (s - 1) := by simp
    _ ≤ (s - 1) * (s - 1) := Nat.mul_le_mul_right (s - 1) (card_validCols_le hA x)
    _ = (s - 1) ^ 2 := (sq (s - 1)).symm

lemma balanced_two_partition_upper_bound :
    ∀ {k s N : ℕ}, 2 ≤ k → 1 ≤ s → N = k * s →
      ∀ (P_A P_C : Fin N → Fin k),
        IsBalancedPartition s P_A →
        IsBalancedPartition s P_C →
        ∀ 𝓜 : Finset (Finset (CliqueEdge N)),
          (∀ rect ∈ 𝓜, IsTwoPartitionCrossingRect P_A P_C rect) →
          (𝓜 : Set (Finset (CliqueEdge N))).PairwiseDisjoint id →
          4 * 𝓜.card ≤ N * (s - 1) ^ 2 := by
  intro k s N hk hs hN P_A P_C hA hC 𝓜 hRect hDisj
  classical
  have hN_pos : 0 < N := by rw [hN]; exact Nat.mul_pos (by omega) (by omega)
  let allValid : Finset (Fin N × Fin N) :=
    Finset.univ.biUnion fun x : Fin N => (validPartners P_A P_C x).image (fun y => (x, y))
  have hallValid_le : allValid.card ≤ N * (s - 1) ^ 2 := by
    calc
      allValid.card ≤ ∑ x : Fin N, ((validPartners P_A P_C x).image (fun y => (x, y))).card :=
        Finset.card_biUnion_le
      _ = ∑ x : Fin N, (validPartners P_A P_C x).card := by
        refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ fun _ _ h => ?_
        exact (Prod.mk.inj h).2
      _ ≤ ∑ _x : Fin N, (s - 1) ^ 2 :=
        Finset.sum_le_sum fun x _ => card_validPartners_le hA hC x
      _ = N * (s - 1) ^ 2 := by simp
  let src : Finset (Finset (CliqueEdge N) × (Bool × Bool)) :=
    𝓜 ×ˢ (Finset.univ : Finset (Bool × Bool))
  have hsrc_card : src.card = 4 * 𝓜.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    ring
  let cornerMap : Finset (CliqueEdge N) × (Bool × Bool) → Fin N × Fin N := fun ⟨rect, b₁, b₂⟩ =>
    if h : IsTwoPartitionCrossingRect P_A P_C rect then
      let u00 := Classical.choose h
      let h' := Classical.choose_spec h
      let u01 := Classical.choose h'
      let h'' := Classical.choose_spec h'
      let u10 := Classical.choose h''
      let h''' := Classical.choose_spec h''
      let u11 := Classical.choose h'''
      match b₁, b₂ with
      | false, false => (u00, u11)
      | false, true => (u01, u10)
      | true, false => (u10, u01)
      | true, true => (u11, u00)
    else (⟨0, hN_pos⟩, ⟨0, hN_pos⟩)
  have hcorner_spec : ∀ rect ∈ 𝓜,
      ∃ u00 u01 u10 u11 : Fin N,
        P_A u00 = P_A u01 ∧ P_A u10 = P_A u11 ∧ P_A u00 ≠ P_A u10 ∧
        P_C u00 = P_C u10 ∧ P_C u01 = P_C u11 ∧ P_C u00 ≠ P_C u01 ∧
        (∃ (h1 : u00 ≠ u11) (h2 : u01 ≠ u10),
          rect = {mkCliqueEdge u00 u11 h1, mkCliqueEdge u01 u10 h2}) ∧
        cornerMap (rect, (false, false)) = (u00, u11) ∧
        cornerMap (rect, (false, true)) = (u01, u10) ∧
        cornerMap (rect, (true, false)) = (u10, u01) ∧
        cornerMap (rect, (true, true)) = (u11, u00) := by
    intro rect hmem
    have h := hRect rect hmem
    let u00 := Classical.choose h
    let h' := Classical.choose_spec h
    let u01 := Classical.choose h'
    let h'' := Classical.choose_spec h'
    let u10 := Classical.choose h''
    let h''' := Classical.choose_spec h''
    let u11 := Classical.choose h'''
    have hspec := Classical.choose_spec h'''
    refine ⟨u00, u01, u10, u11, hspec.1, hspec.2.1, hspec.2.2.1,
      hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2, ?_⟩
    dsimp [cornerMap]
    simp only [h, ↓reduceDIte]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hmaps : ∀ p ∈ src, cornerMap p ∈ allValid := by
    rintro ⟨rect, b₁, b₂⟩ hp
    have hmem : rect ∈ 𝓜 := (Finset.mem_product.mp hp).1
    rcases hcorner_spec rect hmem with
      ⟨u00, u01, u10, u11, hA0, hA1, hAne, hC0, hC1, hCne, _, hc0, hc1, hc2, hc3⟩
    have hmem_valid : ∀ x y w : Fin N,
        P_A y ≠ P_A x → P_C y ≠ P_C x → P_A w = P_A x → P_C w = P_C y →
        (x, y) ∈ allValid := by
      intro x y w hAy hCy hwA hwC
      refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_image.mpr ⟨y, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAy, hCy, ⟨w, hwA, hwC⟩⟩
    cases b₁ <;> cases b₂
    · rw [hc0]; exact hmem_valid u00 u11 u01 (by rw [← hA1]; exact hAne.symm)
        (by rw [← hC1]; exact hCne.symm) hA0.symm hC1
    · rw [hc1]; exact hmem_valid u01 u10 u00 (by rw [← hA0]; exact hAne.symm)
        (by rw [← hC0]; exact hCne) hA0 hC0
    · rw [hc2]; exact hmem_valid u10 u01 u11 (by rw [← hA0]; exact hAne)
        (by rw [← hC0]; exact hCne.symm) hA1.symm hC1.symm
    · rw [hc3]; exact hmem_valid u11 u00 u10 (by rw [← hA1]; exact hAne)
        (by rw [← hC1]; exact hCne) hA1 hC0.symm
  have hinj : Set.InjOn cornerMap (src : Set (Finset (CliqueEdge N) × (Bool × Bool))) := by
    rintro ⟨rect₁, b₁, b₂⟩ hp₁ ⟨rect₂, d₁, d₂⟩ hp₂ hEq
    have hmem₁ : rect₁ ∈ 𝓜 := (Finset.mem_product.mp hp₁).1
    have hmem₂ : rect₂ ∈ 𝓜 := (Finset.mem_product.mp hp₂).1
    rcases hcorner_spec rect₁ hmem₁ with
      ⟨u00, u01, u10, u11, hA0, hA1, hAne, hC0, hC1, hCne, ⟨h1, h2, hrect₁⟩, hc0, hc1, hc2, hc3⟩
    rcases hcorner_spec rect₂ hmem₂ with
      ⟨v00, v01, v10, v11, _, _, _, _, _, _, ⟨h1', h2', hrect₂⟩, hd0, hd1, hd2, hd3⟩
    have hedge_of_pair : ∀ (r : Finset (CliqueEdge N)) (x₁ x₂ : Bool) (p : Fin N × Fin N),
        p = cornerMap (r, (x₁, x₂)) → r ∈ 𝓜 →
        (r = rect₁ → ∃ hne : p.1 ≠ p.2, mkCliqueEdge p.1 p.2 hne ∈ rect₁) ∧
        (r = rect₂ → ∃ hne : p.1 ≠ p.2, mkCliqueEdge p.1 p.2 hne ∈ rect₂) := by
      intro r x₁ x₂ p hp_eq _
      constructor
      · intro hr; subst hr
        cases x₁ <;> cases x₂
        · rw [hc0] at hp_eq; subst hp_eq; exact ⟨h1, by rw [hrect₁]; simp⟩
        · rw [hc1] at hp_eq; subst hp_eq; exact ⟨h2, by rw [hrect₁]; simp⟩
        · rw [hc2] at hp_eq; subst hp_eq; exact ⟨h2.symm, by rw [mkCliqueEdge_comm, hrect₁]; simp⟩
        · rw [hc3] at hp_eq; subst hp_eq; exact ⟨h1.symm, by rw [mkCliqueEdge_comm, hrect₁]; simp⟩
      · intro hr; subst hr
        cases x₁ <;> cases x₂
        · rw [hd0] at hp_eq; subst hp_eq; exact ⟨h1', by rw [hrect₂]; simp⟩
        · rw [hd1] at hp_eq; subst hp_eq; exact ⟨h2', by rw [hrect₂]; simp⟩
        · rw [hd2] at hp_eq; subst hp_eq; exact ⟨h2'.symm, by rw [mkCliqueEdge_comm, hrect₂]; simp⟩
        · rw [hd3] at hp_eq; subst hp_eq; exact ⟨h1'.symm, by rw [mkCliqueEdge_comm, hrect₂]; simp⟩
    let p := cornerMap (rect₁, (b₁, b₂))
    rcases (hedge_of_pair rect₁ b₁ b₂ p rfl hmem₁).1 rfl with ⟨_hne₁, he₁⟩
    rcases (hedge_of_pair rect₂ d₁ d₂ p hEq hmem₂).2 rfl with ⟨_hne₂, he₂⟩
    have hrect_eq : rect₁ = rect₂ := by
      by_contra hne_r
      exact Finset.disjoint_left.mp (hDisj hmem₁ hmem₂ hne_r) he₁ he₂
    subst hrect_eq
    have h01 : u00 ≠ u01 := fun h => hCne (by rw [h])
    have h02 : u00 ≠ u10 := fun h => hAne (by rw [h])
    have h03 : u00 ≠ u11 := h1
    have h12 : u01 ≠ u10 := h2
    have h13 : u01 ≠ u11 := fun h => hAne (by rw [hA0, h, hA1])
    have h23 : u10 ≠ u11 := fun h => hCne (by rw [hC0, h, ← hC1])
    have hfst := congrArg Prod.fst hEq
    refine Prod.ext rfl ?_
    cases b₁ <;> cases b₂ <;> cases d₁ <;> cases d₂
    · rfl
    · rw [hc0, hc1] at hfst; exact False.elim (h01 hfst)
    · rw [hc0, hc2] at hfst; exact False.elim (h02 hfst)
    · rw [hc0, hc3] at hfst; exact False.elim (h03 hfst)
    · rw [hc1, hc0] at hfst; exact False.elim (h01 hfst.symm)
    · rfl
    · rw [hc1, hc2] at hfst; exact False.elim (h12 hfst)
    · rw [hc1, hc3] at hfst; exact False.elim (h13 hfst)
    · rw [hc2, hc0] at hfst; exact False.elim (h02 hfst.symm)
    · rw [hc2, hc1] at hfst; exact False.elim (h12 hfst.symm)
    · rfl
    · rw [hc2, hc3] at hfst; exact False.elim (h23 hfst)
    · rw [hc3, hc0] at hfst; exact False.elim (h03 hfst.symm)
    · rw [hc3, hc1] at hfst; exact False.elim (h13 hfst.symm)
    · rw [hc3, hc2] at hfst; exact False.elim (h23 hfst.symm)
    · rfl
  calc
    4 * 𝓜.card = src.card := hsrc_card.symm
    _ = (src.image cornerMap).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ allValid.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ ≤ N * (s - 1) ^ 2 := hallValid_le

/-! ## Part 2: Exact Extremal Realizability When `s ∣ k` -/

private lemma two_mul_card_cliqueEdge (s : ℕ) :
    2 * Fintype.card (CliqueEdge s) = s * (s - 1) := by
  let ltSet : Finset (Fin s × Fin s) := Finset.univ.filter fun p => p.1 < p.2
  let gtSet : Finset (Fin s × Fin s) := Finset.univ.filter fun p => p.2 < p.1
  let neSet : Finset (Fin s × Fin s) := Finset.univ.filter fun p => p.1 ≠ p.2
  let diagSet : Finset (Fin s × Fin s) := Finset.univ.filter fun p => p.1 = p.2
  have hlt_card : Fintype.card (CliqueEdge s) = ltSet.card := Fintype.card_subtype _
  have hswap : ltSet.card = gtSet.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => ?_) (fun _ _ _ _ h => ?_) (fun q hq => ?_)
    · simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · simp only [gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
  have hdisj_lg : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [ltSet, gtSet, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hne_eq : ltSet ∪ gtSet = neSet := by
    ext p
    simp only [ltSet, gtSet, neSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim ne_of_lt (fun h' => (ne_of_lt h').symm), fun h => lt_or_gt_of_ne h⟩
  have hdisj_nd : Disjoint neSet diagSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [neSet, diagSet, Finset.mem_filter] at h1 h2
    exact h1.2 h2.2
  have huniv_eq : neSet ∪ diagSet = (Finset.univ : Finset (Fin s × Fin s)) := by
    ext p
    simp only [neSet, diagSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (ne_or_eq p.1 p.2) True.intro
  have hdiag_card : diagSet.card = s := by
    have hEq : diagSet = Finset.univ.image (fun i : Fin s => (i, i)) := by
      ext ⟨a, b⟩
      simp [diagSet, eq_comm]
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_fin]
  have htot : neSet.card + s = s * s := by
    have htot_eq : (neSet ∪ diagSet).card = s * s := by
      rw [huniv_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rwa [Finset.card_union_of_disjoint hdisj_nd, hdiag_card] at htot_eq
  have h2 : 2 * ltSet.card = neSet.card := by
    have := Finset.card_union_of_disjoint hdisj_lg
    rw [hne_eq, ← hswap] at this
    linarith
  rw [hlt_card, h2]
  cases s with
  | zero => omega
  | succ s' =>
    have : neSet.card = (s' + 1) * s' := by nlinarith
    simpa using this

lemma balanced_two_partition_extremal_realizability :
    ∀ {k s N : ℕ}, 2 ≤ k → 1 ≤ s → s ∣ k → N = k * s →
      ∃ (P_A P_C : Fin N → Fin k) (𝓜 : Finset (Finset (CliqueEdge N))),
        IsBalancedPartition s P_A ∧
        IsBalancedPartition s P_C ∧
        (∀ rect ∈ 𝓜, IsTwoPartitionCrossingRect P_A P_C rect) ∧
        (𝓜 : Set (Finset (CliqueEdge N))).PairwiseDisjoint id ∧
        4 * 𝓜.card = N * (s - 1) ^ 2 := by
  intro k s N _hk _hs hsk hN
  rcases hsk with ⟨m, hm_eq⟩
  have hk_ms : k = m * s := by linarith
  have hN_mss : N = m * (s * s) := by rw [hN, hk_ms, mul_assoc]
  let eGrid : Fin N ≃ Fin m × Fin s × Fin s :=
    (finCongr hN_mss).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongrRight fun _ => finProdFinEquiv.symm))
  let ePart : Fin m × Fin s ≃ Fin k :=
    finProdFinEquiv.trans (finCongr hk_ms.symm)
  let P_A : Fin N → Fin k := fun v => ePart ((eGrid v).1, (eGrid v).2.1)
  let P_C : Fin N → Fin k := fun v => ePart ((eGrid v).1, (eGrid v).2.2)
  have hBalA : IsBalancedPartition s P_A := by
    intro r
    let p := ePart.symm r
    have hEq : (Finset.univ.filter fun v : Fin N => P_A v = r) =
        Finset.univ.image (fun j : Fin s => eGrid.symm (p.1, p.2, j)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv
        have hpv : ((eGrid v).1, (eGrid v).2.1) = p := by
          apply ePart.injective
          simpa [P_A, p] using hv
        refine ⟨(eGrid v).2.2, ?_⟩
        apply eGrid.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext (Prod.mk.inj hpv).1.symm (Prod.ext (Prod.mk.inj hpv).2.symm rfl)
      · rintro ⟨j, rfl⟩
        dsimp [P_A]
        rw [Equiv.apply_symm_apply]
        exact ePart.apply_symm_apply r
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => ?_), Finset.card_fin]
    exact (Prod.mk.inj (Prod.mk.inj (eGrid.symm.injective h)).2).2
  have hBalC : IsBalancedPartition s P_C := by
    intro r
    let p := ePart.symm r
    have hEq : (Finset.univ.filter fun v : Fin N => P_C v = r) =
        Finset.univ.image (fun i : Fin s => eGrid.symm (p.1, i, p.2)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv
        have hpv : ((eGrid v).1, (eGrid v).2.2) = p := by
          apply ePart.injective
          simpa [P_C, p] using hv
        refine ⟨(eGrid v).2.1, ?_⟩
        apply eGrid.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext (Prod.mk.inj hpv).1.symm (Prod.ext rfl (Prod.mk.inj hpv).2.symm)
      · rintro ⟨i, rfl⟩
        dsimp [P_C]
        rw [Equiv.apply_symm_apply]
        exact ePart.apply_symm_apply r
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => ?_), Finset.card_fin]
    exact (Prod.mk.inj (Prod.mk.inj (eGrid.symm.injective h)).2).1
  let Idx := Fin m × CliqueEdge s × CliqueEdge s
  let v00 (x : Idx) : Fin N := eGrid.symm (x.1, x.2.1.1.1, x.2.2.1.1)
  let v01 (x : Idx) : Fin N := eGrid.symm (x.1, x.2.1.1.1, x.2.2.1.2)
  let v10 (x : Idx) : Fin N := eGrid.symm (x.1, x.2.1.1.2, x.2.2.1.1)
  let v11 (x : Idx) : Fin N := eGrid.symm (x.1, x.2.1.1.2, x.2.2.1.2)
  have hv00_ne_v11 : ∀ x : Idx, v00 x ≠ v11 x := by
    intro x h
    have := eGrid.symm.injective h
    exact (ne_of_lt x.2.1.2) (Prod.mk.inj (Prod.mk.inj this).2).1
  have hv01_ne_v10 : ∀ x : Idx, v01 x ≠ v10 x := by
    intro x h
    have := eGrid.symm.injective h
    exact (ne_of_lt x.2.1.2) (Prod.mk.inj (Prod.mk.inj this).2).1
  let rectOf (x : Idx) : Finset (CliqueEdge N) :=
    {mkCliqueEdge (v00 x) (v11 x) (hv00_ne_v11 x),
     mkCliqueEdge (v01 x) (v10 x) (hv01_ne_v10 x)}
  have hrect_valid : ∀ x : Idx, IsTwoPartitionCrossingRect P_A P_C (rectOf x) := by
    intro x
    refine ⟨v00 x, v01 x, v10 x, v11 x, ?_, ?_, ?_, ?_, ?_, ?_,
      hv00_ne_v11 x, hv01_ne_v10 x, rfl⟩
    · dsimp [P_A, v00, v01]; simp only [Equiv.apply_symm_apply]
    · dsimp [P_A, v10, v11]; simp only [Equiv.apply_symm_apply]
    · dsimp [P_A, v00, v10]; simp only [Equiv.apply_symm_apply]
      intro h; exact (ne_of_lt x.2.1.2) (Prod.mk.inj (ePart.injective h)).2
    · dsimp [P_C, v00, v10]; simp only [Equiv.apply_symm_apply]
    · dsimp [P_C, v01, v11]; simp only [Equiv.apply_symm_apply]
    · dsimp [P_C, v00, v01]; simp only [Equiv.apply_symm_apply]
      intro h; exact (ne_of_lt x.2.2.2) (Prod.mk.inj (ePart.injective h)).2
  have hrecover : ∀ (x y : Idx) (e : CliqueEdge N),
      e ∈ rectOf x → e ∈ rectOf y → x = y := by
    intro x y e hex hey
    have hedge_info : ∀ (z : Idx), e ∈ rectOf z →
        (eGrid e.1.1).1 = z.1 ∧
        ((eGrid e.1.1).2.1 = z.2.1.1.1 ∧ (eGrid e.1.2).2.1 = z.2.1.1.2 ∨
         (eGrid e.1.1).2.1 = z.2.1.1.2 ∧ (eGrid e.1.2).2.1 = z.2.1.1.1) ∧
        ((eGrid e.1.1).2.2 = z.2.2.1.1 ∧ (eGrid e.1.2).2.2 = z.2.2.1.2 ∨
         (eGrid e.1.1).2.2 = z.2.2.1.2 ∧ (eGrid e.1.2).2.2 = z.2.2.1.1) := by
      intro z hz
      simp only [rectOf, Finset.mem_insert, Finset.mem_singleton] at hz
      have hpair : (e.1.1 = v00 z ∧ e.1.2 = v11 z) ∨ (e.1.1 = v11 z ∧ e.1.2 = v00 z) ∨
          (e.1.1 = v01 z ∧ e.1.2 = v10 z) ∨ (e.1.1 = v10 z ∧ e.1.2 = v01 z) := by
        rcases hz with hz | hz
        · have heq : mkCliqueEdge e.1.1 e.1.2 (ne_of_lt e.2) =
              mkCliqueEdge (v00 z) (v11 z) (hv00_ne_v11 z) := by
            rw [← hz]; unfold mkCliqueEdge; simp [e.2]
          rcases endpoints_of_mkCliqueEdge_eq (ne_of_lt e.2) (hv00_ne_v11 z) heq with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · have heq : mkCliqueEdge e.1.1 e.1.2 (ne_of_lt e.2) =
              mkCliqueEdge (v01 z) (v10 z) (hv01_ne_v10 z) := by
            rw [← hz]; unfold mkCliqueEdge; simp [e.2]
          rcases endpoints_of_mkCliqueEdge_eq (ne_of_lt e.2) (hv01_ne_v10 z) heq with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2, v00, v01, v10, v11]
    rcases hedge_info x hex with ⟨hbx, hrx, hcx⟩
    rcases hedge_info y hey with ⟨hby, hry, hcy⟩
    have hb : x.1 = y.1 := hbx.symm.trans hby
    have hr : x.2.1 = y.2.1 := by
      rcases hrx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hry with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Subtype.ext (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
      · have hlt1 := x.2.1.2; have hlt2 := y.2.1.2
        rw [h1.symm.trans h3, h2.symm.trans h4] at hlt1
        exact False.elim (lt_asymm hlt1 hlt2)
      · have hlt1 := x.2.1.2; have hlt2 := y.2.1.2
        rw [h2.symm.trans h4, h1.symm.trans h3] at hlt1
        exact False.elim (lt_asymm hlt1 hlt2)
      · exact Subtype.ext (Prod.ext (h2.symm.trans h4) (h1.symm.trans h3))
    have hc : x.2.2 = y.2.2 := by
      rcases hcx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcy with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Subtype.ext (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
      · have hlt1 := x.2.2.2; have hlt2 := y.2.2.2
        rw [h1.symm.trans h3, h2.symm.trans h4] at hlt1
        exact False.elim (lt_asymm hlt1 hlt2)
      · have hlt1 := x.2.2.2; have hlt2 := y.2.2.2
        rw [h2.symm.trans h4, h1.symm.trans h3] at hlt1
        exact False.elim (lt_asymm hlt1 hlt2)
      · exact Subtype.ext (Prod.ext (h2.symm.trans h4) (h1.symm.trans h3))
    exact Prod.ext hb (Prod.ext hr hc)
  have hrectOf_inj : Function.Injective rectOf := by
    intro x y hEq
    have he : mkCliqueEdge (v00 x) (v11 x) (hv00_ne_v11 x) ∈ rectOf x := by simp [rectOf]
    have he' : mkCliqueEdge (v00 x) (v11 x) (hv00_ne_v11 x) ∈ rectOf y := hEq ▸ he
    exact hrecover x y _ he he'
  let 𝓜 : Finset (Finset (CliqueEdge N)) := Finset.univ.image rectOf
  refine ⟨P_A, P_C, 𝓜, hBalA, hBalC, ?_, ?_, ?_⟩
  · intro rect hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, rfl⟩
    exact hrect_valid x
  · intro r₁ hr₁ r₂ hr₂ hne
    rcases Finset.mem_image.mp hr₁ with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨y, _, rfl⟩
    change Disjoint (rectOf x) (rectOf y)
    rw [Finset.disjoint_left]
    intro e hex hey
    exact hne (congrArg rectOf (hrecover x y e hex hey))
  · rw [Finset.card_image_of_injective _ hrectOf_inj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    have hce := two_mul_card_cliqueEdge s
    calc
      4 * (m * (Fintype.card (CliqueEdge s) * Fintype.card (CliqueEdge s)))
          = m * (2 * Fintype.card (CliqueEdge s)) ^ 2 := by ring
      _ = m * (s * (s - 1)) ^ 2 := by rw [hce]
      _ = (m * (s * s)) * (s - 1) ^ 2 := by ring
      _ = N * (s - 1) ^ 2 := by rw [← hN_mss]

public theorem balanced_two_partition_rectangle_barrier_holds :
    Claim.balancedTwoPartitionRectangleBarrier :=
  ⟨fun hk hs hN P_A P_C hA hC 𝓜 hRect hDisj =>
    balanced_two_partition_upper_bound hk hs hN P_A P_C hA hC 𝓜 hRect hDisj,
   fun hk hs hsk hN =>
    balanced_two_partition_extremal_realizability hk hs hsk hN⟩

end TruthMines.Results.FrobeniusJordanCrossingWires
