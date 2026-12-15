/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.RealTypedEFX
public import TruthMines.AdditiveEFX.ThreeTypesReduction
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.List

/-!
# General-`n` Almost-Common-Worst (`n - 1` Agents) Complete `EFX₀` Theorem

Whenever at least `n - 1` of the `n` agents rank a good type `c` as their least-valued type
(`∃ iStar, ∀ j ≠ iStar, ∀ k, w j c ≤ w j k`), any complete `IsTypeCountEFX0` allocation on the
remaining types extends unconditionally to arbitrary stock `q : ℕ` of type `c`
(`exists_typeCount_efx0_add_almost_min_type`).

Specializing to `t = 3` types (`exists_typeCount_efx0_three_types_of_almost_common_worst`) and
starting from `m c = 0` (`TwoGoodTypes.lean`) yields complete strong `EFX₀` allocations across all
`(m 0, m 1, m 2) ∈ ℕ³` whenever at most one agent fails to rank some type `c ∈ Fin 3` last.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section AlmostCommonWorst

/-- For any allocation `x` and target agent `iStar`, maximizing utilitarian welfare among
Pareto-improving bundle permutations yields `y = x ∘ σ` together with a duplicate-free directed
strict-envy chain `xs : List ι` from an unenvied source `xs[0]` to `iStar = xs[xs.length - 1]`. -/
theorem exists_typeCount_pareto_unenvied_chain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (w : ι → Fin t → ℤ) (x : ι → Fin t → ℕ) (iStar : ι) :
    ∃ (σ : Equiv.Perm ι) (xs : List ι) (hpos : 0 < xs.length),
      (∀ i : ι, typeVal (w i) (x i) ≤ typeVal (w i) (x (σ i))) ∧
      xs.Nodup ∧
      xs[xs.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = iStar ∧
      (∀ u : ι, typeVal (w u) (x (σ (xs[0]'hpos))) ≤ typeVal (w u) (x (σ u))) ∧
      (∀ (q : ℕ) (hq : q + 1 < xs.length),
        typeVal (w (xs[q]'(Nat.lt_of_succ_lt hq))) (x (σ (xs[q]'(Nat.lt_of_succ_lt hq)))) <
        typeVal (w (xs[q]'(Nat.lt_of_succ_lt hq))) (x (σ (xs[q + 1]'hq)))) := by
  let P : Finset (Equiv.Perm ι) :=
    Finset.univ.filter (fun σ : Equiv.Perm ι =>
      ∀ i : ι, typeVal (w i) (x i) ≤ typeVal (w i) (x (σ i)))
  have h1_mem : (1 : Equiv.Perm ι) ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => le_refl _⟩
  let W : Equiv.Perm ι → ℤ := fun σ => ∑ i : ι, typeVal (w i) (x (σ i))
  rcases Finset.exists_max_image P W ⟨1, h1_mem⟩ with ⟨σ, hσP, hσmax⟩
  have hσ_le : ∀ i : ι, typeVal (w i) (x i) ≤ typeVal (w i) (x (σ i)) :=
    (Finset.mem_filter.mp hσP).2
  let y : ι → Fin t → ℕ := fun i => x (σ i)
  have hno_back : ∀ (xs : List ι) (hpos : 0 < xs.length),
      xs.Nodup →
      (∀ (q : ℕ) (hq : q + 1 < xs.length),
        typeVal (w (xs[q]'(Nat.lt_of_succ_lt hq))) (y (xs[q]'(Nat.lt_of_succ_lt hq))) <
        typeVal (w (xs[q]'(Nat.lt_of_succ_lt hq))) (y (xs[q + 1]'hq))) →
      ∀ {u : ι}, typeVal (w u) (y u) < typeVal (w u) (y (xs[0]'hpos)) → u ∉ xs := by
    intro xs hpos hnd hch u hu_lt hu_mem
    obtain ⟨m, hm_lt, hxm⟩ := List.getElem_of_mem hu_mem
    let cyc : List ι := xs.take (m + 1)
    have hcyc_nd : cyc.Nodup := hnd.take
    have hcyc_len : cyc.length = m + 1 := List.length_take_of_le (by omega)
    let τ : Equiv.Perm ι := cyc.formPerm
    have hτ_le : ∀ a : ι, typeVal (w a) (y a) ≤ typeVal (w a) (y (τ a)) := by
      intro a
      by_cases ha : a ∈ cyc
      · obtain ⟨q, hq_lt, hcq⟩ := List.getElem_of_mem ha
        rw [← hcq, List.formPerm_apply_getElem cyc hcyc_nd q hq_lt]
        by_cases hqm : q < m
        · have hmod : (q + 1) % cyc.length = q + 1 := Nat.mod_eq_of_lt (by omega)
          have h0 : cyc[q] = xs[q]'(by omega) := List.getElem_take
          have h1 : cyc[(q + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) =
              xs[q + 1]'(by omega) := by
            simp only [hmod]; exact List.getElem_take
          rw [h0, h1]
          exact le_of_lt (hch q (by omega))
        · have hqe : q = m := by omega
          subst hqe
          have hmod : (q + 1) % cyc.length = 0 := by rw [hcyc_len, Nat.mod_self]
          have h0 : cyc[q] = u := List.getElem_take.trans hxm
          have h1 : cyc[(q + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = xs[0]'hpos := by
            simp only [hmod]; exact List.getElem_take
          rw [h0, h1]
          exact le_of_lt hu_lt
      · rw [List.formPerm_apply_of_notMem ha]
    have hu_strict : typeVal (w u) (y u) < typeVal (w u) (y (τ u)) := by
      have hm_cyc : m < cyc.length := by omega
      have hcm : cyc[m]'hm_cyc = u := List.getElem_take.trans hxm
      have happ := List.formPerm_apply_getElem cyc hcyc_nd m hm_cyc
      have hmod : (m + 1) % cyc.length = 0 := by rw [hcyc_len, Nat.mod_self]
      rw [hcm] at happ; rw [happ]
      have h0 : cyc[(m + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = xs[0]'hpos := by
        simp only [hmod]; exact List.getElem_take
      rw [h0]; exact hu_lt
    let σ' : Equiv.Perm ι := τ.trans σ
    have hσ'P : σ' ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => le_trans (hσ_le a) (hτ_le a)⟩
    have hW_lt : W σ < W σ' :=
      Finset.sum_lt_sum (fun a _ => hτ_le a) ⟨u, Finset.mem_univ _, hu_strict⟩
    exact not_lt_of_ge (hσmax σ' hσ'P) hW_lt
  have hwalk : ∀ (rem : ℕ) (xs : List ι) (hpos : 0 < xs.length),
      Fintype.card ι - xs.length ≤ rem →
      xs.Nodup →
      xs[xs.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = iStar →
      (∀ (q : ℕ) (hq : q + 1 < xs.length),
        typeVal (w (xs[q]'(Nat.lt_of_succ_lt hq))) (y (xs[q]'(Nat.lt_of_succ_lt hq))) <
        typeVal (w (xs[q]'(Nat.lt_of_succ_lt hq))) (y (xs[q + 1]'hq))) →
      ∃ (zs : List ι) (hzpos : 0 < zs.length),
        zs.Nodup ∧
        zs[zs.length - 1]'(Nat.sub_lt hzpos Nat.one_pos) = iStar ∧
        (∀ u : ι, typeVal (w u) (y (zs[0]'hzpos)) ≤ typeVal (w u) (y u)) ∧
        (∀ (q : ℕ) (hq : q + 1 < zs.length),
          typeVal (w (zs[q]'(Nat.lt_of_succ_lt hq))) (y (zs[q]'(Nat.lt_of_succ_lt hq))) <
          typeVal (w (zs[q]'(Nat.lt_of_succ_lt hq))) (y (zs[q + 1]'hq))) := by
    intro rem
    induction rem with
    | zero =>
        intro xs hpos hrem hnd hlast hch
        by_cases hunenv : ∀ u : ι, typeVal (w u) (y (xs[0]'hpos)) ≤ typeVal (w u) (y u)
        · exact ⟨xs, hpos, hnd, hlast, hunenv, hch⟩
        · push Not at hunenv
          rcases hunenv with ⟨u, hu_lt⟩
          have hnot : u ∉ xs := hno_back xs hpos hnd hch hu_lt
          have hle' := (List.nodup_cons.mpr ⟨hnot, hnd⟩).length_le_card
          simp only [List.length_cons] at hle'
          omega
    | succ rem ih =>
        intro xs hpos hrem hnd hlast hch
        by_cases hunenv : ∀ u : ι, typeVal (w u) (y (xs[0]'hpos)) ≤ typeVal (w u) (y u)
        · exact ⟨xs, hpos, hnd, hlast, hunenv, hch⟩
        · push Not at hunenv
          rcases hunenv with ⟨u, hu_lt⟩
          have hnot : u ∉ xs := hno_back xs hpos hnd hch hu_lt
          let xs' : List ι := u :: xs
          have hpos' : 0 < xs'.length := by simp [xs']
          have hnd' : xs'.Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
          have hrem' : Fintype.card ι - xs'.length ≤ rem := by
            have hle' : xs'.length ≤ Fintype.card ι := hnd'.length_le_card
            simp only [xs', List.length_cons] at hle' ⊢
            omega
          have hlast' : xs'[xs'.length - 1]'(Nat.sub_lt hpos' Nat.one_pos) = iStar := by
            cases hxs : xs with
            | nil => simp [hxs] at hpos
            | cons a rest =>
                simp only [xs', hxs, List.length_cons, Nat.add_sub_cancel] at hlast ⊢
                exact hlast
          have hch' : ∀ (q : ℕ) (hq : q + 1 < xs'.length),
              typeVal (w (xs'[q]'(Nat.lt_of_succ_lt hq))) (y (xs'[q]'(Nat.lt_of_succ_lt hq))) <
              typeVal (w (xs'[q]'(Nat.lt_of_succ_lt hq))) (y (xs'[q + 1]'hq)) := by
            intro q hq
            cases q with
            | zero =>
                simpa [xs'] using hu_lt
            | succ q' =>
                have hq' : q' + 1 < xs.length := by
                  simp only [xs', List.length_cons] at hq; omega
                simpa [xs'] using hch q' hq'
          exact ih xs' hpos' hrem' hnd' hlast' hch'
  rcases hwalk (Fintype.card ι) [iStar] (by simp) (by omega) (List.nodup_singleton iStar)
    (by simp) (fun q hq => by simp at hq) with ⟨zs, hzpos, hnd, hlast, hunenv, hch⟩
  exact ⟨σ, zs, hzpos, hσ_le, hnd, hlast, hunenv, hch⟩

/-- **Almost-Universally-Minimal-Type Extension Theorem**:
Given an `IsTypeCountEFX0` allocation `x₀` of `m₀` under a nonnegative profile `w`, if at most one
agent `iStar : ι` fails to rank type `c` at or below every type that can appear
(`∀ j ≠ iStar, ∀ k, m₀ k ≠ 0 → w j c ≤ w j k`), then adding any number `q : ℕ` of copies of type
`c` to the inventory still admits a complete `IsTypeCountEFX0` allocation. -/
theorem exists_typeCount_efx0_add_almost_min_type
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {t : ℕ} {w : ι → Fin t → ℤ} (hw : IsNonnegTypeProfile w)
    {m₀ : Fin t → ℕ} {x₀ : ι → Fin t → ℕ}
    (halloc₀ : IsTypeCountAlloc m₀ x₀) (hefx₀ : IsTypeCountEFX0 w x₀)
    (c : Fin t) (iStar : ι)
    (hmin : ∀ j : ι, j ≠ iStar → ∀ k : Fin t, m₀ k ≠ 0 → w j c ≤ w j k) (q : ℕ) :
    ∃ x : ι → Fin t → ℕ,
      IsTypeCountAlloc (fun k => m₀ k + if k = c then q else 0) x ∧ IsTypeCountEFX0 w x := by
  induction q with
  | zero =>
      refine ⟨x₀, ?_, hefx₀⟩
      intro k; simp [halloc₀ k]
  | succ q ih =>
      rcases ih with ⟨x, hxalloc, hxefx⟩
      rcases exists_typeCount_pareto_unenvied_chain w x iStar with
        ⟨σ, xs, hpos, hσ_le, hnd, hlast, hunenv, hch⟩
      let y : ι → Fin t → ℕ := fun i => x (σ i)
      have hyalloc : IsTypeCountAlloc (fun k => m₀ k + if k = c then q else 0) y :=
        hxalloc.comp_perm σ
      have hyefx : IsTypeCountEFX0 w y := hxefx.comp_perm_of_le σ hσ_le
      let s : ι := xs[0]'hpos
      have hs_unenv : ∀ u : ι, typeVal (w u) (y s) ≤ typeVal (w u) (y u) := hunenv
      have hmin_s : ∀ j : ι, j ≠ iStar → ∀ k : Fin t, 1 ≤ y s k → w j c ≤ w j k := by
        intro j hne k hysk
        by_cases hkc : k = c
        · subst hkc; exact le_refl _
        · have hmk : m₀ k ≠ 0 := by
            have hsum := hyalloc k
            simp only [hkc, ↓reduceIte, add_zero] at hsum
            have hle : y s k ≤ ∑ l : ι, y l k :=
              Finset.single_le_sum (f := fun l : ι => y l k)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
            omega
          exact hmin j hne k hmk
      let bNew : Fin t → ℕ := fun k => y s k + if k = c then 1 else 0
      have hbNew_val : ∀ u : ι, typeVal (w u) bNew = typeVal (w u) (y s) + w u c := by
        intro u
        change typeVal (w u) (fun k => y s k + if k = c then 1 else 0) = _
        rw [typeVal_add]
        congr 1; unfold typeVal; simp
      by_cases hlt : typeVal (w iStar) (y iStar) < typeVal (w iStar) bNew
      · -- Rotate along `xs` via `τ = xs.formPerm` and place `bNew = y s + e_c` at `iStar`!
        let τ : Equiv.Perm ι := xs.formPerm
        have hτ_iStar : τ iStar = s := by
          have happ := List.formPerm_apply_getElem xs hnd (xs.length - 1)
            (Nat.sub_lt hpos Nat.one_pos)
          have hmod : (xs.length - 1 + 1) % xs.length = 0 := by
            rw [Nat.sub_add_cancel hpos, Nat.mod_self]
          rw [hlast] at happ
          rw [happ]
          simp [s, hmod]
        let y' : ι → Fin t → ℕ := fun i k => y (τ i) k + if i = iStar ∧ k = c then 1 else 0
        have hy'_iStar : y' iStar = bNew := by
          funext k; simp [y', bNew, hτ_iStar]
        have hy'_other : ∀ {i : ι}, i ≠ iStar → y' i = y (τ i) := by
          intro i hne; funext k; simp [y', hne]
        have hy'_ge : ∀ i : ι, typeVal (w i) (y i) ≤ typeVal (w i) (y' i) := by
          intro i
          by_cases hi_star : i = iStar
          · subst hi_star; rw [hy'_iStar]; exact le_of_lt hlt
          · rw [hy'_other hi_star]
            by_cases hi_mem : i ∈ xs
            · obtain ⟨q, hq_lt, hxq⟩ := List.getElem_of_mem hi_mem
              have hq_ne : q ≠ xs.length - 1 := by
                intro hEq
                apply hi_star
                rw [← hxq, ← hlast]
                congr 1
              have hq1 : q + 1 < xs.length := by omega
              have happ := List.formPerm_apply_getElem xs hnd q hq_lt
              have hmod : (q + 1) % xs.length = q + 1 := Nat.mod_eq_of_lt hq1
              rw [← hxq]
              change typeVal (w xs[q]) (y xs[q]) ≤ typeVal (w xs[q]) (y (xs.formPerm xs[q]))
              rw [happ]
              simp only [hmod]
              exact le_of_lt (hch q hq1)
            · rw [List.formPerm_apply_of_notMem hi_mem]
        refine ⟨y', ?_, ?_⟩
        · intro k
          dsimp [y']
          rw [Finset.sum_add_distrib, (hyalloc.comp_perm τ) k]
          by_cases hkc : k = c
          · subst hkc; simp; omega
          · simp [hkc]
        · intro i j k hxk
          by_cases hjs : j = iStar
          · subst hjs
            rw [hy'_iStar] at hxk ⊢
            by_cases his : i = j
            · subst his
              rw [hy'_iStar]
              linarith [hw i k]
            · rw [hbNew_val i]
              have hi_unenv := hs_unenv i
              have hi_own := hy'_ge i
              by_cases hkc : k = c
              · subst hkc; linarith
              · have h1 : 1 ≤ y s k := by
                  dsimp [bNew] at hxk; simp [hkc] at hxk; exact hxk
                have h2 := hmin_s i his k h1
                linarith
          · change 1 ≤ y' j k at hxk
            rw [hy'_other hjs] at hxk ⊢
            exact le_trans (hyefx i (τ j) k hxk) (hy'_ge i)
      · -- `iStar` does not envy `bNew`: give `e_c` directly to `s`!
        push Not at hlt
        let y' : ι → Fin t → ℕ := fun i k => y i k + if i = s ∧ k = c then 1 else 0
        have hy'_s : y' s = bNew := by funext k; simp [y', bNew]
        have hy'_other : ∀ {j : ι}, j ≠ s → y' j = y j := by
          intro j hne; funext k; simp [y', hne]
        have hy'_ge : ∀ i : ι, typeVal (w i) (y i) ≤ typeVal (w i) (y' i) := by
          intro i
          by_cases his : i = s
          · rw [his, hy'_s, hbNew_val]; linarith [hw s c]
          · rw [hy'_other his]
        refine ⟨y', ?_, ?_⟩
        · intro k
          dsimp [y']
          rw [Finset.sum_add_distrib, hyalloc k]
          by_cases hkc : k = c
          · subst hkc; simp; omega
          · simp [hkc]
        · intro i j k hxk
          by_cases hjs : j = s
          · rw [hjs, hy'_s] at hxk ⊢
            have hi_own := hy'_ge i
            by_cases his : i = iStar
            · rw [his] at hi_own ⊢
              linarith [hw iStar k]
            · rw [hbNew_val i]
              have hi_unenv := hs_unenv i
              by_cases hkc : k = c
              · subst hkc; linarith
              · have h1 : 1 ≤ y s k := by
                  dsimp [bNew] at hxk; simp [hkc] at hxk; exact hxk
                have h2 := hmin_s i his k h1
                linarith
          · change 1 ≤ y' j k at hxk
            rw [hy'_other hjs] at hxk ⊢
            exact le_trans (hyefx i j k hxk) (hy'_ge i)

/-- **General-`n` Three-Type Almost-Common-Worst (`n - 1` Agents) Complete `EFX₀` Theorem**:
For any finite nonempty agent set `ι` and nonnegative three-type profile `w : ι → Fin 3 → ℤ`, if at
most one agent `iStar : ι` fails to rank some type `c : Fin 3` last (`∀ j ≠ iStar, ∀ k, w j c ≤ w j k`),
then complete `IsTypeCountEFX0 w` allocations exist for all multiplicity vectors `m : Fin 3 → ℕ`. -/
theorem exists_typeCount_efx0_three_types_of_almost_common_worst
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    (c : Fin 3) (iStar : ι)
    (hworst : ∀ j : ι, j ≠ iStar → ∀ k : Fin 3, w j c ≤ w j k)
    (m : Fin 3 → ℕ) :
    ∃ x : ι → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let m₀ : Fin 3 → ℕ := fun k => if k = c then 0 else m k
  rcases exists_typeCount_efx0_three_types_of_zero_stock hw c (m := m₀) (by simp [m₀]) with
    ⟨x₀, halloc₀, hefx₀⟩
  rcases exists_typeCount_efx0_add_almost_min_type hw halloc₀ hefx₀ c iStar
    (fun j hne k _ => hworst j hne k) (m c) with ⟨x, hxalloc, hxefx⟩
  refine ⟨x, ?_, hxefx⟩
  intro k
  have hk := hxalloc k
  dsimp [m₀] at hk
  by_cases hkc : k = c
  · subst hkc; simpa using hk
  · simpa [hkc] using hk

/-- Bundle-allocation corollary of `exists_typeCount_efx0_three_types_of_almost_common_worst`. -/
theorem exists_complete_efx0_three_types_of_almost_common_worst
    {ι G : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype G] [DecidableEq G]
    (τ : G → Fin 3) {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    (c : Fin 3) (iStar : ι)
    (hworst : ∀ j : ι, j ≠ iStar → ∀ k : Fin 3, w j c ≤ w j k) :
    ∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 (fun i g => w i (τ g)) X :=
  (exists_complete_efx0_typed_iff τ w).mpr
    (exists_typeCount_efx0_three_types_of_almost_common_worst hw c iStar hworst (typeInventory τ))

/-- Unconditional real-valued two-good-type complete `EFX₀` existence for arbitrary finite nonempty
agent sets `ι` (`w : ι → Fin 2 → ℝ`), lifting `exists_complete_efx0_two_types` via
`exists_complete_efx0_typed_real_of_int`. -/
theorem exists_complete_efx0_two_types_real
    {ι G : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype G] [DecidableEq G]
    (τ : G → Fin 2) {w : ι → Fin 2 → ℝ} (hw : ∀ i : ι, ∀ k : Fin 2, 0 ≤ w i k) :
    ∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 (fun i g => w i (τ g)) X :=
  exists_complete_efx0_typed_real_of_int τ (fun hwZ => exists_complete_efx0_two_types τ hwZ) hw

/-- **Master Four-Agent Three-Type `max_worst ≤ 2` Scarce-Favorite Reduction Theorem**:
Combining `four_agents_three_types_reduces_to_scarce_fav` with
`exists_typeCount_efx0_three_types_of_almost_common_worst` eliminates all valuation profiles in
which `3` or `4` agents share a least-valued good type, reducing arbitrary nonnegative four-agent
three-type complete `EFX₀` existence to the `15` strict-order ordinal classes satisfying
`∀ c : Fin 3, |{i : Fin 4 | ∀ k, w i c ≤ w i k}| ≤ 2` and `1 ≤ m 0 < |N₀| ≤ 4`. -/
theorem four_agents_three_types_reduces_to_max_worst_two
    (hmw2 : ∀ (w : Fin 4 → Fin 3 → ℤ) (m : Fin 3 → ℕ),
      IsPosTypeProfile w →
      IsStrictTypeOrder w →
      (∀ c : Fin 3, (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2) →
      (∀ k : Fin 3, 1 ≤ m k) →
      m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x)
    {w : Fin 4 → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w) (m : Fin 3 → ℕ) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  refine four_agents_three_types_reduces_to_scarce_fav ?_ hw m
  intro w' m' hpos hstrict _hno_cw hm_pos hm0_lt
  by_cases hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w' i c ≤ w' i k)).card ≤ 2
  · exact hmw2 w' m' hpos hstrict hmw hm_pos hm0_lt
  · push Not at hmw
    rcases hmw with ⟨c, hgt2⟩
    let Wc : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w' i c ≤ w' i k)
    change 2 < Wc.card at hgt2
    have hcompl_le1 : ((Finset.univ : Finset (Fin 4)) \ Wc).card ≤ 1 := by
      have hcard := Finset.card_sdiff_of_subset (Finset.subset_univ Wc)
      have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
      omega
    obtain ⟨iStar, hiStar⟩ : ∃ iStar : Fin 4, ∀ j : Fin 4, j ≠ iStar → j ∈ Wc := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcompl_le1 with h0 | h1
      · refine ⟨0, fun j _ => ?_⟩
        by_contra hj
        have hmem : j ∈ (Finset.univ : Finset (Fin 4)) \ Wc :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        have hpos_c : 0 < ((Finset.univ : Finset (Fin 4)) \ Wc).card :=
          Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      · rcases Finset.card_eq_one.mp h1 with ⟨iStar, hEq⟩
        refine ⟨iStar, fun j hne => ?_⟩
        by_contra hj
        have hmem : j ∈ (Finset.univ : Finset (Fin 4)) \ Wc :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        rw [hEq] at hmem
        exact hne (Finset.mem_singleton.mp hmem)
    exact exists_typeCount_efx0_three_types_of_almost_common_worst
      (fun i k => le_of_lt (hpos i k)) c iStar
      (fun j hne => (Finset.mem_filter.mp (hiStar j hne)).2) m'

end AlmostCommonWorst

end TruthMines.AdditiveEFX
