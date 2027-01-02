/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Statement
import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof.SchurBaer

import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

/-!
# Proofs of Dietzmann's Lemma and the FC-Group Structure Theorem

This file establishes:
- Dietzmann's Lemma (Dietzmann 1937; Robinson 1996, Lemma 14.5.7);
- Reusable FC-group helpers (finiteness of conjugacy classes, finite-index
  centralizers of finite sets, finiteness of `[H, H]` for finitely generated
  subgroups `H` of an FC-group, finite normal closure of finite periodic sets);
- B. H. Neumann's FC-Group Structure Theorem (B. H. Neumann 1951; Robinson 1996,
  Theorem 14.5.9).
-/

public section

namespace TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof

open Subgroup
open scoped commutatorElement

/-- Conjugating every entry of a list conjugates its product. -/
private lemma list_prod_map_conj {G : Type*} [Group G] (s : G) (l : List G) :
    (l.map (fun y => s⁻¹ * y * s)).prod = s⁻¹ * l.prod * s := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    group

/-- Conjugating by `s⁻¹` preserves the multiplicity of `s` in a list. -/
private lemma list_count_map_conj_self {G : Type*} [Group G] [DecidableEq G]
    (s : G) (l : List G) :
    (l.map (fun y => s⁻¹ * y * s)).count s = l.count s := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons, ih]
    have hiff : (s⁻¹ * a * s == s) = (a == s) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro h
        calc a = s * (s⁻¹ * a * s) * s⁻¹ := by group
          _ = s * s * s⁻¹ := by rw [h]
          _ = s := by group
      · rintro rfl; group
    rw [hiff]

/-- Sliding `k` occurrences of `s` to the left of a word over a conjugation-invariant
set `S`. -/
private lemma slide_left_of_count_ge {G : Type*} [Group G] [DecidableEq G]
    {S : Set G} (hnorm : ∀ x ∈ S, ∀ g : G, g * x * g⁻¹ ∈ S)
    {s : G} (k : ℕ) :
    ∀ l : List G, (∀ x ∈ l, x ∈ S) → k ≤ l.count s →
      ∃ r : List G, (∀ x ∈ r, x ∈ S) ∧ r.length + k = l.length ∧ l.prod = s ^ k * r.prod := by
  induction k with
  | zero =>
    intro l hl _
    exact ⟨l, hl, by simp, by simp⟩
  | succ k ih =>
    intro l hl hcnt
    have hmem : s ∈ l := List.count_pos_iff.mp (by omega)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
    let l₁' := l₁.map (fun y => s⁻¹ * y * s)
    have hl₁' : ∀ x ∈ l₁' ++ l₂, x ∈ S := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have hyS : y ∈ S := hl y (by simp [hy])
        simpa [inv_inv] using hnorm y hyS s⁻¹
      · exact hl x (by simp [hx])
    have hcnt' : k ≤ (l₁' ++ l₂).count s := by
      rw [List.count_append, list_count_map_conj_self]
      have horig : (l₁ ++ s :: l₂).count s = l₁.count s + (l₂.count s + 1) := by
        simp [List.count_append]
      omega
    obtain ⟨r, hrS, hrlen, hrprod⟩ := ih (l₁' ++ l₂) hl₁' hcnt'
    refine ⟨r, hrS, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_map, l₁'] at hrlen ⊢
      omega
    · have hprod1 : (l₁ ++ s :: l₂).prod = s * (l₁' ++ l₂).prod := by
        simp only [List.prod_append, List.prod_cons, l₁', list_prod_map_conj]
        group
      rw [hprod1, hrprod, pow_succ', mul_assoc]

/-- **Dietzmann's Lemma** (Dietzmann 1937; Robinson 1996, Lemma 14.5.7). -/
theorem dietzmann_finite_closure_of_finite_normal_periodic_subset :
    Claim.dietzmann_finite_closure_of_finite_normal_periodic_subset := by
  intro G _ S hS hnorm hper
  classical
  let Sfin : Finset G := hS.toFinset
  have hmemSfin : ∀ x, x ∈ Sfin ↔ x ∈ S := fun x => hS.mem_toFinset
  -- Step 1: Every element of `closure S` is a product of a positive word in `S`.
  have hpos_word : ∀ g ∈ Subgroup.closure S,
      ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = g := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun x _ => ∃ l : List G, (∀ y ∈ l, y ∈ S) ∧ l.prod = x)
      ?_ ?_ ?_ ?_ hg
    · intro x hx
      exact ⟨[x], by simpa using hx, by simp⟩
    · exact ⟨[], by simp, by simp⟩
    · rintro a b _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
      refine ⟨l₁ ++ l₂, ?_, by simp⟩
      intro y hy
      rw [List.mem_append] at hy
      exact hy.elim (hl₁ y) (hl₂ y)
    · rintro a ha ⟨l, hl, rfl⟩
      clear ha
      induction l with
      | nil => exact ⟨[], by simp, by simp⟩
      | cons x t ih =>
        have hxS : x ∈ S := hl x (by simp)
        obtain ⟨lt, hltS, hltprod⟩ := ih (fun y hy => hl y (by simp [hy]))
        have hord_pos : 0 < orderOf x := orderOf_pos_iff.mpr (hper x hxS)
        have hx_inv : x ^ (orderOf x - 1) = x⁻¹ := by
          refine eq_inv_of_mul_eq_one_left ?_
          rw [← pow_succ, Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
        refine ⟨lt ++ List.replicate (orderOf x - 1) x, ?_, ?_⟩
        · intro y hy
          rw [List.mem_append] at hy
          rcases hy with hy | hy
          · exact hltS y hy
          · rw [List.mem_replicate] at hy
            exact hy.2 ▸ hxS
        · simp [List.prod_append, List.prod_replicate, hltprod, hx_inv]
  -- Step 2: Uniform exponent `N > 0` killing every element of `S`.
  let N : ℕ := ∏ x ∈ Sfin, orderOf x
  have hN_pos : 0 < N :=
    Finset.prod_pos fun x hx => orderOf_pos_iff.mpr (hper x ((hmemSfin x).mp hx))
  have hpowN : ∀ x ∈ S, x ^ N = 1 := by
    intro x hx
    exact orderOf_dvd_iff_pow_eq_one.mp
      (Finset.dvd_prod_of_mem _ ((hmemSfin x).mpr hx))
  -- Step 3: Shorten every word over `S` until every element of `S` occurs `< N` times.
  have hshort : ∀ n : ℕ, ∀ l : List G, l.length = n → (∀ x ∈ l, x ∈ S) →
      ∃ l' : List G, (∀ x ∈ l', x ∈ S) ∧ l'.prod = l.prod ∧ ∀ s ∈ S, l'.count s < N := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hlen hlS
      by_cases hbound : ∀ s ∈ S, l.count s < N
      · exact ⟨l, hlS, rfl, hbound⟩
      · push Not at hbound
        obtain ⟨s, hsS, hcnt⟩ := hbound
        obtain ⟨r, hrS, hrlen, hrprod⟩ := slide_left_of_count_ge hnorm N l hlS hcnt
        have hr_lt : r.length < n := by omega
        have hrprod' : r.prod = l.prod := by
          rw [hrprod, hpowN s hsS, one_mul]
        obtain ⟨l', hl'S, hl'prod, hl'cnt⟩ := ih r.length hr_lt r rfl hrS
        exact ⟨l', hl'S, hl'prod.trans hrprod', hl'cnt⟩
  -- Step 4: Every reduced word has length `≤ Sfin.card * N`, giving a surjection from a finite type.
  let B : ℕ := Sfin.card * N
  let eval : (Σ k : Fin (B + 1), Fin k.1 → Sfin) → G :=
    fun p => (List.ofFn fun i : Fin p.1.1 => (p.2 i : G)).prod
  have hsub : (Subgroup.closure S : Set G) ⊆ Set.range eval := by
    intro g hg
    obtain ⟨l, hlS, rfl⟩ := hpos_word g hg
    obtain ⟨l', hl'S, hl'prod, hl'cnt⟩ := hshort l.length l rfl hlS
    have hlen_sum : l'.length = ∑ s ∈ Sfin, l'.count s := by
      have haux : ∀ m : List G, (∀ x ∈ m, x ∈ Sfin) → m.length = ∑ s ∈ Sfin, m.count s := by
        intro m
        induction m with
        | nil => intro _; simp
        | cons a t iht =>
          intro hm
          have ha : a ∈ Sfin := hm a (by simp)
          have ht : ∀ x ∈ t, x ∈ Sfin := fun x hx => hm x (by simp [hx])
          simp only [List.length_cons, List.count_cons, iht ht]
          rw [Finset.sum_add_distrib]
          have h1 : (∑ s ∈ Sfin, if a = s then 1 else 0) = 1 := by
            simp [Finset.sum_ite_eq, ha]
          have hbeq : ∀ s : G, (if (a == s) = true then 1 else 0) = if a = s then 1 else 0 := by
            intro s; simp
          simp_rw [hbeq]
          omega
      exact haux l' (fun x hx => (hmemSfin x).mpr (hl'S x hx))
    have hlen_le : l'.length ≤ B := by
      rw [hlen_sum]
      calc ∑ s ∈ Sfin, l'.count s
          ≤ ∑ _s ∈ Sfin, N := Finset.sum_le_sum fun s hs =>
            Nat.le_of_lt (hl'cnt s ((hmemSfin s).mp hs))
        _ = Sfin.card * N := by simp
    refine ⟨⟨⟨l'.length, Nat.lt_succ_of_le hlen_le⟩,
      fun i => ⟨l'.get i, (hmemSfin _).mpr (hl'S _ (List.get_mem _ _))⟩⟩, ?_⟩
    simpa [eval] using hl'prod
  have hfin_range : (Set.range eval).Finite := Set.finite_range eval
  exact (hfin_range.subset hsub).to_subtype

/-- In an FC-group, every element has a finite conjugacy class. -/
lemma conjugacyClass_finite_of_isFCGroup {G : Type*} [Group G] (hFC : IsFCGroup G) (g : G) :
    {y : G | ∃ h : G, h * g * h⁻¹ = y}.Finite := by
  have : (Subgroup.centralizer ({g} : Set G)).FiniteIndex := hFC g
  have : Finite (G ⧸ Subgroup.centralizer ({g} : Set G)) :=
    (Subgroup.centralizer ({g} : Set G)).finite_quotient_of_finiteIndex
  let φ : G ⧸ Subgroup.centralizer ({g} : Set G) → G :=
    Quotient.lift (fun h => h * g * h⁻¹) (fun a b hab => by
      have hc : a⁻¹ * b ∈ Subgroup.centralizer ({g} : Set G) :=
        QuotientGroup.leftRel_apply.mp hab
      have hcomm : g * (a⁻¹ * b) = (a⁻¹ * b) * g := hc g (Set.mem_singleton g)
      calc a * g * a⁻¹ = a * (g * (a⁻¹ * b)) * b⁻¹ := by group
        _ = a * ((a⁻¹ * b) * g) * b⁻¹ := by rw [hcomm]
        _ = b * g * b⁻¹ := by group)
  have hsub : {y : G | ∃ h : G, h * g * h⁻¹ = y} ⊆ Set.range φ := by
    rintro y ⟨h, rfl⟩
    exact ⟨QuotientGroup.mk h, rfl⟩
  exact (Set.finite_range φ).subset hsub

/-- In an FC-group, the centralizer of any finite subset has finite index. -/
lemma finiteIndex_centralizer_of_finite_of_isFCGroup {G : Type*} [Group G]
    (hFC : IsFCGroup G) {S : Set G} (hS : S.Finite) :
    (Subgroup.centralizer S).FiniteIndex := by
  have hEq : Subgroup.centralizer S = ⨅ s : S, Subgroup.centralizer ({(s : G)} : Set G) := by
    ext x
    simp [Subgroup.mem_centralizer_iff, Subgroup.mem_iInf]
  rw [hEq]
  have : Finite S := hS.to_subtype
  rw [Subgroup.finiteIndex_iff]
  exact Subgroup.index_iInf_ne_zero fun s => Subgroup.finiteIndex_iff.mp (hFC s.1)

/-- In an FC-group, every finitely generated subgroup has finite commutator subgroup. -/
lemma finite_commutator_of_fg_of_isFCGroup {G : Type*} [Group G]
    (hFC : IsFCGroup G) (H : Subgroup G) [Group.FG H] :
    Finite (_root_.commutator H) := by
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG (G := H)
  let S' : Set G := (H.subtype) '' (S : Set H)
  have hS'fin : S'.Finite := S.finite_toSet.image _
  have : (Subgroup.centralizer S').FiniteIndex :=
    finiteIndex_centralizer_of_finite_of_isFCGroup hFC hS'fin
  have hC_sub : ((Subgroup.centralizer S').subgroupOf H).FiniteIndex :=
    finiteIndex_comap H.subtype (Subgroup.centralizer S')
  have hC_le : (Subgroup.centralizer S').subgroupOf H ≤ Subgroup.center H := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hy : y ∈ Subgroup.closure (S : Set H) := by rw [hS]; trivial
    refine Subgroup.closure_induction
      (p := fun z _ => z * x = x * z) ?_ ?_ ?_ ?_ hy
    · intro s hs
      apply Subtype.ext
      exact hx (H.subtype s) ⟨s, hs, rfl⟩
    · simp
    · intro a b _ _ iha ihb
      calc (a * b) * x = a * (b * x) := mul_assoc _ _ _
        _ = a * (x * b) := by rw [ihb]
        _ = (a * x) * b := (mul_assoc _ _ _).symm
        _ = (x * a) * b := by rw [iha]
        _ = x * (a * b) := mul_assoc _ _ _
    · intro a _ iha
      calc a⁻¹ * x = a⁻¹ * (x * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * x) * a⁻¹ := by rw [← iha]
        _ = x * a⁻¹ := by group
  have hZ : (Subgroup.center H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := (Subgroup.centralizer S').subgroupOf H) hC_le
  exact schur_finite_commutator_of_finite_central_index H hZ

/-- In an FC-group, any finite set of elements of finite order is contained in a
finite normal subgroup of `G`. -/
lemma exists_finite_normal_subgroup_of_finite_periodic_of_isFCGroup {G : Type*} [Group G]
    (hFC : IsFCGroup G) {F : Set G} (hF : F.Finite) (hper : ∀ x ∈ F, IsOfFinOrder x) :
    ∃ (N : Subgroup G) (_ : N.Normal), Finite N ∧ F ⊆ (N : Set G) := by
  let U : Set G := ⋃ x ∈ F, {y : G | ∃ g : G, g * x * g⁻¹ = y}
  have hU_fin : U.Finite := hF.biUnion fun x _ => conjugacyClass_finite_of_isFCGroup hFC x
  have hU_norm : ∀ y ∈ U, ∀ g : G, g * y * g⁻¹ ∈ U := by
    intro y hy g
    simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq] at hy ⊢
    rcases hy with ⟨x, hxF, a, rfl⟩
    exact ⟨x, hxF, g * a, by group⟩
  have hU_per : ∀ y ∈ U, IsOfFinOrder y := by
    intro y hy
    simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq] at hy
    rcases hy with ⟨x, hxF, a, rfl⟩
    rcases isOfFinOrder_iff_pow_eq_one.mp (hper x hxF) with ⟨n, hn, hxn⟩
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [conj_pow, hxn]; group⟩
  have hN_fin : Finite (Subgroup.closure U) :=
    dietzmann_finite_closure_of_finite_normal_periodic_subset G U hU_fin hU_norm hU_per
  have hN_norm : (Subgroup.closure U).Normal := by
    constructor
    intro n hn g
    refine Subgroup.closure_induction
      (p := fun x _ => g * x * g⁻¹ ∈ Subgroup.closure U) ?_ ?_ ?_ ?_ hn
    · intro x hx; exact Subgroup.subset_closure (hU_norm x hx g)
    · simp
    · intro a b _ _ iha ihb
      have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [this]
      exact Subgroup.mul_mem _ iha ihb
    · intro a _ iha
      have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [this]
      exact Subgroup.inv_mem _ iha
  have hFU : F ⊆ (Subgroup.closure U : Set G) := by
    intro x hx
    exact Subgroup.subset_closure <| Set.mem_biUnion hx ⟨1, by simp⟩
  exact ⟨Subgroup.closure U, hN_norm, hN_fin, hFU⟩

/-- In an FC-group, every element of the commutator subgroup has finite order. -/
lemma isOfFinOrder_of_mem_commutator_of_isFCGroup {G : Type*} [Group G]
    (hFC : IsFCGroup G) {w : G} (hw : w ∈ _root_.commutator G) : IsOfFinOrder w := by
  have hex : ∃ F : Finset G,
      w ∈ (_root_.commutator (Subgroup.closure (F : Set G))).map
        (Subgroup.closure (F : Set G)).subtype := by
    classical
    change w ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ at hw
    rw [Subgroup.commutator_def] at hw
    refine Subgroup.closure_induction
      (p := fun x _ => ∃ F : Finset G,
        x ∈ (_root_.commutator (Subgroup.closure (F : Set G))).map
          (Subgroup.closure (F : Set G)).subtype)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨a, -, b, -, rfl⟩
      refine ⟨{a, b}, ?_⟩
      let H := Subgroup.closure (({a, b} : Finset G) : Set G)
      have ha : a ∈ H := Subgroup.subset_closure (by simp)
      have hb : b ∈ H := Subgroup.subset_closure (by simp)
      refine ⟨⁅(⟨a, ha⟩ : H), ⟨b, hb⟩⁆, Subgroup.commutator_mem_commutator trivial trivial, ?_⟩
      rfl
    · exact ⟨∅, Subgroup.one_mem _⟩
    · rintro x y _ _ ⟨F₁, hx⟩ ⟨F₂, hy⟩
      refine ⟨F₁ ∪ F₂, ?_⟩
      have hle : ∀ (A B : Finset G), A ⊆ B →
          (_root_.commutator (Subgroup.closure (A : Set G))).map
            (Subgroup.closure (A : Set G)).subtype ≤
          (_root_.commutator (Subgroup.closure (B : Set G))).map
            (Subgroup.closure (B : Set G)).subtype := by
        intro A B hAB
        have hsub : Subgroup.closure (A : Set G) ≤ Subgroup.closure (B : Set G) :=
          Subgroup.closure_mono (Finset.coe_subset.mpr hAB)
        have hcomm_map :
            Subgroup.map (Subgroup.inclusion hsub)
              (_root_.commutator (Subgroup.closure (A : Set G))) ≤
              _root_.commutator (Subgroup.closure (B : Set G)) := by
          change Subgroup.map (Subgroup.inclusion hsub)
            ⁅(⊤ : Subgroup (Subgroup.closure (A : Set G))), ⊤⁆ ≤ _
          rw [Subgroup.map_commutator]
          exact Subgroup.commutator_mono le_top le_top
        calc (_root_.commutator (Subgroup.closure (A : Set G))).map
                (Subgroup.closure (A : Set G)).subtype
            = (Subgroup.map (Subgroup.inclusion hsub)
                (_root_.commutator (Subgroup.closure (A : Set G)))).map
                (Subgroup.closure (B : Set G)).subtype := by
              rw [Subgroup.map_map]; rfl
          _ ≤ (_root_.commutator (Subgroup.closure (B : Set G))).map
                (Subgroup.closure (B : Set G)).subtype :=
              Subgroup.map_mono hcomm_map
      exact Subgroup.mul_mem _
        (hle F₁ (F₁ ∪ F₂) Finset.subset_union_left hx)
        (hle F₂ (F₁ ∪ F₂) Finset.subset_union_right hy)
    · rintro x _ ⟨F, hx⟩
      exact ⟨F, Subgroup.inv_mem _ hx⟩
  obtain ⟨F, ⟨u, hu, rfl⟩⟩ := hex
  have : Group.FG (Subgroup.closure (F : Set G)) := by
    have : Finite (F : Set G) := F.finite_toSet.to_subtype
    exact Group.closure_finite_fg (F : Set G)
  have : Finite (_root_.commutator (Subgroup.closure (F : Set G))) :=
    finite_commutator_of_fg_of_isFCGroup hFC _
  have hu_fin : IsOfFinOrder (⟨u, hu⟩ : _root_.commutator (Subgroup.closure (F : Set G))) :=
    isOfFinOrder_of_finite _
  rw [isOfFinOrder_iff_pow_eq_one] at hu_fin ⊢
  rcases hu_fin with ⟨n, hn, hpow⟩
  refine ⟨n, hn, ?_⟩
  have := congrArg (fun z : _root_.commutator (Subgroup.closure (F : Set G)) => ((z : _ ) : G)) hpow
  simpa using this

/-- **B. H. Neumann's FC-Group Structure Theorem** (B. H. Neumann 1951; Robinson 1996,
Theorem 14.5.9). -/
theorem fc_group_torsion_and_commutator_structure :
    Claim.fc_group_torsion_and_commutator_structure := by
  intro G _ hFC
  -- Part 1: `G ⧸ Z(G)` is periodic (`IsMulTorsion`).
  have hQ_torsion : IsMulTorsion (G ⧸ Subgroup.center G) := by
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      have : (Subgroup.centralizer ({g} : Set G)).FiniteIndex := hFC g
      have : Finite (G ⧸ Subgroup.centralizer ({g} : Set G)) :=
        (Subgroup.centralizer ({g} : Set G)).finite_quotient_of_finiteIndex
      let φ : G ⧸ Subgroup.centralizer ({g} : Set G) → G :=
        Quotient.lift (fun h => ⁅h, g⁆) (fun a b hab => by
          have hc : a⁻¹ * b ∈ Subgroup.centralizer ({g} : Set G) :=
            QuotientGroup.leftRel_apply.mp hab
          have hcomm : g * (a⁻¹ * b) = (a⁻¹ * b) * g := hc g (Set.mem_singleton g)
          simp only [commutatorElement_def]
          calc a * g * a⁻¹ * g⁻¹ = a * (g * (a⁻¹ * b)) * b⁻¹ * g⁻¹ := by group
            _ = a * ((a⁻¹ * b) * g) * b⁻¹ * g⁻¹ := by rw [hcomm]
            _ = b * g * b⁻¹ * g⁻¹ := by group)
      let Sg : Set G := {w : G | ∃ h : G, ⁅h, g⁆ = w}
      have hSg_fin : Sg.Finite := (Set.finite_range φ).subset (by
        rintro w ⟨h, rfl⟩; exact ⟨QuotientGroup.mk h, rfl⟩)
      have hSg_per : ∀ w ∈ Sg, IsOfFinOrder w := by
        rintro w ⟨h, rfl⟩
        exact isOfFinOrder_of_mem_commutator_of_isFCGroup hFC
          (Subgroup.commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤) trivial trivial)
      obtain ⟨D, hD_norm, hD_fin, hSg_D⟩ :=
        exists_finite_normal_subgroup_of_finite_periodic_of_isFCGroup hFC hSg_fin hSg_per
      have : Finite (D : Set G) := hD_fin
      have hCD_finIdx : (Subgroup.centralizer (D : Set G)).FiniteIndex :=
        finiteIndex_centralizer_of_finite_of_isFCGroup hFC (Set.toFinite (D : Set G))
      have hCD_norm : (Subgroup.centralizer (D : Set G)).Normal := by
        constructor
        intro c hc a d hd
        have had : a⁻¹ * d * a ∈ D := by
          simpa [inv_inv] using hD_norm.conj_mem d hd a⁻¹
        have hcomm := hc (a⁻¹ * d * a) had
        calc d * (a * c * a⁻¹) = a * ((a⁻¹ * d * a) * c) * a⁻¹ := by group
          _ = a * (c * (a⁻¹ * d * a)) * a⁻¹ := by rw [hcomm]
          _ = a * c * a⁻¹ * d := by group
      let e : ℕ := (Subgroup.centralizer (D : Set G)).index
      have he_pos : 0 < e := Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp hCD_finIdx)
      have hge_C : g ^ e ∈ Subgroup.centralizer (D : Set G) := by
        have : Finite (G ⧸ Subgroup.centralizer (D : Set G)) :=
          (Subgroup.centralizer (D : Set G)).finite_quotient_of_finiteIndex
        let _ : Fintype (G ⧸ Subgroup.centralizer (D : Set G)) := Fintype.ofFinite _
        have hqpow : (QuotientGroup.mk (s := Subgroup.centralizer (D : Set G)) g) ^ e = 1 := by
          change (QuotientGroup.mk g) ^ Nat.card (G ⧸ Subgroup.centralizer (D : Set G)) = 1
          rw [Nat.card_eq_fintype_card]
          exact pow_card_eq_one
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqpow
        exact hqpow
      let g' : G := g ^ e
      let k : ℕ := Nat.card D
      have hk_pos : 0 < k := Nat.card_pos
      have hcomm_D : ∀ h : G, ⁅h, g'⁆ ∈ D := by
        intro h
        have hq_comm : QuotientGroup.mk (s := D) (h * g * h⁻¹) = QuotientGroup.mk (s := D) g := by
          rw [QuotientGroup.eq]
          have hhg : ⁅h, g⁆ ∈ D := hSg_D ⟨h, rfl⟩
          have heq : (h * g * h⁻¹)⁻¹ * g =
              (h * g * h⁻¹)⁻¹ * (⁅h, g⁆)⁻¹ * ((h * g * h⁻¹)⁻¹)⁻¹ := by
            simp [commutatorElement_def]; group
          rw [heq]
          exact hD_norm.conj_mem _ (D.inv_mem hhg) _
        have hq_pow : QuotientGroup.mk (s := D) (h * g' * h⁻¹) = QuotientGroup.mk (s := D) g' := by
          dsimp only [g']
          rw [← conj_pow, QuotientGroup.mk_pow, hq_comm, ← QuotientGroup.mk_pow]
        have hmem : (h * g' * h⁻¹)⁻¹ * g' ∈ D := QuotientGroup.eq.mp hq_pow
        have hinv : g'⁻¹ * (h * g' * h⁻¹) ∈ D := by
          simpa [mul_assoc] using D.inv_mem hmem
        have hconj := hD_norm.conj_mem _ hinv (h * g' * h⁻¹)
        have heq2 : (h * g' * h⁻¹) * (g'⁻¹ * (h * g' * h⁻¹)) * (h * g' * h⁻¹)⁻¹ = ⁅h, g'⁆ := by
          simp [commutatorElement_def]; group
        rwa [heq2] at hconj
      have hpow_center : g ^ (e * k) ∈ Subgroup.center G := by
        rw [Subgroup.mem_center_iff]
        intro h
        have hmul : h * g' * h⁻¹ = ⁅h, g'⁆ * g' := by simp [commutatorElement_def]
        have hcomm_dg : Commute ⁅h, g'⁆ g' := hge_C ⁅h, g'⁆ (hcomm_D h)
        have hd_pow : ⁅h, g'⁆ ^ k = 1 := by
          let _ : Fintype D := Fintype.ofFinite D
          have hDpow : (⟨⁅h, g'⁆, hcomm_D h⟩ : D) ^ k = 1 := by
            dsimp only [k]
            rw [Nat.card_eq_fintype_card]
            exact pow_card_eq_one
          simpa using congrArg Subtype.val hDpow
        have hconj : h * g ^ (e * k) * h⁻¹ = g ^ (e * k) := by
          rw [pow_mul, ← conj_pow]
          change (h * g' * h⁻¹) ^ k = g' ^ k
          rw [hmul, hcomm_dg.mul_pow, hd_pow, one_mul]
        calc h * g ^ (e * k) = (h * g ^ (e * k) * h⁻¹) * h := by group
          _ = g ^ (e * k) * h := by rw [hconj]
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨e * k, Nat.mul_pos he_pos hk_pos, ?_⟩
      change (QuotientGroup.mk (s := Subgroup.center G) g) ^ (e * k) = 1
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hpow_center
  -- Part 2: Build the characteristic locally finite torsion subgroup `T`.
  let T : Subgroup G :=
    { carrier := {g : G | IsOfFinOrder g}
      one_mem' := isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩
      mul_mem' := by
        intro a b ha hb
        change IsOfFinOrder (a * b)
        obtain ⟨N, _, hN_fin, hsub⟩ :=
          exists_finite_normal_subgroup_of_finite_periodic_of_isFCGroup hFC
            (Set.toFinite ({a, b} : Set G)) (by
              intro x hx
              rcases hx with rfl | rfl
              · exact ha
              · exact hb)
        have habN : a * b ∈ N := N.mul_mem (hsub (by simp)) (hsub (by simp))
        have hfin : IsOfFinOrder (⟨a * b, habN⟩ : N) := isOfFinOrder_of_finite _
        rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
        rcases hfin with ⟨n, hn, hpow⟩
        exact ⟨n, hn, by simpa using congrArg Subtype.val hpow⟩
      inv_mem' := fun {a} ha => ha.inv }
  have hT_char : T.Characteristic := by
    rw [Subgroup.characteristic_iff_le_comap]
    intro e g hg
    change IsOfFinOrder g at hg
    change IsOfFinOrder (e g)
    rw [isOfFinOrder_iff_pow_eq_one] at hg ⊢
    rcases hg with ⟨n, hn, hpow⟩
    exact ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩
  have hT_locfin : IsLocallyFinite T := by
    intro K hK
    obtain ⟨S, hS⟩ := Group.exists_of_isMulFG (G := K)
    let F : Set G := (T.subtype.comp K.subtype) '' (S : Set K)
    have hF_fin : F.Finite := S.finite_toSet.image _
    have hF_per : ∀ x ∈ F, IsOfFinOrder x := by
      rintro _ ⟨s, _, rfl⟩
      exact s.1.2
    obtain ⟨N, _, hN_fin, hFN⟩ :=
      exists_finite_normal_subgroup_of_finite_periodic_of_isFCGroup hFC hF_fin hF_per
    have hK_N : ∀ x : K, ((x : T) : G) ∈ N := by
      intro x
      have hx : x ∈ Subgroup.closure (S : Set K) := by rw [hS]; trivial
      refine Subgroup.closure_induction (G := K)
        (p := fun z _ => ((z : T) : G) ∈ N) ?_ ?_ ?_ ?_ hx
      · intro s hs; exact hFN ⟨s, hs, rfl⟩
      · exact N.one_mem
      · intro a b _ _ iha ihb; exact N.mul_mem iha ihb
      · intro a _ iha; exact N.inv_mem iha
    let ι : K → N := fun x => ⟨((x : T) : G), hK_N x⟩
    have hι : Function.Injective ι := fun x y hxy =>
      Subtype.ext <| Subtype.ext <| congrArg (fun z : N => (z : G)) hxy
    exact Finite.of_injective ι hι
  have hcomm_T : _root_.commutator G ≤ T := fun w hw =>
    isOfFinOrder_of_mem_commutator_of_isFCGroup hFC hw
  have hQT_comm : IsMulCommutative (G ⧸ T) := by
    refine ⟨⟨fun x y => ?_⟩⟩
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        change QuotientGroup.mk (s := T) (a * b) = QuotientGroup.mk (s := T) (b * a)
        rw [QuotientGroup.eq]
        have hmem : ⁅b⁻¹, a⁻¹⁆ ∈ T :=
          hcomm_T (Subgroup.commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤) trivial trivial)
        have heq : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
          simp [commutatorElement_def]; group
        rwa [heq]
  have hQT_tf : IsMulTorsionFree (G ⧸ T) := by
    refine ⟨fun {n} hn {x y} _ hpow => ?_⟩
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        change QuotientGroup.mk (s := T) a = QuotientGroup.mk (s := T) b
        rw [QuotientGroup.eq]
        have hq : (QuotientGroup.mk (s := T) (a⁻¹ * b)) ^ n = 1 := by
          have hc : Commute (QuotientGroup.mk (s := T) a)⁻¹ (QuotientGroup.mk (s := T) b) :=
            hQT_comm.is_comm.comm _ _
          change (QuotientGroup.mk (s := T) a⁻¹ * QuotientGroup.mk (s := T) b) ^ n = 1
          rw [QuotientGroup.mk_inv, hc.mul_pow, inv_pow]
          have hpow' : (QuotientGroup.mk (s := T) a) ^ n = (QuotientGroup.mk (s := T) b) ^ n := hpow
          rw [hpow', inv_mul_cancel]
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
        have hfin : IsOfFinOrder ((a⁻¹ * b) ^ n) := hq
        rw [isOfFinOrder_iff_pow_eq_one] at hfin
        rcases hfin with ⟨m, hm, hpm⟩
        rw [← pow_mul] at hpm
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n * m, Nat.mul_pos (Nat.pos_of_ne_zero hn) hm, hpm⟩
  exact ⟨hQ_torsion, T, hT_char, fun _ => Iff.rfl, hT_locfin, hcomm_T, hQT_tf, hQT_comm⟩

end TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof
