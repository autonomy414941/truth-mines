/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Statement
import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof.SchurBaer
import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof.DietzmannFC

import Mathlib.Algebra.Group.Commutator

set_option autoImplicit false

/-!
# Proof of B. H. Neumann's BFC Theorem

This file establishes B. H. Neumann's BFC Theorem (B. H. Neumann 1954;
Robinson 1996, Theorem 14.5.11): a group `G` has finite commutator subgroup
`[G, G]` if and only if the conjugacy class sizes `[G : C_G(g)]` are uniformly
bounded by a finite natural number `n`.
-/

public section

namespace TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof

open Subgroup
open scoped commutatorElement

/-- **B. H. Neumann's BFC Theorem** (B. H. Neumann 1954; Robinson 1996,
Theorem 14.5.11). -/
theorem neumann_bfc_theorem : Claim.neumann_bfc_theorem := by
  intro G _
  constructor
  · -- Forward direction: `Finite [G, G] → uniform bound n = |[G, G]|`.
    intro hfin
    refine ⟨Nat.card (_root_.commutator G), fun g => ?_⟩
    let ψ : G ⧸ Subgroup.centralizer ({g} : Set G) → _root_.commutator G :=
      Quotient.lift
        (fun h => ⟨⁅h, g⁆,
          Subgroup.commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤) trivial trivial⟩)
        (fun a b hab => by
          apply Subtype.ext
          have hc : a⁻¹ * b ∈ Subgroup.centralizer ({g} : Set G) :=
            QuotientGroup.leftRel_apply.mp hab
          have hcomm : g * (a⁻¹ * b) = (a⁻¹ * b) * g := hc g (Set.mem_singleton g)
          simp only [commutatorElement_def]
          calc a * g * a⁻¹ * g⁻¹ = a * (g * (a⁻¹ * b)) * b⁻¹ * g⁻¹ := by group
            _ = a * ((a⁻¹ * b) * g) * b⁻¹ * g⁻¹ := by rw [hcomm]
            _ = b * g * b⁻¹ * g⁻¹ := by group)
    have hψ_inj : Function.Injective ψ := by
      intro x y hxy
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b =>
          apply Quotient.sound
          change (QuotientGroup.leftRel (Subgroup.centralizer ({g} : Set G))) a b
          rw [QuotientGroup.leftRel_apply]
          intro z hz
          rw [Set.mem_singleton_iff.mp hz]
          have hval : ⁅a, g⁆ = ⁅b, g⁆ := congrArg Subtype.val hxy
          have hconj : a * g * a⁻¹ = b * g * b⁻¹ := by
            simp only [commutatorElement_def] at hval
            exact mul_right_cancel hval
          calc g * (a⁻¹ * b) = a⁻¹ * (a * g * a⁻¹) * b := by group
            _ = a⁻¹ * (b * g * b⁻¹) * b := by rw [hconj]
            _ = a⁻¹ * b * g := by group
    have : Finite (G ⧸ Subgroup.centralizer ({g} : Set G)) := Finite.of_injective ψ hψ_inj
    refine ⟨Subgroup.finiteIndex_of_finite_quotient, ?_⟩
    change Nat.card (G ⧸ Subgroup.centralizer ({g} : Set G)) ≤ Nat.card (_root_.commutator G)
    exact Nat.card_le_card_of_injective ψ hψ_inj
  · -- Backward direction: uniform bound `n` on `[G : C_G(g)]` implies `Finite [G, G]`.
    rintro ⟨n, hbound⟩
    have hFC : IsFCGroup G := fun g => (hbound g).1
    -- Pick `a : G` realizing the maximum conjugacy class size `m ≤ n`.
    classical
    let m : ℕ := Nat.findGreatest (fun k => ∃ g : G, (Subgroup.centralizer ({g} : Set G)).index = k) n
    have h1_idx : (Subgroup.centralizer ({(1 : G)} : Set G)).index = 1 := by
      rw [show Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ by
        ext x; simp [Subgroup.mem_centralizer_iff], Subgroup.index_top]
    have h1_le : 1 ≤ n := h1_idx ▸ (hbound 1).2
    have hm_spec : ∃ a : G, (Subgroup.centralizer ({a} : Set G)).index = m :=
      Nat.findGreatest_spec (P := fun k => ∃ g : G, (Subgroup.centralizer ({g} : Set G)).index = k) (m := 1) h1_le ⟨1, h1_idx⟩
    obtain ⟨a, ha_idx⟩ := hm_spec
    have hm_max : ∀ g : G, (Subgroup.centralizer ({g} : Set G)).index ≤ m := fun g =>
      Nat.le_findGreatest (hbound g).2 ⟨g, rfl⟩
    -- Build finitely generated `H = ⟨a, rep(q)⟩` for coset reps of `C_G(a)`.
    have : (Subgroup.centralizer ({a} : Set G)).FiniteIndex := hFC a
    let Q := G ⧸ Subgroup.centralizer ({a} : Set G)
    have : Finite Q := (Subgroup.centralizer ({a} : Set G)).finite_quotient_of_finiteIndex
    let rep : Q → G := fun q => Quotient.out q
    have hrep_inj : Function.Injective (fun q : Q => rep q * a * (rep q)⁻¹) := by
      intro q₁ q₂ hq
      dsimp only at hq
      have hc : (rep q₁)⁻¹ * rep q₂ ∈ Subgroup.centralizer ({a} : Set G) := by
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        calc a * ((rep q₁)⁻¹ * rep q₂) = (rep q₁)⁻¹ * (rep q₁ * a * (rep q₁)⁻¹) * rep q₂ := by group
          _ = (rep q₁)⁻¹ * (rep q₂ * a * (rep q₂)⁻¹) * rep q₂ := by rw [hq]
          _ = (rep q₁)⁻¹ * rep q₂ * a := by group
      have hmk : QuotientGroup.mk (s := Subgroup.centralizer ({a} : Set G)) (rep q₁) =
          QuotientGroup.mk (s := Subgroup.centralizer ({a} : Set G)) (rep q₂) :=
        QuotientGroup.eq.mpr hc
      simpa [rep] using hmk
    let S : Set G := insert a (Set.range rep)
    have hS_fin : S.Finite := (Set.finite_range rep).insert a
    let H : Subgroup G := Subgroup.closure S
    have : Group.FG H := by
      have : Finite S := hS_fin.to_subtype
      exact Group.closure_finite_fg S
    have hHcomm_fin : Finite (_root_.commutator H) :=
      finite_commutator_of_fg_of_isFCGroup hFC H
    -- Embed `[H, H]` into a finite normal subgroup `N₀ ◁ G` via Dietzmann's Lemma.
    let N₁ : Set G := ((_root_.commutator H).map H.subtype : Set G)
    have hN₁_fin : N₁.Finite := by
      have : Finite ((_root_.commutator H).map H.subtype) :=
        Finite.of_surjective
          (fun x : _root_.commutator H =>
            (⟨((x : H) : G), ⟨x.1, x.2, rfl⟩⟩ : (_root_.commutator H).map H.subtype))
          (by rintro ⟨y, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
      exact Set.toFinite N₁
    have hN₁_per : ∀ w ∈ N₁, IsOfFinOrder w := by
      rintro _ ⟨x, hx, rfl⟩
      have hxG : (x : G) ∈ _root_.commutator G := by
        have hle : (_root_.commutator H).map H.subtype ≤ _root_.commutator G := by
          change Subgroup.map H.subtype ⁅(⊤ : Subgroup H), ⊤⁆ ≤ ⁅(⊤ : Subgroup G), ⊤⁆
          rw [Subgroup.map_commutator]
          exact Subgroup.commutator_mono le_top le_top
        exact hle ⟨x, hx, rfl⟩
      exact isOfFinOrder_of_mem_commutator_of_isFCGroup hFC hxG
    obtain ⟨N₀, hN₀_norm, hN₀_fin, hN₁_sub⟩ :=
      exists_finite_normal_subgroup_of_finite_periodic_of_isFCGroup hFC hN₁_fin hN₁_per
    -- Take `C = C_G(S)` (finite index in `G`) and show `[G, C] ≤ N₀`.
    let C : Subgroup G := Subgroup.centralizer S
    have hC_finIdx : C.FiniteIndex := finiteIndex_centralizer_of_finite_of_isFCGroup hFC hS_fin
    have hcomm_C_N₀ : ∀ c ∈ C, ∀ x : G, ⁅x, c⁆ ∈ N₀ := by
      intro c hc x
      let b : G := a * c
      have : (Subgroup.centralizer ({b} : Set G)).FiniteIndex := hFC b
      have : Finite (G ⧸ Subgroup.centralizer ({b} : Set G)) :=
        (Subgroup.centralizer ({b} : Set G)).finite_quotient_of_finiteIndex
      let f : Q → G ⧸ Subgroup.centralizer ({b} : Set G) := fun q => QuotientGroup.mk (rep q)
      have hconj_b : ∀ q : Q, rep q * b * (rep q)⁻¹ = rep q * a * (rep q)⁻¹ * c := by
        intro q
        have hcq : rep q * c = c * rep q := hc (rep q) (Set.mem_insert_of_mem a ⟨q, rfl⟩)
        calc rep q * (a * c) * (rep q)⁻¹ = rep q * a * (c * (rep q)⁻¹) := by group
          _ = rep q * a * ((rep q)⁻¹ * c) := by
            have : c * (rep q)⁻¹ = (rep q)⁻¹ * c := by
              calc c * (rep q)⁻¹ = (rep q)⁻¹ * (rep q * c) * (rep q)⁻¹ := by group
                _ = (rep q)⁻¹ * (c * rep q) * (rep q)⁻¹ := by rw [hcq]
                _ = (rep q)⁻¹ * c := by group
            rw [this]
          _ = rep q * a * (rep q)⁻¹ * c := by group
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ hq
        dsimp only [f] at hq
        have hcb : (rep q₁)⁻¹ * rep q₂ ∈ Subgroup.centralizer ({b} : Set G) :=
          QuotientGroup.eq.mp hq
        have hcomm : b * ((rep q₁)⁻¹ * rep q₂) = (rep q₁)⁻¹ * rep q₂ * b :=
          hcb b (Set.mem_singleton b)
        have hconj_eq : rep q₁ * b * (rep q₁)⁻¹ = rep q₂ * b * (rep q₂)⁻¹ := by
          calc rep q₁ * b * (rep q₁)⁻¹ = rep q₁ * (b * ((rep q₁)⁻¹ * rep q₂)) * (rep q₂)⁻¹ := by group
            _ = rep q₁ * ((rep q₁)⁻¹ * rep q₂ * b) * (rep q₂)⁻¹ := by rw [hcomm]
            _ = rep q₂ * b * (rep q₂)⁻¹ := by group
        rw [hconj_b q₁, hconj_b q₂] at hconj_eq
        exact hrep_inj (mul_right_cancel hconj_eq)
      have hcard_le : Nat.card (G ⧸ Subgroup.centralizer ({b} : Set G)) ≤ Nat.card Q := by
        change (Subgroup.centralizer ({b} : Set G)).index ≤ (Subgroup.centralizer ({a} : Set G)).index
        rw [ha_idx]
        exact hm_max b
      have hf_surj : Function.Surjective f := by
        classical
        let _ : Fintype Q := Fintype.ofFinite Q
        let _ : Fintype (G ⧸ Subgroup.centralizer ({b} : Set G)) := Fintype.ofFinite _
        have hcard_eq : Fintype.card Q = Fintype.card (G ⧸ Subgroup.centralizer ({b} : Set G)) := by
          have h1 := Fintype.card_le_of_injective f hf_inj
          have h2 : Fintype.card (G ⧸ Subgroup.centralizer ({b} : Set G)) ≤ Fintype.card Q := by
            simpa [Nat.card_eq_fintype_card] using hcard_le
          omega
        exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
      obtain ⟨q₁, hq₁⟩ := hf_surj (QuotientGroup.mk x)
      have hx_b : x * b * x⁻¹ = rep q₁ * a * (rep q₁)⁻¹ * c := by
        have hcb : (rep q₁)⁻¹ * x ∈ Subgroup.centralizer ({b} : Set G) :=
          QuotientGroup.eq.mp hq₁
        have hcomm := hcb b (Set.mem_singleton b)
        rw [← hconj_b q₁]
        calc x * b * x⁻¹ = rep q₁ * ((rep q₁)⁻¹ * x * b) * x⁻¹ := by group
          _ = rep q₁ * (b * ((rep q₁)⁻¹ * x)) * x⁻¹ := by rw [← hcomm]
          _ = rep q₁ * b * (rep q₁)⁻¹ := by group
      let q₂ : Q := QuotientGroup.mk x
      have hx_a : x * a * x⁻¹ = rep q₂ * a * (rep q₂)⁻¹ := by
        have hca : (rep q₂)⁻¹ * x ∈ Subgroup.centralizer ({a} : Set G) :=
          QuotientGroup.eq.mp (by simp [rep, q₂])
        have hcomm := hca a (Set.mem_singleton a)
        calc x * a * x⁻¹ = rep q₂ * ((rep q₂)⁻¹ * x * a) * x⁻¹ := by group
          _ = rep q₂ * (a * ((rep q₂)⁻¹ * x)) * x⁻¹ := by rw [← hcomm]
          _ = rep q₂ * a * (rep q₂)⁻¹ := by group
      have hcomm_eq : ⁅x, c⁆ = (rep q₂ * a⁻¹ * (rep q₂)⁻¹) * (rep q₁ * a * (rep q₁)⁻¹) := by
        have hxc : x * c * x⁻¹ = (x * a * x⁻¹)⁻¹ * (x * b * x⁻¹) := by
          dsimp only [b]; group
        calc ⁅x, c⁆ = (x * c * x⁻¹) * c⁻¹ := by simp [commutatorElement_def]
          _ = (x * a * x⁻¹)⁻¹ * (x * b * x⁻¹) * c⁻¹ := by rw [hxc]
          _ = (rep q₂ * a * (rep q₂)⁻¹)⁻¹ * (rep q₁ * a * (rep q₁)⁻¹ * c) * c⁻¹ := by
            rw [hx_a, hx_b]
          _ = (rep q₂ * a⁻¹ * (rep q₂)⁻¹) * (rep q₁ * a * (rep q₁)⁻¹) := by group
      -- Express the RHS inside `(_root_.commutator H).map H.subtype`.
      let aH : H := ⟨a, Subgroup.subset_closure (Set.mem_insert a _)⟩
      let g₁H : H := ⟨rep q₁, Subgroup.subset_closure (Set.mem_insert_of_mem a ⟨q₁, rfl⟩)⟩
      let g₂H : H := ⟨rep q₂, Subgroup.subset_closure (Set.mem_insert_of_mem a ⟨q₂, rfl⟩)⟩
      let wH : H := ⁅g₂H, aH⁻¹⁆ * (aH⁻¹ * ⁅g₁H, aH⁆ * aH)
      have hwH_mem : wH ∈ _root_.commutator H := by
        have h1 : ⁅g₂H, aH⁻¹⁆ ∈ _root_.commutator H :=
          Subgroup.commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤) trivial trivial
        have h2 : ⁅g₁H, aH⁆ ∈ _root_.commutator H :=
          Subgroup.commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤) trivial trivial
        have h3 : aH⁻¹ * ⁅g₁H, aH⁆ * aH ∈ _root_.commutator H := by
          simpa [inv_inv] using
            (inferInstance : (_root_.commutator H).Normal).conj_mem _ h2 aH⁻¹
        exact (_root_.commutator H).mul_mem h1 h3
      have hwH_val : (wH : G) = ⁅x, c⁆ := by
        rw [hcomm_eq]
        simp only [wH, aH, g₁H, g₂H, Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def]
        group
      exact hN₁_sub ⟨wH, hwH_mem, hwH_val⟩
    -- Quotient by `N₀`: `C` maps into `Z(G / N₀)`, so `[G / N₀, G / N₀]` is finite by Schur.
    let π := QuotientGroup.mk' N₀
    have hC_center : C.map π ≤ Subgroup.center (G ⧸ N₀) := by
      rintro _ ⟨c, hc, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro q
      induction q using Quotient.inductionOn with
      | h x =>
        change QuotientGroup.mk (s := N₀) (x * c) = QuotientGroup.mk (s := N₀) (c * x)
        rw [QuotientGroup.eq]
        have hmem : ⁅x, c⁆ ∈ N₀ := hcomm_C_N₀ c hc x
        have heq : (x * c)⁻¹ * (c * x) = (x * c)⁻¹ * (⁅x, c⁆)⁻¹ * (x * c) := by
          simp [commutatorElement_def]; group
        rw [heq]
        exact hN₀_norm.conj_mem' _ (N₀.inv_mem hmem) _
    have hCmap_finIdx : (C.map π).FiniteIndex := by
      rw [Subgroup.finiteIndex_iff]
      intro h0
      have hdvd := Subgroup.index_map_dvd (H := C) (QuotientGroup.mk'_surjective N₀)
      rw [h0, zero_dvd_iff] at hdvd
      exact Subgroup.finiteIndex_iff.mp hC_finIdx hdvd
    have hZ_finIdx : (Subgroup.center (G ⧸ N₀)).FiniteIndex :=
      Subgroup.finiteIndex_of_le (H := C.map π) hC_center
    have hQcomm_fin : Finite (_root_.commutator (G ⧸ N₀)) :=
      schur_finite_commutator_of_finite_central_index (G ⧸ N₀) hZ_finIdx
    have hcomm_map : (_root_.commutator G).map π = _root_.commutator (G ⧸ N₀) := by
      change Subgroup.map π ⁅(⊤ : Subgroup G), ⊤⁆ = ⁅(⊤ : Subgroup (G ⧸ N₀)), ⊤⁆
      rw [Subgroup.map_commutator, Subgroup.map_top,
        MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N₀)]
    let f : _root_.commutator G →* _root_.commutator (G ⧸ N₀) :=
      (π.comp (_root_.commutator G).subtype).codRestrict (_root_.commutator (G ⧸ N₀)) (fun x => by
        rw [← hcomm_map]; exact ⟨x.1, x.2, rfl⟩)
    have hf_ker_fin : Finite f.ker := by
      let ι : f.ker → N₀ := fun x => ⟨((x : _root_.commutator G) : G), by
        have hx : f x.1 = 1 := x.2
        have hx' : π ((x : _root_.commutator G) : G) = 1 := congrArg Subtype.val hx
        exact (QuotientGroup.eq_one_iff _).mp hx'⟩
      have hι : Function.Injective ι := fun x y hxy =>
        Subtype.ext <| Subtype.ext <| congrArg (fun z : N₀ => (z : G)) hxy
      exact Finite.of_injective ι hι
    have hf_ker_finIdx : f.ker.FiniteIndex := by
      have : Finite f.range := inferInstance
      have : Finite (_root_.commutator G ⧸ f.ker) :=
        Finite.of_equiv f.range (QuotientGroup.quotientKerEquivRange f).symm.toEquiv
      exact Subgroup.finiteIndex_of_finite_quotient
    exact finite_of_finite_subgroup_of_finiteIndex f.ker

end TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof
