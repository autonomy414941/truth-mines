/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Solvable
public import TruthMines.Core.GroupTheory.HallSubgroups.Basic

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Philip Hall's Existence, Conjugacy, and Containment Theorem

This file proves Philip Hall's theorem (P. Hall, *A note on soluble groups*, J. London Math. Soc.
3 (1928), 98–105; D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., GTM 80, §9.1
Theorem 9.1.7; I. M. Isaacs, *Finite Group Theory*, GSM 92, Ch. 3 Theorem 3.13):

For every finite solvable group `G` and every set of primes `π : Set ℕ`:
1. **Existence** (`exists_isHallSubgroup_of_isSolvable`): `G` has a Hall `π`-subgroup.
2. **Conjugacy** (`exists_conj_eq_of_isHallSubgroup_of_isSolvable`): any two Hall `π`-subgroups
   of `G` are conjugate in `G`.
3. **Containment** (`exists_le_isHallSubgroup_of_isSolvable`,
   `exists_le_conj_of_isPiGroup_of_isHallSubgroup_of_isSolvable`): every `π`-subgroup of `G` is
   contained in a conjugate of any Hall `π`-subgroup of `G`.

The proof builds directly on Mathlib's Schur–Zassenhaus theorem
(`Subgroup.exists_right_complement'_of_coprime`) and its abelian transversal quotient action
(`Subgroup.exists_smul_eq`, `Subgroup.isComplement'_stabilizer_of_coprime`), from which we first
derive conjugacy of complements to an abelian normal subgroup of coprime order and index
(`exists_conj_eq_of_isComplement'_of_isMulCommutative`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace TruthMines.Core.GroupTheory.HallSubgroups

section AbelianSchurZassenhausConjugacy

/-- If `N` is a normal subgroup of `G` with `N ⊓ K = ⊥` and `N ⊔ K = ⊤`, then `K` is a right
complement of `N` (`Subgroup.IsComplement' N K`). -/
theorem isComplement'_of_normal_of_inf_eq_bot_of_sup_eq_top {G : Type*} [Group G]
    {N K : Subgroup G} [N.Normal] (hinf : N ⊓ K = ⊥) (hsup : N ⊔ K = ⊤) :
    Subgroup.IsComplement' N K := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique]
  intro g
  have hmem : g⁻¹ ∈ (K : Set G) * (N : Set G) := by
    rw [← Subgroup.mul_normal K N]
    show g⁻¹ ∈ K ⊔ N
    rw [sup_comm, hsup]
    exact Subgroup.mem_top _
  obtain ⟨k, hk, n, hn, hkn⟩ := Set.mem_mul.mp hmem
  refine ⟨(⟨n⁻¹, N.inv_mem hn⟩, ⟨k⁻¹, K.inv_mem hk⟩), ?_, ?_⟩
  · change n⁻¹ * k⁻¹ = g
    rw [← mul_inv_rev, hkn, inv_inv]
  · rintro ⟨⟨n', hn'⟩, ⟨k', hk'⟩⟩ heq
    change n' * k' = g at heq
    have h1 : n⁻¹ * k⁻¹ = g := by rw [← mul_inv_rev, hkn, inv_inv]
    have h2 : n * n' = k⁻¹ * k'⁻¹ := by
      have : n' * k' = n⁻¹ * k⁻¹ := heq.trans h1.symm
      calc
        n * n' = n * (n' * k') * k'⁻¹ := by group
        _ = n * (n⁻¹ * k⁻¹) * k'⁻¹ := by rw [this]
        _ = k⁻¹ * k'⁻¹ := by group
    have hmem_inf : n * n' ∈ N ⊓ K :=
      ⟨N.mul_mem hn hn', h2 ▸ K.mul_mem (K.inv_mem hk) (K.inv_mem hk')⟩
    rw [hinf, Subgroup.mem_bot] at hmem_inf
    have hn_eq : n' = n⁻¹ := by
      calc
        n' = n⁻¹ * (n * n') := by group
        _ = n⁻¹ * 1 := by rw [hmem_inf]
        _ = n⁻¹ := mul_one _
    have hk_eq : k' = k⁻¹ := by
      have h3 : k⁻¹ * k'⁻¹ = 1 := h2.symm.trans hmem_inf
      calc
        k' = (k⁻¹ * k'⁻¹)⁻¹ * k⁻¹ := by group
        _ = 1⁻¹ * k⁻¹ := by rw [h3]
        _ = k⁻¹ := by simp
    exact Prod.ext (Subtype.ext hn_eq) (Subtype.ext hk_eq)

/-- **Abelian Schur–Zassenhaus Conjugacy**: If `N` is an abelian normal subgroup of `G` of finite
index with `Nat.Coprime (Nat.card N) N.index`, then any two complements `K₁, K₂` of `N` are
conjugate by an element of `N`. -/
theorem exists_conj_eq_of_isComplement'_of_isMulCommutative {G : Type*} [Group G]
    {N K₁ K₂ : Subgroup G} [N.Normal] [IsMulCommutative N] [N.FiniteIndex]
    (hN : Nat.Coprime (Nat.card N) N.index)
    (hK₁ : Subgroup.IsComplement' N K₁) (hK₂ : Subgroup.IsComplement' N K₂) :
    ∃ n : N, MulAut.conj (n : G) • K₁ = K₂ := by
  let mkQ : N.LeftTransversal → N.QuotientDiff := Quotient.mk''
  have hstab : ∀ {K : Subgroup G} (hK : Subgroup.IsComplement' N K),
      MulAction.stabilizer G (mkQ ⟨(K : Set G), hK.symm⟩) = K := by
    intro K hK
    set α : N.LeftTransversal := ⟨(K : Set G), hK.symm⟩
    set q : N.QuotientDiff := mkQ α
    have hle : K ≤ MulAction.stabilizer G q := by
      intro k hk
      change k • q = q
      have hsmul : MulOpposite.op k⁻¹ • α = α := by
        apply Subtype.ext
        ext x
        change x ∈ MulOpposite.op k⁻¹ • (K : Set G) ↔ x ∈ (K : Set G)
        simp only [Set.mem_smul_set, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact K.mul_mem hy (K.inv_mem hk)
        · intro hx
          exact ⟨x * k, K.mul_mem hx hk, by group⟩
      exact congrArg mkQ hsmul
    have hcomp : Subgroup.IsComplement' N (MulAction.stabilizer G q) :=
      Subgroup.isComplement'_stabilizer_of_coprime hN
    refine le_antisymm ?_ hle
    intro g hg
    obtain ⟨⟨⟨n, hn⟩, ⟨k, hk⟩⟩, hnk, _⟩ :=
      (Subgroup.isComplement_iff_existsUnique.mp hK) g
    change n * k = g at hnk
    have hk_stab : k ∈ MulAction.stabilizer G q := hle hk
    have hn_stab : n ∈ MulAction.stabilizer G q := by
      have : n = g * k⁻¹ := by rw [← hnk]; group
      rw [this]
      exact (MulAction.stabilizer G q).mul_mem hg ((MulAction.stabilizer G q).inv_mem hk_stab)
    have hn_bot : n ∈ N ⊓ MulAction.stabilizer G q := ⟨hn, hn_stab⟩
    have hdisj : N ⊓ MulAction.stabilizer G q = ⊥ :=
      disjoint_iff.mp hcomp.isCompl.disjoint
    rw [hdisj, Subgroup.mem_bot] at hn_bot
    rw [← hnk, hn_bot, one_mul]
    exact hk
  set q₁ : N.QuotientDiff := mkQ ⟨(K₁ : Set G), hK₁.symm⟩
  set q₂ : N.QuotientDiff := mkQ ⟨(K₂ : Set G), hK₂.symm⟩
  obtain ⟨n, hn⟩ := Subgroup.exists_smul_eq hN q₁ q₂
  refine ⟨n, ?_⟩
  have h1 : MulAction.stabilizer G q₁ = K₁ := hstab hK₁
  have h2 : MulAction.stabilizer G q₂ = K₂ := hstab hK₂
  rw [← h1, ← h2, ← hn, Subgroup.pointwise_smul_def]
  exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj (n : G) q₁).symm

end AbelianSchurZassenhausConjugacy

section HallTheorem

universe u

private theorem hall_theorem_aux (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G], Nat.card G = n →
      ∀ (π : Set ℕ),
        (∃ H : Subgroup G, IsHallSubgroup π H) ∧
        (∀ K H : Subgroup G, IsPiGroup π K → IsHallSubgroup π H →
          ∃ g : G, K ≤ MulAut.conj g • H) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ _ hcardG π
    by_cases hsub : Subsingleton G
    · refine ⟨⟨⊤, isHallSubgroup_top_of_isPiGroup (isPiGroup_subsingleton π)⟩, ?_⟩
      intro K H _ _
      refine ⟨1, fun x _ => ?_⟩
      rw [Subsingleton.elim x 1]
      exact (MulAut.conj (1 : G) • H).one_mem
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨p, N, hp, hN_norm, hN_ne, hN_pgrp, hN_comm, _, _⟩ :=
        exists_minimal_normal_isPGroup_of_isSolvable (G := G)
      have : N.Normal := hN_norm
      have : IsMulCommutative N := hN_comm
      have : Fact p.Prime := ⟨hp⟩
      have hN_card_gt : 1 < Nat.card N :=
        Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot N).mpr hN_ne)
      have hQ_lt : Nat.card (G ⧸ N) < n := by
        rw [← hcardG, ← Subgroup.index_eq_card]
        have hmul := Subgroup.card_mul_index N
        have hidx_pos : 0 < N.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
        nlinarith
      have hIH_Q := ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) rfl π
      set mk := QuotientGroup.mk' N
      have hcomap_map : ∀ S : Subgroup G, (S.map mk).comap mk = S ⊔ N := by
        intro S
        ext x
        simp only [Subgroup.mem_comap, Subgroup.mem_map, mk, QuotientGroup.mk'_apply]
        constructor
        · rintro ⟨s, hs, hsx⟩
          have hmem : s⁻¹ * x ∈ N := QuotientGroup.eq.mp hsx
          have : x = s * (s⁻¹ * x) := by group
          rw [this]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hs) (Subgroup.mem_sup_right hmem)
        · intro hx
          have hx' : x ∈ (S : Set G) * (N : Set G) := by
            rw [← Subgroup.mul_normal S N]
            exact hx
          obtain ⟨s, hs, y, hy, rfl⟩ := Set.mem_mul.mp hx'
          refine ⟨s, hs, ?_⟩
          rw [QuotientGroup.eq]
          simpa using hy
      have hmap_conj : ∀ (g : G) (H : Subgroup G),
          MulAut.conj (mk g) • (H.map mk) = (MulAut.conj g • H).map mk := by
        intro g H
        ext q
        simp only [Subgroup.pointwise_smul_def, Subgroup.mem_map]
        constructor
        · rintro ⟨y, ⟨h, hh, rfl⟩, rfl⟩
          exact ⟨g * h * g⁻¹, ⟨h, hh, rfl⟩, by simp [map_mul, map_inv]⟩
        · rintro ⟨x, ⟨h, hh, rfl⟩, rfl⟩
          exact ⟨mk h, ⟨h, hh, rfl⟩, by simp [map_mul, map_inv]⟩
      by_cases hpπ : p ∈ π
      · -- Case 1: `p ∈ π`, so `N` is a `π`-group.
        have hN_pi : IsPiGroup π N :=
          ((isPiGroup_singleton_iff_isPGroup hp).mpr hN_pgrp).mono (Set.singleton_subset_iff.mpr hpπ)
        refine ⟨?_, ?_⟩
        · obtain ⟨Hbar, hHbar⟩ := hIH_Q.1
          exact ⟨Hbar.comap mk, hHbar.comap_quotientMk_of_isPiGroup hN_pi⟩
        · intro K H hK hH
          obtain ⟨gbar, hgbar⟩ := hIH_Q.2 (K.map mk) (H.map mk) (hK.map mk) hH.map_quotientMk
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N gbar
          rw [hmap_conj g H] at hgbar
          refine ⟨g, ?_⟩
          have hH'_hall : IsHallSubgroup π (MulAut.conj g • H) := hH.conj g
          have hN_le : N ≤ MulAut.conj g • H := hH'_hall.le_of_normal_isPiGroup hN_pi
          have hle_comap : K ≤ ((MulAut.conj g • H).map mk).comap mk := by
            intro x hx
            exact hgbar (Subgroup.mem_map_of_mem mk hx)
          rw [hcomap_map, sup_eq_left.mpr hN_le] at hle_comap
          exact hle_comap
      · -- Case 2: `p ∉ π`, so `N` is a `π'`-group.
        have hN_pi' : IsPiGroup {p} N := (isPiGroup_singleton_iff_isPGroup hp).mpr hN_pgrp
        have hdisj : Disjoint π {p} := Set.disjoint_singleton_right.mpr hpπ
        refine ⟨?_, ?_⟩
        · -- Existence via Mathlib's Schur–Zassenhaus theorem on `M = Hbar.comap mk`.
          obtain ⟨Hbar, hHbar⟩ := hIH_Q.1
          set M : Subgroup G := Hbar.comap mk
          have hN_le_M : N ≤ M := by
            intro y hy
            change mk y ∈ Hbar
            have h1 : mk y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
            rw [h1]
            exact Hbar.one_mem
          set N_M : Subgroup M := N.subgroupOf M
          have : N_M.Normal := Subgroup.normal_subgroupOf
          have hN_M_pi' : IsPiGroup {p} N_M :=
            hN_pi'.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hN_le_M).symm
          -- `M ⧸ N_M ≃* Hbar`, so `N_M.index = Nat.card Hbar` is a `π`-number.
          let φ : M →* Hbar :=
            { toFun := fun x => ⟨mk x.1, x.2⟩
              map_one' := Subtype.ext (map_one _)
              map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
          have hker : φ.ker = N_M := by
            ext ⟨x, hx⟩
            simp [φ, N_M, mk, MonoidHom.mem_ker, Subtype.ext_iff, QuotientGroup.eq_one_iff,
              Subgroup.mem_subgroupOf]
          have hsurj : Function.Surjective φ := by
            rintro ⟨q, hq⟩
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
            exact ⟨⟨x, hq⟩, rfl⟩
          let e : (M ⧸ N_M) ≃* Hbar :=
            (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
          have hidx_eq : N_M.index = Nat.card Hbar := by
            rw [Subgroup.index_eq_card]
            exact Nat.card_congr e.toEquiv
          have hcop : Nat.Coprime (Nat.card N_M) N_M.index := by
            rw [hidx_eq]
            exact (hHbar.1.coprime_card_of_disjoint hN_M_pi' hdisj).symm
          obtain ⟨H_M, hH_M⟩ := Subgroup.exists_right_complement'_of_coprime hcop
          refine ⟨H_M.map M.subtype, ?_⟩
          have hcard_H_M : Nat.card H_M = Nat.card Hbar := by
            rw [← hidx_eq]
            exact hH_M.card_right
          have hcard_H : Nat.card (H_M.map M.subtype) = Nat.card Hbar := by
            rw [← hcard_H_M]
            exact Nat.card_congr
              (Subgroup.equivMapOfInjective H_M M.subtype Subtype.val_injective).symm.toEquiv
          have hH_pi : IsPiGroup π (H_M.map M.subtype) := by
            rw [isPiGroup_iff_card, hcard_H]
            exact isPiGroup_iff_card.mp hHbar.1
          have hM_idx : M.index = Hbar.index :=
            Subgroup.index_comap_of_surjective Hbar (QuotientGroup.mk'_surjective N)
          have hH_idx : (H_M.map M.subtype).index = Nat.card N * Hbar.index := by
            have h1 := Subgroup.card_mul_index (H_M.map M.subtype)
            have h2 := Subgroup.card_mul_index M
            have h3 := Subgroup.card_mul_index N_M
            have hN_card : Nat.card N_M = Nat.card N :=
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN_le_M).toEquiv
            rw [hcard_H] at h1
            rw [hM_idx] at h2
            rw [hN_card, hidx_eq] at h3
            apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Hbar))
            nlinarith
          refine ⟨hH_pi, Subgroup.FiniteIndex.index_ne_zero, fun q hq hdvd => ?_⟩
          rw [hH_idx] at hdvd
          rcases hq.dvd_mul.mp hdvd with hqN | hqHbar
          · have hqp : q = p := Set.mem_singleton_iff.mp (hN_pi'.prime_mem_of_dvd_card hq hqN)
            exact hqp ▸ hpπ
          · exact hHbar.2.2 q hq hqHbar
        · -- Containment & conjugacy.
          intro K H hK hH
          obtain ⟨gbar, hgbar⟩ := hIH_Q.2 (K.map mk) (H.map mk) (hK.map mk) hH.map_quotientMk
          obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective N gbar
          rw [hmap_conj g₁ H] at hgbar
          set H₁ : Subgroup G := MulAut.conj g₁ • H
          have hH₁ : IsHallSubgroup π H₁ := hH.conj g₁
          have hK_le : K ≤ H₁ ⊔ N := by
            have : K ≤ (H₁.map mk).comap mk := fun x hx => hgbar (Subgroup.mem_map_of_mem mk hx)
            rwa [hcomap_map] at this
          set M : Subgroup G := H₁ ⊔ N
          by_cases hM_top : M = ⊤
          · -- Subcase 2b: `H₁ ⊔ N = ⊤`. Apply abelian Schur–Zassenhaus conjugacy in `L = K ⊔ N`.
            set L : Subgroup G := K ⊔ N
            set N_L : Subgroup L := N.subgroupOf L
            set K_L : Subgroup L := K.subgroupOf L
            set H_L : Subgroup L := (H₁ ⊓ L).subgroupOf L
            have : N_L.Normal := Subgroup.normal_subgroupOf
            have hN_L_equiv : N_L ≃* N := Subgroup.subgroupOfEquivOfLe le_sup_right
            have : IsMulCommutative N_L :=
              ⟨⟨fun a b => hN_L_equiv.injective (by
                rw [map_mul, map_mul, hN_comm.is_comm.comm])⟩⟩
            have hN_L_pi' : IsPiGroup {p} N_L := hN_pi'.of_mulEquiv hN_L_equiv.symm
            have hK_L_pi : IsPiGroup π K_L :=
              hK.of_mulEquiv (Subgroup.subgroupOfEquivOfLe le_sup_left).symm
            -- `N_L` and `K_L` are complements in `L`.
            have hNK_inf : N_L ⊓ K_L = ⊥ :=
              hN_L_pi'.inf_eq_bot_of_disjoint hK_L_pi hdisj.symm
            have hNK_sup : N_L ⊔ K_L = ⊤ := by
              rw [eq_top_iff]
              rintro ⟨x, hxL⟩ _
              have hx' : x ∈ (K : Set G) * (N : Set G) := by
                rw [← Subgroup.mul_normal K N]
                exact hxL
              obtain ⟨k, hk, y, hy, rfl⟩ := Set.mem_mul.mp hx'
              have h1 : (⟨k, Subgroup.mem_sup_left hk⟩ : L) ∈ K_L := hk
              have h2 : (⟨y, Subgroup.mem_sup_right hy⟩ : L) ∈ N_L := hy
              have hprod : (⟨k * y, hxL⟩ : L) =
                  ⟨k, Subgroup.mem_sup_left hk⟩ * ⟨y, Subgroup.mem_sup_right hy⟩ := rfl
              rw [hprod]
              exact Subgroup.mul_mem _ (Subgroup.mem_sup_right h1) (Subgroup.mem_sup_left h2)
            have hcomp_K : Subgroup.IsComplement' N_L K_L :=
              isComplement'_of_normal_of_inf_eq_bot_of_sup_eq_top hNK_inf hNK_sup
            -- `N_L` and `H_L` are complements in `L` (Dedekind modular law).
            have hH_L_pi : IsPiGroup π H_L :=
              (hH₁.1.inf_left (L := L)).of_mulEquiv
                (Subgroup.subgroupOfEquivOfLe inf_le_right).symm
            have hNH_inf : N_L ⊓ H_L = ⊥ :=
              hN_L_pi'.inf_eq_bot_of_disjoint hH_L_pi hdisj.symm
            have hNH_sup : N_L ⊔ H_L = ⊤ := by
              rw [eq_top_iff]
              rintro ⟨x, hxL⟩ _
              have hxM : x ∈ (H₁ : Set G) * (N : Set G) := by
                rw [← Subgroup.mul_normal H₁ N]
                show x ∈ M
                rw [hM_top]
                exact Subgroup.mem_top _
              obtain ⟨h, hh, y, hy, rfl⟩ := Set.mem_mul.mp hxM
              have hhL : h ∈ L := by
                have hyL : y ∈ L := Subgroup.mem_sup_right hy
                have : h = (h * y) * y⁻¹ := by group
                rw [this]
                exact L.mul_mem hxL (L.inv_mem hyL)
              have h1 : (⟨h, hhL⟩ : L) ∈ H_L := ⟨hh, hhL⟩
              have h2 : (⟨y, Subgroup.mem_sup_right hy⟩ : L) ∈ N_L := hy
              have hprod : (⟨h * y, hxL⟩ : L) =
                  ⟨h, hhL⟩ * ⟨y, Subgroup.mem_sup_right hy⟩ := rfl
              rw [hprod]
              exact Subgroup.mul_mem _ (Subgroup.mem_sup_right h1) (Subgroup.mem_sup_left h2)
            have hcomp_H : Subgroup.IsComplement' N_L H_L :=
              isComplement'_of_normal_of_inf_eq_bot_of_sup_eq_top hNH_inf hNH_sup
            have hcop_NL : Nat.Coprime (Nat.card N_L) N_L.index := by
              rw [← hcomp_K.card_right]
              exact (hK_L_pi.coprime_card_of_disjoint hN_L_pi' hdisj).symm
            obtain ⟨nL, hnL⟩ :=
              exists_conj_eq_of_isComplement'_of_isMulCommutative hcop_NL hcomp_H hcomp_K
            refine ⟨(nL.1 : G) * g₁, ?_⟩
            intro k hk
            have hk_KL : (⟨k, Subgroup.mem_sup_left hk⟩ : L) ∈ K_L := hk
            rw [← hnL, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hk_KL
            have hconj_eq : ((MulAut.conj (nL.1 : L))⁻¹ ⟨k, Subgroup.mem_sup_left hk⟩ : L).1 =
                (MulAut.conj (nL.1 : G))⁻¹ k := by
              simp
            have hmem_H1 : (MulAut.conj (nL.1 : G))⁻¹ k ∈ H₁ := by
              rw [← hconj_eq]
              exact hk_KL.1
            change k ∈ MulAut.conj ((nL.1 : G) * g₁) • H
            rw [map_mul, mul_smul]
            exact Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr hmem_H1
          · -- Subcase 2a: `M < ⊤`, apply IH to the proper subgroup `M`.
            have hM_lt : Nat.card M < n := by
              rw [← hcardG]
              have hmul := Subgroup.card_mul_index M
              have hidx_gt : 1 < M.index := by
                have hne1 : M.index ≠ 1 := fun h1 => hM_top (Subgroup.index_eq_one.mp h1)
                have hpos : 0 < M.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
                omega
              nlinarith [Nat.card_pos (α := M)]
            have hIH_M := ih (Nat.card M) hM_lt M rfl π
            have hK_M : IsPiGroup π (K.subgroupOf M) :=
              hK.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hK_le).symm
            have hH₁_M : IsHallSubgroup π (H₁.subgroupOf M) :=
              hH₁.subgroupOf_le le_sup_left
            obtain ⟨m, hm⟩ := hIH_M.2 (K.subgroupOf M) (H₁.subgroupOf M) hK_M hH₁_M
            refine ⟨(m : G) * g₁, ?_⟩
            intro k hk
            have hk_M : (⟨k, hK_le hk⟩ : M) ∈ K.subgroupOf M := hk
            have hk_conj := hm hk_M
            rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hk_conj
            have hmem_H1 : (MulAut.conj (m : G))⁻¹ k ∈ H₁ := by
              simpa [Subgroup.mem_subgroupOf, MulAut.conj_apply] using hk_conj
            change k ∈ MulAut.conj ((m : G) * g₁) • H
            rw [map_mul, mul_smul]
            exact Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr hmem_H1

/-- **Philip Hall's Existence Theorem** (Hall 1928; Robinson §9.1 Thm. 9.1.7; Isaacs Thm. 3.13):
every finite solvable group `G` has a Hall `π`-subgroup for every set of primes `π`. -/
theorem exists_isHallSubgroup_of_isSolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (π : Set ℕ) :
    ∃ H : Subgroup G, IsHallSubgroup π H :=
  (hall_theorem_aux (Nat.card G) G rfl π).1

/-- Every `π`-subgroup of a finite solvable group `G` is contained in a conjugate of any Hall
`π`-subgroup of `G` (Robinson §9.1 Thm. 9.1.7; Isaacs Thm. 3.13). -/
theorem exists_le_conj_of_isPiGroup_of_isHallSubgroup_of_isSolvable {G : Type*} [Group G]
    [Finite G] [Group.IsSolvable G] {π : Set ℕ} {K H : Subgroup G}
    (hK : IsPiGroup π K) (hH : IsHallSubgroup π H) :
    ∃ g : G, K ≤ MulAut.conj g • H :=
  (hall_theorem_aux (Nat.card G) G rfl π).2 K H hK hH

/-- **Philip Hall's Containment Theorem** (Hall 1928; Robinson §9.1 Thm. 9.1.7; Isaacs Thm. 3.13):
every `π`-subgroup of a finite solvable group `G` is contained in some Hall `π`-subgroup of `G`. -/
theorem exists_le_isHallSubgroup_of_isSolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {π : Set ℕ} {K : Subgroup G} (hK : IsPiGroup π K) :
    ∃ H : Subgroup G, IsHallSubgroup π H ∧ K ≤ H := by
  obtain ⟨H₀, hH₀⟩ := exists_isHallSubgroup_of_isSolvable (G := G) π
  obtain ⟨g, hg⟩ := exists_le_conj_of_isPiGroup_of_isHallSubgroup_of_isSolvable hK hH₀
  exact ⟨MulAut.conj g • H₀, hH₀.conj g, hg⟩

/-- **Philip Hall's Conjugacy Theorem** (Hall 1928; Robinson §9.1 Thm. 9.1.7; Isaacs Thm. 3.13):
any two Hall `π`-subgroups of a finite solvable group `G` are conjugate in `G`. -/
theorem exists_conj_eq_of_isHallSubgroup_of_isSolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {π : Set ℕ} {H₁ H₂ : Subgroup G}
    (hH₁ : IsHallSubgroup π H₁) (hH₂ : IsHallSubgroup π H₂) :
    ∃ g : G, MulAut.conj g • H₁ = H₂ := by
  obtain ⟨g, hg⟩ := exists_le_conj_of_isPiGroup_of_isHallSubgroup_of_isSolvable hH₂.1 hH₁
  refine ⟨g, ((hH₂.eq_of_le (hH₁.conj g).1 hg)).symm⟩

/-- In a finite solvable group `G`, a subgroup `H` is a Hall `π`-subgroup if and only if it is a
maximal `π`-subgroup of `G`. -/
theorem isHallSubgroup_iff_maximal_isPiGroup_of_isSolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {π : Set ℕ} {H : Subgroup G} :
    IsHallSubgroup π H ↔ IsPiGroup π H ∧ ∀ K : Subgroup G, IsPiGroup π K → H ≤ K → K = H := by
  constructor
  · intro hH
    exact ⟨hH.1, fun K hK hle => (hH.eq_of_le hK hle).symm⟩
  · rintro ⟨hH, hmax⟩
    obtain ⟨H', hH', hle⟩ := exists_le_isHallSubgroup_of_isSolvable hH
    rw [← hmax H' hH'.1 hle]
    exact hH'

end HallTheorem

end TruthMines.Core.GroupTheory.HallSubgroups
