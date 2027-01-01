/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration.Filtration

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lefschetz Primitive Decomposition on Associated Graded Spaces

This module defines the primitive subspaces `P_m` of the associated graded space of
Deligne's monodromy weight filtration and establishes the internal direct-sum Lefschetz
primitive decomposition, dimension symmetry, primitive dimension difference, unimodality,
and equality with Jordan-block multiplicities over an arbitrary field `k`
(P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.6.1;
C. A. M. Peters and J. H. M. Steenbrink, *Mixed Hodge Structures*, Springer (2008), §11.1.3).

## Main definitions

* `primitiveSubspace N hN m`: for `m : ℕ`, the kernel of
  `grPow N W hshift m (m + 1) : gr W m →ₗ[k] gr W (-m - 2)`.
* `lefschetzSummand N hN m j`: the image of `primitiveSubspace N hN (m + 2 * j)` in
  `gr W m` under `grPow N W hshift (m + 2 * j) j`.

## Main results

* `grPow_injective_of_le`: for `r : ℕ` and `j ≤ r`, `grPow N W hshift r j` is injective.
* `lefschetz_splitting`: for `m : ℕ`, `gr W m` splits as the internal direct sum of
  `primitiveSubspace N hN m` and the range of `grPow N W hshift (m + 2) 1`.
* `lefschetz_primitive_decomposition`: for every `m : ℤ`, the subspaces
  `lefschetzSummand N hN m j` (`j ≥ max 0 (-m)`) form a finite internal direct sum in `gr W m`,
  and `grPow` maps `primitiveSubspace N hN (m + 2 * j)` injectively onto each summand.
* Dimension identities: `finrank_gr_neg`, `finrank_primitiveSubspace`, `finrank_gr_add_two_le`,
  and `finrank_primitiveSubspace_eq_jordan_count`.
-/

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Shorthand for the shift property of `monodromyWeightFiltration N hN`. -/
lemma monodromyWeightFiltration_maps_le {N : Module.End k V} (hN : IsNilpotent N) (i : ℤ) :
    (monodromyWeightFiltration N hN i).map N ≤ monodromyWeightFiltration N hN (i - 2) :=
  (isMonodromyWeightFiltration_monodromyWeightFiltration N hN).maps_le i

/-- Shorthand for the Hard Lefschetz bijectivity of `grPow N W hshift m m`. -/
lemma monodromyWeightFiltration_bijective_grPow {N : Module.End k V} (hN : IsNilpotent N) (m : ℕ) :
    Function.Bijective
      (grPow N (monodromyWeightFiltration N hN) (monodromyWeightFiltration_maps_le hN) (m : ℤ) m) :=
  (isMonodromyWeightFiltration_monodromyWeightFiltration N hN).bijective_grPow m

/-- Hard Lefschetz linear equivalence `gr W m ≃ₗ[k] gr W (-m)` for `m : ℕ`. -/
noncomputable def hardLefschetzEquiv {N : Module.End k V} (hN : IsNilpotent N) (m : ℕ) :
    gr (monodromyWeightFiltration N hN) (m : ℤ) ≃ₗ[k]
    gr (monodromyWeightFiltration N hN) (-(m : ℤ)) :=
  (LinearEquiv.ofBijective
    (grPow N (monodromyWeightFiltration N hN) (monodromyWeightFiltration_maps_le hN) (m : ℤ) m)
    (monodromyWeightFiltration_bijective_grPow hN m)).trans
    (grCast (monodromyWeightFiltration N hN) (by ring : (m : ℤ) - 2 * m = -(m : ℤ)))

/-- For every `r : ℕ` and `j ≤ r`, `grPow N W hshift r j : gr W r →ₗ[k] gr W (r - 2 * j)`
is injective. -/
theorem grPow_injective_of_le {N : Module.End k V} (hN : IsNilpotent N) {r j : ℕ} (hjr : j ≤ r) :
    Function.Injective
      (grPow N (monodromyWeightFiltration N hN) (monodromyWeightFiltration_maps_le hN) (r : ℤ) j) := by
  let W := monodromyWeightFiltration N hN
  let hs := monodromyWeightFiltration_maps_le hN
  have hcomp : ∀ x : gr W (r : ℤ),
      grCast W (by omega : (r : ℤ) - 2 * j - 2 * ((r - j : ℕ) : ℤ) = (r : ℤ) - 2 * (j + (r - j)))
        (grPow N W hs ((r : ℤ) - 2 * j) (r - j) (grPow N W hs (r : ℤ) j x)) =
      grCast W (by omega : (r : ℤ) - 2 * r = (r : ℤ) - 2 * (j + (r - j)))
        (grPow N W hs (r : ℤ) r x) := by
    intro x
    obtain ⟨v, rfl⟩ := grMk_surjective W (r : ℤ) x
    rw [grPow_grMk, grPow_grMk, grPow_grMk, grCast_grMk, grCast_grMk]
    exact (grMk_eq_grMk_iff W _ _ _).mpr (by
      have heq : (N ^ (r - j)) ((N ^ j) v.1) = (N ^ r) v.1 := by
        rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hjr]
      change (N ^ (r - j)) ((N ^ j) v.1) - (N ^ r) v.1 ∈ _
      rw [heq, sub_self]; exact Submodule.zero_mem _)
  intro x y hxy
  have := hcomp x
  rw [hxy] at this
  have heq := this.symm.trans (hcomp y)
  have h1 := (grCast W (by omega :
    (r : ℤ) - 2 * r = (r : ℤ) - 2 * (j + (r - j)))).injective heq
  exact (monodromyWeightFiltration_bijective_grPow hN r).1 h1

/-- The `m`-th primitive subspace
`P_m := ker(grPow N W hshift m (m + 1) : gr W m →ₗ[k] gr W (-m - 2))` for `m : ℕ`. -/
noncomputable def primitiveSubspace (N : Module.End k V) (hN : IsNilpotent N) (m : ℕ) :
    Submodule k (gr (monodromyWeightFiltration N hN) (m : ℤ)) :=
  LinearMap.ker
    (grPow N (monodromyWeightFiltration N hN) (monodromyWeightFiltration_maps_le hN) (m : ℤ) (m + 1))

lemma mem_primitiveSubspace_iff {N : Module.End k V} (hN : IsNilpotent N) (m : ℕ)
    (x : gr (monodromyWeightFiltration N hN) (m : ℤ)) :
    x ∈ primitiveSubspace N hN m ↔
      grPow N (monodromyWeightFiltration N hN) (monodromyWeightFiltration_maps_le hN)
        (m : ℤ) (m + 1) x = 0 :=
  Iff.rfl

/-- One-step Lefschetz splitting: for every `m : ℕ`,
`gr W m = P_m ⊕ range(grPow N W hshift (m + 2) 1)`. -/
theorem lefschetz_splitting {N : Module.End k V} (hN : IsNilpotent N) (m : ℕ) :
    IsCompl
      (primitiveSubspace N hN m)
      (LinearMap.range
        ((grCast (monodromyWeightFiltration N hN)
            (by push_cast; ring : ((m + 2 : ℕ) : ℤ) - 2 * (1 : ℕ) = (m : ℤ))).toLinearMap.comp
          (grPow N (monodromyWeightFiltration N hN) (monodromyWeightFiltration_maps_le hN)
            ((m + 2 : ℕ) : ℤ) 1))) := by
  let W := monodromyWeightFiltration N hN
  let hs := monodromyWeightFiltration_maps_le hN
  let α : gr W ((m + 2 : ℕ) : ℤ) →ₗ[k] gr W (m : ℤ) :=
    (grCast W (by push_cast; ring : ((m + 2 : ℕ) : ℤ) - 2 * (1 : ℕ) = (m : ℤ))).toLinearMap.comp
      (grPow N W hs ((m + 2 : ℕ) : ℤ) 1)
  let β : gr W (m : ℤ) →ₗ[k] gr W ((m : ℤ) - 2 * (m + 1)) :=
    grPow N W hs (m : ℤ) (m + 1)
  have hβα_bij : Function.Bijective (β.comp α) := by
    have hcomp : ∀ x : gr W ((m + 2 : ℕ) : ℤ),
        grCast W (by push_cast; ring :
          (m : ℤ) - 2 * (m + 1) = ((m + 2 : ℕ) : ℤ) - 2 * (m + 2))
          (β (α x)) =
        grPow N W hs ((m + 2 : ℕ) : ℤ) (m + 2) x := by
      intro x
      obtain ⟨v, rfl⟩ := grMk_surjective W ((m + 2 : ℕ) : ℤ) x
      have h1 : α (grMk W ((m + 2 : ℕ) : ℤ) v) =
          grMk W (m : ℤ) ⟨(N ^ 1) v.1, by
            have := map_pow_le_of_shift N W hs ((m + 2 : ℕ) : ℤ) 1 ⟨v.1, v.2, rfl⟩
            rwa [show ((m + 2 : ℕ) : ℤ) - 2 * (1 : ℕ) = (m : ℤ) by omega] at this⟩ := by
        simp only [α, LinearMap.comp_apply, LinearEquiv.coe_coe, grPow_grMk, grCast_grMk]
      rw [h1]
      have h2 : β (grMk W (m : ℤ) ⟨(N ^ 1) v.1, by
            have := map_pow_le_of_shift N W hs ((m + 2 : ℕ) : ℤ) 1 ⟨v.1, v.2, rfl⟩
            rwa [show ((m + 2 : ℕ) : ℤ) - 2 * (1 : ℕ) = (m : ℤ) by omega] at this⟩) =
          grMk W ((m : ℤ) - 2 * (m + 1)) ⟨(N ^ (m + 1)) ((N ^ 1) v.1),
            map_pow_le_of_shift N W hs (m : ℤ) (m + 1) ⟨(N ^ 1) v.1, by
              have := map_pow_le_of_shift N W hs ((m + 2 : ℕ) : ℤ) 1 ⟨v.1, v.2, rfl⟩
              rwa [show ((m + 2 : ℕ) : ℤ) - 2 * (1 : ℕ) = (m : ℤ) by omega] at this, rfl⟩⟩ := by
        simp only [β, grPow_grMk]
        rfl
      rw [h2, grCast_grMk, grPow_grMk]
      apply grMk_val_eq W
      change (N ^ (m + 1)) ((N ^ 1) v.1) = (N ^ (m + 2)) v.1
      rw [← Module.End.mul_apply, ← pow_add]
    have hbij := monodromyWeightFiltration_bijective_grPow hN (m + 2)
    let e := grCast W (by push_cast; ring :
      (m : ℤ) - 2 * (m + 1) = ((m + 2 : ℕ) : ℤ) - 2 * (m + 2))
    have heq_comp : e.toLinearMap.comp (β.comp α) = grPow N W hs ((m + 2 : ℕ) : ℤ) (m + 2) :=
      LinearMap.ext fun x => hcomp x
    constructor
    · intro x y hxy
      exact hbij.1 (by
        rw [← heq_comp]
        exact congrArg e hxy)
    · intro y
      obtain ⟨x, hx⟩ := hbij.2 (e y)
      exact ⟨x, e.injective (by
        have h := congrArg (fun f => f x) heq_comp
        exact h.trans hx)⟩
  let eβα : gr W ((m + 2 : ℕ) : ℤ) ≃ₗ[k] gr W ((m : ℤ) - 2 * (m + 1)) :=
    LinearEquiv.ofBijective (β.comp α) hβα_bij
  constructor
  · rw [Submodule.disjoint_def]
    rintro x hxP ⟨y, rfl⟩
    have h0 : (β.comp α) y = 0 := hxP
    have hy0 : y = 0 := hβα_bij.1 (h0.trans (map_zero _).symm)
    rw [hy0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let y : gr W ((m + 2 : ℕ) : ℤ) := eβα.symm (β x)
    have hx_split : x = (x - α y) + α y := by abel
    rw [hx_split]
    refine Submodule.add_mem_sup ?_ ⟨y, rfl⟩
    show β (x - α y) = 0
    rw [map_sub]
    have : β (α y) = β x := eβα.apply_symm_apply (β x)
    rw [this, sub_self]

/-- The `j`-th Lefschetz summand in `gr W m`: the image of `P_{m + 2j}` under `grPow` for `N^j`,
defined for `j : ℕ` with `0 ≤ m + 2 * j` (and `⊥` otherwise). -/
noncomputable def lefschetzSummand (N : Module.End k V) (hN : IsNilpotent N)
    (m : ℤ) (j : ℕ) : Submodule k (gr (monodromyWeightFiltration N hN) m) :=
  if h : 0 ≤ m + 2 * (j : ℤ) then
    let r : ℕ := (m + 2 * (j : ℤ)).toNat
    let W := monodromyWeightFiltration N hN
    let hs := monodromyWeightFiltration_maps_le hN
    (primitiveSubspace N hN r).map
      ((grCast W (by omega : (r : ℤ) - 2 * (j : ℕ) = m)).toLinearMap.comp
        (grPow N W hs (r : ℤ) j))
  else ⊥

/-- For `m : ℤ` and `j : ℕ` with `j ≥ max 0 (-m)`, `grPow` maps `P_{m + 2j}` injectively into
`gr W m`. -/
theorem grPow_injective_on_primitive {N : Module.End k V} (hN : IsNilpotent N)
    (m : ℤ) (j : ℕ) (hj : max 0 (-m) ≤ (j : ℤ)) :
    let r : ℕ := (m + 2 * (j : ℤ)).toNat
    Function.Injective
      (((grCast (monodromyWeightFiltration N hN) (by omega : (r : ℤ) - 2 * (j : ℕ) = m)).toLinearMap.comp
        (grPow N (monodromyWeightFiltration N hN) (monodromyWeightFiltration_maps_le hN) (r : ℤ) j)).comp
        (primitiveSubspace N hN r).subtype) := by
  intro r
  have hjr : j ≤ r := by omega
  have hinj := grPow_injective_of_le hN hjr
  exact (grCast _ _).injective.comp (hinj.comp Subtype.val_injective)

/-- Internal direct-sum Lefschetz primitive decomposition for nonnegative weights `m : ℕ`:
`gr W m = ⨁_{j : ℕ} N^j (P_{m + 2j})` (Deligne, *Weil II*, §1.6.1). -/
theorem lefschetz_primitive_decomposition_nat {N : Module.End k V} (hN : IsNilpotent N) (m : ℕ) :
    DirectSum.IsInternal (lefschetzSummand N hN (m : ℤ)) := by
  let W := monodromyWeightFiltration N hN
  let hs := monodromyWeightFiltration_maps_le hN
  have ⟨n, hn⟩ := hN
  have htop_bot : ∀ r : ℕ, n ≤ r → Subsingleton (gr W (r : ℤ)) := by
    intro r hr
    have hpow : N ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
    exact subsingleton_gr_of_eq W (r : ℤ) (by
      have hW_n_top : W (r : ℤ) = ⊤ :=
        monodromyWeightFiltration_eq_top_of_pow_eq_zero hN hpow (by omega)
      have hW_pred_top : W ((r : ℤ) - 1) = ⊤ := by
        by_cases heq : r = n
        · rw [heq]; change monodromyWeightFiltration N hN ((n : ℤ) - 1) = ⊤
          rw [monodromyWeightFiltration_sub_one_eq_ker hN hpow, hn, LinearMap.ker_zero]
        · exact monodromyWeightFiltration_eq_top_of_pow_eq_zero hN hpow (by omega)
      rw [hW_n_top, hW_pred_top])
  suffices h : ∀ d : ℕ, ∀ m : ℕ, n ≤ m + d →
      DirectSum.IsInternal (lefschetzSummand N hN (m : ℤ)) by
    exact h n m (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm
    have : Subsingleton (gr W (m : ℤ)) := htop_bot m (by omega)
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]; intro j; rw [Submodule.disjoint_def]
      intro x _ _; exact Subsingleton.elim x 0
    · apply eq_top_iff.mpr; intro x _
      rw [show x = 0 from Subsingleton.elim x 0]; exact Submodule.zero_mem _
  | succ d ih =>
    intro m hm
    have hih : DirectSum.IsInternal (lefschetzSummand N hN ((m + 2 : ℕ) : ℤ)) :=
      ih (m + 2) (by omega)
    have hcompl := lefschetz_splitting hN m
    let α : gr W ((m + 2 : ℕ) : ℤ) →ₗ[k] gr W (m : ℤ) :=
      (grCast W (by push_cast; ring : ((m + 2 : ℕ) : ℤ) - 2 * (1 : ℕ) = (m : ℤ))).toLinearMap.comp
        (grPow N W hs ((m + 2 : ℕ) : ℤ) 1)
    have hα_inj : Function.Injective α :=
      (grCast _ _).injective.comp (grPow_injective_of_le hN (by omega : 1 ≤ m + 2))
    have hsum_zero : lefschetzSummand N hN (m : ℤ) 0 = primitiveSubspace N hN m := by
      unfold lefschetzSummand
      rw [dite_eq_left (by omega : 0 ≤ (m : ℤ) + 2 * ((0 : ℕ) : ℤ))]
      have aux : ∀ (r : ℕ) (_ : r = m) (h : (r : ℤ) - 2 * ((0 : ℕ) : ℤ) = (m : ℤ)),
          (primitiveSubspace N hN r).map
            ((grCast W h).toLinearMap.comp (grPow N W hs (r : ℤ) 0)) =
          primitiveSubspace N hN m := by
        rintro r rfl h
        ext x
        simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rwa [grPow_zero N W hs (r : ℤ) y]
        · intro hx
          exact ⟨x, hx, grPow_zero N W hs (r : ℤ) x⟩
      exact aux _ (by omega) _
    have hsum_succ : ∀ j : ℕ,
        lefschetzSummand N hN (m : ℤ) (j + 1) =
          (lefschetzSummand N hN ((m + 2 : ℕ) : ℤ) j).map α := by
      intro j
      unfold lefschetzSummand
      rw [dite_eq_left (by positivity : 0 ≤ (m : ℤ) + 2 * ((j + 1 : ℕ) : ℤ)),
          dite_eq_left (by positivity : 0 ≤ ((m + 2 : ℕ) : ℤ) + 2 * (j : ℤ)),
          ← Submodule.map_comp]
      have aux : ∀ (r₁ r₂ : ℕ) (_ : r₁ = r₂)
          (h1 : (r₁ : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) = (m : ℤ))
          (h2 : (r₂ : ℤ) - 2 * (j : ℤ) = ((m + 2 : ℕ) : ℤ)),
          (primitiveSubspace N hN r₁).map
            ((grCast W h1).toLinearMap.comp (grPow N W hs (r₁ : ℤ) (j + 1))) =
          (primitiveSubspace N hN r₂).map
            (α.comp ((grCast W h2).toLinearMap.comp (grPow N W hs (r₂ : ℤ) j))) := by
        rintro r _ rfl h1 h2
        congr 1; apply LinearMap.ext; intro y
        obtain ⟨v, rfl⟩ := grMk_surjective W (r : ℤ) y
        simp only [α, LinearMap.comp_apply, LinearEquiv.coe_coe, grPow_grMk, grCast_grMk]
        apply grMk_val_eq W
        change (N ^ (j + 1)) v.1 = (N ^ 1) ((N ^ j) v.1)
        rw [← Module.End.mul_apply, ← pow_add, add_comm]
      exact aux _ _ (by omega) _ _
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hih ⊢
    constructor
    · rw [iSupIndep_def]
      intro j
      cases j with
      | zero =>
        rw [hsum_zero]
        have hle : (⨆ (t : ℕ) (_ : t ≠ 0), lefschetzSummand N hN (m : ℤ) t) ≤
            LinearMap.range α := by
          refine iSup₂_le fun t ht => ?_
          cases t with
          | zero => exact absurd rfl ht
          | succ t' =>
            rw [hsum_succ]
            exact fun _ ⟨y, _, hy⟩ => ⟨y, hy⟩
        exact hcompl.disjoint.mono_right hle
      | succ j' =>
        rw [hsum_succ j']
        have hdisj := iSupIndep_def.mp hih.1 j'
        rw [Submodule.disjoint_def]
        intro x hx1 hx2
        have hsplit : (⨆ (t : ℕ) (_ : t ≠ j' + 1), lefschetzSummand N hN (m : ℤ) t) =
            primitiveSubspace N hN m ⊔
              (⨆ (t' : ℕ) (_ : t' ≠ j'), lefschetzSummand N hN ((m + 2 : ℕ) : ℤ) t').map α := by
          apply le_antisymm
          · refine iSup₂_le fun t ht => ?_
            cases t with
            | zero => rw [hsum_zero]; exact le_sup_left
            | succ t' =>
              rw [hsum_succ t']
              have ht' : t' ≠ j' := fun h => ht (congrArg Nat.succ h)
              exact le_trans (Submodule.map_mono (le_iSup₂_of_le t' ht' le_rfl)) le_sup_right
          · refine sup_le ?_ ?_
            · rw [← hsum_zero]
              exact le_iSup₂_of_le 0 (Nat.succ_ne_zero j').symm le_rfl
            · rw [Submodule.map_iSup]
              refine iSup_le fun t' => ?_
              rw [Submodule.map_iSup]
              refine iSup_le fun ht' => ?_
              rw [← hsum_succ t']
              exact le_iSup₂_of_le (t' + 1) (fun h => ht' (Nat.succ_injective h)) le_rfl
        rw [hsplit, Submodule.mem_sup] at hx2
        obtain ⟨p, hp, q, hq, hsum⟩ := hx2
        have hx1_r : x ∈ LinearMap.range α := by
          rcases hx1 with ⟨y, _, hy⟩; exact ⟨y, hy⟩
        have hq_r : q ∈ LinearMap.range α := by
          rcases hq with ⟨y, _, hy⟩; exact ⟨y, hy⟩
        have hp_r : p ∈ LinearMap.range α := by
          have : p = x - q := by rw [← hsum]; abel
          rw [this]; exact (LinearMap.range α).sub_mem hx1_r hq_r
        have hp0 : p = 0 := Submodule.disjoint_def.mp hcompl.disjoint p hp hp_r
        rw [hp0, zero_add] at hsum
        subst hsum
        rcases hx1 with ⟨y1, hy1, hy1eq⟩
        rcases hq with ⟨y2, hy2, hy2eq⟩
        have hy_eq : y1 = y2 := hα_inj (hy1eq.trans hy2eq.symm)
        have : y1 = 0 := Submodule.disjoint_def.mp hdisj y1 hy1 (hy_eq ▸ hy2)
        rw [← hy1eq, this, map_zero]
    · apply eq_top_iff.mpr
      rw [← hcompl.codisjoint.eq_top]
      refine sup_le ?_ ?_
      · rw [← hsum_zero]; exact le_iSup _ 0
      · have : LinearMap.range α =
            (⨆ t : ℕ, lefschetzSummand N hN ((m + 2 : ℕ) : ℤ) t).map α := by
          rw [hih.2, Submodule.map_top]
        rw [this, Submodule.map_iSup]
        refine iSup_le fun t => ?_
        rw [← hsum_succ t]
        exact le_iSup _ (t + 1)

/-- Internal direct-sum Lefschetz primitive decomposition for all weights `m : ℤ`:
`gr W m = ⨁_{j ≥ max 0 (-m)} N^j (P_{m + 2j})` (Deligne, *Weil II*, §1.6.1). -/
theorem lefschetz_primitive_decomposition {N : Module.End k V} (hN : IsNilpotent N) (m : ℤ) :
    DirectSum.IsInternal (fun j : {j : ℕ // max 0 (-m) ≤ (j : ℤ)} =>
      lefschetzSummand N hN m j.1) := by
  by_cases hm : 0 ≤ m
  · have hnat := lefschetz_primitive_decomposition_nat hN m.toNat
    have hmeq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
    have hmax : max 0 (-m) = 0 := max_eq_left (by omega)
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hnat ⊢
    rw [← hmeq] at *
    constructor
    · rw [iSupIndep_def]
      intro j
      have hdisj := iSupIndep_def.mp hnat.1 j.1
      refine hdisj.mono_right ?_
      refine iSup₂_le fun t ht => ?_
      exact le_iSup₂_of_le t.1 (fun h => ht (Subtype.ext h)) le_rfl
    · rw [← hnat.2]
      apply le_antisymm
      · exact iSup_le fun j => le_iSup _ j.1
      · exact iSup_le fun j => le_iSup (fun t : {j : ℕ // max 0 (-(m.toNat : ℤ)) ≤ (j : ℤ)} => lefschetzSummand N hN (m.toNat : ℤ) t.1) ⟨j, by omega⟩
  · let r : ℕ := (-m).toNat
    have hreq : -(r : ℤ) = m := by omega
    have hnat := lefschetz_primitive_decomposition_nat hN r
    let e : gr (monodromyWeightFiltration N hN) (r : ℤ) ≃ₗ[k]
        gr (monodromyWeightFiltration N hN) m :=
      (hardLefschetzEquiv hN r).trans (grCast _ hreq)
    have hmap : ∀ t : ℕ,
        (lefschetzSummand N hN (r : ℤ) t).map e.toLinearMap =
          lefschetzSummand N hN m (t + r) := by
      intro t
      let W := monodromyWeightFiltration N hN
      let hs := monodromyWeightFiltration_maps_le hN
      unfold lefschetzSummand
      rw [dite_eq_left (by positivity : 0 ≤ (r : ℤ) + 2 * (t : ℤ)),
          dite_eq_left (by push_cast; omega : 0 ≤ m + 2 * ((t + r : ℕ) : ℤ)),
          ← Submodule.map_comp]
      have aux : ∀ (p₁ p₂ : ℕ) (_ : p₁ = p₂)
          (h1 : (p₁ : ℤ) - 2 * (t : ℤ) = (r : ℤ))
          (h2 : (p₂ : ℤ) - 2 * ((t + r : ℕ) : ℤ) = m),
          (primitiveSubspace N hN p₁).map
            (e.toLinearMap.comp ((grCast W h1).toLinearMap.comp (grPow N W hs (p₁ : ℤ) t))) =
          (primitiveSubspace N hN p₂).map
            ((grCast W h2).toLinearMap.comp (grPow N W hs (p₂ : ℤ) (t + r))) := by
        rintro p _ rfl h1 h2
        congr 1; apply LinearMap.ext; intro y
        obtain ⟨v, rfl⟩ := grMk_surjective W (p : ℤ) y
        simp only [e, hardLefschetzEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, grPow_grMk, grCast_grMk]
        dsimp only [W, hs]
        rw [grPow_grMk, grCast_grMk, grCast_grMk]
        apply grMk_val_eq (monodromyWeightFiltration N hN)
        change (N ^ r) ((N ^ t) v.1) = (N ^ (t + r)) v.1
        rw [← Module.End.mul_apply, ← pow_add, add_comm]
      exact aux _ _ (by omega) _ _
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hnat ⊢
    constructor
    · rw [iSupIndep_def]
      intro j
      have hjr : r ≤ j.1 := by have := j.2; omega
      let t0 : ℕ := j.1 - r
      have ht0 : t0 + r = j.1 := Nat.sub_add_cancel hjr
      have hdisj := iSupIndep_def.mp hnat.1 t0
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have h1 : e.symm x ∈ lefschetzSummand N hN (r : ℤ) t0 := by
        rw [← ht0, ← hmap t0] at hx1
        rcases hx1 with ⟨y, hy, hyx⟩
        have : e.symm x = y := e.injective (by simpa using hyx.symm)
        rwa [this]
      have h2 : e.symm x ∈ ⨆ (t : ℕ) (_ : t ≠ t0), lefschetzSummand N hN (r : ℤ) t := by
        have hmap_sup :
            (⨆ (k : {k : ℕ // max 0 (-m) ≤ (k : ℤ)}) (_ : k ≠ j),
              lefschetzSummand N hN m k.1) ≤
            (⨆ (t : ℕ) (_ : t ≠ t0), lefschetzSummand N hN (r : ℤ) t).map e.toLinearMap := by
          refine iSup₂_le fun k hk => ?_
          have hkr : r ≤ k.1 := by have := k.2; omega
          let t := k.1 - r
          have ht : t + r = k.1 := Nat.sub_add_cancel hkr
          have hne : t ≠ t0 := fun h => hk (Subtype.ext (by omega))
          rw [← ht, ← hmap t]
          exact Submodule.map_mono (le_iSup₂_of_le t hne le_rfl)
        rcases hmap_sup hx2 with ⟨y, hy, hyx⟩
        have : e.symm x = y := e.injective (by simpa using hyx.symm)
        rwa [this]
      exact e.symm.injective (by
        rw [map_zero]
        exact Submodule.disjoint_def.mp hdisj _ h1 h2)
    · apply eq_top_iff.mpr
      intro x _
      have hxe : e.symm x ∈ ⨆ t : ℕ, lefschetzSummand N hN (r : ℤ) t := by
        rw [hnat.2]; trivial
      have hle : (⨆ t : ℕ, lefschetzSummand N hN (r : ℤ) t).map e.toLinearMap ≤
          ⨆ j : {j : ℕ // max 0 (-m) ≤ (j : ℤ)}, lefschetzSummand N hN m j.1 := by
        rw [Submodule.map_iSup]
        refine iSup_le fun t => ?_
        rw [hmap t]
        exact le_iSup (fun j : {j : ℕ // max 0 (-m) ≤ (j : ℤ)} => lefschetzSummand N hN m j.1)
          ⟨t + r, by omega⟩
      exact hle ⟨e.symm x, hxe, e.apply_symm_apply x⟩

/-- Symmetry of graded dimensions: `finrank (gr W m) = finrank (gr W (-m))` for all `m : ℤ`. -/
theorem finrank_gr_neg {N : Module.End k V} (hN : IsNilpotent N) (m : ℤ) :
    Module.finrank k (gr (monodromyWeightFiltration N hN) m) =
    Module.finrank k (gr (monodromyWeightFiltration N hN) (-m)) := by
  by_cases hm : 0 ≤ m
  · have h1 := (hardLefschetzEquiv hN m.toNat).finrank_eq
    have hmeq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
    rwa [hmeq] at h1
  · have h1 := (hardLefschetzEquiv hN (-m).toNat).finrank_eq
    have hmeq : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    rw [hmeq, neg_neg] at h1
    exact h1.symm

/-- Primitive dimension formula: for all `m : ℕ`,
`finrank P_m + finrank (gr W (m + 2)) = finrank (gr W m)`. -/
theorem finrank_primitiveSubspace_add {N : Module.End k V} (hN : IsNilpotent N) (m : ℕ) :
    Module.finrank k (primitiveSubspace N hN m) +
      Module.finrank k (gr (monodromyWeightFiltration N hN) ((m + 2 : ℕ) : ℤ)) =
    Module.finrank k (gr (monodromyWeightFiltration N hN) (m : ℤ)) := by
  let W := monodromyWeightFiltration N hN
  let hs := monodromyWeightFiltration_maps_le hN
  let α : gr W ((m + 2 : ℕ) : ℤ) →ₗ[k] gr W (m : ℤ) :=
    (grCast W (by push_cast; ring : ((m + 2 : ℕ) : ℤ) - 2 * (1 : ℕ) = (m : ℤ))).toLinearMap.comp
      (grPow N W hs ((m + 2 : ℕ) : ℤ) 1)
  have hα_inj : Function.Injective α :=
    (grCast _ _).injective.comp (grPow_injective_of_le hN (by omega : 1 ≤ m + 2))
  have hcompl := lefschetz_splitting hN m
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (primitiveSubspace N hN m) (LinearMap.range α)
  rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  have hrange : Module.finrank k (LinearMap.range α) =
      Module.finrank k (gr (monodromyWeightFiltration N hN) ((m + 2 : ℕ) : ℤ)) :=
    LinearMap.finrank_range_of_inj hα_inj
  rw [hrange] at hsum; omega

/-- Primitive dimension difference: `finrank P_m = finrank (gr W m) - finrank (gr W (m + 2))`. -/
theorem finrank_primitiveSubspace {N : Module.End k V} (hN : IsNilpotent N) (m : ℕ) :
    Module.finrank k (primitiveSubspace N hN m) =
      Module.finrank k (gr (monodromyWeightFiltration N hN) (m : ℤ)) -
      Module.finrank k (gr (monodromyWeightFiltration N hN) ((m + 2 : ℕ) : ℤ)) := by
  have := finrank_primitiveSubspace_add hN m
  omega

/-- Unimodality: `finrank (gr W (m + 2)) ≤ finrank (gr W m)` for all `m : ℕ`. -/
theorem finrank_gr_add_two_le {N : Module.End k V} (hN : IsNilpotent N) (m : ℕ) :
    Module.finrank k (gr (monodromyWeightFiltration N hN) ((m + 2 : ℕ) : ℤ)) ≤
    Module.finrank k (gr (monodromyWeightFiltration N hN) (m : ℤ)) := by
  have := finrank_primitiveSubspace_add hN m
  omega

/-- Additivity of `gr` dimension across a product `(V₁ × V₂, N₁ × N₂)`. -/
private lemma finrank_gr_prod {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂) (i : ℤ) :
    Module.finrank k (gr (monodromyWeightFiltration (LinearMap.prodMap N₁ N₂)
      (by
        obtain ⟨m₁, hm₁⟩ := hN₁; obtain ⟨m₂, hm₂⟩ := hN₂
        refine ⟨max m₁ m₂, ?_⟩; apply LinearMap.ext; rintro ⟨x₁, x₂⟩
        have hpow : ∀ m : ℕ, (LinearMap.prodMap N₁ N₂ ^ m) (x₁, x₂) =
            ((N₁ ^ m) x₁, (N₂ ^ m) x₂) := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', Module.End.mul_apply, ihm, pow_succ', Module.End.mul_apply,
              pow_succ', Module.End.mul_apply]; rfl
        rw [hpow]
        have h1 : N₁ ^ max m₁ m₂ = 0 := by
          have : max m₁ m₂ = (max m₁ m₂ - m₁) + m₁ := by omega
          rw [this, pow_add, hm₁, mul_zero]
        have h2 : N₂ ^ max m₁ m₂ = 0 := by
          have : max m₁ m₂ = (max m₁ m₂ - m₂) + m₂ := by omega
          rw [this, pow_add, hm₂, mul_zero]
        simp [h1, h2])) i) =
    Module.finrank k (gr (monodromyWeightFiltration N₁ hN₁) i) +
    Module.finrank k (gr (monodromyWeightFiltration N₂ hN₂) i) := by
  let W₁ := monodromyWeightFiltration N₁ hN₁
  let W₂ := monodromyWeightFiltration N₂ hN₂
  have hNp : IsNilpotent (LinearMap.prodMap N₁ N₂) := by
    obtain ⟨m₁, hm₁⟩ := hN₁; obtain ⟨m₂, hm₂⟩ := hN₂
    refine ⟨max m₁ m₂, ?_⟩; apply LinearMap.ext; rintro ⟨x₁, x₂⟩
    have hpow : ∀ m : ℕ, (LinearMap.prodMap N₁ N₂ ^ m) (x₁, x₂) =
        ((N₁ ^ m) x₁, (N₂ ^ m) x₂) := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', Module.End.mul_apply, ihm, pow_succ', Module.End.mul_apply,
          pow_succ', Module.End.mul_apply]; rfl
    rw [hpow]
    have h1 : N₁ ^ max m₁ m₂ = 0 := by
      have : max m₁ m₂ = (max m₁ m₂ - m₁) + m₁ := by omega
      rw [this, pow_add, hm₁, mul_zero]
    have h2 : N₂ ^ max m₁ m₂ = 0 := by
      have : max m₁ m₂ = (max m₁ m₂ - m₂) + m₂ := by omega
      rw [this, pow_add, hm₂, mul_zero]
    simp [h1, h2]
  have hWi : ∀ j, monodromyWeightFiltration (LinearMap.prodMap N₁ N₂) hNp j =
      (W₁ j).prod (W₂ j) := monodromyWeightFiltration_prod hN₁ hN₂
  have h1 := Submodule.finrank_quotient_add_finrank ((W₁ (i - 1)).comap (W₁ i).subtype)
  have h2 := Submodule.finrank_quotient_add_finrank ((W₂ (i - 1)).comap (W₂ i).subtype)
  have h3 := Submodule.finrank_quotient_add_finrank
    (((monodromyWeightFiltration (LinearMap.prodMap N₁ N₂) hNp) (i - 1)).comap
      ((monodromyWeightFiltration (LinearMap.prodMap N₁ N₂) hNp) i).subtype)
  have hdim_top : Module.finrank k (monodromyWeightFiltration (LinearMap.prodMap N₁ N₂) hNp i) =
      Module.finrank k (W₁ i) + Module.finrank k (W₂ i) := by
    rw [hWi i]
    have e : ((W₁ i).prod (W₂ i)) ≃ₗ[k] W₁ i × W₂ i :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_prod]
  have hdim_sub :
      Module.finrank k (((monodromyWeightFiltration (LinearMap.prodMap N₁ N₂) hNp) (i - 1)).comap
        ((monodromyWeightFiltration (LinearMap.prodMap N₁ N₂) hNp) i).subtype) =
      Module.finrank k ((W₁ (i - 1)).comap (W₁ i).subtype) +
      Module.finrank k ((W₂ (i - 1)).comap (W₂ i).subtype) := by
    rw [hWi i, hWi (i - 1)]
    let e : (((W₁ (i - 1)).prod (W₂ (i - 1))).comap ((W₁ i).prod (W₂ i)).subtype) ≃ₗ[k]
        (W₁ (i - 1)).comap (W₁ i).subtype × (W₂ (i - 1)).comap (W₂ i).subtype :=
      { toFun := fun x => (⟨⟨x.1.1.1, x.1.2.1⟩, x.2.1⟩, ⟨⟨x.1.1.2, x.1.2.2⟩, x.2.2⟩)
        invFun := fun y => ⟨⟨(y.1.1.1, y.2.1.1), ⟨y.1.1.2, y.2.1.2⟩⟩, ⟨y.1.2, y.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_prod]
  have hsum_top := Submodule.finrank_quotient_add_finrank
    (((monodromyWeightFiltration (LinearMap.prodMap N₁ N₂) hNp) (i - 1)).comap
      ((monodromyWeightFiltration (LinearMap.prodMap N₁ N₂) hNp) i).subtype)
  change Module.finrank k (gr (monodromyWeightFiltration (LinearMap.prodMap N₁ N₂) hNp) i) + _ = _ at hsum_top
  rw [hdim_top, hdim_sub] at hsum_top
  change Module.finrank k (gr (monodromyWeightFiltration N₁ hN₁) i) + _ = _ at h1
  change Module.finrank k (gr (monodromyWeightFiltration N₂ hN₂) i) + _ = _ at h2
  omega

/-- Jordan-block multiplicity identity: in any nilpotent cyclic decomposition of `(V, N)` into
blocks `C i` of dimension `d i`, `finrank P_m` equals the number of blocks of dimension `m + 1`. -/
theorem finrank_primitiveSubspace_eq_jordan_count {N : Module.End k V} (hN : IsNilpotent N)
    {s : ℕ} {d : Fin s → ℕ} {v : Fin s → V}
    (hd : ∀ i, 0 < d i)
    (hNd : ∀ i, (N ^ d i) (v i) = 0)
    (hlin : ∀ i, LinearIndependent k (fun r : Fin (d i) => (N ^ (r : ℕ)) (v i)))
    (hint : DirectSum.IsInternal (fun i =>
      Submodule.span k (Set.range fun r : Fin (d i) => (N ^ (r : ℕ)) (v i))))
    (m : ℕ) :
    Module.finrank k (primitiveSubspace N hN m) =
      (Finset.univ.filter fun i : Fin s => d i = m + 1).card := by
  let C : Fin s → Submodule k V := fun i =>
    Submodule.span k (Set.range fun r : Fin (d i) => (N ^ (r : ℕ)) (v i))
  have hinv : ∀ i, (C i).map N ≤ C i := by
    rintro i _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨r, rfl⟩
      rw [← Module.End.mul_apply, ← pow_succ']
      by_cases hr : (r : ℕ) + 1 < d i
      · exact Submodule.subset_span ⟨⟨(r : ℕ) + 1, hr⟩, rfl⟩
      · have heq : (r : ℕ) + 1 = d i := by omega
        rw [heq, hNd i]; exact Submodule.zero_mem _
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  let NC : ∀ i, Module.End k (C i) := fun i => N.restrict fun x hx => hinv i ⟨x, hx, rfl⟩
  have hNC_nilp : ∀ i, IsNilpotent (NC i) := by
    intro i
    obtain ⟨M, hM⟩ := hN
    refine ⟨M, ?_⟩
    ext x
    have hpow : ∀ l : ℕ, ((NC i ^ l) x : V) = (N ^ l) x.1 := by
      intro l; induction l with
      | zero => rfl
      | succ l ihl =>
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change N ((NC i ^ l) x : V) = N ((N ^ l) x.1); rw [ihl]
    simp [hpow, hM]
  -- Dimension of gr W j on V equals the sum of dimensions over the blocks C i
  have hdim_gr_sum : ∀ j : ℤ,
      Module.finrank k (gr (monodromyWeightFiltration N hN) j) =
        ∑ i : Fin s, Module.finrank k (gr (monodromyWeightFiltration (NC i) (hNC_nilp i)) j) := by
    intro j
    let hpi_equiv : (∀ i : Fin s, C i) ≃ₗ[k] V :=
      (DirectSum.linearEquivFunOnFintype k (Fin s) (fun i => C i)).symm.trans
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap C) hint)
    let Npi : Module.End k (∀ i : Fin s, C i) :=
      { toFun := fun f i => NC i (f i)
        map_add' := fun f g => funext fun i => map_add _ _ _
        map_smul' := fun c f => funext fun i => by change (NC i) (c • f i) = c • (NC i) (f i); exact map_smul _ _ _ }
    have hcomm : hpi_equiv.toLinearMap.comp Npi = N.comp hpi_equiv.toLinearMap := by
      apply LinearMap.ext; intro f
      classical
      have hsymm : ∀ g : ∀ i : Fin s, C i,
          DirectSum.coeLinearMap C
            ((DirectSum.linearEquivFunOnFintype k (Fin s) (fun i => C i)).symm g) =
          ∑ i : Fin s, (g i : V) := by
        intro g
        have hg : g = ∑ i : Fin s, Pi.single i (g i) := by
          ext i; simp [Finset.sum_apply]
        have hsingle : ∀ (i : Fin s) (x : C i),
            (DirectSum.linearEquivFunOnFintype k (Fin s) (fun i => C i)).symm (Pi.single i x) =
              DirectSum.of (fun i => C i) i x := by
          intro i x
          apply (DirectSum.linearEquivFunOnFintype k (Fin s) (fun i => C i)).injective
          rw [LinearEquiv.apply_symm_apply]
          ext j
          by_cases h : i = j
          · subst h; simp [DirectSum.linearEquivFunOnFintype_apply]
          · simp [DirectSum.linearEquivFunOnFintype_apply, DirectSum.of_apply, h]
        conv_lhs => rw [hg, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hsingle, DirectSum.coeLinearMap_of]
      change DirectSum.coeLinearMap C
          ((DirectSum.linearEquivFunOnFintype k (Fin s) (fun i => C i)).symm (Npi f)) =
        N (DirectSum.coeLinearMap C
          ((DirectSum.linearEquivFunOnFintype k (Fin s) (fun i => C i)).symm f))
      rw [hsymm, hsymm, map_sum]
      exact Finset.sum_congr rfl fun i _ => rfl
    have hNpi_nilp : IsNilpotent Npi := by
      obtain ⟨M, hM⟩ := hN
      refine ⟨M, ?_⟩
      apply LinearMap.ext; intro f; funext i
      have hpow : ∀ l : ℕ, (Npi ^ l) f i = (NC i ^ l) (f i) := by
        intro l; induction l with
        | zero => rfl
        | succ l ihl =>
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
          change NC i ((Npi ^ l) f i) = NC i ((NC i ^ l) (f i)); rw [ihl]
      have hpow2 : ∀ l : ℕ, ((NC i ^ l) (f i) : V) = (N ^ l) (f i).1 := by
        intro l; induction l with
        | zero => rfl
        | succ l ihl =>
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
          change N ((NC i ^ l) (f i) : V) = N ((N ^ l) (f i).1); rw [ihl]
      rw [hpow]
      exact Subtype.ext (by rw [hpow2, hM]; rfl)
    -- Compute W_j(Npi) = pi (fun i => W_j(NC i)) by uniqueness
    let Wpi : ℤ → Submodule k (∀ i : Fin s, C i) := fun l =>
      Submodule.pi Set.univ fun i => monodromyWeightFiltration (NC i) (hNC_nilp i) l
    have hWpi : IsMonodromyWeightFiltration Npi Wpi := by
      have hpow_pi : ∀ (l : ℕ) (f : ∀ i : Fin s, C i) (i : Fin s),
          (Npi ^ l) f i = (NC i ^ l) (f i) := by
        intro l; induction l with
        | zero => intro _ _; rfl
        | succ l ihl =>
          intro f i; rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
          change NC i ((Npi ^ l) f i) = NC i ((NC i ^ l) (f i)); rw [ihl]
      have hs_pi : ∀ l : ℤ, (Wpi l).map Npi ≤ Wpi (l - 2) := by
        rintro l _ ⟨f, hf, rfl⟩ i _
        exact monodromyWeightFiltration_maps_le (hNC_nilp i) l ⟨f i, hf i trivial, rfl⟩
      refine ⟨?_, ?_, ?_, hs_pi, ?_⟩
      · intro a b hab f hf i _
        exact (isMonodromyWeightFiltration_monodromyWeightFiltration (NC i) (hNC_nilp i)).mono
          hab (hf i trivial)
      · by_cases hne : Nonempty (Fin s)
        · choose a ha using fun i =>
            (isMonodromyWeightFiltration_monodromyWeightFiltration (NC i) (hNC_nilp i)).exists_bot
          refine ⟨Finset.univ.inf' Finset.univ_nonempty a, fun l hl => ?_⟩
          ext f; simp only [Wpi, Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_bot]
          constructor
          · intro hf; ext i
            have := ha i l (hl.trans (Finset.inf'_le a (Finset.mem_univ i)))
            have hmem := hf i; rw [this, Submodule.mem_bot] at hmem; simp [hmem]
          · rintro rfl i; exact Submodule.zero_mem _
        · refine ⟨0, fun l _ => ?_⟩
          ext f; simp only [Wpi, Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_bot]
          constructor
          · intro _; ext i; exact (hne ⟨i⟩).elim
          · rintro rfl i; exact (hne ⟨i⟩).elim
      · by_cases hne : Nonempty (Fin s)
        · choose b hb using fun i =>
            (isMonodromyWeightFiltration_monodromyWeightFiltration (NC i) (hNC_nilp i)).exists_top
          refine ⟨Finset.univ.sup' Finset.univ_nonempty b, fun l hl => ?_⟩
          ext f; simp only [Wpi, Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_top,
            iff_true]
          intro i
          rw [hb i l ((Finset.le_sup' b (Finset.mem_univ i)).trans hl)]; trivial
        · refine ⟨0, fun l _ => ?_⟩
          ext f; simp only [Wpi, Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_top,
            iff_true]
          intro i; exact (hne ⟨i⟩).elim
      · intro r
        constructor
        · intro a b hab
          obtain ⟨x, rfl⟩ := grMk_surjective Wpi (r : ℤ) a
          obtain ⟨y, rfl⟩ := grMk_surjective Wpi (r : ℤ) b
          have hsub0 : grPow Npi Wpi hs_pi (r : ℤ) r (grMk Wpi (r : ℤ) (x - y)) = 0 := by
            rw [map_sub, map_sub, hab, sub_self]
          rw [grPow_grMk, grMk_eq_zero_iff] at hsub0
          rw [← sub_eq_zero, ← map_sub, grMk_eq_zero_iff]
          intro i _
          have hi0 : grPow (NC i) _ (monodromyWeightFiltration_maps_le (hNC_nilp i)) (r : ℤ) r
              (grMk _ (r : ℤ) ⟨(x - y).1 i, (x - y).2 i trivial⟩) = 0 := by
            rw [grPow_grMk, grMk_eq_zero_iff]
            have := hsub0 i trivial
            change (Npi ^ r) (x - y).1 i ∈ _ at this
            rwa [hpow_pi] at this
          exact (grMk_eq_zero_iff _ _ _).mp
            ((monodromyWeightFiltration_bijective_grPow (hNC_nilp i) r).1
              (hi0.trans (map_zero _).symm))
        · intro b
          obtain ⟨y, rfl⟩ := grMk_surjective Wpi ((r : ℤ) - 2 * r) b
          have hex : ∀ i : Fin s, ∃ u : monodromyWeightFiltration (NC i) (hNC_nilp i) (r : ℤ),
              (NC i ^ r) u.1 - y.1 i ∈
                monodromyWeightFiltration (NC i) (hNC_nilp i) ((r : ℤ) - 2 * r - 1) := by
            intro i
            obtain ⟨a, ha⟩ := (monodromyWeightFiltration_bijective_grPow (hNC_nilp i) r).2
              (grMk _ _ ⟨y.1 i, y.2 i trivial⟩)
            obtain ⟨u, rfl⟩ := grMk_surjective _ (r : ℤ) a
            rw [grPow_grMk] at ha
            refine ⟨u, ?_⟩
            have h0 : grMk (monodromyWeightFiltration (NC i) (hNC_nilp i)) ((r : ℤ) - 2 * r)
                ((⟨(NC i ^ r) u.1, map_pow_le_of_shift _ _ (monodromyWeightFiltration_maps_le (hNC_nilp i)) r r ⟨u.1, u.2, rfl⟩⟩ :
                  monodromyWeightFiltration (NC i) (hNC_nilp i) ((r : ℤ) - 2 * r)) -
                 (⟨y.1 i, y.2 i trivial⟩ :
                  monodromyWeightFiltration (NC i) (hNC_nilp i) ((r : ℤ) - 2 * r))) = 0 := by
              rw [map_sub, ha, sub_self]
            exact (grMk_eq_zero_iff _ _ _).mp h0
          choose u hu using hex
          refine ⟨grMk Wpi (r : ℤ) ⟨fun i => (u i).1, fun i _ => (u i).2⟩, ?_⟩
          rw [grPow_grMk, ← sub_eq_zero, ← map_sub, grMk_eq_zero_iff]
          intro i _
          change (Npi ^ r) (fun i => (u i).1) i - y.1 i ∈ _
          rw [hpow_pi]
          exact hu i
    have hWpi_eq : monodromyWeightFiltration Npi hNpi_nilp = Wpi :=
      ((eq_monodromyWeightFiltration_iff Npi hNpi_nilp Wpi).mpr hWpi).symm
    have hgr_eq_pi : Module.finrank k (gr (monodromyWeightFiltration N hN) j) =
        Module.finrank k (gr Wpi j) := by
      rw [← hWpi_eq]
      have hmap_eq := fun l => map_monodromyWeightFiltration_eq_of_equiv hNpi_nilp hN
        hpi_equiv hcomm l
      let e_top : monodromyWeightFiltration Npi hNpi_nilp j ≃ₗ[k]
          monodromyWeightFiltration N hN j :=
        { toFun := fun x => ⟨hpi_equiv x.1, (hmap_eq j) ▸ ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨hpi_equiv.symm y.1, by
            have hy : y.1 ∈ (monodromyWeightFiltration Npi hNpi_nilp j).map hpi_equiv.toLinearMap :=
              (hmap_eq j).symm ▸ y.2
            rcases hy with ⟨x, hx, hxe⟩
            have : hpi_equiv.symm y.1 = x := hpi_equiv.injective (by simpa using hxe.symm)
            rwa [this]⟩
          left_inv := fun x => Subtype.ext (hpi_equiv.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (hpi_equiv.apply_symm_apply y.1)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      let e_sub : ((monodromyWeightFiltration Npi hNpi_nilp (j - 1)).comap
            (monodromyWeightFiltration Npi hNpi_nilp j).subtype) ≃ₗ[k]
          ((monodromyWeightFiltration N hN (j - 1)).comap
            (monodromyWeightFiltration N hN j).subtype) :=
        { toFun := fun x => ⟨e_top x.1, (hmap_eq (j - 1)) ▸ ⟨x.1.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨e_top.symm y.1, by
            have hy : y.1.1 ∈ (monodromyWeightFiltration Npi hNpi_nilp (j - 1)).map
                hpi_equiv.toLinearMap := (hmap_eq (j - 1)).symm ▸ y.2
            rcases hy with ⟨x, hx, hxe⟩
            have : (e_top.symm y.1).1 = x := hpi_equiv.injective (by simpa [e_top] using hxe.symm)
            change (e_top.symm y.1).1 ∈ monodromyWeightFiltration Npi hNpi_nilp (j - 1)
            rwa [this]⟩
          left_inv := fun x => Subtype.ext (e_top.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e_top.apply_symm_apply y.1)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      have hf1 := Submodule.finrank_quotient_add_finrank
        ((monodromyWeightFiltration N hN (j - 1)).comap (monodromyWeightFiltration N hN j).subtype)
      have hf2 := Submodule.finrank_quotient_add_finrank
        ((monodromyWeightFiltration Npi hNpi_nilp (j - 1)).comap
          (monodromyWeightFiltration Npi hNpi_nilp j).subtype)
      rw [← e_top.finrank_eq, ← e_sub.finrank_eq] at hf1
      change Module.finrank k (gr (monodromyWeightFiltration N hN) j) + _ = _ at hf1
      change Module.finrank k (gr (monodromyWeightFiltration Npi hNpi_nilp) j) + _ = _ at hf2
      omega
    rw [hgr_eq_pi]
    have hsum_top := Submodule.finrank_quotient_add_finrank
      ((Wpi (j - 1)).comap (Wpi j).subtype)
    have hsum_i : ∀ i : Fin s,
        Module.finrank k (gr (monodromyWeightFiltration (NC i) (hNC_nilp i)) j) +
        Module.finrank k ((monodromyWeightFiltration (NC i) (hNC_nilp i) (j - 1)).comap
          (monodromyWeightFiltration (NC i) (hNC_nilp i) j).subtype) =
        Module.finrank k (monodromyWeightFiltration (NC i) (hNC_nilp i) j) :=
      fun i => Submodule.finrank_quotient_add_finrank _
    have hdim_pi : ∀ l : ℤ,
        Module.finrank k (Wpi l) =
          ∑ i : Fin s, Module.finrank k (monodromyWeightFiltration (NC i) (hNC_nilp i) l) := by
      intro l
      let e : Wpi l ≃ₗ[k] (∀ i : Fin s, monodromyWeightFiltration (NC i) (hNC_nilp i) l) :=
        { toFun := fun x i => ⟨x.1 i, x.2 i trivial⟩
          invFun := fun f => ⟨fun i => (f i).1, fun i _ => (f i).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, Module.finrank_pi_fintype]
    have hdim_sub : Module.finrank k ((Wpi (j - 1)).comap (Wpi j).subtype) =
        ∑ i : Fin s, Module.finrank k ((monodromyWeightFiltration (NC i) (hNC_nilp i) (j - 1)).comap
          (monodromyWeightFiltration (NC i) (hNC_nilp i) j).subtype) := by
      let e : ((Wpi (j - 1)).comap (Wpi j).subtype) ≃ₗ[k]
          (∀ i : Fin s, (monodromyWeightFiltration (NC i) (hNC_nilp i) (j - 1)).comap
            (monodromyWeightFiltration (NC i) (hNC_nilp i) j).subtype) :=
        { toFun := fun x i => ⟨⟨x.1.1 i, x.1.2 i trivial⟩, x.2 i trivial⟩
          invFun := fun f => ⟨⟨fun i => (f i).1.1, fun i _ => (f i).1.2⟩, fun i _ => (f i).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, Module.finrank_pi_fintype]
    have htot : (∑ i : Fin s, Module.finrank k (gr (monodromyWeightFiltration (NC i) (hNC_nilp i)) j)) +
        (∑ i : Fin s, Module.finrank k ((monodromyWeightFiltration (NC i) (hNC_nilp i) (j - 1)).comap
          (monodromyWeightFiltration (NC i) (hNC_nilp i) j).subtype)) =
        ∑ i : Fin s, Module.finrank k (monodromyWeightFiltration (NC i) (hNC_nilp i) j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hsum_i i
    rw [hdim_pi j, hdim_sub] at hsum_top
    change Module.finrank k (gr Wpi j) + _ = _ at hsum_top
    omega
  -- On a single cyclic block of size d i, finrank P_m = 1 if d i = m + 1 else 0
  have hsingle : ∀ i : Fin s,
      Module.finrank k (primitiveSubspace (NC i) (hNC_nilp i) m) =
        if d i = m + 1 then 1 else 0 := by
    intro i
    let W := monodromyWeightFiltration (NC i) (hNC_nilp i)
    let bi : Module.Basis (Fin (d i)) k (C i) := Module.Basis.span (hlin i)
    have hbi_coe : ∀ r : Fin (d i), (bi r : V) = (N ^ (r : ℕ)) (v i) := fun r =>
      congrArg Subtype.val (Module.Basis.span_apply (hlin i) r)
    -- Compute finrank (gr W j) = if ∃ r : Fin (d i), d i - 1 - 2r = j then 1 else 0
    have hgr_single : ∀ j : ℤ,
        Module.finrank k (gr W j) =
          if ∃ r : Fin (d i), (d i : ℤ) - 1 - 2 * (r : ℤ) = j then 1 else 0 := by
      intro j
      let F : ℤ → Submodule k (C i) := fun l =>
        (Submodule.span k {w | ∃ r : Fin (d i),
          (d i : ℤ) - 1 - 2 * (r : ℤ) ≤ l ∧ w = (N ^ (r : ℕ)) (v i)}).comap (C i).subtype
      have hdim_F : ∀ l : ℤ,
          Module.finrank k (F l) =
            (Finset.univ.filter fun r : Fin (d i) => (d i : ℤ) - 1 - 2 * (r : ℤ) ≤ l).card := by
        intro l
        let S := Finset.univ.filter fun r : Fin (d i) => (d i : ℤ) - 1 - 2 * (r : ℤ) ≤ l
        have hF_eq : F l = Submodule.span k (Set.range fun r : S => bi r.1) := by
          ext x
          simp only [F, Submodule.mem_comap, Submodule.coe_subtype]
          constructor
          · intro hx
            have hmem : ∀ w ∈ Submodule.span k {w | ∃ r : Fin (d i),
                (d i : ℤ) - 1 - 2 * (r : ℤ) ≤ l ∧ w = (N ^ (r : ℕ)) (v i)},
                w ∈ (Submodule.span k (Set.range fun r : S => bi r.1)).map (C i).subtype := by
              intro w hw
              induction hw using Submodule.span_induction with
              | mem y hy =>
                rcases hy with ⟨r, hr, rfl⟩
                refine ⟨bi r, Submodule.subset_span ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩, rfl⟩, ?_⟩
                exact hbi_coe r
              | zero => exact Submodule.zero_mem _
              | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
              | smul c a _ ha => exact Submodule.smul_mem _ c ha
            obtain ⟨z, hz, hzx⟩ := hmem x.1 hx
            rwa [show x = z from Subtype.ext hzx.symm]
          · intro hx
            induction hx using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨⟨r, hr⟩, rfl⟩
              exact Submodule.subset_span ⟨r, (Finset.mem_filter.mp hr).2, hbi_coe r⟩
            | zero => exact Submodule.zero_mem _
            | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
            | smul c a _ ha => exact Submodule.smul_mem _ c ha
        rw [hF_eq]
        change Module.finrank k (Submodule.span k (Set.range (bi ∘ Subtype.val))) = _
        rw [finrank_span_eq_card (bi.linearIndependent.comp Subtype.val Subtype.val_injective),
          Fintype.card_coe]
      have hW_eq_F : W = F := by
        funext l
        change monodromyWeightFiltration (NC i) (hNC_nilp i) l = F l
        rw [monodromyWeightFiltration_eq_iSup_ker_inf_range (hNC_nilp i) l]
        have hNC_pow : ∀ (q : ℕ) (r : Fin (d i)),
            ((NC i) ^ q) (bi r) =
              if h : (r : ℕ) + q < d i then bi ⟨(r : ℕ) + q, h⟩ else 0 := by
          intro q r
          have hsub : ∀ t : ℕ, (((NC i) ^ t) (bi r) : V) = (N ^ (t + (r : ℕ))) (v i) := by
            intro t; induction t with
            | zero => simpa using hbi_coe r
            | succ t iht =>
              rw [pow_succ', Module.End.mul_apply]
              change N (((NC i) ^ t) (bi r) : V) = (N ^ (t + 1 + (r : ℕ))) (v i)
              rw [iht, ← Module.End.mul_apply, ← pow_succ']; congr 2; omega
          split_ifs with h
          · apply Subtype.ext; rw [hsub, hbi_coe]; congr 2; dsimp; omega
          · apply Subtype.ext; rw [hsub]
            have heq : q + (r : ℕ) = (q + (r : ℕ) - d i) + d i := by omega
            rw [heq, pow_add, Module.End.mul_apply, hNd i, map_zero]; rfl
        apply le_antisymm
        · refine iSup₂_le fun p q => iSup_le fun hpq x hx => ?_
          rcases hx with ⟨hker, y, rfl⟩
          have hy := (bi.sum_repr y).symm
          rw [hy, map_sum]
          refine Submodule.sum_mem _ fun r _ => ?_
          rw [map_smul, hNC_pow]
          split_ifs with hr
          · by_cases hlt : (r : ℕ) + q + (p + 1) < d i
            · have hval : bi.repr y r = 0 := by
                have hk : ((NC i) ^ (p + 1)) (((NC i) ^ q) y) = 0 := hker
                rw [hy, map_sum, map_sum] at hk
                have := congrArg (fun z => bi.repr z ⟨(r : ℕ) + q + (p + 1), hlt⟩) hk
                simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul,
                  Finsupp.smul_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
                have ht : ∀ r' : Fin (d i),
                    bi.repr y r' • bi.repr (((NC i) ^ (p + 1)) (((NC i) ^ q) (bi r')))
                      ⟨(r : ℕ) + q + (p + 1), hlt⟩ = if r' = r then bi.repr y r else 0 := by
                  intro r'
                  by_cases heq : r' = r
                  · subst heq
                    rw [ite_eq_left rfl, hNC_pow, dite_eq_left hr, hNC_pow, dite_eq_left hlt]
                    simp [Module.Basis.repr_self]
                  · rw [ite_eq_right heq, hNC_pow]
                    by_cases h1 : (r' : ℕ) + q < d i
                    · rw [dite_eq_left h1, hNC_pow]
                      by_cases h2 : (r' : ℕ) + q + (p + 1) < d i
                      · rw [dite_eq_left h2, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
                        · simp
                        · intro hfin; apply heq; apply Fin.ext
                          have := congrArg Fin.val hfin; dsimp at this; omega
                      · rw [dite_eq_right h2, map_zero, Finsupp.coe_zero, Pi.zero_apply, smul_zero]
                    · rw [dite_eq_right h1, map_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply,
                        smul_zero]
                simp_rw [ht] at this
                simpa using this
              simp [hval]
            · refine Submodule.smul_mem _ _ ?_
              exact Submodule.subset_span ⟨⟨(r : ℕ) + q, hr⟩, by push_cast; omega, hbi_coe ⟨(r : ℕ) + q, hr⟩⟩
          · simp
        · intro x hx
          simp only [F, Submodule.mem_comap, Submodule.coe_subtype] at hx
          have hmem : ∀ w ∈ Submodule.span k {w | ∃ r : Fin (d i),
              (d i : ℤ) - 1 - 2 * (r : ℤ) ≤ l ∧ w = (N ^ (r : ℕ)) (v i)},
              w ∈ (⨆ (p : ℕ) (q : ℕ) (_ : (p : ℤ) - q = l),
                (LinearMap.ker ((NC i) ^ (p + 1)) ⊓ LinearMap.range ((NC i) ^ q))).map (C i).subtype := by
            intro w hw
            induction hw using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨r, hr, rfl⟩
              let q : ℕ := (r : ℕ)
              let p : ℕ := (l + q).toNat
              have hpq : (p : ℤ) - q = l := by omega
              refine ⟨bi r, ?_, hbi_coe r⟩
              refine Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem q
                (Submodule.mem_iSup_of_mem hpq ?_))
              constructor
              · change ((NC i) ^ (p + 1)) (bi r) = 0
                rw [hNC_pow, dite_eq_right (by omega)]
              · refine ⟨bi ⟨0, hd i⟩, ?_⟩
                rw [hNC_pow, dite_eq_left (by change 0 + q < d i; omega)]
                apply Subtype.ext; rw [hbi_coe, hbi_coe]; congr 2; dsimp; omega
            | zero => exact Submodule.zero_mem _
            | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
            | smul c a _ ha => exact Submodule.smul_mem _ c ha
          obtain ⟨z, hz, hzx⟩ := hmem x.1 hx
          rwa [show x = z from Subtype.ext hzx.symm]
      have hdim_q := Submodule.finrank_quotient_add_finrank ((W (j - 1)).comap (W j).subtype)
      have hsub_eq : Module.finrank k ((W (j - 1)).comap (W j).subtype) =
          Module.finrank k (W (j - 1)) := by
        have hle : W (j - 1) ≤ W j :=
          (isMonodromyWeightFiltration_monodromyWeightFiltration (NC i) (hNC_nilp i)).mono
            (by linarith)
        let e : ((W (j - 1)).comap (W j).subtype) ≃ₗ[k] W (j - 1) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact e.finrank_eq
      rw [hsub_eq, hW_eq_F, hdim_F j, hdim_F (j - 1)] at hdim_q
      by_cases hex : ∃ r : Fin (d i), (d i : ℤ) - 1 - 2 * (r : ℤ) = j
      · obtain ⟨r0, hr0⟩ := hex
        have hfilt : (Finset.univ.filter fun r : Fin (d i) => (d i : ℤ) - 1 - 2 * (r : ℤ) ≤ j) =
            insert r0 (Finset.univ.filter fun r : Fin (d i) =>
              (d i : ℤ) - 1 - 2 * (r : ℤ) ≤ j - 1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hr
            by_cases heq : r = r0
            · exact Or.inl heq
            · right; have : (d i : ℤ) - 1 - 2 * (r : ℤ) ≠ j := fun h => heq (Fin.ext (by omega)); omega
          · rintro (rfl | hr) <;> omega
        have hnotmem : r0 ∉ (Finset.univ.filter fun r : Fin (d i) =>
            (d i : ℤ) - 1 - 2 * (r : ℤ) ≤ j - 1) := by
          simp; omega
        rw [hfilt, Finset.card_insert_of_notMem hnotmem] at hdim_q
        rw [ite_eq_left ⟨r0, hr0⟩]
        have hgr_dim : Module.finrank k (gr W j) =
            Module.finrank k (↥(F j) ⧸ (F (j - 1)).comap (F j).subtype) :=
          congrArg (fun (G : ℤ → Submodule k (C i)) => Module.finrank k (gr G j)) hW_eq_F
        omega
      · have hfilt : (Finset.univ.filter fun r : Fin (d i) => (d i : ℤ) - 1 - 2 * (r : ℤ) ≤ j) =
            (Finset.univ.filter fun r : Fin (d i) => (d i : ℤ) - 1 - 2 * (r : ℤ) ≤ j - 1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hr
            by_contra h
            exact hex ⟨r, by omega⟩
          · intro hr; omega
        rw [hfilt] at hdim_q
        rw [ite_eq_right hex]
        have hgr_dim : Module.finrank k (gr W j) =
            Module.finrank k (↥(F j) ⧸ (F (j - 1)).comap (F j).subtype) :=
          congrArg (fun (G : ℤ → Submodule k (C i)) => Module.finrank k (gr G j)) hW_eq_F
        omega
    rw [finrank_primitiveSubspace (hNC_nilp i) m, hgr_single (m : ℤ), hgr_single ((m + 2 : ℕ) : ℤ)]
    have hdi := hd i
    by_cases h1 : d i = m + 1
    · rw [ite_eq_left h1]
      have ha : ∃ r : Fin (d i), (d i : ℤ) - 1 - 2 * (r : ℤ) = (m : ℤ) :=
        ⟨⟨0, hdi⟩, by change (d i : ℤ) - 1 - 2 * (0 : ℤ) = (m : ℤ); omega⟩
      have hb : ¬ ∃ r : Fin (d i), (d i : ℤ) - 1 - 2 * (r : ℤ) = ((m + 2 : ℕ) : ℤ) := by
        rintro ⟨r, hr⟩; omega
      rw [ite_eq_left ha, ite_eq_right hb]
    · rw [ite_eq_right h1]
      by_cases ha : ∃ r : Fin (d i), (d i : ℤ) - 1 - 2 * (r : ℤ) = (m : ℤ)
      · obtain ⟨r0, hr0⟩ := ha
        have hb : ∃ r : Fin (d i), (d i : ℤ) - 1 - 2 * (r : ℤ) = ((m + 2 : ℕ) : ℤ) :=
          ⟨⟨(r0 : ℕ) - 1, by omega⟩, by push_cast; omega⟩
        rw [ite_eq_left ⟨r0, hr0⟩, ite_eq_left hb]
      · have hb : ¬ ∃ r : Fin (d i), (d i : ℤ) - 1 - 2 * (r : ℤ) = ((m + 2 : ℕ) : ℤ) := by
          rintro ⟨r, hr⟩
          exact ha ⟨⟨(r : ℕ) + 1, by omega⟩, by push_cast; omega⟩
        rw [ite_eq_right ha, ite_eq_right hb]
  -- Combine via Primitive dimension formula
  have hV := finrank_primitiveSubspace_add hN m
  have hblocks : ∀ i : Fin s,
      Module.finrank k (primitiveSubspace (NC i) (hNC_nilp i) m) +
      Module.finrank k (gr (monodromyWeightFiltration (NC i) (hNC_nilp i)) ((m + 2 : ℕ) : ℤ)) =
      Module.finrank k (gr (monodromyWeightFiltration (NC i) (hNC_nilp i)) (m : ℤ)) :=
    fun i => finrank_primitiveSubspace_add (hNC_nilp i) m
  have hsum :
      (∑ i : Fin s, Module.finrank k (primitiveSubspace (NC i) (hNC_nilp i) m)) +
      (∑ i : Fin s, Module.finrank k (gr (monodromyWeightFiltration (NC i) (hNC_nilp i)) ((m + 2 : ℕ) : ℤ))) =
      ∑ i : Fin s, Module.finrank k (gr (monodromyWeightFiltration (NC i) (hNC_nilp i)) (m : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hblocks i
  rw [hdim_gr_sum (m : ℤ), hdim_gr_sum ((m + 2 : ℕ) : ℤ)] at hV
  have heq : Module.finrank k (primitiveSubspace N hN m) =
      ∑ i : Fin s, Module.finrank k (primitiveSubspace (NC i) (hNC_nilp i) m) := by omega
  rw [heq]
  simp_rw [hsingle]
  rw [Finset.sum_boole]
  simp

end TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration
