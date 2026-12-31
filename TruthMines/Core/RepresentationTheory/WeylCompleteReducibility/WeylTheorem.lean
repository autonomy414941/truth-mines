/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.RepresentationTheory.WeylCompleteReducibility.Casimir
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.Order.Atoms

import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Weyl's Complete Reducibility Theorem

This file proves **Weyl's Complete Reducibility Theorem** for finite-dimensional representations of
finite-dimensional semisimple Lie algebras over fields of characteristic zero, following:

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §6.3,
  Theorem 6.3.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, GTM 129, §9.3, Theorem 9.23.
* J.-P. Serre, *Complex Semisimple Lie Algebras*, Ch. I, §6, Theorem 2.
* A. W. Knapp, *Lie Groups Beyond an Introduction* (2nd ed.), Ch. I, §4, Theorem 1.79.

## Main Results

* `exists_isCompl_of_codim_one_of_isIrreducible`: codimension-1 splitting when the submodule is
  irreducible (via `[L, L] = L` in the trivial case and the kernel of the Casimir operator in
  the nontrivial case).
* `exists_isCompl_of_codim_one`: codimension-1 splitting for an arbitrary submodule (by induction
  on `Module.finrank K N`).
* `weyl_complete_reducibility` / `instComplementedLattice`: **Weyl's Complete Reducibility
  Theorem** — every `LieSubmodule K L M` admits a complementary `LieSubmodule`.
* `instIsAtomistic`: the lattice `LieSubmodule K L M` is atomistic.
* `exists_section_of_surjective` and `exists_retraction_of_injective`: every short exact sequence
  of finite-dimensional `L`-modules splits.
* `exists_directSum_isIrreducible` and `exists_lieModuleEquiv_directSum_isIrreducible`: every
  finite-dimensional `L`-module decomposes as a finite internal (and external) direct sum of
  irreducible `LieSubmodule`s.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.RepresentationTheory.WeylCompleteReducibility

open LieAlgebra LieModule LinearMap Module
open scoped DirectSum

section LatticeHelpers

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

omit [LieAlgebra K L] [LieModule K L M] in
/-- Strictly ordered `LieSubmodule`s induce strictly ordered underlying `Submodule`s. -/
private lemma toSubmodule_lt_of_lt {A B : LieSubmodule K L M} (h : A < B) :
    A.toSubmodule < B.toSubmodule :=
  lt_of_le_of_ne h.le fun hEq => h.ne (SetLike.ext fun x => SetLike.ext_iff.mp hEq x)

/-- Construct a `LieModuleEquiv` from a bijective `LieModuleHom`. -/
private noncomputable def lieModuleEquivOfBijective
    {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
    (f : M →ₗ⁅K,L⁆ N) (hf : Function.Bijective f) : M ≃ₗ⁅K,L⁆ N :=
  { Equiv.ofBijective f hf with
    map_add' := fun x y => map_add f x y
    map_smul' := fun c x => map_smul f c x
    map_lie' := fun {x m} => f.map_lie x m }

omit [LieAlgebra K L] [LieModule K L M] in
/-- An atomic `LieSubmodule` is irreducible as a `LieModule`. -/
theorem isIrreducible_of_isAtom (W : LieSubmodule K L M) (hW : IsAtom W) :
    LieModule.IsIrreducible K L W := by
  have : Nontrivial W := (LieSubmodule.nontrivial_iff_ne_bot K L M).mpr hW.1
  refine LieModule.IsIrreducible.mk fun U hU => ?_
  let U' : LieSubmodule K L M := U.map W.incl
  have hU'_le : U' ≤ W := by
    rintro x ⟨u, -, rfl⟩
    exact u.2
  have hU'_ne : U' ≠ ⊥ := by
    intro hbot
    apply hU
    rw [eq_bot_iff]
    intro u hu
    have hmem : (u : M) ∈ U' := ⟨u, hu, rfl⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hU'_eq : U' = W := (hW.le_iff.mp hU'_le).resolve_left hU'_ne
  rw [eq_top_iff]
  intro w _
  have hw : (w : M) ∈ U' := by
    rw [hU'_eq]
    exact w.2
  rcases hw with ⟨u, hu, huw⟩
  have hu_in : u ∈ U := hu
  have hEq : w = u := Subtype.ext huw.symm
  rw [hEq]
  exact hu_in

omit [LieAlgebra K L] [LieModule K L M] in
/-- Every nonzero `LieSubmodule` of a finite-dimensional module contains an atomic
(hence irreducible) `LieSubmodule`. -/
theorem exists_isAtom_le [Module.Finite K M] (N : LieSubmodule K L M) (hN : N ≠ ⊥) :
    ∃ W : LieSubmodule K L M, IsAtom W ∧ W ≤ N := by
  have hAux : ∀ d : ℕ, ∀ A : LieSubmodule K L M, A ≠ ⊥ → Module.finrank K A = d →
      ∃ W : LieSubmodule K L M, IsAtom W ∧ W ≤ A := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro A hA hd
      by_cases hAtom : IsAtom A
      · exact ⟨A, hAtom, le_rfl⟩
      · have hnot : ¬ ∀ B : LieSubmodule K L M, B < A → B = ⊥ := by
          intro hall
          exact hAtom ⟨hA, hall⟩
        push Not at hnot
        rcases hnot with ⟨B, hBA, hBne⟩
        have hlt : Module.finrank K B < d := by
          rw [← hd]
          exact Submodule.finrank_lt_finrank_of_lt (toSubmodule_lt_of_lt hBA)
        obtain ⟨W, hW, hWB⟩ := ih (Module.finrank K B) hlt B hBne rfl
        exact ⟨W, hW, hWB.trans hBA.le⟩
  exact hAux (Module.finrank K N) N hN rfl

omit [LieAlgebra K L] [LieModule K L M] in
/-- If `W ≤ N` are `LieSubmodule`s and `W` is irreducible, then the corresponding submodule
`W.comap N.incl` of `N` is also irreducible. -/
private lemma isIrreducible_comap_incl {W N : LieSubmodule K L M} (hWN : W ≤ N)
    [LieModule.IsIrreducible K L W] :
    LieModule.IsIrreducible K L (W.comap N.incl) := by
  have : Nontrivial W := LieModule.nontrivial_of_isIrreducible K L W
  let e : W ≃ₗ⁅K,L⁆ (W.comap N.incl : LieSubmodule K L N) :=
    { toFun := fun w => ⟨⟨w.1, hWN w.2⟩, w.2⟩
      invFun := fun u => ⟨u.1.1, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  have : Nontrivial (W.comap N.incl) := e.symm.toEquiv.nontrivial
  refine LieModule.IsIrreducible.mk fun U hU => ?_
  let U' : LieSubmodule K L W := U.comap (e : W →ₗ⁅K,L⁆ (W.comap N.incl))
  have hU'_ne : U' ≠ ⊥ := by
    intro hbot
    apply hU
    rw [eq_bot_iff]
    intro u hu
    have hmem : e.symm u ∈ U' := by
      change e (e.symm u) ∈ U
      simpa using hu
    rw [hbot, LieSubmodule.mem_bot] at hmem
    calc u = e (e.symm u) := (e.apply_symm_apply u).symm
      _ = e 0 := by rw [hmem]
      _ = 0 := map_zero e
  have hU'_top : U' = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top U').resolve_left hU'_ne
  rw [eq_top_iff]
  intro u _
  have : e.symm u ∈ U' := hU'_top ▸ LieSubmodule.mem_top _
  simpa [U'] using this

/-- Pushing a complementary `Submodule` into `LieSubmodule` when the Lie action is trivial. -/
private def lieSubmoduleOfIsTrivial [LieModule.IsTrivial L M] (V : Submodule K M) :
    LieSubmodule K L M where
  __ := V
  lie_mem {x m} _ := by
    rw [trivial_lie_zero]
    exact V.zero_mem

end LatticeHelpers

section CodimOneSplitting

universe uM

variable {K L : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSemisimple K L]

/-- **Codimension-1 splitting (irreducible submodule case)** (Humphreys §6.3):
if `N` is an irreducible `LieSubmodule` of codimension 1 in a finite-dimensional `L`-module `M`,
then `N` has a complementary `LieSubmodule` `N'`. -/
theorem exists_isCompl_of_codim_one_of_isIrreducible
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M]
    (N : LieSubmodule K L M) (hcodim : Module.finrank K (M ⧸ N) = 1)
    [LieModule.IsIrreducible K L N] :
    ∃ N' : LieSubmodule K L M, IsCompl N N' := by
  have hQtriv : LieModule.IsTrivial L (M ⧸ N) := isTrivial_of_finrank_eq_one hcodim
  have hlie_mem_N : ∀ (x : L) (m : M), ⁅x, m⁆ ∈ N := by
    intro x m
    rw [← LieSubmodule.Quotient.mk_eq_zero N, LieModuleHom.map_lie]
    exact hQtriv.trivial x (LieSubmodule.Quotient.mk' N m)
  by_cases hNtriv : LieModule.IsTrivial L N
  · -- Case 1: `L` acts trivially on `N`, hence `[L, L] = L` acts trivially on all of `M`.
    have hMtriv : LieModule.IsTrivial L M := by
      refine ⟨fun x m => ?_⟩
      have hx : x ∈ (LieAlgebra.derivedSeries K L 1 : LieIdeal K L) := by
        rw [derivedSeries_one_eq_top_of_isSemisimple]
        exact LieSubmodule.mem_top x
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨a, -, b, -, rfl⟩
        have hb : ⁅b, m⁆ ∈ N := hlie_mem_N b m
        have ha : ⁅a, m⁆ ∈ N := hlie_mem_N a m
        have h1 : ⁅a, ⁅b, m⁆⁆ = 0 := by
          have := hNtriv.trivial a ⟨⁅b, m⁆, hb⟩
          exact congr_arg Subtype.val this
        have h2 : ⁅b, ⁅a, m⁆⁆ = 0 := by
          have := hNtriv.trivial b ⟨⁅a, m⁆, ha⟩
          exact congr_arg Subtype.val this
        rw [lie_lie, h1, h2, sub_self]
      | zero => simp
      | add y z _ _ hy hz => rw [add_lie, hy, hz, add_zero]
      | smul c y _ hy => rw [smul_lie, hy, smul_zero]
    have : LieModule.IsTrivial L M := hMtriv
    obtain ⟨V, hV⟩ := Submodule.exists_isCompl N.toSubmodule
    refine ⟨lieSubmoduleOfIsTrivial V, ?_⟩
    exact (LieSubmodule.isCompl_toSubmodule).mp hV
  · -- Case 2: `N` is nontrivial irreducible; use the Casimir operator of `effectiveIdeal K L N`.
    have : LieAlgebra.HasTrivialRadical K L := inferInstance
    have : LieAlgebra.IsKilling K L := inferInstance
    let I : LieIdeal K L := LieModule.ker K L N
    let L₀ : LieIdeal K L := effectiveIdeal K L N
    have hcomplIL : IsCompl I L₀ := LieIdeal.isCompl_killingCompl I
    -- First show `I` acts trivially on all of `M` because `I` is semisimple (`[I, I] = I`).
    have hI_triv_M : ∀ x ∈ I, ∀ m : M, ⁅x, m⁆ = 0 := by
      have : LieAlgebra.IsSemisimple K I := isSemisimple_of_ideal I
      intro x hx m
      suffices ∀ z : I, z ∈ (LieAlgebra.derivedSeries K I 1 : LieIdeal K I) → ⁅(z : L), m⁆ = 0 by
        exact this ⟨x, hx⟩
          (by rw [derivedSeries_one_eq_top_of_isSemisimple]; exact LieSubmodule.mem_top _)
      intro z hz
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨a, -, b, -, rfl⟩
        have hb : ⁅(b : L), m⁆ ∈ N := hlie_mem_N b m
        have ha : ⁅(a : L), m⁆ ∈ N := hlie_mem_N a m
        have h1 : ⁅(a : L), ⁅(b : L), m⁆⁆ = 0 := by
          have := (LieModule.mem_ker K L N a.1).mp a.2 ⟨⁅(b : L), m⁆, hb⟩
          exact congr_arg Subtype.val this
        have h2 : ⁅(b : L), ⁅(a : L), m⁆⁆ = 0 := by
          have := (LieModule.mem_ker K L N b.1).mp b.2 ⟨⁅(a : L), m⁆, ha⟩
          exact congr_arg Subtype.val this
        change ⁅⁅(a : L), (b : L)⁆, m⁆ = 0
        rw [lie_lie, h1, h2, sub_self]
      | zero => simp
      | add y w _ _ hy hw =>
        change ⁅(y : L) + (w : L), m⁆ = 0
        rw [add_lie, hy, hw, add_zero]
      | smul c y _ hy =>
        change ⁅c • (y : L), m⁆ = 0
        rw [smul_lie, hy, smul_zero]
    -- Build the Casimir endomorphism `c_M : M →ₗ⁅K,L⁆ M` from the trace form of `N` on `L₀`.
    have : LieAlgebra.IsKilling K L₀ := isKilling_effectiveIdeal
    have : LieAlgebra.HasTrivialRadical K L₀ := inferInstance
    have : LieModule.IsFaithful K L₀ N := isFaithful_effectiveIdeal
    have hβ : (LieModule.traceForm K L₀ N).Nondegenerate :=
      traceForm_nondegenerate (K := K) (L := L₀) (M := N)
    let c₀_M : M →ₗ⁅K,L₀⁆ M :=
      casimirHom (M := M) (LieModule.traceForm K L₀ N) hβ
        (traceForm_bilinIsSymm K L₀ N) (LieModule.traceForm_lieInvariant K L₀ N)
    let c_M : M →ₗ⁅K,L⁆ M :=
      { toLinearMap := c₀_M.toLinearMap
        map_lie' := by
          intro x m
          have hx : x ∈ (I ⊔ L₀ : LieIdeal K L) := by
            rw [hcomplIL.sup_eq_top]
            exact LieSubmodule.mem_top x
          rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule,
            Submodule.mem_sup] at hx
          rcases hx with ⟨a, ha, b, hb, rfl⟩
          have hb_comm : c₀_M ⁅(⟨b, hb⟩ : L₀), m⁆ = ⁅(⟨b, hb⟩ : L₀), c₀_M m⁆ :=
            c₀_M.map_lie ⟨b, hb⟩ m
          change c₀_M ⁅a + b, m⁆ = ⁅a + b, c₀_M m⁆
          rw [add_lie, add_lie, map_add, hI_triv_M a ha m, hI_triv_M a ha (c₀_M m),
            map_zero, zero_add, zero_add]
          exact hb_comm }
    -- `c_M` maps all of `M` into `N`.
    have hc_range : ∀ m : M, c_M m ∈ N := by
      intro m
      change (casimir (M := M) (LieModule.traceForm K L₀ N) hβ) m ∈ N
      unfold casimir casimirOfBasis
      rw [LinearMap.sum_apply]
      refine N.toSubmodule.sum_mem fun i _ => ?_
      exact hlie_mem_N _ _
    -- On `N`, `c_M` restricts to `effectiveCasimirHom (M := N)`, which is bijective.
    have hc_restrict : ∀ n : N, c_M (n : M) =
        (effectiveCasimirHom (K := K) (L := L) (M := N) n : M) := by
      intro n
      change (casimir (M := M) (LieModule.traceForm K L₀ N) hβ) (n : M) =
        ((casimir (M := N) (LieModule.traceForm K L₀ N) hβ) n : M)
      unfold casimir casimirOfBasis
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LieModule.toEnd_apply_apply]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => rfl
    have hc_bij : Function.Bijective (effectiveCasimirHom (K := K) (L := L) (M := N)) :=
      effectiveCasimirHom_bijective_of_isIrreducible (K := K) (L := L) (M := N) hNtriv
    -- Take `N' = c_M.ker`.
    refine ⟨c_M.ker, ?_⟩
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro m ⟨hmN, hmker⟩
      have hm0_c : c_M m = 0 := hmker
      have h0 : effectiveCasimirHom (K := K) (L := L) (M := N) ⟨m, hmN⟩ = 0 := by
        apply Subtype.ext
        rw [← hc_restrict ⟨m, hmN⟩, hm0_c]
        rfl
      have hm0 : (⟨m, hmN⟩ : N) = 0 := hc_bij.1 (by simpa [map_zero] using h0)
      exact congr_arg Subtype.val hm0
    · rw [codisjoint_iff, eq_top_iff]
      intro m _
      obtain ⟨n, hn⟩ := hc_bij.2 ⟨c_M m, hc_range m⟩
      have hcn : c_M (n : M) = c_M m := by
        rw [hc_restrict n, hn]
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup]
      refine ⟨(n : M), n.2, m - (n : M), ?_, by abel⟩
      change c_M (m - (n : M)) = 0
      rw [map_sub, hcn, sub_self]

/-- **Codimension-1 splitting (arbitrary submodule)** (Humphreys §6.3):
any `LieSubmodule` of codimension 1 in a finite-dimensional module over a finite-dimensional
semisimple Lie algebra in characteristic zero has a complementary `LieSubmodule`. -/
theorem exists_isCompl_of_codim_one
    {M : Type uM} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M]
    (N : LieSubmodule K L M) (hcodim : Module.finrank K (M ⧸ N) = 1) :
    ∃ N' : LieSubmodule K L M, IsCompl N N' := by
  have hInd : ∀ d : ℕ, ∀ (P : Type uM) [AddCommGroup P] [Module K P] [LieRingModule L P]
      [LieModule K L P] [Module.Finite K P] (A : LieSubmodule K L P),
      Module.finrank K (P ⧸ A) = 1 → Module.finrank K A = d →
      ∃ A' : LieSubmodule K L P, IsCompl A A' := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro P _ _ _ _ _ A hcodimA hdimA
      by_cases hAbot : A = ⊥
      · subst hAbot
        exact ⟨⊤, isCompl_bot_top⟩
      · obtain ⟨W, hW_atom, hWA⟩ := exists_isAtom_le A hAbot
        have hW_irr : LieModule.IsIrreducible K L W := isIrreducible_of_isAtom W hW_atom
        by_cases hWeq : W = A
        · subst hWeq
          exact exists_isCompl_of_codim_one_of_isIrreducible W hcodimA
        · let π : P →ₗ⁅K,L⁆ P ⧸ W := LieSubmodule.Quotient.mk' W
          let Abar : LieSubmodule K L (P ⧸ W) := A.map π
          -- Compute `finrank K Abar` and `finrank K ((P ⧸ W) ⧸ Abar)`.
          have hker_restrict : LinearMap.ker (π.toLinearMap.domRestrict A.toSubmodule) =
              W.toSubmodule.comap A.toSubmodule.subtype := by
            ext ⟨a, ha⟩
            simp [π, LinearMap.mem_ker]
          have hrange_restrict : LinearMap.range (π.toLinearMap.domRestrict A.toSubmodule) =
              Abar.toSubmodule := by
            ext q
            constructor
            · rintro ⟨⟨a, ha⟩, rfl⟩
              exact ⟨a, ha, rfl⟩
            · rintro ⟨a, ha, rfl⟩
              exact ⟨⟨a, ha⟩, rfl⟩
          have hW_fin : Module.finrank K (W.toSubmodule.comap A.toSubmodule.subtype) =
              Module.finrank K W := by
            let eW : W.toSubmodule.comap A.toSubmodule.subtype ≃ₗ[K] W :=
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun w => ⟨⟨w.1, hWA w.2⟩, w.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            exact eW.finrank_eq
          have hdim_sum : Module.finrank K Abar + Module.finrank K W = Module.finrank K A := by
            have h := LinearMap.finrank_range_add_finrank_ker
              (π.toLinearMap.domRestrict A.toSubmodule)
            rw [hrange_restrict, hker_restrict, hW_fin] at h
            exact h
          have hW_pos : 0 < Module.finrank K W := by
            have : Nontrivial W := (LieSubmodule.nontrivial_iff_ne_bot K L P).mpr hW_atom.1
            exact Module.finrank_pos
          have hdim_Abar_lt : Module.finrank K Abar < d := by omega
          have hcodim_Abar : Module.finrank K ((P ⧸ W) ⧸ Abar) = 1 := by
            have h1 := Submodule.finrank_quotient_add_finrank A.toSubmodule
            have h2 := Submodule.finrank_quotient_add_finrank W.toSubmodule
            have h3 := Submodule.finrank_quotient_add_finrank Abar.toSubmodule
            change Module.finrank K (P ⧸ A) + Module.finrank K A = Module.finrank K P at h1
            change Module.finrank K (P ⧸ W) + Module.finrank K W = Module.finrank K P at h2
            change Module.finrank K ((P ⧸ W) ⧸ Abar) + Module.finrank K Abar =
              Module.finrank K (P ⧸ W) at h3
            omega
          -- Apply induction hypothesis in `P ⧸ W`.
          obtain ⟨Ubar, hUbar⟩ := ih (Module.finrank K Abar) hdim_Abar_lt (P ⧸ W) Abar
            hcodim_Abar rfl
          let U : LieSubmodule K L P := Ubar.comap π
          have hWU : W ≤ U := by
            intro w hw
            change π w ∈ Ubar
            rw [(LieSubmodule.Quotient.mk_eq_zero W).mpr hw]
            exact Ubar.zero_mem
          let WinU : LieSubmodule K L U := W.comap U.incl
          have hWinU_irr : LieModule.IsIrreducible K L WinU := isIrreducible_comap_incl hWU
          -- `U ⧸ WinU ≃ₗ[K] Ubar` and `finrank K Ubar = 1`.
          have hUbar_dim : Module.finrank K Ubar = 1 := by
            have hq := Submodule.finrank_quotient_add_finrank Abar.toSubmodule
            change Module.finrank K ((P ⧸ W) ⧸ Abar) + Module.finrank K Abar =
              Module.finrank K (P ⧸ W) at hq
            have hcompl_sub : IsCompl Abar.toSubmodule Ubar.toSubmodule :=
              (LieSubmodule.isCompl_toSubmodule).mpr hUbar
            have hadd := Submodule.finrank_sup_add_finrank_inf_eq Abar.toSubmodule Ubar.toSubmodule
            rw [hcompl_sub.sup_eq_top, hcompl_sub.inf_eq_bot, finrank_top, finrank_bot,
              add_zero] at hadd
            change Module.finrank K (P ⧸ W) = Module.finrank K Abar + Module.finrank K Ubar at hadd
            omega
          have hcodim_WinU : Module.finrank K (U ⧸ WinU) = 1 := by
            let ψ : U →ₗ[K] Ubar :=
              { toFun := fun u => ⟨π u.1, u.2⟩
                map_add' := fun u v => by ext; exact map_add π u.1 v.1
                map_smul' := fun c u => by ext; exact map_smul π c u.1 }
            have hψ_surj : Function.Surjective ψ := by
              rintro ⟨q, hq⟩
              obtain ⟨p, rfl⟩ := LieSubmodule.Quotient.surjective_mk' W q
              exact ⟨⟨p, hq⟩, rfl⟩
            have hψ_ker : LinearMap.ker ψ = WinU.toSubmodule := by
              ext ⟨u, hu⟩
              simp only [LinearMap.mem_ker, LieSubmodule.mem_toSubmodule]
              change (⟨π u, hu⟩ : Ubar) = 0 ↔ u ∈ W
              rw [Subtype.ext_iff]
              exact LieSubmodule.Quotient.mk_eq_zero W
            have h := LinearMap.finrank_range_add_finrank_ker ψ
            rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, hψ_ker, hUbar_dim] at h
            change 1 + Module.finrank K WinU = Module.finrank K U at h
            have hq := Submodule.finrank_quotient_add_finrank WinU.toSubmodule
            change Module.finrank K (U ⧸ WinU) + Module.finrank K WinU = Module.finrank K U at hq
            omega
          -- Split `WinU` inside `U` using the irreducible codimension-1 case.
          obtain ⟨A'U, hA'U⟩ := exists_isCompl_of_codim_one_of_isIrreducible WinU hcodim_WinU
          let A' : LieSubmodule K L P := A'U.map U.incl
          refine ⟨A', ?_⟩
          rw [isCompl_iff]
          refine ⟨?_, ?_⟩
          · rw [disjoint_iff, eq_bot_iff]
            rintro p ⟨hpA, ⟨u, huA', rfl⟩⟩
            have hπu : π u.1 ∈ (Abar ⊓ Ubar : LieSubmodule K L (P ⧸ W)) :=
              ⟨⟨u.1, hpA, rfl⟩, u.2⟩
            rw [hUbar.inf_eq_bot, LieSubmodule.mem_bot] at hπu
            have huW : u ∈ WinU := (LieSubmodule.Quotient.mk_eq_zero W).mp hπu
            have hu0 : u ∈ (WinU ⊓ A'U : LieSubmodule K L U) := ⟨huW, huA'⟩
            rw [hA'U.inf_eq_bot, LieSubmodule.mem_bot] at hu0
            exact congr_arg Subtype.val hu0
          · rw [codisjoint_iff, eq_top_iff]
            intro p _
            have hπp : π p ∈ (Abar ⊔ Ubar : LieSubmodule K L (P ⧸ W)) := by
              rw [hUbar.sup_eq_top]
              exact LieSubmodule.mem_top _
            rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule,
              Submodule.mem_sup] at hπp
            rcases hπp with ⟨_, ⟨a, haA, rfl⟩, ubar, hubar, hp_eq⟩
            change π a + ubar = π p at hp_eq
            obtain ⟨u0, hu0⟩ := LieSubmodule.Quotient.surjective_mk' W ubar
            have hu0U : u0 ∈ U := by
              change π u0 ∈ Ubar
              rwa [hu0]
            have hu_split : (⟨u0, hu0U⟩ : U) ∈ (WinU ⊔ A'U : LieSubmodule K L U) := by
              rw [hA'U.sup_eq_top]
              exact LieSubmodule.mem_top _
            rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule,
              Submodule.mem_sup] at hu_split
            rcases hu_split with ⟨w, hw, v, hv, hwv⟩
            have hrem_W : p - a - u0 ∈ W := by
              rw [← LieSubmodule.Quotient.mk_eq_zero W]
              change π (p - a - u0) = 0
              rw [map_sub, map_sub, hu0, ← hp_eq]
              abel
            have hrem_A : a + w.1 + (p - a - u0) ∈ A :=
              A.add_mem (A.add_mem haA (hWA hw)) (hWA hrem_W)
            have hv_A' : (v : P) ∈ A' := ⟨v, hv, rfl⟩
            have hsum_p : (a + w.1 + (p - a - u0)) + v.1 = p := by
              have hu0_eq : w.1 + v.1 = u0 := congr_arg Subtype.val hwv
              calc (a + w.1 + (p - a - u0)) + v.1
                  = p + (w.1 + v.1) - u0 := by abel
                _ = p + u0 - u0 := by rw [hu0_eq]
                _ = p := by abel
            rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule,
              Submodule.mem_sup]
            exact ⟨a + w.1 + (p - a - u0), hrem_A, v.1, hv_A', hsum_p⟩
  exact hInd (Module.finrank K N) M N hcodim rfl

end CodimOneSplitting

section WeylCompleteReducibility

variable {K L M : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSemisimple K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [Module.Finite K M]

/-- **Weyl's Complete Reducibility Theorem** (Humphreys §6.3, Theorem 6.3; Fulton–Harris §9.3,
Theorem 9.23; Serre Ch. I, §6, Theorem 2; Knapp Ch. I, §4, Theorem 1.79):
every `LieSubmodule` of a finite-dimensional representation of a finite-dimensional semisimple
Lie algebra over a field of characteristic zero admits a complementary `LieSubmodule`. -/
theorem weyl_complete_reducibility (N : LieSubmodule K L M) :
    ∃ N' : LieSubmodule K L M, IsCompl N N' := by
  by_cases hNbot : N = ⊥
  · subst hNbot
    exact ⟨⊤, isCompl_bot_top⟩
  · -- Construct the `L`-submodule `V` of linear maps `M →ₗ[K] N` acting as a scalar on `N`,
    -- and its codimension-1 submodule `W` of maps vanishing on `N`.
    let V : LieSubmodule K L (M →ₗ[K] N) :=
      { carrier := { f : M →ₗ[K] N | ∃ c : K, ∀ n : N, f (n : M) = c • n }
        add_mem' := by
          rintro f g ⟨cf, hcf⟩ ⟨cg, hcg⟩
          refine ⟨cf + cg, fun n => ?_⟩
          simp [hcf n, hcg n, add_smul]
        zero_mem' := ⟨0, fun n => by simp⟩
        smul_mem' := by
          rintro a f ⟨cf, hcf⟩
          refine ⟨a * cf, fun n => ?_⟩
          simp [hcf n, mul_smul]
        lie_mem := by
          rintro x f ⟨cf, hcf⟩
          refine ⟨0, fun n => ?_⟩
          simp only [LieHom.lie_apply, zero_smul]
          change ⁅x, f (n : M)⁆ - f ((⁅x, n⁆ : N) : M) = 0
          rw [hcf n, hcf ⁅x, n⁆, lie_smul, sub_self] }
    let W : LieSubmodule K L V :=
      { carrier := { f : V | ∀ n : N, f.1 (n : M) = 0 }
        add_mem' := fun {f g} hf hg n => by
          change (f.1 + g.1) (n : M) = 0
          simp [hf n, hg n]
        zero_mem' := fun _ => rfl
        smul_mem' := fun c {f} hf n => by
          change (c • f.1) (n : M) = 0
          simp [hf n]
        lie_mem := fun {x f} hf n => by
          change ⁅x, f.1 (n : M)⁆ - f.1 ((⁅x, n⁆ : N) : M) = 0
          rw [hf n, hf ⁅x, n⁆, lie_zero, sub_self] }
    -- Pick a nonzero element `n₀ : N` to extract the unique scalar of each `f : V`.
    have hN_nt : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot K L M).mpr hNbot
    obtain ⟨n₀, hn₀⟩ := exists_ne (0 : N)
    have hscalar_unique : ∀ (f : V) (c₁ c₂ : K),
        (∀ n : N, f.1 (n : M) = c₁ • n) → (∀ n : N, f.1 (n : M) = c₂ • n) → c₁ = c₂ := by
      intro f c₁ c₂ h₁ h₂
      have h : (c₁ - c₂) • n₀ = 0 := by
        rw [sub_smul, ← h₁ n₀, ← h₂ n₀, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hn₀)
    -- Define the linear functional `ev : V →ₗ[K] K` sending `f` to its scalar on `N`.
    let ev : V →ₗ[K] K :=
      { toFun := fun f => f.2.choose
        map_add' := fun f g => by
          have hf := f.2.choose_spec
          have hg := g.2.choose_spec
          have hfg := (f + g).2.choose_spec
          refine hscalar_unique (f + g) _ (f.2.choose + g.2.choose) hfg fun n => ?_
          change f.1 (n : M) + g.1 (n : M) = (f.2.choose + g.2.choose) • n
          rw [hf n, hg n, add_smul]
        map_smul' := fun a f => by
          have hf := f.2.choose_spec
          have haf := (a • f).2.choose_spec
          refine hscalar_unique (a • f) _ (a * f.2.choose) haf fun n => ?_
          change a • f.1 (n : M) = (a * f.2.choose) • n
          rw [hf n, mul_smul] }
    have hev_ker : LinearMap.ker ev = W.toSubmodule := by
      ext f
      simp only [LinearMap.mem_ker, LieSubmodule.mem_toSubmodule]
      constructor
      · intro h n
        have hf := f.2.choose_spec n
        have h0 : f.2.choose = 0 := h
        rw [h0, zero_smul] at hf
        exact hf
      · intro hf
        exact hscalar_unique f f.2.choose 0 f.2.choose_spec (fun n => by simp [hf n])
    -- Construct a `K`-linear retraction `r : M →ₗ[K] N` to witness surjectivity of `ev`.
    have hev_surj : Function.Surjective ev := by
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl N.toSubmodule
      let r : M →ₗ[K] N := N.toSubmodule.projectionOnto C hC
      have hr_left : ∀ n : N, r (n : M) = n := fun n =>
        Submodule.projectionOnto_apply_left hC n
      have hrV : r ∈ V := ⟨1, fun n => by rw [hr_left n, one_smul]⟩
      have hev_r : ev ⟨r, hrV⟩ = 1 :=
        hscalar_unique ⟨r, hrV⟩ _ 1 hrV.choose_spec fun n => by rw [hr_left n, one_smul]
      intro c
      refine ⟨c • ⟨r, hrV⟩, ?_⟩
      rw [map_smul, hev_r, smul_eq_mul, mul_one]
    have hcodimW : Module.finrank K (V ⧸ W) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker ev
      rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_self, hev_ker] at h
      change 1 + Module.finrank K W = Module.finrank K V at h
      have hq := Submodule.finrank_quotient_add_finrank W.toSubmodule
      change Module.finrank K (V ⧸ W) + Module.finrank K W = Module.finrank K V at hq
      omega
    -- Apply codimension-1 splitting to `W ≤ V`.
    obtain ⟨W', hW'⟩ := exists_isCompl_of_codim_one W hcodimW
    have hW'_ne : W' ≠ ⊥ := by
      intro hbot
      have htop : W = ⊤ := by
        have hsup := hW'.sup_eq_top
        rwa [hbot, sup_bot_eq] at hsup
      have hq := Submodule.finrank_quotient_add_finrank W.toSubmodule
      change Module.finrank K (V ⧸ W) + Module.finrank K W.toSubmodule = Module.finrank K V at hq
      have hWtop : W.toSubmodule = ⊤ := congr_arg LieSubmodule.toSubmodule htop
      rw [hWtop, finrank_top] at hq
      omega
    have hW'_nt : Nontrivial W' := (LieSubmodule.nontrivial_iff_ne_bot K L V).mpr hW'_ne
    obtain ⟨⟨f, hfW'⟩, hf_ne⟩ := exists_ne (0 : W')
    have hf_notW : f ∉ W := by
      intro hfW
      have hf0 : f ∈ (W ⊓ W' : LieSubmodule K L V) := ⟨hfW, hfW'⟩
      rw [hW'.inf_eq_bot, LieSubmodule.mem_bot] at hf0
      exact hf_ne (Subtype.ext hf0)
    have hc_ne : ev f ≠ 0 := by
      intro h0
      apply hf_notW
      have : f ∈ LinearMap.ker ev := h0
      rwa [hev_ker] at this
    -- Show `L` acts trivially on `f` since `⁅x, V⁆ ≤ W` and `W'` is `L`-invariant.
    have hf_inv : ∀ x : L, ⁅x, f.1⁆ = 0 := by
      intro x
      have hmemW : ⁅x, f⁆ ∈ W := by
        intro n
        have hfc := f.2.choose_spec
        change ⁅x, f.1 (n : M)⁆ - f.1 ((⁅x, n⁆ : N) : M) = 0
        rw [hfc n, hfc ⁅x, n⁆, lie_smul, sub_self]
      have hmemW' : ⁅x, f⁆ ∈ W' := W'.lie_mem hfW'
      have h0 : ⁅x, f⁆ ∈ (W ⊓ W' : LieSubmodule K L V) := ⟨hmemW, hmemW'⟩
      rw [hW'.inf_eq_bot, LieSubmodule.mem_bot] at h0
      exact congr_arg Subtype.val h0
    -- Rescale `f` by `(ev f)⁻¹` to obtain an `L`-equivariant retraction `p : M →ₗ⁅K,L⁆ N`.
    let p : M →ₗ⁅K,L⁆ N :=
      { toLinearMap := (ev f)⁻¹ • f.1
        map_lie' := by
          intro x m
          have h0 := LinearMap.congr_fun (hf_inv x) m
          simp only [LieHom.lie_apply, LinearMap.zero_apply, sub_eq_zero] at h0
          change (ev f)⁻¹ • f.1 ⁅x, m⁆ = ⁅x, (ev f)⁻¹ • f.1 m⁆
          rw [lie_smul, ← h0] }
    have hp_retract : ∀ n : N, p (n : M) = n := by
      intro n
      have hspec : f.1 (n : M) = ev f • n := f.2.choose_spec n
      change (ev f)⁻¹ • f.1 (n : M) = n
      rw [hspec, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    refine ⟨p.ker, ?_⟩
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro m ⟨hmN, hmker⟩
      have hm0_p : p m = 0 := hmker
      have : (⟨m, hmN⟩ : N) = 0 := by
        rw [← hp_retract ⟨m, hmN⟩]
        exact hm0_p
      exact congr_arg Subtype.val this
    · rw [codisjoint_iff, eq_top_iff]
      intro m _
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup]
      refine ⟨(p m : M), (p m).2, m - (p m : M), ?_, by abel⟩
      change p (m - (p m : M)) = 0
      rw [map_sub, hp_retract (p m), sub_self]

/-- The lattice of `LieSubmodule`s of a finite-dimensional representation of a finite-dimensional
semisimple Lie algebra over a field of characteristic zero is complemented. -/
instance instComplementedLattice : ComplementedLattice (LieSubmodule K L M) where
  exists_isCompl := weyl_complete_reducibility

/-- The lattice of `LieSubmodule`s of a finite-dimensional representation of a finite-dimensional
semisimple Lie algebra over a field of characteristic zero is atomistic. -/
instance instIsAtomistic : IsAtomistic (LieSubmodule K L M) := by
  refine ⟨fun N => ?_⟩
  have hAux : ∀ d : ℕ, ∀ A : LieSubmodule K L M, Module.finrank K A = d →
      ∃ s : Set (LieSubmodule K L M), A = sSup s ∧ ∀ B ∈ s, IsAtom B := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro A hd
      by_cases hAbot : A = ⊥
      · exact ⟨∅, by simp [hAbot], by simp⟩
      · obtain ⟨W, hW_atom, hWA⟩ := exists_isAtom_le A hAbot
        obtain ⟨W', hW'⟩ := weyl_complete_reducibility W
        let B : LieSubmodule K L M := W' ⊓ A
        have hlt : Module.finrank K B < d := by
          rw [← hd]
          refine Submodule.finrank_lt_finrank_of_lt (toSubmodule_lt_of_lt ?_)
          refine lt_of_le_of_ne inf_le_right fun hBA => ?_
          have hWB : W ≤ W' := hWA.trans (hBA.symm.le.trans inf_le_left)
          have hWbot : W = ⊥ :=
            eq_bot_iff.mpr ((le_inf le_rfl hWB).trans hW'.inf_eq_bot.le)
          exact hW_atom.1 hWbot
        obtain ⟨s, hs_eq, hs_atom⟩ := ih (Module.finrank K B) hlt B rfl
        refine ⟨insert W s, ?_, ?_⟩
        · rw [sSup_insert, ← hs_eq]
          have hsup_le : W ⊔ B ≤ A := sup_le hWA inf_le_right
          have hle_sup : A ≤ W ⊔ B := by
            intro a ha
            have ha_top : a ∈ (W ⊔ W' : LieSubmodule K L M) := by
              rw [hW'.sup_eq_top]
              exact LieSubmodule.mem_top a
            rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule,
              Submodule.mem_sup] at ha_top
            rcases ha_top with ⟨w, hw, w', hw', rfl⟩
            have hw'_A : w' ∈ A := by
              have := A.sub_mem ha (hWA hw)
              simpa [add_sub_cancel_left] using this
            rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule,
              Submodule.mem_sup]
            exact ⟨w, hw, w', ⟨hw', hw'_A⟩, rfl⟩
          exact le_antisymm hle_sup hsup_le
        · rintro C (rfl | hC)
          · exact hW_atom
          · exact hs_atom C hC
  obtain ⟨s, hs_eq, hs_atom⟩ := hAux (Module.finrank K N) N rfl
  exact ⟨s, hs_eq ▸ isLUB_sSup s, hs_atom⟩

/-- **Splitting of surjections (short exact sequences)**: every surjective morphism
`g : M →ₗ⁅K,L⁆ P` of finite-dimensional `L`-modules admits an `L`-equivariant section
`s : P →ₗ⁅K,L⁆ M` with `g.comp s = LieModuleHom.id`. -/
theorem exists_section_of_surjective
    {P : Type*} [AddCommGroup P] [Module K P] [LieRingModule L P] [LieModule K L P]
    (g : M →ₗ⁅K,L⁆ P) (hg : Function.Surjective g) :
    ∃ s : P →ₗ⁅K,L⁆ M, g.comp s = LieModuleHom.id := by
  obtain ⟨N', hN'⟩ := weyl_complete_reducibility g.ker
  let g' : N' →ₗ⁅K,L⁆ P := g.comp N'.incl
  have hinj : Function.Injective g' := by
    intro a b hab
    have hker : (a : M) - (b : M) ∈ g.ker := by
      rw [LieModuleHom.mem_ker, map_sub, sub_eq_zero]
      exact hab
    have hmem : (a : M) - (b : M) ∈ (g.ker ⊓ N' : LieSubmodule K L M) :=
      ⟨hker, N'.sub_mem a.2 b.2⟩
    rw [hN'.inf_eq_bot, LieSubmodule.mem_bot] at hmem
    exact Subtype.ext (sub_eq_zero.mp hmem)
  have hsurj : Function.Surjective g' := by
    intro p
    obtain ⟨m, rfl⟩ := hg p
    have hm : m ∈ (g.ker ⊔ N' : LieSubmodule K L M) := by
      rw [hN'.sup_eq_top]
      exact LieSubmodule.mem_top m
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hm
    rcases hm with ⟨k, hk, n, hn, rfl⟩
    refine ⟨⟨n, hn⟩, ?_⟩
    change g n = g (k + n)
    rw [map_add, (LieModuleHom.mem_ker).mp hk, zero_add]
  let e : N' ≃ₗ⁅K,L⁆ P := lieModuleEquivOfBijective g' ⟨hinj, hsurj⟩
  refine ⟨N'.incl.comp (e.symm : P →ₗ⁅K,L⁆ N'), ?_⟩
  ext p
  change e (e.symm p) = p
  exact e.apply_symm_apply p

/-- **Splitting of injections (short exact sequences)**: every injective morphism
`f : N →ₗ⁅K,L⁆ M` of finite-dimensional `L`-modules admits an `L`-equivariant retraction
`r : M →ₗ⁅K,L⁆ N` with `r.comp f = LieModuleHom.id`. -/
theorem exists_retraction_of_injective
    {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
    (f : N →ₗ⁅K,L⁆ M) (hf : Function.Injective f) :
    ∃ r : M →ₗ⁅K,L⁆ N, r.comp f = LieModuleHom.id := by
  obtain ⟨N', hN'⟩ := weyl_complete_reducibility f.range
  let π : M →ₗ⁅K,L⁆ M ⧸ N' := LieSubmodule.Quotient.mk' N'
  let g : N →ₗ⁅K,L⁆ M ⧸ N' := π.comp f
  have hinj : Function.Injective g := by
    intro a b hab
    have hmem : f (a - b) ∈ (f.range ⊓ N' : LieSubmodule K L M) := by
      refine ⟨⟨a - b, rfl⟩, ?_⟩
      change f (a - b) ∈ N'
      rw [← LieSubmodule.Quotient.mk_eq_zero N']
      change g (a - b) = 0
      rw [map_sub, sub_eq_zero]
      exact hab
    rw [hN'.inf_eq_bot, LieSubmodule.mem_bot] at hmem
    exact sub_eq_zero.mp (hf (by simpa [map_zero] using hmem))
  have hsurj : Function.Surjective g := by
    intro q
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N' q
    have hm : m ∈ (f.range ⊔ N' : LieSubmodule K L M) := by
      rw [hN'.sup_eq_top]
      exact LieSubmodule.mem_top m
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hm
    rcases hm with ⟨_, ⟨a, rfl⟩, n', hn', rfl⟩
    refine ⟨a, ?_⟩
    change π (f a) = π (f a + n')
    rw [map_add, (LieSubmodule.Quotient.mk_eq_zero N').mpr hn', add_zero]
  let e : N ≃ₗ⁅K,L⁆ M ⧸ N' := lieModuleEquivOfBijective g ⟨hinj, hsurj⟩
  refine ⟨(e.symm : M ⧸ N' →ₗ⁅K,L⁆ N).comp π, ?_⟩
  ext a
  change e.symm (e a) = a
  exact e.symm_apply_apply a

/-- **Internal direct sum decomposition into irreducible `LieSubmodule`s**:
every finite-dimensional representation `M` of a finite-dimensional semisimple Lie algebra `L`
over a field of characteristic zero decomposes as a finite internal direct sum of irreducible
`LieSubmodule`s. -/
theorem exists_directSum_isIrreducible :
    ∃ (n : ℕ) (V : Fin n → LieSubmodule K L M),
      (∀ i, LieModule.IsIrreducible K L (V i)) ∧
      DirectSum.IsInternal (fun i => (V i : Submodule K M)) := by
  classical
  have hAux : ∀ d : ℕ, ∀ A : LieSubmodule K L M, Module.finrank K A = d →
      ∃ (s : Finset (LieSubmodule K L M)),
        (∀ V ∈ s, IsAtom V) ∧
        (sSupIndep (s : Set (LieSubmodule K L M))) ∧
        (s.sup _root_.id = A) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro A hd
      by_cases hAbot : A = ⊥
      · exact ⟨∅, by simp, by simp [sSupIndep], by simp [hAbot]⟩
      · obtain ⟨W, hW_atom, hWA⟩ := exists_isAtom_le A hAbot
        obtain ⟨W', hW'⟩ := weyl_complete_reducibility W
        let B : LieSubmodule K L M := W' ⊓ A
        have hlt : Module.finrank K B < d := by
          rw [← hd]
          refine Submodule.finrank_lt_finrank_of_lt (toSubmodule_lt_of_lt ?_)
          refine lt_of_le_of_ne inf_le_right fun hBA => ?_
          have hWB : W ≤ W' := hWA.trans (hBA.symm.le.trans inf_le_left)
          have hWbot : W = ⊥ :=
            eq_bot_iff.mpr ((le_inf le_rfl hWB).trans hW'.inf_eq_bot.le)
          exact hW_atom.1 hWbot
        obtain ⟨s, hs_atom, hs_indep, hs_sup⟩ := ih (Module.finrank K B) hlt B rfl
        have hW_disj_B : Disjoint W B := hW'.disjoint.mono_right inf_le_left
        have hW_not_mem : W ∉ s := by
          intro hWs
          have hWB : W ≤ B := by
            rw [← hs_sup]
            exact Finset.le_sup (f := _root_.id) hWs
          have hWbot : W = ⊥ :=
            eq_bot_iff.mpr ((le_inf le_rfl hWB).trans hW_disj_B.le_bot)
          exact hW_atom.1 hWbot
        have hsup_eq : W ⊔ B = A := by
          refine le_antisymm (sup_le hWA inf_le_right) ?_
          intro a ha
          have ha_top : a ∈ (W ⊔ W' : LieSubmodule K L M) := by
            rw [hW'.sup_eq_top]
            exact LieSubmodule.mem_top a
          rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule,
            Submodule.mem_sup] at ha_top
          rcases ha_top with ⟨w, hw, w', hw', rfl⟩
          have hw'_A : w' ∈ A := by
            have := A.sub_mem ha (hWA hw)
            simpa [add_sub_cancel_left] using this
          rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule,
            Submodule.mem_sup]
          exact ⟨w, hw, w', ⟨hw', hw'_A⟩, rfl⟩
        refine ⟨insert W s, ?_, ?_, ?_⟩
        · intro V hV
          rcases Finset.mem_insert.mp hV with rfl | hVs
          · exact hW_atom
          · exact hs_atom V hVs
        · intro V hV
          rw [Finset.coe_insert] at hV ⊢
          rcases Set.mem_insert_iff.mp hV with hVW | hVs
          · subst hVW
            have hdiff : insert V (s : Set (LieSubmodule K L M)) \ {V} = (s : Set _) := by
              ext U
              simp only [Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe]
              constructor
              · rintro ⟨rfl | hU, hne⟩
                · exact absurd rfl hne
                · exact hU
              · intro hU
                exact ⟨Or.inr hU, fun h => hW_not_mem (h ▸ hU)⟩
            rw [hdiff]
            exact hW_disj_B.mono_right (sSup_le fun U hU =>
              hs_sup ▸ Finset.le_sup (f := _root_.id) (Finset.mem_coe.mp hU))
          · have hVneW : V ≠ W := fun h => hW_not_mem (h ▸ hVs)
            have hdiff : insert W (s : Set (LieSubmodule K L M)) \ {V} =
                insert W ((s : Set _) \ {V}) := by
              ext U
              simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | hU, hne⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hU, hne⟩
              · rintro (rfl | ⟨hU, hne⟩)
                · exact ⟨Or.inl rfl, hVneW.symm⟩
                · exact ⟨Or.inr hU, hne⟩
            rw [hdiff, sSup_insert, disjoint_iff, eq_bot_iff]
            intro x ⟨hxV, hxSup⟩
            have hxSup' : x ∈ (W ⊔ sSup ((s : Set (LieSubmodule K L M)) \ {V})).toSubmodule :=
              hxSup
            rw [LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hxSup'
            rename' hxSup' => hxSup
            rcases hxSup with ⟨w, hwW, y, hyS, rfl⟩
            have hVB : V ≤ B := hs_sup ▸ Finset.le_sup (f := _root_.id) hVs
            have hSB : sSup ((s : Set (LieSubmodule K L M)) \ {V}) ≤ B :=
              sSup_le fun U hU => hs_sup ▸ Finset.le_sup (f := _root_.id) hU.1
            have hwB : w ∈ B := by
              have := B.sub_mem (hVB hxV) (hSB hyS)
              simpa [add_sub_cancel_right] using this
            have hw0 : w = 0 := by
              have hmem : w ∈ (W ⊓ B : LieSubmodule K L M) := ⟨hwW, hwB⟩
              rw [hW_disj_B.eq_bot, LieSubmodule.mem_bot] at hmem
              exact hmem
            have hyV : y ∈ V := by simpa [hw0] using hxV
            have hy0 : y ∈ (V ⊓ sSup ((s : Set (LieSubmodule K L M)) \ {V}) :
                LieSubmodule K L M) := ⟨hyV, hyS⟩
            rw [(hs_indep hVs).eq_bot, LieSubmodule.mem_bot] at hy0
            simp [hw0, hy0]
        · rw [Finset.sup_insert, _root_.id, hs_sup, hsup_eq]
  obtain ⟨s, hs_atom, hs_indep, hs_sup⟩ := hAux (Module.finrank K (⊤ : LieSubmodule K L M)) ⊤ rfl
  let e : Fin s.card ≃ s := s.equivFin.symm
  let V : Fin s.card → LieSubmodule K L M := fun i => (e i).1
  refine ⟨s.card, V, fun i => isIrreducible_of_isAtom (V i) (hs_atom (V i) (e i).2), ?_⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro i
    have hind : Disjoint (V i) (sSup ((s : Set (LieSubmodule K L M)) \ {V i})) :=
      hs_indep (e i).2
    rw [← LieSubmodule.disjoint_toSubmodule] at hind
    refine hind.mono_right ?_
    rw [iSup_le_iff]
    intro j
    rw [iSup_le_iff]
    intro hji
    have hne : V j ≠ V i := fun h => hji (e.injective (Subtype.ext h))
    have hle : V j ≤ sSup ((s : Set (LieSubmodule K L M)) \ {V i}) :=
      le_sSup ⟨(e j).2, hne⟩
    exact hle
  · rw [eq_top_iff]
    intro m _
    have hm : m ∈ (s.sup _root_.id : LieSubmodule K L M) := by
      rw [hs_sup]
      exact LieSubmodule.mem_top m
    suffices ∀ t : Finset (LieSubmodule K L M), t ⊆ s →
        ((t.sup _root_.id : LieSubmodule K L M) : Submodule K M) ≤
          ⨆ i : Fin s.card, (V i : Submodule K M) by
      exact this s (Finset.Subset.refl s) hm
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert W t' hWt' iht =>
      rw [Finset.sup_insert, _root_.id, LieSubmodule.sup_toSubmodule]
      refine sup_le ?_ (iht (Finset.Subset.trans (Finset.subset_insert W t') ht))
      have hWs : W ∈ s := ht (Finset.mem_insert_self W t')
      let i : Fin s.card := e.symm ⟨W, hWs⟩
      have hVi : V i = W := congr_arg Subtype.val (e.apply_symm_apply ⟨W, hWs⟩)
      rw [← hVi]
      exact le_iSup (fun j : Fin s.card => (V j : Submodule K M)) i

/-- **External direct sum equivalence into irreducibles**: every finite-dimensional `L`-module `M`
is isomorphic as an `L`-module to the direct sum `⨁ i, V i` of a finite family of irreducible
`LieSubmodule`s of `M`. -/
theorem exists_lieModuleEquiv_directSum_isIrreducible :
    ∃ (n : ℕ) (V : Fin n → LieSubmodule K L M),
      (∀ i, LieModule.IsIrreducible K L (V i)) ∧
      Nonempty (M ≃ₗ⁅K,L⁆ ⨁ (i : Fin n), V i) := by
  obtain ⟨n, V, hV_irr, hV_int⟩ := exists_directSum_isIrreducible (K := K) (L := L) (M := M)
  let φLin : (⨁ (i : Fin n), V i) →ₗ[K] M :=
    DirectSum.toModule K (Fin n) M (fun i => (V i).incl.toLinearMap)
  let φ : (⨁ (i : Fin n), V i) →ₗ⁅K,L⁆ M :=
    { toLinearMap := φLin
      map_lie' := by
        intro x u
        change φLin ⁅x, u⁆ = ⁅x, φLin u⁆
        induction u using DirectSum.induction_on with
        | zero => simp
        | of i v =>
          have hof : ⁅x, DirectSum.of (fun j => V j) i v⁆ =
              DirectSum.of (fun j => V j) i ⁅x, v⁆ := by
            ext j
            rw [DirectSum.lie_module_bracket_apply]
            by_cases hji : j = i
            · subst hji; simp
            · simp [DirectSum.of_eq_of_ne _ _ _ hji]
          rw [hof]
          change φLin (DirectSum.lof K (Fin n) (fun j => V j) i ⁅x, v⁆) =
            ⁅x, φLin (DirectSum.lof K (Fin n) (fun j => V j) i v)⁆
          rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
          rfl
        | add u₁ u₂ hu₁ hu₂ =>
          rw [lie_add, map_add, map_add, lie_add, hu₁, hu₂] }
  have hbij : Function.Bijective φ := hV_int
  let e : (⨁ (i : Fin n), V i) ≃ₗ⁅K,L⁆ M := lieModuleEquivOfBijective φ hbij
  exact ⟨n, V, hV_irr, ⟨e.symm⟩⟩

end WeylCompleteReducibility

end TruthMines.Core.RepresentationTheory.WeylCompleteReducibility
