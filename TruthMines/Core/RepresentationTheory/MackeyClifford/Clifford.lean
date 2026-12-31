/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.RepresentationTheory.MackeyClifford.Mackey
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Clifford's Theorem and the Clifford Correspondence

This module develops Clifford theory for finite-dimensional complex representations of finite groups
relative to a normal subgroup `N ⊴ G`, building on `MackeyClifford.Mackey`:

* The `G`-conjugation action on representations and characters of a normal subgroup `N ⊴ G`
  (`conjNormalClassFun`, `conjNormalFDRep`), built directly on Mathlib's `MulAut.conjNormal`.
* The **inertia subgroup** `inertiaSubgroup N W = {g ∈ G | ᵍW ≅ W}` with `N ≤ inertiaSubgroup N W`.
* The `W`-isotypic component `isotypicSubmodule N W V` and its `I_G(W)`-subrepresentation
  `isotypicFDRep N W V`.
* **Clifford's Theorem** (Clifford 1937; Isaacs Ch. 6 Thm. 6.2; Curtis–Reiner Vol. I §11):
  - `clifford_constituents_conjugate`: every simple `N`-constituent of `Res_N^G V` is `G`-conjugate
    to `W`;
  - `clifford_multiplicity_eq`: all `G`-conjugates of `W` occur with the same multiplicity
    `e = dim Hom_N(W, Res_N^G V) > 0`;
  - `clifford_character_formula`: `Res_N^G χ_V = e * ∑_{q ∈ G / I_G(W)} ^{cosetRep q} χ_W`;
  - `clifford_finrank_eq`, `clifford_index_mul_finrank_dvd`, `clifford_index_dvd_index`:
    `dim V = e * [G : I_G(W)] * dim W`, `[G : I_G(W)] * dim W ∣ dim V`, and
    `[G : I_G(W)] ∣ [G : N]`;
  - `clifford_isotypic_iso_indFDRep` and `clifford_isotypic_simple`:
    `V ≅ Ind_{I_G(W)}^G V_W` with `V_W` simple as an `I_G(W)`-representation.
* **Clifford Correspondence** (Isaacs Ch. 6 Thm. 6.11):
  `Ind_T^G` induces a bijection (`cliffordCorrespondenceEquiv`) between isomorphism classes of
  simple `T`-representations lying over `W` and isomorphism classes of simple `G`-representations
  lying over `W`, preserving the `W`-multiplicity `e` and scaling dimension by `[G : T]`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Module
open TruthMines.Core.RepresentationTheory.Burnside
open TruthMines.Core.RepresentationTheory.FrobeniusKernel

namespace TruthMines.Core.RepresentationTheory.MackeyClifford

/-! ## Conjugation Action on a Normal Subgroup and Inertia Subgroup -/

section NormalConjugation

variable {G : Type*} [Group G]

/-- Representative of a left coset `q : G ⧸ T`. -/
def cosetRep (T : Subgroup G) (q : G ⧸ T) : G :=
  Quotient.out q

theorem mk_cosetRep (T : Subgroup G) (q : G ⧸ T) :
    QuotientGroup.mk (s := T) (cosetRep T q) = q :=
  Quotient.out_eq q

/-- Conjugate of a function `φ : N → ℂ` on a normal subgroup `N ⊴ G` by `g ∈ G`:
`(ᵍφ)(n) = φ(g⁻¹ n g)`. -/
def conjNormalClassFun (N : Subgroup G) [N.Normal] (g : G) (φ : N → ℂ) : N → ℂ :=
  fun n => φ ((MulAut.conjNormal (H := N) g).symm n)

@[simp]
theorem conjNormalClassFun_one (N : Subgroup G) [N.Normal] (φ : N → ℂ) :
    conjNormalClassFun N 1 φ = φ := by
  ext n
  change φ ((MulAut.conjNormal (H := N) 1).symm n) = φ n
  congr 1
  exact Subtype.ext (by rw [MulAut.conjNormal_symm_apply]; group)

theorem conjNormalClassFun_mul (N : Subgroup G) [N.Normal] (g₁ g₂ : G) (φ : N → ℂ) :
    conjNormalClassFun N (g₁ * g₂) φ = conjNormalClassFun N g₁ (conjNormalClassFun N g₂ φ) := by
  ext n
  change φ ((MulAut.conjNormal (H := N) (g₁ * g₂)).symm n) =
    φ ((MulAut.conjNormal (H := N) g₂).symm ((MulAut.conjNormal (H := N) g₁).symm n))
  congr 1
  exact Subtype.ext (by simp only [MulAut.conjNormal_symm_apply]; group)

/-- Conjugate representation `ᵍW : FDRep ℂ N` of `W : FDRep ℂ N` for a normal subgroup `N ⊴ G`. -/
def conjNormalFDRep (N : Subgroup G) [N.Normal] (g : G) (W : FDRep ℂ N) : FDRep ℂ N :=
  pullbackFDRep ((MulAut.conjNormal (H := N) g).symm).toMonoidHom W

@[simp]
theorem character_conjNormalFDRep (N : Subgroup G) [N.Normal] (g : G) (W : FDRep ℂ N) :
    (conjNormalFDRep N g W).character = conjNormalClassFun N g W.character :=
  rfl

@[simp]
theorem finrank_conjNormalFDRep (N : Subgroup G) [N.Normal] (g : G) (W : FDRep ℂ N) :
    Module.finrank ℂ (conjNormalFDRep N g W) = Module.finrank ℂ W :=
  rfl

theorem simple_conjNormalFDRep (N : Subgroup G) [N.Normal] (g : G) (W : FDRep ℂ N) [Simple W] :
    Simple (conjNormalFDRep N g W) :=
  simple_pullbackFDRep_of_surjective ((MulAut.conjNormal (H := N) g).symm).surjective W

/-- Conjugation by `g` preserves isomorphisms of `N`-representations. -/
def conjNormalFDRepIso (N : Subgroup G) [N.Normal] (g : G) {W₁ W₂ : FDRep ℂ N} (e : W₁ ≅ W₂) :
    conjNormalFDRep N g W₁ ≅ conjNormalFDRep N g W₂ :=
  pullbackFDRepIso ((MulAut.conjNormal (H := N) g).symm).toMonoidHom e

/-- Conjugation by `1` is canonically isomorphic to the identity. -/
def conjNormalFDRepOneIso (N : Subgroup G) [N.Normal] (W : FDRep ℂ N) :
    conjNormalFDRep N 1 W ≅ W :=
  isoOfEquivariant (LinearEquiv.refl ℂ W) fun n => LinearMap.ext fun w => by
    change W.ρ ((MulAut.conjNormal (H := N) 1).symm n) w = W.ρ n w
    congr 2
    exact Subtype.ext (by rw [MulAut.conjNormal_symm_apply]; group)

/-- Left action compatibility: `^{g₁ g₂} W ≅ ^{g₁}(^{g₂} W)`. -/
def conjNormalFDRepMulIso (N : Subgroup G) [N.Normal] (g₁ g₂ : G) (W : FDRep ℂ N) :
    conjNormalFDRep N (g₁ * g₂) W ≅ conjNormalFDRep N g₁ (conjNormalFDRep N g₂ W) :=
  isoOfEquivariant (LinearEquiv.refl ℂ W) fun n => LinearMap.ext fun w => by
    change W.ρ ((MulAut.conjNormal (H := N) (g₁ * g₂)).symm n) w =
      W.ρ ((MulAut.conjNormal (H := N) g₂).symm ((MulAut.conjNormal (H := N) g₁).symm n)) w
    congr 2
    exact Subtype.ext (by simp only [MulAut.conjNormal_symm_apply]; group)

/-- Conjugation by an element of `N` yields an isomorphic `N`-representation. -/
def conjNormalFDRepMemIso (N : Subgroup G) [N.Normal] (n : N) (W : FDRep ℂ N) :
    conjNormalFDRep N n.1 W ≅ W :=
  isoOfEquivariant
    { toFun := W.ρ n
      invFun := W.ρ n⁻¹
      map_add' := map_add (W.ρ n)
      map_smul' := map_smul (W.ρ n)
      left_inv := fun w => by
        have hm := congrArg (fun (T : Module.End ℂ W) => T w) (W.ρ.map_mul n⁻¹ n).symm
        change W.ρ n⁻¹ (W.ρ n w) = W.ρ (n⁻¹ * n) w at hm
        rw [hm, inv_mul_cancel, map_one]
        rfl
      right_inv := fun w => by
        have hm := congrArg (fun (T : Module.End ℂ W) => T w) (W.ρ.map_mul n n⁻¹).symm
        change W.ρ n (W.ρ n⁻¹ w) = W.ρ (n * n⁻¹) w at hm
        rw [hm, mul_inv_cancel, map_one]
        rfl }
    (fun x => LinearMap.ext fun w => by
      change W.ρ n (W.ρ ((MulAut.conjNormal (H := N) n.1).symm x) w) = W.ρ x (W.ρ n w)
      have h1 := congrArg (fun (T : Module.End ℂ W) => T w)
        (W.ρ.map_mul n ((MulAut.conjNormal (H := N) n.1).symm x)).symm
      have h2 := congrArg (fun (T : Module.End ℂ W) => T w) (W.ρ.map_mul x n).symm
      change W.ρ n (W.ρ ((MulAut.conjNormal (H := N) n.1).symm x) w) =
        W.ρ (n * (MulAut.conjNormal (H := N) n.1).symm x) w at h1
      change W.ρ x (W.ρ n w) = W.ρ (x * n) w at h2
      rw [h1, h2]
      congr 2
      exact Subtype.ext (by simp only [Subgroup.coe_mul, MulAut.conjNormal_symm_apply]; group))

/-- Restricting a `G`-representation `V` to `N` is invariant under `G`-conjugation:
`ᵍ(Res_N^G V) ≅ Res_N^G V`. -/
def conjNormalFDRepResIso (N : Subgroup G) [N.Normal] (g : G) (V : FDRep ℂ G) :
    conjNormalFDRep N g (resFDRep N V) ≅ resFDRep N V :=
  isoOfEquivariant
    { toFun := V.ρ g
      invFun := V.ρ g⁻¹
      map_add' := map_add (V.ρ g)
      map_smul' := map_smul (V.ρ g)
      left_inv := fun v => by
        have hm := congrArg (fun (T : Module.End ℂ V) => T v) (V.ρ.map_mul g⁻¹ g).symm
        change V.ρ g⁻¹ (V.ρ g v) = V.ρ (g⁻¹ * g) v at hm
        rw [hm, inv_mul_cancel, map_one]
        rfl
      right_inv := fun v => by
        have hm := congrArg (fun (T : Module.End ℂ V) => T v) (V.ρ.map_mul g g⁻¹).symm
        change V.ρ g (V.ρ g⁻¹ v) = V.ρ (g * g⁻¹) v at hm
        rw [hm, mul_inv_cancel, map_one]
        rfl }
    (fun n => LinearMap.ext fun v => by
      change V.ρ g (V.ρ (((MulAut.conjNormal (H := N) g).symm n : N) : G) v) = V.ρ n.1 (V.ρ g v)
      rw [MulAut.conjNormal_symm_apply]
      have h1 := congrArg (fun (T : Module.End ℂ V) => T v)
        (V.ρ.map_mul g (g⁻¹ * n.1 * g)).symm
      have h2 := congrArg (fun (T : Module.End ℂ V) => T v) (V.ρ.map_mul n.1 g).symm
      change V.ρ g (V.ρ (g⁻¹ * n.1 * g) v) = V.ρ (g * (g⁻¹ * n.1 * g)) v at h1
      change V.ρ n.1 (V.ρ g v) = V.ρ (n.1 * g) v at h2
      rw [h1, h2]
      congr 2
      group)

/-- For any `G`-class function `ψ` and any `φ : N → ℂ`,
`⟪Res_N^G ψ, ᵍφ⟫_N = ⟪Res_N^G ψ, φ⟫_N`. -/
theorem charInner_resClassFun_conjNormal [Fintype G] (N : Subgroup G) [N.Normal] [Fintype N]
    {ψ : G → ℂ} (hψ : ψ ∈ classFunctions G) (φ : N → ℂ) (g : G) :
    charInner (resClassFun N ψ) (conjNormalClassFun N g φ) =
      charInner (resClassFun N ψ) φ := by
  unfold charInner
  congr 1
  refine Fintype.sum_equiv ((MulAut.conjNormal (H := N) g).symm).toEquiv _ _ fun n => ?_
  change ψ n.1 * star (φ ((MulAut.conjNormal (H := N) g).symm n)) =
    ψ (((MulAut.conjNormal (H := N) g).symm n : N) : G) *
      star (φ ((MulAut.conjNormal (H := N) g).symm n))
  rw [MulAut.conjNormal_symm_apply]
  have hconj : ψ (g⁻¹ * n.1 * g) = ψ n.1 := by simpa using hψ n.1 g⁻¹
  rw [hconj]

/-- The **inertia subgroup** `I_G(W) = {g ∈ G | ᵍW ≅ W}` of a representation `W : FDRep ℂ N` of a
normal subgroup `N ⊴ G`. -/
def inertiaSubgroup (N : Subgroup G) [N.Normal] (W : FDRep ℂ N) : Subgroup G where
  carrier := {g : G | Nonempty (conjNormalFDRep N g W ≅ W)}
  one_mem' := ⟨conjNormalFDRepOneIso N W⟩
  mul_mem' := fun {g₁ g₂} ⟨e₁⟩ ⟨e₂⟩ =>
    ⟨conjNormalFDRepMulIso N g₁ g₂ W ≪≫ conjNormalFDRepIso N g₁ e₂ ≪≫ e₁⟩
  inv_mem' := fun {g} ⟨e⟩ =>
    ⟨(conjNormalFDRepIso N g⁻¹ e).symm ≪≫
      (conjNormalFDRepMulIso N g⁻¹ g W).symm ≪≫
      (by simpa [inv_mul_cancel] using conjNormalFDRepOneIso N W)⟩

@[simp]
theorem mem_inertiaSubgroup (N : Subgroup G) [N.Normal] (W : FDRep ℂ N) {g : G} :
    g ∈ inertiaSubgroup N W ↔ Nonempty (conjNormalFDRep N g W ≅ W) :=
  Iff.rfl

/-- Every normal subgroup `N ⊴ G` is contained in the inertia subgroup `I_G(W)`. -/
theorem le_inertiaSubgroup (N : Subgroup G) [N.Normal] (W : FDRep ℂ N) :
    N ≤ inertiaSubgroup N W :=
  fun n hn => ⟨conjNormalFDRepMemIso N ⟨n, hn⟩ W⟩

/-- Character characterization of the inertia subgroup: `g ∈ I_G(W)` iff `ᵍχ_W = χ_W`. -/
theorem mem_inertiaSubgroup_iff_character_eq [Fintype G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) {g : G} :
    g ∈ inertiaSubgroup N W ↔ conjNormalClassFun N g W.character = W.character := by
  have : Fintype N := Fintype.ofFinite N
  rw [mem_inertiaSubgroup, nonempty_iso_iff_character_eq, character_conjNormalFDRep]

/-- Two `G`-conjugates `^{g₁} W` and `^{g₂} W` are isomorphic if and only if `g₁` and `g₂` lie in
the same left coset of `I_G(W)` in `G`. -/
theorem nonempty_iso_conjNormalFDRep_iff (N : Subgroup G) [N.Normal] (W : FDRep ℂ N)
    (g₁ g₂ : G) :
    Nonempty (conjNormalFDRep N g₁ W ≅ conjNormalFDRep N g₂ W) ↔
      (g₁ : G ⧸ inertiaSubgroup N W) = (g₂ : G ⧸ inertiaSubgroup N W) := by
  rw [QuotientGroup.eq, mem_inertiaSubgroup]
  constructor
  · rintro ⟨e⟩
    have e1 : conjNormalFDRep N (g₁⁻¹ * g₂) W ≅ conjNormalFDRep N g₁⁻¹ (conjNormalFDRep N g₂ W) :=
      conjNormalFDRepMulIso N g₁⁻¹ g₂ W
    have e2 : conjNormalFDRep N g₁⁻¹ (conjNormalFDRep N g₂ W) ≅
        conjNormalFDRep N g₁⁻¹ (conjNormalFDRep N g₁ W) :=
      conjNormalFDRepIso N g₁⁻¹ e.symm
    have e3 : conjNormalFDRep N g₁⁻¹ (conjNormalFDRep N g₁ W) ≅ W :=
      (conjNormalFDRepMulIso N g₁⁻¹ g₁ W).symm ≪≫
        (by simpa [inv_mul_cancel] using conjNormalFDRepOneIso N W)
    exact ⟨e1 ≪≫ e2 ≪≫ e3⟩
  · rintro ⟨e⟩
    have e1 : conjNormalFDRep N g₂ W ≅ conjNormalFDRep N g₁ (conjNormalFDRep N (g₁⁻¹ * g₂) W) := by
      have hmul : g₁ * (g₁⁻¹ * g₂) = g₂ := mul_inv_cancel_left g₁ g₂
      exact (by simpa [hmul] using (conjNormalFDRepMulIso N g₁ (g₁⁻¹ * g₂) W))
    have e2 : conjNormalFDRep N g₁ (conjNormalFDRep N (g₁⁻¹ * g₂) W) ≅ conjNormalFDRep N g₁ W :=
      conjNormalFDRepIso N g₁ e
    exact ⟨(e1 ≪≫ e2).symm⟩

end NormalConjugation

/-! ## Lying Over, Isotypic Components, and Clifford's Theorem -/

section CliffordTheorem

variable {G : Type*} [Group G]

/-- A representation `V : FDRep ℂ G` **lies over** a representation `W : FDRep ℂ N` if
`dim Hom_N(W, Res_N^G V) > 0` (for simple `W` and finite `G`, equivalently `W` occurs as an
irreducible constituent of `Res_N^G V`). -/
def LiesOver (N : Subgroup G) (W : FDRep ℂ N) (V : FDRep ℂ G) : Prop :=
  0 < Module.finrank ℂ (W ⟶ resFDRep N V)

theorem liesOver_iff_exists_nonzero_hom (N : Subgroup G) (W : FDRep ℂ N) (V : FDRep ℂ G) :
    LiesOver N W V ↔ ∃ f : W ⟶ resFDRep N V, f ≠ 0 := by
  unfold LiesOver
  rw [Module.finrank_pos_iff (R := ℂ)]
  exact ⟨fun ⟨⟨f, g, hfg⟩⟩ => by
      by_cases hf : f = 0
      · exact ⟨g, fun hg => hfg (hf.trans hg.symm)⟩
      · exact ⟨f, hf⟩,
    fun ⟨f, hf⟩ => ⟨⟨f, 0, hf⟩⟩⟩

theorem liesOver_iff_charInner_ne_zero [Fintype G] (N : Subgroup G) [Fintype N]
    (W : FDRep ℂ N) (V : FDRep ℂ G) :
    LiesOver N W V ↔ charInner (resClassFun N V.character) W.character ≠ 0 := by
  unfold LiesOver
  rw [← character_resFDRep, charInner_character, Nat.cast_ne_zero]
  omega

theorem liesOver_of_iso_right {N : Subgroup G} {W : FDRep ℂ N} {V₁ V₂ : FDRep ℂ G}
    (e : V₁ ≅ V₂) (h : LiesOver N W V₁) : LiesOver N W V₂ := by
  rw [liesOver_iff_exists_nonzero_hom] at h ⊢
  obtain ⟨f, hf⟩ := h
  let eRes : resFDRep N V₁ ≅ resFDRep N V₂ := pullbackFDRepIso N.subtype e
  refine ⟨f ≫ eRes.hom, fun h0 => hf ?_⟩
  calc f = f ≫ eRes.hom ≫ eRes.inv := by simp
    _ = (f ≫ eRes.hom) ≫ eRes.inv := by rw [Category.assoc]
    _ = 0 ≫ eRes.inv := by rw [h0]
    _ = 0 := Limits.zero_comp

theorem liesOver_of_iso_left {N : Subgroup G} {W₁ W₂ : FDRep ℂ N} {V : FDRep ℂ G}
    (e : W₁ ≅ W₂) (h : LiesOver N W₁ V) : LiesOver N W₂ V := by
  rw [liesOver_iff_exists_nonzero_hom] at h ⊢
  obtain ⟨f, hf⟩ := h
  refine ⟨e.inv ≫ f, fun h0 => hf ?_⟩
  calc f = e.hom ≫ e.inv ≫ f := by simp
    _ = e.hom ≫ (e.inv ≫ f) := rfl
    _ = e.hom ≫ 0 := by rw [h0]
    _ = 0 := Limits.comp_zero

/-- The `W`-isotypic (homogeneous) component of `Res_N^G V`: the sum of the images of all
`N`-equivariant maps `W ⟶ Res_N^G V`. -/
def isotypicSubmodule (N : Subgroup G) (W : FDRep ℂ N) (V : FDRep ℂ G) : Submodule ℂ V :=
  ⨆ (f : W ⟶ resFDRep N V), LinearMap.range f.hom.hom.hom

/-- The `W`-isotypic component is `N`-invariant. -/
theorem isotypicSubmodule_invariant_N (N : Subgroup G) (W : FDRep ℂ N) (V : FDRep ℂ G) :
    ∀ (n : N), ∀ v ∈ isotypicSubmodule N W V, V.ρ n.1 v ∈ isotypicSubmodule N W V := by
  intro n v hv
  have hle : isotypicSubmodule N W V ≤ (isotypicSubmodule N W V).comap (V.ρ n.1) := by
    refine iSup_le fun f => ?_
    rintro _ ⟨w, rfl⟩
    change (resFDRep N V).ρ n (f.hom.hom.hom w) ∈ isotypicSubmodule N W V
    rw [← fdRepHom_comm_apply f n w]
    exact le_iSup (fun f : W ⟶ resFDRep N V => LinearMap.range f.hom.hom.hom) f
      ⟨W.ρ n w, rfl⟩
  exact hle hv

/-- Isomorphic `N`-representations define the same isotypic component. -/
theorem isotypicSubmodule_eq_of_iso (N : Subgroup G) {W₁ W₂ : FDRep ℂ N} (e : W₁ ≅ W₂)
    (V : FDRep ℂ G) :
    isotypicSubmodule N W₁ V = isotypicSubmodule N W₂ V := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f => ?_
    have hle : LinearMap.range f.hom.hom.hom ≤ LinearMap.range (e.inv ≫ f).hom.hom.hom := by
      rintro _ ⟨w, rfl⟩
      refine ⟨e.hom.hom.hom w, ?_⟩
      have hid := congrArg (fun (φ : W₁ ⟶ W₁) => φ.hom.hom.hom w) e.hom_inv_id
      change f.hom.hom.hom (e.inv.hom.hom.hom (e.hom.hom.hom w)) = f.hom.hom.hom w
      exact congrArg f.hom.hom.hom hid
    exact hle.trans (le_iSup (fun g : W₂ ⟶ resFDRep N V => LinearMap.range g.hom.hom.hom) (e.inv ≫ f))
  · refine iSup_le fun f => ?_
    have hle : LinearMap.range f.hom.hom.hom ≤ LinearMap.range (e.hom ≫ f).hom.hom.hom := by
      rintro _ ⟨w, rfl⟩
      refine ⟨e.inv.hom.hom.hom w, ?_⟩
      have hid := congrArg (fun (φ : W₂ ⟶ W₂) => φ.hom.hom.hom w) e.inv_hom_id
      change f.hom.hom.hom (e.hom.hom.hom (e.inv.hom.hom.hom w)) = f.hom.hom.hom w
      exact congrArg f.hom.hom.hom hid
    exact hle.trans (le_iSup (fun g : W₁ ⟶ resFDRep N V => LinearMap.range g.hom.hom.hom) (e.hom ≫ f))

/-- Action of `V.ρ g` on isotypic components: `V.ρ g (V_W) = V_{ᵍW}`. -/
theorem map_rho_isotypicSubmodule (N : Subgroup G) [N.Normal] (W : FDRep ℂ N) (V : FDRep ℂ G)
    (g : G) :
    (isotypicSubmodule N W V).map (V.ρ g) = isotypicSubmodule N (conjNormalFDRep N g W) V := by
  have hshift : ∀ (g' : G) (U : FDRep ℂ N),
      (isotypicSubmodule N U V).map (V.ρ g') ≤ isotypicSubmodule N (conjNormalFDRep N g' U) V := by
    intro g' U
    rw [isotypicSubmodule, Submodule.map_iSup]
    refine iSup_le fun f => ?_
    let fLin : (conjNormalFDRep N g' U : Type) →ₗ[ℂ] (resFDRep N V : Type) :=
      (V.ρ g').comp f.hom.hom.hom
    let f' : conjNormalFDRep N g' U ⟶ resFDRep N V :=
      homOfEquivariant fLin fun n => LinearMap.ext fun u => by
        change V.ρ g' (f.hom.hom.hom (U.ρ ((MulAut.conjNormal (H := N) g').symm n) u)) =
          V.ρ n.1 (V.ρ g' (f.hom.hom.hom u))
        have hcomm := fdRepHom_comm_apply f ((MulAut.conjNormal (H := N) g').symm n) u
        change f.hom.hom.hom (U.ρ ((MulAut.conjNormal (H := N) g').symm n) u) =
          V.ρ (((MulAut.conjNormal (H := N) g').symm n : N) : G) (f.hom.hom.hom u) at hcomm
        rw [MulAut.conjNormal_symm_apply] at hcomm
        rw [hcomm]
        have h1 := congrArg (fun (T : Module.End ℂ V) => T (f.hom.hom.hom u))
          (V.ρ.map_mul g' (g'⁻¹ * n.1 * g')).symm
        have h2 := congrArg (fun (T : Module.End ℂ V) => T (f.hom.hom.hom u))
          (V.ρ.map_mul n.1 g').symm
        change V.ρ g' (V.ρ (g'⁻¹ * n.1 * g') (f.hom.hom.hom u)) =
          V.ρ (g' * (g'⁻¹ * n.1 * g')) (f.hom.hom.hom u) at h1
        change V.ρ n.1 (V.ρ g' (f.hom.hom.hom u)) = V.ρ (n.1 * g') (f.hom.hom.hom u) at h2
        rw [h1, h2]
        congr 2
        group
    have hrange : (LinearMap.range f.hom.hom.hom).map (V.ρ g') ≤ LinearMap.range f'.hom.hom.hom := by
      rintro v ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    exact hrange.trans
      (le_iSup (fun φ : conjNormalFDRep N g' U ⟶ resFDRep N V => LinearMap.range φ.hom.hom.hom) f')
  refine le_antisymm (hshift g W) ?_
  have hback := hshift g⁻¹ (conjNormalFDRep N g W)
  have heq : isotypicSubmodule N (conjNormalFDRep N g⁻¹ (conjNormalFDRep N g W)) V =
      isotypicSubmodule N W V := by
    refine isotypicSubmodule_eq_of_iso N ?_ V
    exact (conjNormalFDRepMulIso N g⁻¹ g W).symm ≪≫
      (by simpa [inv_mul_cancel] using conjNormalFDRepOneIso N W)
  rw [heq] at hback
  intro v hv
  have hv' : V.ρ g⁻¹ v ∈ isotypicSubmodule N W V := hback ⟨v, hv, rfl⟩
  refine ⟨V.ρ g⁻¹ v, hv', ?_⟩
  have hm := congrArg (fun (T : Module.End ℂ V) => T v) (V.ρ.map_mul g g⁻¹).symm
  change V.ρ g (V.ρ g⁻¹ v) = V.ρ (g * g⁻¹) v at hm
  rw [hm, mul_inv_cancel, map_one]
  rfl

/-- The `W`-isotypic component is invariant under the inertia subgroup `I_G(W)`. -/
theorem isotypicSubmodule_invariant_inertia (N : Subgroup G) [N.Normal] (W : FDRep ℂ N)
    (V : FDRep ℂ G) :
    ∀ (t : inertiaSubgroup N W), ∀ v ∈ isotypicSubmodule N W V,
      V.ρ t.1 v ∈ isotypicSubmodule N W V := by
  intro t v hv
  obtain ⟨e⟩ := (mem_inertiaSubgroup N W).mp t.2
  have hmem : V.ρ t.1 v ∈ (isotypicSubmodule N W V).map (V.ρ t.1) := ⟨v, hv, rfl⟩
  rw [map_rho_isotypicSubmodule, isotypicSubmodule_eq_of_iso N e V] at hmem
  exact hmem

/-- The `W`-isotypic component viewed as a finite-dimensional representation of `I_G(W)`. -/
def isotypicFDRep (N : Subgroup G) [N.Normal] (W : FDRep ℂ N) (V : FDRep ℂ G) :
    FDRep ℂ (inertiaSubgroup N W) :=
  subFDRep (resFDRep (inertiaSubgroup N W) V) (isotypicSubmodule N W V)
    (isotypicSubmodule_invariant_inertia N W V)

/-- Every simple `N`-subrepresentation contained in a sum of isotypic components `⨆ i, V_{W_i}`
(for simple `W_i`) must be isomorphic to one of the `W_i`. -/
private theorem exists_iso_of_le_iSup_isotypic [Finite G] (N : Subgroup G)
    {ι : Type*} (W : ι → FDRep ℂ N) (hW : ∀ i, Simple (W i))
    (V : FDRep ℂ G) (U : FDRep ℂ N) [Simple U]
    (φ : U ⟶ resFDRep N V) (hφ : φ ≠ 0)
    (hle : LinearMap.range φ.hom.hom.hom ≤ ⨆ i : ι, isotypicSubmodule N (W i) V) :
    ∃ i : ι, Nonempty (W i ≅ U) := by
  have : Fintype N := Fintype.ofFinite N
  have : Nontrivial U := nontrivial_of_simple U
  have hcomm := fdRepHom_comm_apply φ
  have hker_inv : ∀ n : N, ∀ u ∈ LinearMap.ker φ.hom.hom.hom,
      U.ρ n u ∈ LinearMap.ker φ.hom.hom.hom := by
    intro n u hu
    simp only [LinearMap.mem_ker] at hu ⊢
    rw [hcomm, hu, map_zero]
  have hker_bot : LinearMap.ker φ.hom.hom.hom = ⊥ := by
    rcases ((simple_iff_forall_invariant_submodule U).mp inferInstance).2 _ hker_inv with hbot | htop
    · exact hbot
    · exfalso; apply hφ; ext u; exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  have hφ_inj : Function.Injective φ.hom.hom.hom := LinearMap.ker_eq_bot.mp hker_bot
  let M : Submodule ℂ (resFDRep N V) := LinearMap.range φ.hom.hom.hom
  have hM_inv : ∀ n : N, ∀ v ∈ M, (resFDRep N V).ρ n v ∈ M := by
    rintro n _ ⟨u, rfl⟩; exact ⟨U.ρ n u, hcomm n u⟩
  have eUM : U ≅ subFDRep (resFDRep N V) M hM_inv :=
    isoOfEquivariant (LinearEquiv.ofInjective φ.hom.hom.hom hφ_inj)
      (fun n => LinearMap.ext fun u => Subtype.ext (hcomm n u))
  obtain ⟨p, _, hrange, hself⟩ := exists_equivariant_proj_of_invariant (resFDRep N V) M hM_inv
  have hex : ∃ (i : ι) (f : W i ⟶ resFDRep N V), f ≫ p ≠ 0 := by
    by_contra hall
    push Not at hall
    have hvanish : ⨆ i : ι, isotypicSubmodule N (W i) V ≤ LinearMap.ker p.hom.hom.hom := by
      refine iSup_le fun i => iSup_le fun f => ?_
      rintro _ ⟨w, rfl⟩
      exact congrArg (fun (ψ : W i ⟶ resFDRep N V) => ψ.hom.hom.hom w) (hall i f)
    have hM_ker : M ≤ LinearMap.ker p.hom.hom.hom := hle.trans hvanish
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    have hmemM : φ.hom.hom.hom u ∈ M := ⟨u, rfl⟩
    have h1 : p.hom.hom.hom (φ.hom.hom.hom u) = φ.hom.hom.hom u := hself _ hmemM
    have h2 : p.hom.hom.hom (φ.hom.hom.hom u) = 0 := LinearMap.mem_ker.mp (hM_ker hmemM)
    exact hu (hφ_inj (by rw [← h1, h2, map_zero]))
  obtain ⟨i, f, hfp⟩ := hex
  have : Simple (W i) := hW i
  let toM : W i ⟶ subFDRep (resFDRep N V) M hM_inv :=
    homOfEquivariant
      { toFun := fun w => ⟨(f ≫ p).hom.hom.hom w, by
          rw [← hrange]
          exact ⟨f.hom.hom.hom w, rfl⟩⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      (fun n => LinearMap.ext fun w => Subtype.ext (fdRepHom_comm_apply (f ≫ p) n w))
  let toU : W i ⟶ U := toM ≫ eUM.inv
  have htoU_ne : toU ≠ 0 := by
    intro h0
    have htoM0 : toM = 0 := by
      calc toM = (toM ≫ eUM.inv) ≫ eUM.hom := by simp
        _ = toU ≫ eUM.hom := rfl
        _ = 0 ≫ eUM.hom := by rw [h0]
        _ = 0 := Limits.zero_comp
    apply hfp
    ext w
    exact congrArg Subtype.val
      (congrArg (fun (ψ : W i ⟶ subFDRep (resFDRep N V) M hM_inv) => ψ.hom.hom.hom w) htoM0)
  have hfin_pos : 0 < Module.finrank ℂ (W i ⟶ U) :=
    (Module.finrank_pos_iff (R := ℂ)).mpr ⟨⟨toU, 0, htoU_ne⟩⟩
  have hchar_ne : charInner U.character (W i).character ≠ 0 := by
    rw [charInner_character]
    exact Nat.cast_ne_zero.mpr hfin_pos.ne'
  rw [charInner_irr_orthonormal U (W i)] at hchar_ne
  by_cases hiso : Nonempty (U ≅ W i)
  · obtain ⟨e⟩ := hiso
    exact ⟨i, ⟨e.symm⟩⟩
  · simp [hiso] at hchar_ne

/-- Direct-sum decomposition of `V` into the isotypic components of the `G`-conjugates of `W`. -/
theorem clifford_isotypic_decomposition [Finite G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W] (V : FDRep ℂ G) [Simple V] (hLies : LiesOver N W V) :
    let T := inertiaSubgroup N W
    let M : G ⧸ T → Submodule ℂ V :=
      fun q => isotypicSubmodule N (conjNormalFDRep N (cosetRep T q) W) V
    iSupIndep M ∧ (⨆ q : G ⧸ T, M q) = ⊤ := by
  intro T M
  have hM_mk : ∀ g : G, isotypicSubmodule N (conjNormalFDRep N g W) V = M (QuotientGroup.mk g) := by
    intro g
    have hq : QuotientGroup.mk (s := T) g = QuotientGroup.mk (s := T) (cosetRep T (QuotientGroup.mk (s := T) g)) :=
      (mk_cosetRep T (QuotientGroup.mk g)).symm
    obtain ⟨e⟩ := (nonempty_iso_conjNormalFDRep_iff N W g _).mpr hq
    exact isotypicSubmodule_eq_of_iso N e V
  have hsup_inv : ∀ g : G, ∀ v ∈ (⨆ q : G ⧸ T, M q), V.ρ g v ∈ (⨆ q : G ⧸ T, M q) := by
    intro g v hv
    have hle : (⨆ q : G ⧸ T, M q) ≤ (⨆ q : G ⧸ T, M q).comap (V.ρ g) := by
      refine iSup_le fun q => ?_
      intro u hu
      change V.ρ g u ∈ ⨆ q' : G ⧸ T, M q'
      have hmem : V.ρ g u ∈ (M q).map (V.ρ g) := ⟨u, hu, rfl⟩
      rw [map_rho_isotypicSubmodule] at hmem
      have hmul : isotypicSubmodule N
          (conjNormalFDRep N g (conjNormalFDRep N (cosetRep T q) W)) V =
          isotypicSubmodule N (conjNormalFDRep N (g * cosetRep T q) W) V :=
        (isotypicSubmodule_eq_of_iso N (conjNormalFDRepMulIso N g (cosetRep T q) W) V).symm
      rw [hmul, hM_mk] at hmem
      exact le_iSup M (QuotientGroup.mk (g * cosetRep T q)) hmem
    exact hle hv
  have hsup_ne_bot : (⨆ q : G ⧸ T, M q) ≠ ⊥ := by
    obtain ⟨f, hf⟩ := (liesOver_iff_exists_nonzero_hom N W V).mp hLies
    have hne : LinearMap.range f.hom.hom.hom ≠ ⊥ := by
      intro hbot
      apply hf
      ext w
      exact (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self f.hom.hom.hom w)
    have hle1 : LinearMap.range f.hom.hom.hom ≤ isotypicSubmodule N W V :=
      le_iSup (fun φ : W ⟶ resFDRep N V => LinearMap.range φ.hom.hom.hom) f
    have hle2 : isotypicSubmodule N W V = M (QuotientGroup.mk 1) := by
      rw [← hM_mk 1]
      exact (isotypicSubmodule_eq_of_iso N (conjNormalFDRepOneIso N W) V).symm
    have hle3 : LinearMap.range f.hom.hom.hom ≤ ⨆ q : G ⧸ T, M q :=
      hle1.trans (hle2 ▸ le_iSup M (QuotientGroup.mk 1))
    intro hbot
    exact hne (le_bot_iff.mp (hle3.trans hbot.le))
  have hsup_top : (⨆ q : G ⧸ T, M q) = ⊤ := by
    rcases ((simple_iff_forall_invariant_submodule V).mp inferInstance).2 _ hsup_inv with hbot | htop
    · exact absurd hbot hsup_ne_bot
    · exact htop
  have hindep : iSupIndep M := by
    rw [iSupIndep_def]
    intro q₀
    rw [disjoint_iff, Submodule.eq_bot_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨v₀, ⟨hv₀1, hv₀2⟩, hv₀_ne⟩ := hnot
    let I : Submodule ℂ (resFDRep N V) := M q₀ ⊓ ⨆ (q : G ⧸ T) (_ : q ≠ q₀), M q
    have hI_inv : ∀ n : N, ∀ v ∈ I, (resFDRep N V).ρ n v ∈ I := by
      intro n v ⟨hv1, hv2⟩
      refine ⟨isotypicSubmodule_invariant_N N _ V n v hv1, ?_⟩
      have hle : (⨆ (q : G ⧸ T) (_ : q ≠ q₀), M q) ≤
          (⨆ (q : G ⧸ T) (_ : q ≠ q₀), M q).comap (V.ρ n.1) := by
        refine iSup_le fun q => iSup_le fun hq => ?_
        intro u hu
        exact le_iSup₂ (f := fun (q : G ⧸ T) (_ : q ≠ q₀) => M q) q hq
          (isotypicSubmodule_invariant_N N _ V n u hu)
      exact hle hv2
    have hI_nt : Nontrivial (subFDRep (resFDRep N V) I hI_inv) :=
      ⟨⟨⟨v₀, hv₀1, hv₀2⟩, 0, fun h => hv₀_ne (congrArg Subtype.val h)⟩⟩
    obtain ⟨S, hS, hSsimp⟩ := exists_simple_subrepresentation (subFDRep (resFDRep N V) I hI_inv)
    let U : FDRep ℂ N := subFDRep (subFDRep (resFDRep N V) I hI_inv) S hS
    let φ : U ⟶ resFDRep N V :=
      homOfEquivariant (I.subtype.comp S.subtype) (fun _ => LinearMap.ext fun _ => rfl)
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have : Nontrivial U := nontrivial_of_simple U
      obtain ⟨u, hu⟩ := exists_ne (0 : U)
      have h := congrArg (fun (ψ : U ⟶ resFDRep N V) => ψ.hom.hom.hom u) h0
      exact hu (Subtype.ext (Subtype.ext h))
    have hle1 : LinearMap.range φ.hom.hom.hom ≤ ⨆ (_ : Unit), M q₀ := by
      rintro _ ⟨u, rfl⟩
      exact le_iSup (fun _ : Unit => M q₀) () u.1.2.1
    obtain ⟨_, ⟨e₁⟩⟩ := exists_iso_of_le_iSup_isotypic N
      (fun _ : Unit => conjNormalFDRep N (cosetRep T q₀) W)
      (fun _ => simple_conjNormalFDRep N _ W) V U φ hφ_ne hle1
    have hle2 : LinearMap.range φ.hom.hom.hom ≤
        ⨆ (q : {q : G ⧸ T // q ≠ q₀}), M q.1 := by
      rintro _ ⟨u, rfl⟩
      have hu2 : u.1.1 ∈ ⨆ (q : G ⧸ T) (_ : q ≠ q₀), M q := u.1.2.2
      have hEq : (⨆ (q : G ⧸ T) (_ : q ≠ q₀), M q) =
          ⨆ (q : {q : G ⧸ T // q ≠ q₀}), M q.1 := by
        refine le_antisymm (iSup_le fun q => iSup_le fun hq =>
          le_iSup (fun x : {q : G ⧸ T // q ≠ q₀} => M x.1) ⟨q, hq⟩)
          (iSup_le fun ⟨q, hq⟩ => le_iSup₂ (f := fun (q : G ⧸ T) (_ : q ≠ q₀) => M q) q hq)
      exact hEq ▸ hu2
    obtain ⟨⟨q, hq_ne⟩, ⟨e₂⟩⟩ := exists_iso_of_le_iSup_isotypic N
      (fun x : {q : G ⧸ T // q ≠ q₀} => conjNormalFDRep N (cosetRep T x.1) W)
      (fun x => simple_conjNormalFDRep N _ W) V U φ hφ_ne hle2
    have hq_eq : QuotientGroup.mk (s := T) (cosetRep T q) = QuotientGroup.mk (s := T) (cosetRep T q₀) :=
      (nonempty_iso_conjNormalFDRep_iff N W (cosetRep T q) (cosetRep T q₀)).mp
        ⟨e₂ ≪≫ e₁.symm⟩
    rw [mk_cosetRep, mk_cosetRep] at hq_eq
    exact hq_ne hq_eq
  exact ⟨hindep, hsup_top⟩

/-- **Clifford's Theorem (Part 1: Conjugacy of Constituents)** (Clifford 1937; Isaacs Thm. 6.2):
every simple `N`-constituent `U` of `Res_N^G V` is `G`-conjugate to `W`. -/
theorem clifford_constituents_conjugate [Finite G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W] (V : FDRep ℂ G) [Simple V] (hLies : LiesOver N W V)
    (U : FDRep ℂ N) [Simple U] (hU : LiesOver N U V) :
    ∃ g : G, Nonempty (conjNormalFDRep N g W ≅ U) := by
  obtain ⟨_, hsup_top⟩ := clifford_isotypic_decomposition N W V hLies
  obtain ⟨φ, hφ⟩ := (liesOver_iff_exists_nonzero_hom N U V).mp hU
  have hle : LinearMap.range φ.hom.hom.hom ≤
      ⨆ q : G ⧸ inertiaSubgroup N W,
        isotypicSubmodule N (conjNormalFDRep N (cosetRep (inertiaSubgroup N W) q) W) V := by
    rw [hsup_top]
    exact le_top
  obtain ⟨q, hiso⟩ := exists_iso_of_le_iSup_isotypic N
    (fun q : G ⧸ inertiaSubgroup N W => conjNormalFDRep N (cosetRep (inertiaSubgroup N W) q) W)
    (fun q => simple_conjNormalFDRep N (cosetRep (inertiaSubgroup N W) q) W) V U φ hφ hle
  exact ⟨cosetRep (inertiaSubgroup N W) q, hiso⟩

/-- **Clifford's Theorem (Part 2: Equal Multiplicities)**:
every `G`-conjugate `ᵍW` occurs in `Res_N^G V` with the same multiplicity as `W`. -/
theorem clifford_multiplicity_eq [Finite G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) (V : FDRep ℂ G) (g : G) :
    Module.finrank ℂ (conjNormalFDRep N g W ⟶ resFDRep N V) =
      Module.finrank ℂ (W ⟶ resFDRep N V) := by
  have : Fintype G := Fintype.ofFinite G
  have : Fintype N := Fintype.ofFinite N
  have hC : (Module.finrank ℂ (conjNormalFDRep N g W ⟶ resFDRep N V) : ℂ) =
      (Module.finrank ℂ (W ⟶ resFDRep N V) : ℂ) := by
    rw [← charInner_character, ← charInner_character, character_resFDRep, character_conjNormalFDRep,
      charInner_resClassFun_conjNormal N (fun x y => V.char_conj x y) W.character g]
  exact_mod_cast hC

/-- **Clifford's Theorem (Part 3: Character Formula)** (Clifford 1937; Isaacs Ch. 6 Thm. 6.2):
`Res_N^G χ_V = e * ∑_{q ∈ G / I_G(W)} ^{cosetRep q} χ_W`, where `e = dim Hom_N(W, Res_N^G V)`. -/
theorem clifford_character_formula [Fintype G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W] [Fintype (G ⧸ inertiaSubgroup N W)]
    (V : FDRep ℂ G) [Simple V] (hLies : LiesOver N W V) :
    resClassFun N V.character =
      fun n => (Module.finrank ℂ (W ⟶ resFDRep N V) : ℂ) *
        ∑ q : G ⧸ inertiaSubgroup N W,
          conjNormalClassFun N (cosetRep (inertiaSubgroup N W) q) W.character n := by
  classical
  have : Fintype N := Fintype.ofFinite N
  let T := inertiaSubgroup N W
  let e : ℕ := Module.finrank ℂ (W ⟶ resFDRep N V)
  let rhs : N → ℂ := fun n =>
    (e : ℂ) * ∑ q : G ⧸ T, conjNormalClassFun N (cosetRep T q) W.character n
  have hrhs_cf : rhs ∈ classFunctions N := by
    intro n x
    simp only [rhs]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    exact (conjNormalFDRep N (cosetRep T q) W).char_conj n x
  let S := completeIrrSystem N
  refine eq_of_forall_charInner_irr_eq S
    (resClassFun_mem_classFunctions N (fun x y => V.char_conj x y)) hrhs_cf fun i => ?_
  have hrhs_inner : charInner rhs (S.rep i).character =
      (e : ℂ) * ∑ q : G ⧸ T,
        charInner (conjNormalFDRep N (cosetRep T q) W).character (S.rep i).character := by
    have hrhs_eq : rhs = (e : ℂ) • fun n =>
        ∑ q : G ⧸ T, (conjNormalFDRep N (cosetRep T q) W).character n := rfl
    rw [hrhs_eq, charInner_smul_left, charInner_sum_left]
  rw [hrhs_inner]
  have : Simple (S.rep i) := S.simple i
  by_cases hU : LiesOver N (S.rep i) V
  · obtain ⟨g, ⟨eIso⟩⟩ := clifford_constituents_conjugate N W V hLies (S.rep i) hU
    let q₀ : G ⧸ T := QuotientGroup.mk g
    have hq₀_iso : Nonempty (conjNormalFDRep N (cosetRep T q₀) W ≅ S.rep i) := by
      have hsame : QuotientGroup.mk (s := T) (cosetRep T q₀) = QuotientGroup.mk (s := T) g := mk_cosetRep T q₀
      obtain ⟨e'⟩ := (nonempty_iso_conjNormalFDRep_iff N W (cosetRep T q₀) g).mpr hsame
      exact ⟨e' ≪≫ eIso⟩
    have hlhs : charInner (resClassFun N V.character) (S.rep i).character = (e : ℂ) := by
      rw [← character_resFDRep, charInner_character]
      have hchar : (S.rep i).character = (conjNormalFDRep N g W).character :=
        (FDRep.char_iso eIso).symm
      have h1 : charInner (resFDRep N V).character (S.rep i).character =
          charInner (resFDRep N V).character (conjNormalFDRep N g W).character := by
        rw [hchar]
      rw [← charInner_character, h1, charInner_character, clifford_multiplicity_eq N W V g]
    rw [hlhs]
    have hsum : ∑ q : G ⧸ T,
        charInner (conjNormalFDRep N (cosetRep T q) W).character (S.rep i).character = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
      have h0 : charInner (conjNormalFDRep N (cosetRep T q₀) W).character (S.rep i).character = 1 := by
        have := simple_conjNormalFDRep N (cosetRep T q₀) W
        rw [charInner_irr_orthonormal]; simp [hq₀_iso]
      have hrest : ∑ q ∈ Finset.univ.erase q₀,
          charInner (conjNormalFDRep N (cosetRep T q) W).character (S.rep i).character = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
        have := simple_conjNormalFDRep N (cosetRep T q) W
        rw [charInner_irr_orthonormal]
        refine ite_eq_right fun ⟨eQ⟩ => absurd ?_ hq_ne
        obtain ⟨eQ₀⟩ := hq₀_iso
        have hsame := (nonempty_iso_conjNormalFDRep_iff N W (cosetRep T q) (cosetRep T q₀)).mp
          ⟨eQ ≪≫ eQ₀.symm⟩
        rwa [mk_cosetRep, mk_cosetRep] at hsame
      rw [h0, hrest, add_zero]
    rw [hsum, mul_one]
  · have hlhs0 : charInner (resClassFun N V.character) (S.rep i).character = 0 := by
      by_contra hne
      exact hU ((liesOver_iff_charInner_ne_zero N (S.rep i) V).mpr hne)
    rw [hlhs0]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => ?_)
    have := simple_conjNormalFDRep N (cosetRep T q) W
    rw [charInner_irr_orthonormal]
    refine ite_eq_right fun ⟨eQ⟩ => absurd ?_ hU
    have hq_lies : LiesOver N (conjNormalFDRep N (cosetRep T q) W) V := by
      unfold LiesOver
      rw [clifford_multiplicity_eq]
      exact hLies
    exact liesOver_of_iso_left eQ hq_lies

/-- **Clifford's Theorem (Part 4: Degree Identity)** (Isaacs Thm. 6.2):
`dim V = e * [G : I_G(W)] * dim W`. -/
theorem clifford_finrank_eq [Finite G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W] (V : FDRep ℂ G) [Simple V] (hLies : LiesOver N W V) :
    Module.finrank ℂ V =
      Module.finrank ℂ (W ⟶ resFDRep N V) * (inertiaSubgroup N W).index * Module.finrank ℂ W := by
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (G ⧸ inertiaSubgroup N W) := Fintype.ofFinite _
  have h1 := congrFun (clifford_character_formula N W V hLies) 1
  have hterm : ∀ q : G ⧸ inertiaSubgroup N W,
      conjNormalClassFun N (cosetRep (inertiaSubgroup N W) q) W.character 1 =
        (Module.finrank ℂ W : ℂ) := by
    intro q
    change (conjNormalFDRep N (cosetRep (inertiaSubgroup N W) q) W).character 1 = _
    rw [FDRep.char_one, finrank_conjNormalFDRep]
  simp_rw [hterm] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at h1
  have hcard : Nat.card (G ⧸ inertiaSubgroup N W) = (inertiaSubgroup N W).index := rfl
  rw [hcard] at h1
  have hC : (Module.finrank ℂ V : ℂ) =
      ((Module.finrank ℂ (W ⟶ resFDRep N V) * (inertiaSubgroup N W).index *
        Module.finrank ℂ W : ℕ) : ℂ) := by
    have hV1 : resClassFun N V.character 1 = (Module.finrank ℂ V : ℂ) := by
      change V.character 1 = _
      exact FDRep.char_one V
    rw [← hV1, h1]
    push_cast
    ring
  exact_mod_cast hC

/-- **Clifford's Theorem (Divisibility Corollaries)**:
`[G : I_G(W)] * dim W ∣ dim V` and `[G : I_G(W)] ∣ [G : N]`. -/
theorem clifford_index_mul_finrank_dvd [Finite G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W] (V : FDRep ℂ G) [Simple V] (hLies : LiesOver N W V) :
    (inertiaSubgroup N W).index * Module.finrank ℂ W ∣ Module.finrank ℂ V := by
  refine ⟨Module.finrank ℂ (W ⟶ resFDRep N V), ?_⟩
  rw [clifford_finrank_eq N W V hLies]
  ring

theorem clifford_index_dvd_index (N : Subgroup G) [N.Normal] (W : FDRep ℂ N) :
    (inertiaSubgroup N W).index ∣ N.index :=
  Subgroup.index_dvd_of_le (le_inertiaSubgroup N W)

/-- **Clifford's Theorem (Part 5: Induction from the Isotypic Component)** (Clifford 1937;
Isaacs Ch. 6 Thm. 6.2 & 6.11):
`V ≅ Ind_{I_G(W)}^G V_W`, where `V_W = isotypicFDRep N W V`. -/
theorem clifford_isotypic_iso_indFDRep [Finite G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W] (V : FDRep ℂ G) [Simple V] (hLies : LiesOver N W V) :
    Nonempty (V ≅ indFDRep (inertiaSubgroup N W) (isotypicFDRep N W V)) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let T := inertiaSubgroup N W
  have : Fintype (G ⧸ T) := Fintype.ofFinite _
  obtain ⟨hindep, hsup_top⟩ := clifford_isotypic_decomposition N W V hLies
  let M : G ⧸ T → Submodule ℂ V :=
    fun q => isotypicSubmodule N (conjNormalFDRep N (cosetRep T q) W) V
  -- Linear equivalence `(∀ q : G ⧸ T, M q) ≃ₗ[ℂ] V` from `iSupIndep M` and `⨆ q, M q = ⊤`.
  let sumMap : (∀ q : G ⧸ T, M q) →ₗ[ℂ] V :=
    { toFun := fun f => ∑ q : G ⧸ T, (f q).1
      map_add' := fun f₁ f₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  have hsum_inj : Function.Injective sumMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    funext q₀
    apply Subtype.ext
    have h0 : ∑ q : G ⧸ T, (f q).1 = 0 := hf
    have hsplit : (f q₀).1 + ∑ q ∈ Finset.univ.erase q₀, (f q).1 = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun q => (f q).1) (Finset.mem_univ q₀)]
      exact h0
    have heq : (f q₀).1 = - ∑ q ∈ Finset.univ.erase q₀, (f q).1 := eq_neg_of_add_eq_zero_left hsplit
    have hmem2 : (f q₀).1 ∈ ⨆ (q : G ⧸ T) (_ : q ≠ q₀), M q := by
      rw [heq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun q hq => ?_)
      have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
      exact le_iSup₂ (f := fun (q : G ⧸ T) (_ : q ≠ q₀) => M q) q hq_ne (f q).2
    have hdisj : Disjoint (M q₀) (⨆ (q : G ⧸ T) (_ : q ≠ q₀), M q) :=
      (iSupIndep_def.mp hindep) q₀
    exact (Submodule.mem_bot ℂ).mp ((disjoint_iff.mp hdisj) ▸ ⟨(f q₀).2, hmem2⟩)
  have hsum_surj : Function.Surjective sumMap := by
    rw [← LinearMap.range_eq_top]
    rw [← hsup_top]
    refine le_antisymm (hsup_top.symm ▸ le_top) (iSup_le fun q => ?_)
    intro v hv
    refine ⟨Pi.single q ⟨v, hv⟩, ?_⟩
    change ∑ q' : G ⧸ T, (Pi.single (M := fun q' => M q') q ⟨v, hv⟩ q').1 = v
    rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'; simp [Pi.single_eq_of_ne hq']
    · intro h; exact absurd (Finset.mem_univ q) h
  let eSum : (∀ q : G ⧸ T, M q) ≃ₗ[ℂ] V := LinearEquiv.ofBijective sumMap ⟨hsum_inj, hsum_surj⟩
  have hdim_each : ∀ q : G ⧸ T, Module.finrank ℂ (M q) = Module.finrank ℂ (isotypicFDRep N W V) := by
    intro q
    let g := cosetRep T q
    have hmap : (isotypicSubmodule N W V).map (V.ρ g) = M q := map_rho_isotypicSubmodule N W V g
    let eLin : V ≃ₗ[ℂ] V :=
      { toFun := V.ρ g
        invFun := V.ρ g⁻¹
        map_add' := map_add (V.ρ g)
        map_smul' := map_smul (V.ρ g)
        left_inv := fun v => by
          have hm := congrArg (fun (T : Module.End ℂ V) => T v) (V.ρ.map_mul g⁻¹ g).symm
          change V.ρ g⁻¹ (V.ρ g v) = V.ρ (g⁻¹ * g) v at hm
          rw [hm, inv_mul_cancel, map_one]; rfl
        right_inv := fun v => by
          have hm := congrArg (fun (T : Module.End ℂ V) => T v) (V.ρ.map_mul g g⁻¹).symm
          change V.ρ g (V.ρ g⁻¹ v) = V.ρ (g * g⁻¹) v at hm
          rw [hm, mul_inv_cancel, map_one]; rfl }
    have hsub : (isotypicSubmodule N W V).map eLin.toLinearMap = M q := hmap
    rw [← hsub]
    exact (eLin.submoduleMap (isotypicSubmodule N W V)).symm.finrank_eq
  have hdim_V : Module.finrank ℂ V = T.index * Module.finrank ℂ (isotypicFDRep N W V) := by
    rw [← eSum.finrank_eq, Module.finrank_pi_fintype]
    simp_rw [hdim_each]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rfl
  -- Construct a nonzero `T`-equivariant projection `Res_T^G V ⟶ isotypicFDRep N W V`.
  obtain ⟨p, _, hrange, hself⟩ := exists_equivariant_proj_of_invariant (resFDRep T V)
    (isotypicSubmodule N W V) (isotypicSubmodule_invariant_inertia N W V)
  let π : resFDRep T V ⟶ isotypicFDRep N W V :=
    homOfEquivariant
      { toFun := fun v => ⟨p.hom.hom.hom v, hrange ▸ LinearMap.mem_range_self _ v⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      (fun t => LinearMap.ext fun v => Subtype.ext (fdRepHom_comm_apply p t v))
  have hπ_ne : π ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := (liesOver_iff_exists_nonzero_hom N W V).mp hLies
    have hne : ∃ w : W, f.hom.hom.hom w ≠ 0 := by
      by_contra hall; push Not at hall; apply hf; ext w; exact hall w
    obtain ⟨w, hw⟩ := hne
    have hmem : f.hom.hom.hom w ∈ isotypicSubmodule N W V :=
      le_iSup (fun φ : W ⟶ resFDRep N V => LinearMap.range φ.hom.hom.hom) f ⟨w, rfl⟩
    have h1 : p.hom.hom.hom (f.hom.hom.hom w) = f.hom.hom.hom w := hself _ hmem
    have h2 : p.hom.hom.hom (f.hom.hom.hom w) = 0 :=
      congrArg Subtype.val
        (congrArg (fun (ψ : resFDRep T V ⟶ isotypicFDRep N W V) => ψ.hom.hom.hom (f.hom.hom.hom w)) h0)
    exact hw (h1.symm.trans h2)
  let Φ : V ⟶ indFDRep T (isotypicFDRep N W V) := (resIndHomEquiv T V (isotypicFDRep N W V)).symm π
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    apply hπ_ne
    have := congrArg (resIndHomEquiv T V (isotypicFDRep N W V)) h0
    simpa [Φ] using this
  have hker_inv : ∀ g : G, ∀ v ∈ LinearMap.ker Φ.hom.hom.hom,
      V.ρ g v ∈ LinearMap.ker Φ.hom.hom.hom := by
    intro g v hv
    simp only [LinearMap.mem_ker] at hv ⊢
    rw [fdRepHom_comm_apply Φ, hv, map_zero]
  have hker_bot : LinearMap.ker Φ.hom.hom.hom = ⊥ := by
    rcases ((simple_iff_forall_invariant_submodule V).mp inferInstance).2 _ hker_inv with hbot | htop
    · exact hbot
    · exfalso; apply hΦ_ne; ext v; exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  have hΦ_inj : Function.Injective Φ.hom.hom.hom := LinearMap.ker_eq_bot.mp hker_bot
  have hdim_eq : Module.finrank ℂ V = Module.finrank ℂ (indFDRep T (isotypicFDRep N W V)) := by
    rw [finrank_indFDRep, hdim_V]
  have hΦ_bij : Function.Bijective Φ.hom.hom.hom :=
    ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hΦ_inj⟩
  exact ⟨isoOfEquivariant (LinearEquiv.ofBijective Φ.hom.hom.hom hΦ_bij)
    (fun g => LinearMap.ext fun v => fdRepHom_comm_apply Φ g v)⟩

/-- The `W`-isotypic component `V_W = isotypicFDRep N W V` is simple as an `I_G(W)`-representation. -/
theorem clifford_isotypic_simple [Finite G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W] (V : FDRep ℂ G) [Simple V] (hLies : LiesOver N W V) :
    Simple (isotypicFDRep N W V) := by
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (inertiaSubgroup N W) := Fintype.ofFinite _
  obtain ⟨e⟩ := clifford_isotypic_iso_indFDRep N W V hLies
  have hIndSimp : Simple (indFDRep (inertiaSubgroup N W) (isotypicFDRep N W V)) :=
    Simple.of_iso e.symm
  exact ((mackey_irreducibility_criterion (inertiaSubgroup N W) (isotypicFDRep N W V)).mp hIndSimp).1

end CliffordTheorem

/-! ## Clifford Correspondence -/

section CliffordCorrespondence

variable {G : Type*} [Group G]

/-- The representation `W : FDRep ℂ N` transported to `N.subgroupOf T` when `N ≤ T`. -/
def transportToSubgroupOf {N T : Subgroup G} (hNT : N ≤ T) (W : FDRep ℂ N) :
    FDRep ℂ (N.subgroupOf T) :=
  pullbackFDRep (Subgroup.subgroupOfEquivOfLe hNT).toMonoidHom W

theorem simple_transportToSubgroupOf {N T : Subgroup G} (hNT : N ≤ T) (W : FDRep ℂ N) [Simple W] :
    Simple (transportToSubgroupOf hNT W) :=
  simple_pullbackFDRep_of_surjective (Subgroup.subgroupOfEquivOfLe hNT).surjective W

/-- Inside the inertia subgroup `T = I_G(W)`, the transported representation `W_T` of `N_T`
has full inertia subgroup `I_T(W_T) = ⊤`. -/
theorem inertiaSubgroup_transportToSubgroupOf_eq_top (N : Subgroup G) [N.Normal] (W : FDRep ℂ N) :
    inertiaSubgroup (N.subgroupOf (inertiaSubgroup N W))
      (transportToSubgroupOf (le_inertiaSubgroup N W) W) = ⊤ := by
  let T := inertiaSubgroup N W
  let N_T := N.subgroupOf T
  let W_T := transportToSubgroupOf (le_inertiaSubgroup N W) W
  rw [eq_top_iff]
  intro t _
  rw [mem_inertiaSubgroup]
  obtain ⟨e⟩ := (mem_inertiaSubgroup N W).mp t.2
  let eLin : (conjNormalFDRep N_T t W_T : Type) ≃ₗ[ℂ] (W_T : Type) :=
    FDRep.isoToLinearEquiv (G := N) (V := conjNormalFDRep N t.1 W) (W := W) e
  refine ⟨isoOfEquivariant eLin fun n => LinearMap.ext fun w => ?_⟩
  have hconj : Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup N W)
      ((MulAut.conjNormal (H := N_T) t).symm n) =
      (MulAut.conjNormal (H := N) t.1).symm
        (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup N W) n) :=
    Subtype.ext (by simp only [Subgroup.subgroupOfEquivOfLe, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      MulAut.conjNormal_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv])
  change e.hom.hom.hom
      (W.ρ (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup N W)
        ((MulAut.conjNormal (H := N_T) t).symm n)) w) =
    W.ρ (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup N W) n) (e.hom.hom.hom w)
  rw [hconj]
  exact fdRepHom_comm_apply e.hom (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup N W) n) w

/-- For a simple `U : FDRep ℂ (inertiaSubgroup N W)` lying over `W_T`, its restriction to `N_T`
has character `e * χ_{W_T}` (since the inertia subgroup of `W_T` in `T` is all of `T`). -/
theorem clifford_inertia_res_character [Fintype G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W]
    (U : FDRep ℂ (inertiaSubgroup N W)) [Simple U]
    (hU : LiesOver (N.subgroupOf (inertiaSubgroup N W))
      (transportToSubgroupOf (le_inertiaSubgroup N W) W) U) :
    let T := inertiaSubgroup N W
    let N_T := N.subgroupOf T
    let W_T := transportToSubgroupOf (le_inertiaSubgroup N W) W
    resClassFun N_T U.character =
      (Module.finrank ℂ (W_T ⟶ resFDRep N_T U) : ℂ) • W_T.character := by
  intro T N_T W_T
  have : Fintype T := Fintype.ofFinite T
  have : Simple W_T := simple_transportToSubgroupOf (le_inertiaSubgroup N W) W
  have hI_top : inertiaSubgroup N_T W_T = ⊤ :=
    inertiaSubgroup_transportToSubgroupOf_eq_top N W
  have : Fintype (T ⧸ inertiaSubgroup N_T W_T) := Fintype.ofFinite _
  have hform := clifford_character_formula N_T W_T U hU
  have hsub : Subsingleton (T ⧸ inertiaSubgroup N_T W_T) := by
    refine ⟨fun q₁ q₂ => ?_⟩
    induction q₁ using QuotientGroup.induction_on with | H t₁ =>
    induction q₂ using QuotientGroup.induction_on with | H t₂ =>
    rw [QuotientGroup.eq, hI_top]
    exact Subgroup.mem_top _
  ext n
  have h1 := congrFun hform n
  rw [h1]
  have huniv : (Finset.univ : Finset (T ⧸ inertiaSubgroup N_T W_T)) = {QuotientGroup.mk 1} := by
    ext q
    simp [Subsingleton.elim q (QuotientGroup.mk 1)]
  rw [huniv, Finset.sum_singleton]
  have hout : cosetRep (inertiaSubgroup N_T W_T)
      (QuotientGroup.mk (s := inertiaSubgroup N_T W_T) (1 : T)) ∈
      inertiaSubgroup N_T W_T := by
    rw [hI_top]; exact Subgroup.mem_top _
  have hchar : conjNormalClassFun N_T
      (cosetRep (inertiaSubgroup N_T W_T)
        (QuotientGroup.mk (s := inertiaSubgroup N_T W_T) (1 : T)))
      W_T.character = W_T.character :=
    (mem_inertiaSubgroup_iff_character_eq N_T W_T).mp hout
  rw [hchar]
  rfl

/-- Helper: for `g ∉ I_G(W)` and simple `U₁, U₂ : FDRep ℂ I_G(W)` both lying over `W_T`,
`Res_{T ∩ g T g⁻¹} U₂` and `Res_{T ∩ g T g⁻¹} (ᵍU₁)` have no nonzero intertwining maps. -/
private theorem subsingleton_hom_mackey_of_not_mem_inertia [Fintype G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W]
    (U₁ U₂ : FDRep ℂ (inertiaSubgroup N W)) [Simple U₁] [Simple U₂]
    (hU₁ : LiesOver (N.subgroupOf (inertiaSubgroup N W))
      (transportToSubgroupOf (le_inertiaSubgroup N W) W) U₁)
    (hU₂ : LiesOver (N.subgroupOf (inertiaSubgroup N W))
      (transportToSubgroupOf (le_inertiaSubgroup N W) W) U₂)
    {g : G} (hg : g ∉ inertiaSubgroup N W) :
    Subsingleton
      (resFDRep (mackeySubgroup (inertiaSubgroup N W) (inertiaSubgroup N W) g) U₂ ⟶
        mackeyConjFDRep (inertiaSubgroup N W) (inertiaSubgroup N W) g U₁) := by
  let T := inertiaSubgroup N W
  let N_T := N.subgroupOf T
  let W_T := transportToSubgroupOf (le_inertiaSubgroup N W) W
  have : Fintype N := Fintype.ofFinite N
  let ι : N →* mackeySubgroup T T g :=
    { toFun := fun n =>
        ⟨⟨n.1, le_inertiaSubgroup N W n.2⟩, mem_mackeySubgroup.mpr (le_inertiaSubgroup N W (by
          simpa [mul_assoc] using Subgroup.Normal.conj_mem' ‹N.Normal› n.1 n.2 g))⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let A : FDRep ℂ N := pullbackFDRep ι (resFDRep (mackeySubgroup T T g) U₂)
  let B : FDRep ℂ N := pullbackFDRep ι (mackeyConjFDRep T T g U₁)
  have hAchar : A.character = (Module.finrank ℂ (W_T ⟶ resFDRep N_T U₂) : ℂ) • W.character := by
    have hres := clifford_inertia_res_character N W U₂ hU₂
    ext n
    exact congrFun hres ⟨⟨n.1, le_inertiaSubgroup N W n.2⟩, n.2⟩
  have hBchar : B.character =
      (Module.finrank ℂ (W_T ⟶ resFDRep N_T U₁) : ℂ) • conjNormalClassFun N g W.character := by
    have hres := clifford_inertia_res_character N W U₁ hU₁
    ext n
    have hval := congrFun hres ⟨⟨((MulAut.conjNormal (H := N) g).symm n).1,
      le_inertiaSubgroup N W ((MulAut.conjNormal (H := N) g).symm n).2⟩,
      ((MulAut.conjNormal (H := N) g).symm n).2⟩
    have harg : (⟨g⁻¹ * n.1 * g, mem_mackeySubgroup.mp (ι n).2⟩ : T) =
        ⟨((MulAut.conjNormal (H := N) g).symm n).1,
          le_inertiaSubgroup N W ((MulAut.conjNormal (H := N) g).symm n).2⟩ :=
      Subtype.ext (MulAut.conjNormal_symm_apply g n).symm
    change U₁.character ⟨g⁻¹ * n.1 * g, _⟩ = _
    rw [harg]
    exact hval
  have hnotIso : ¬ Nonempty (conjNormalFDRep N g W ≅ W) := hg
  have hinner0 : charInner B.character A.character = 0 := by
    rw [hAchar, hBchar, charInner_smul_left, charInner_smul_right]
    have := simple_conjNormalFDRep N g W
    have horth : charInner (conjNormalClassFun N g W.character) W.character = 0 := by
      rw [← character_conjNormalFDRep, charInner_irr_orthonormal,
        ite_eq_right (fun h => absurd h hnotIso)]
    rw [horth, mul_zero, mul_zero]
  have hsubAB : Subsingleton (A ⟶ B) := by
    rw [← Module.finrank_zero_iff (R := ℂ)]
    have hC : (Module.finrank ℂ (A ⟶ B) : ℂ) = 0 := by
      rw [← charInner_character, hinner0]
    exact_mod_cast hC
  refine ⟨fun f₁ f₂ => ?_⟩
  let f₁' : A ⟶ B := homOfEquivariant f₁.hom.hom.hom fun n =>
    LinearMap.ext fun v => fdRepHom_comm_apply f₁ (ι n) v
  let f₂' : A ⟶ B := homOfEquivariant f₂.hom.hom.hom fun n =>
    LinearMap.ext fun v => fdRepHom_comm_apply f₂ (ι n) v
  have heq : f₁' = f₂' := Subsingleton.elim f₁' f₂'
  ext v
  change f₁'.hom.hom.hom v = f₂'.hom.hom.hom v
  exact congrArg (fun (φ : A ⟶ B) => φ.hom.hom.hom v) heq

/-- **Clifford Correspondence (Part 1: Simplicity)** (Isaacs Thm. 6.11):
if `U : FDRep ℂ I_G(W)` is simple and lies over `W_T`, then `Ind_{I_G(W)}^G U` is simple. -/
theorem clifford_correspondence_simple [Fintype G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W]
    (U : FDRep ℂ (inertiaSubgroup N W)) [Simple U]
    (hU : LiesOver (N.subgroupOf (inertiaSubgroup N W))
      (transportToSubgroupOf (le_inertiaSubgroup N W) W) U) :
    Simple (indFDRep (inertiaSubgroup N W) U) := by
  have : Fintype (inertiaSubgroup N W) := Fintype.ofFinite _
  rw [mackey_irreducibility_criterion_disjoint]
  exact ⟨inferInstance, fun g hg =>
    subsingleton_hom_mackey_of_not_mem_inertia N W U U hU hU hg⟩

/-- **Clifford Correspondence (Part 2: Multiplicity Preservation and Lying Over)**
(Isaacs Thm. 6.11):
inducing `U : FDRep ℂ I_G(W)` (simple, lying over `W_T`) to `G` preserves the multiplicity of `W`,
so `Ind_{I_G(W)}^G U` lies over `W` with the same `W`-multiplicity `e`. -/
theorem clifford_correspondence_multiplicity [Fintype G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W]
    (U : FDRep ℂ (inertiaSubgroup N W)) [Simple U]
    (hU : LiesOver (N.subgroupOf (inertiaSubgroup N W))
      (transportToSubgroupOf (le_inertiaSubgroup N W) W) U) :
    Module.finrank ℂ (W ⟶ resFDRep N (indFDRep (inertiaSubgroup N W) U)) =
      Module.finrank ℂ (transportToSubgroupOf (le_inertiaSubgroup N W) W ⟶
        resFDRep (N.subgroupOf (inertiaSubgroup N W)) U) := by
  classical
  let T := inertiaSubgroup N W
  let N_T := N.subgroupOf T
  let W_T := transportToSubgroupOf (le_inertiaSubgroup N W) W
  have : Fintype N := Fintype.ofFinite N
  have : Fintype T := Fintype.ofFinite T
  let Q := DoubleCoset.Quotient (N : Set G) (T : Set G)
  have : Finite Q := Finite.of_surjective (DoubleCoset.mk N T) Quotient.mk''_surjective
  have : Fintype Q := Fintype.ofFinite Q
  let q₁ : Q := DoubleCoset.mk N T (1 : G)
  have hq_iff : ∀ g : G, DoubleCoset.mk N T g = q₁ ↔ g ∈ T := by
    intro g
    rw [DoubleCoset.eq]
    constructor
    · rintro ⟨n, hn, t, ht, hEq⟩
      have : g = n⁻¹ * t⁻¹ := by
        calc g = n⁻¹ * (n * g * t) * t⁻¹ := by group
          _ = n⁻¹ * 1 * t⁻¹ := by rw [← hEq]
          _ = n⁻¹ * t⁻¹ := by group
      rw [this]
      exact T.mul_mem (T.inv_mem (le_inertiaSubgroup N W hn)) (T.inv_mem ht)
    · intro hg
      exact ⟨1, N.one_mem, g⁻¹, T.inv_mem hg, by group⟩
  have hresU := clifford_inertia_res_character N W U hU
  let e : ℕ := Module.finrank ℂ (W_T ⟶ resFDRep N_T U)
  have hterm : ∀ s : G,
      indClassFun (mackeySubgroup N T s) (mackeyConjClassFun N T s U.character) =
        (e : ℂ) • conjNormalClassFun N s W.character := by
    intro s
    have htop : mackeySubgroup N T s = ⊤ := by
      ext n
      simp only [Subgroup.mem_top, iff_true, mem_mackeySubgroup]
      exact le_inertiaSubgroup N W (by
        simpa [mul_assoc] using Subgroup.Normal.conj_mem' ‹N.Normal› n.1 n.2 s)
    ext n
    unfold indClassFun
    have hcard : Nat.card (mackeySubgroup N T s) = Nat.card N := by
      rw [htop]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [hcard]
    have hsum : ∀ x : N,
        (if h : x⁻¹ * n * x ∈ mackeySubgroup N T s then
          mackeyConjClassFun N T s U.character ⟨x⁻¹ * n * x, h⟩ else 0) =
          (e : ℂ) * conjNormalClassFun N s W.character n := by
      intro x
      have hxmem : x⁻¹ * n * x ∈ mackeySubgroup N T s := htop ▸ Subgroup.mem_top _
      rw [dite_eq_left hxmem]
      change U.character ⟨s⁻¹ * (x⁻¹ * n * x).1 * s, _⟩ =
        (e : ℂ) * W.character ((MulAut.conjNormal (H := N) s).symm n)
      have hconjN : s⁻¹ * (x⁻¹ * n * x).1 * s ∈ N := by
        simpa [mul_assoc] using Subgroup.Normal.conj_mem' ‹N.Normal› _ (x⁻¹ * n * x).2 s
      have hval := congrFun hresU
        ⟨⟨s⁻¹ * (x⁻¹ * n * x).1 * s, mem_mackeySubgroup.mp hxmem⟩,
          Subgroup.mem_subgroupOf.mpr hconjN⟩
      change U.character ⟨s⁻¹ * (x⁻¹ * n * x).1 * s, _⟩ =
        (e : ℂ) * W.character ⟨s⁻¹ * (x⁻¹ * n * x).1 * s, hconjN⟩ at hval
      rw [hval]
      congr 1
      have hconj_eq : (⟨s⁻¹ * (x⁻¹ * n * x).1 * s, hconjN⟩ : N) =
          ((MulAut.conjNormal (H := N) s).symm x)⁻¹ *
            ((MulAut.conjNormal (H := N) s).symm n) *
            ((MulAut.conjNormal (H := N) s).symm x)⁻¹⁻¹ :=
        Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_symm_apply]; group)
      rw [hconj_eq]
      exact W.char_conj ((MulAut.conjNormal (H := N) s).symm n)
        ((MulAut.conjNormal (H := N) s).symm x)⁻¹
    simp_rw [hsum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ← mul_assoc, inv_mul_cancel₀ (a := (Nat.card N : ℂ))
        (Nat.cast_ne_zero.mpr (Nat.card_pos (α := N)).ne'), one_mul]
    rfl
  have hC : (Module.finrank ℂ (W ⟶ resFDRep N (indFDRep T U)) : ℂ) = (e : ℂ) := by
    rw [← charInner_character, character_resFDRep, character_indFDRep]
    have hmackey : resClassFun N (indClassFun T U.character) =
        fun n => ∑ q : Q, (e : ℂ) * conjNormalClassFun N (doubleCosetRep N T q) W.character n := by
      ext n
      rw [mackey_restriction_classFun N T (fun g h => U.char_conj g h) n]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hterm]
      rfl
    rw [hmackey, charInner_sum_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₁)]
    have hq₁_mem : doubleCosetRep N T q₁ ∈ T := (hq_iff _).mp (mk_doubleCosetRep N T q₁)
    have hq₁_val : charInner (fun n => (e : ℂ) * conjNormalClassFun N (doubleCosetRep N T q₁) W.character n)
        W.character = (e : ℂ) := by
      change charInner ((e : ℂ) • conjNormalClassFun N (doubleCosetRep N T q₁) W.character)
        W.character = (e : ℂ)
      rw [charInner_smul_left,
        (mem_inertiaSubgroup_iff_character_eq N W).mp hq₁_mem, charInner_self_of_simple W, mul_one]
    have hrest : ∑ q ∈ Finset.univ.erase q₁,
        charInner (fun n => (e : ℂ) * conjNormalClassFun N (doubleCosetRep N T q) W.character n)
          W.character = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq_ne : q ≠ q₁ := (Finset.mem_erase.mp hq).1
      have hnotT : doubleCosetRep N T q ∉ T := fun h =>
        hq_ne (by rw [← mk_doubleCosetRep N T q, (hq_iff _).mpr h])
      have hnotIso : ¬ Nonempty (conjNormalFDRep N (doubleCosetRep N T q) W ≅ W) := hnotT
      change charInner ((e : ℂ) • conjNormalClassFun N (doubleCosetRep N T q) W.character)
        W.character = 0
      rw [charInner_smul_left, ← character_conjNormalFDRep]
      have := simple_conjNormalFDRep N (doubleCosetRep N T q) W
      rw [charInner_irr_orthonormal, ite_eq_right (fun h => absurd h hnotIso), mul_zero]
    rw [hq₁_val, hrest, add_zero]
  exact_mod_cast hC

theorem clifford_correspondence_liesOver [Fintype G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W]
    (U : FDRep ℂ (inertiaSubgroup N W)) [Simple U]
    (hU : LiesOver (N.subgroupOf (inertiaSubgroup N W))
      (transportToSubgroupOf (le_inertiaSubgroup N W) W) U) :
    LiesOver N W (indFDRep (inertiaSubgroup N W) U) := by
  unfold LiesOver
  rw [clifford_correspondence_multiplicity N W U hU]
  exact hU

/-- **Clifford Correspondence (Part 3: Injectivity)** (Isaacs Thm. 6.11):
if simple `U₁, U₂ : FDRep ℂ I_G(W)` both lie over `W_T` and `Ind_{I_G(W)}^G U₁ ≅ Ind_{I_G(W)}^G U₂`,
then `U₁ ≅ U₂`. -/
theorem clifford_correspondence_injective [Fintype G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W]
    (U₁ U₂ : FDRep ℂ (inertiaSubgroup N W)) [Simple U₁] [Simple U₂]
    (hU₁ : LiesOver (N.subgroupOf (inertiaSubgroup N W))
      (transportToSubgroupOf (le_inertiaSubgroup N W) W) U₁)
    (hU₂ : LiesOver (N.subgroupOf (inertiaSubgroup N W))
      (transportToSubgroupOf (le_inertiaSubgroup N W) W) U₂)
    (hiso : Nonempty (indFDRep (inertiaSubgroup N W) U₁ ≅ indFDRep (inertiaSubgroup N W) U₂)) :
    Nonempty (U₁ ≅ U₂) := by
  classical
  let T := inertiaSubgroup N W
  have : Fintype T := Fintype.ofFinite T
  let Q := DoubleCoset.Quotient (T : Set G) (T : Set G)
  have : Finite Q := Finite.of_surjective (DoubleCoset.mk T T) Quotient.mk''_surjective
  have : Fintype Q := Fintype.ofFinite Q
  let q₁ : Q := DoubleCoset.mk T T (1 : G)
  have hq_iff : ∀ g : G, DoubleCoset.mk T T g = q₁ ↔ g ∈ T := by
    intro g
    rw [DoubleCoset.eq]
    constructor
    · rintro ⟨t₁, ht₁, t₂, ht₂, hEq⟩
      have : g = t₁⁻¹ * t₂⁻¹ := by
        calc g = t₁⁻¹ * (t₁ * g * t₂) * t₂⁻¹ := by group
          _ = t₁⁻¹ * 1 * t₂⁻¹ := by rw [← hEq]
          _ = t₁⁻¹ * t₂⁻¹ := by group
      rw [this]
      exact T.mul_mem (T.inv_mem ht₁) (T.inv_mem ht₂)
    · intro hg
      exact ⟨g⁻¹, T.inv_mem hg, 1, T.one_mem, by group⟩
  have hq₁_term :
      Module.finrank ℂ
        (resFDRep (mackeySubgroup T T (doubleCosetRep T T q₁)) U₂ ⟶
          mackeyConjFDRep T T (doubleCosetRep T T q₁) U₁) =
      Module.finrank ℂ (U₂ ⟶ U₁) := by
    let _ : Fintype (mackeySubgroup T T (doubleCosetRep T T q₁)) := Fintype.ofFinite _
    let _ : Fintype (mackeySubgroup T T (1 : G)) := Fintype.ofFinite _
    have hC : (Module.finrank ℂ
        (resFDRep (mackeySubgroup T T (doubleCosetRep T T q₁)) U₂ ⟶
          mackeyConjFDRep T T (doubleCosetRep T T q₁) U₁) : ℂ) =
        (Module.finrank ℂ (U₂ ⟶ U₁) : ℂ) := by
      rw [← charInner_character, ← charInner_character,
        character_mackeyConjFDRep, character_resFDRep,
        mackey_intertwining_term_congr T T (mk_doubleCosetRep T T q₁)
          (fun g h => U₁.char_conj g h) (fun g h => U₂.char_conj g h)]
      let e : mackeySubgroup T T (1 : G) ≃ T :=
        { toFun := fun x => x.1
          invFun := fun t => ⟨t, by simp [mem_mackeySubgroup]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      unfold charInner
      rw [Nat.card_congr e]
      congr 1
      refine Fintype.sum_equiv e _ _ fun x => ?_
      have hx : mackeyConjHom T T (1 : G) x = x.1 := Subtype.ext (by
        change (1 : G)⁻¹ * x.1.1 * 1 = x.1.1; group)
      simp only [mackeyConjClassFun, resClassFun, hx, e, Equiv.coe_fn_mk]
    exact_mod_cast hC
  have hInd_fin : Module.finrank ℂ (indFDRep T U₂ ⟶ indFDRep T U₁) = 1 := by
    have := clifford_correspondence_simple N W U₁ hU₁
    have := clifford_correspondence_simple N W U₂ hU₂
    have hC : (Module.finrank ℂ (indFDRep T U₂ ⟶ indFDRep T U₁) : ℂ) = 1 := by
      rw [← charInner_character, charInner_irr_orthonormal]; simp
    exact_mod_cast hC
  have hrest0 : ∑ q ∈ Finset.univ.erase q₁,
      Module.finrank ℂ
        (resFDRep (mackeySubgroup T T (doubleCosetRep T T q)) U₂ ⟶
          mackeyConjFDRep T T (doubleCosetRep T T q) U₁) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_ne : q ≠ q₁ := (Finset.mem_erase.mp hq).1
    have hout_not : doubleCosetRep T T q ∉ T := fun h =>
      hq_ne (by rw [← mk_doubleCosetRep T T q, (hq_iff _).mpr h])
    have := subsingleton_hom_mackey_of_not_mem_inertia N W U₁ U₂ hU₁ hU₂ hout_not
    exact Module.finrank_zero_of_subsingleton
  have hU_fin : Module.finrank ℂ (U₂ ⟶ U₁) = 1 := by
    have hsum := mackey_intertwining_finrank T T U₁ U₂
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₁), hq₁_term, hrest0, add_zero] at hsum
    omega
  have hchar_ne : charInner U₁.character U₂.character ≠ 0 := by
    rw [charInner_character, hU_fin]
    simp
  rw [charInner_irr_orthonormal] at hchar_ne
  by_contra hnot
  simp [hnot] at hchar_ne

/-- **Clifford Correspondence (Part 4: Surjectivity)** (Isaacs Thm. 6.11):
every simple `V : FDRep ℂ G` lying over `W` is isomorphic to `Ind_{I_G(W)}^G U` for a simple
`U : FDRep ℂ I_G(W)` lying over `W_T`. -/
theorem clifford_correspondence_surjective [Fintype G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W] (V : FDRep ℂ G) [Simple V] (hLies : LiesOver N W V) :
    ∃ U : FDRep ℂ (inertiaSubgroup N W),
      Simple U ∧
      LiesOver (N.subgroupOf (inertiaSubgroup N W))
        (transportToSubgroupOf (le_inertiaSubgroup N W) W) U ∧
      Nonempty (indFDRep (inertiaSubgroup N W) U ≅ V) := by
  let T := inertiaSubgroup N W
  let N_T := N.subgroupOf T
  let W_T := transportToSubgroupOf (le_inertiaSubgroup N W) W
  let U := isotypicFDRep N W V
  have hUsimp : Simple U := clifford_isotypic_simple N W V hLies
  obtain ⟨e⟩ := clifford_isotypic_iso_indFDRep N W V hLies
  have hULies : LiesOver N_T W_T U := by
    rw [liesOver_iff_exists_nonzero_hom]
    obtain ⟨f, hf⟩ := (liesOver_iff_exists_nonzero_hom N W V).mp hLies
    let f' : W_T ⟶ resFDRep N_T U :=
      homOfEquivariant
        { toFun := fun w => ⟨f.hom.hom.hom w,
            le_iSup (fun φ : W ⟶ resFDRep N V => LinearMap.range φ.hom.hom.hom) f ⟨w, rfl⟩⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        (fun n => LinearMap.ext fun w =>
          Subtype.ext (fdRepHom_comm_apply f (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup N W) n) w))
    refine ⟨f', fun h0 => hf ?_⟩
    ext w
    exact congrArg Subtype.val
      (congrArg (fun (ψ : W_T ⟶ resFDRep N_T U) => ψ.hom.hom.hom w) h0)
  exact ⟨U, hUsimp, hULies, ⟨e.symm⟩⟩

/-- Setoid of isomorphism on simple finite-dimensional complex representations of `G`. -/
def simpleRepSetoid (G : Type*) [Group G] : Setoid {V : FDRep ℂ G // Simple V} where
  r V W := Nonempty (V.1 ≅ W.1)
  iseqv :=
    { refl := fun V => ⟨Iso.refl V.1⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁ ≪≫ e₂⟩ }

/-- Isomorphism classes of simple finite-dimensional complex representations of `G`. -/
abbrev SimpleRepClass (G : Type*) [Group G] := Quotient (simpleRepSetoid G)

/-- Predicate that a simple isomorphism class lies over `W : FDRep ℂ N`. -/
def SimpleRepClass.LiesOver {G : Type*} [Group G] (N : Subgroup G) (W : FDRep ℂ N) :
    SimpleRepClass G → Prop :=
  Quotient.lift (fun V => MackeyClifford.LiesOver N W V.1) fun _ _ ⟨e⟩ =>
    propext ⟨liesOver_of_iso_right e, liesOver_of_iso_right e.symm⟩

/-- **Clifford Correspondence Bijection** (Isaacs Thm. 6.11):
`Ind_{I_G(W)}^G` induces a bijection between isomorphism classes of simple `I_G(W)`-representations
lying over `W_T` and isomorphism classes of simple `G`-representations lying over `W`. -/
def cliffordCorrespondenceEquiv [Fintype G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W] :
    {c : SimpleRepClass (inertiaSubgroup N W) //
      SimpleRepClass.LiesOver (N.subgroupOf (inertiaSubgroup N W))
        (transportToSubgroupOf (le_inertiaSubgroup N W) W) c} ≃
    {c : SimpleRepClass G // SimpleRepClass.LiesOver N W c} := by
  classical
  let T := inertiaSubgroup N W
  let N_T := N.subgroupOf T
  let W_T := transportToSubgroupOf (le_inertiaSubgroup N W) W
  let rawInd : {U : FDRep ℂ T // Simple U} → SimpleRepClass G := fun U =>
    if hU : LiesOver N_T W_T U.1 then
      haveI := U.2
      Quotient.mk (simpleRepSetoid G) ⟨indFDRep T U.1, clifford_correspondence_simple N W U.1 hU⟩
    else
      Quotient.mk (simpleRepSetoid G) ⟨trivialRep G, inferInstance⟩
  let indClass : SimpleRepClass T → SimpleRepClass G :=
    Quotient.lift rawInd fun U₁ U₂ ⟨e⟩ => by
      have hiff : LiesOver N_T W_T U₁.1 ↔ LiesOver N_T W_T U₂.1 :=
        ⟨liesOver_of_iso_right e, liesOver_of_iso_right e.symm⟩
      dsimp only [rawInd]
      by_cases h1 : LiesOver N_T W_T U₁.1
      · have h2 : LiesOver N_T W_T U₂.1 := hiff.mp h1
        rw [dite_eq_left h1, dite_eq_left h2]
        exact Quotient.sound (s := simpleRepSetoid G) ⟨indFDRepIso T e⟩
      · have h2 : ¬ LiesOver N_T W_T U₂.1 := fun h => h1 (hiff.mpr h)
        rw [dite_eq_right h1, dite_eq_right h2]
  let toFun : {c : SimpleRepClass T // SimpleRepClass.LiesOver N_T W_T c} →
      {c : SimpleRepClass G // SimpleRepClass.LiesOver N W c} :=
    fun ⟨c, hc⟩ =>
      ⟨indClass c, by
        induction c using Quotient.inductionOn with | h U =>
        have hU : LiesOver N_T W_T U.1 := hc
        have := U.2
        change SimpleRepClass.LiesOver N W (rawInd U)
        dsimp only [rawInd]
        rw [dite_eq_left hU]
        exact clifford_correspondence_liesOver N W U.1 hU⟩
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
    apply Subtype.ext
    induction c₁ using Quotient.inductionOn with | h U₁ =>
    induction c₂ using Quotient.inductionOn with | h U₂ =>
    have := U₁.2
    have := U₂.2
    have hU₁ : LiesOver N_T W_T U₁.1 := hc₁
    have hU₂ : LiesOver N_T W_T U₂.1 := hc₂
    have hval : rawInd U₁ = rawInd U₂ := congrArg Subtype.val hEq
    dsimp only [rawInd] at hval
    rw [dite_eq_left hU₁, dite_eq_left hU₂] at hval
    exact Quotient.sound (s := simpleRepSetoid T)
      (clifford_correspondence_injective N W U₁.1 U₂.1 hU₁ hU₂ (Quotient.exact hval))
  · rintro ⟨c, hc⟩
    induction c using Quotient.inductionOn with | h V =>
    have := V.2
    have hV : LiesOver N W V.1 := hc
    obtain ⟨U, hUsimp, hULies, ⟨e⟩⟩ := clifford_correspondence_surjective N W V.1 hV
    refine ⟨⟨Quotient.mk (simpleRepSetoid T) ⟨U, hUsimp⟩, hULies⟩, Subtype.ext ?_⟩
    change rawInd ⟨U, hUsimp⟩ = Quotient.mk (simpleRepSetoid G) V
    dsimp only [rawInd]
    rw [dite_eq_left hULies]
    exact Quotient.sound (s := simpleRepSetoid G) ⟨e⟩

@[simp]
theorem cliffordCorrespondenceEquiv_apply_mk [Fintype G] (N : Subgroup G) [N.Normal]
    (W : FDRep ℂ N) [Simple W]
    (U : FDRep ℂ (inertiaSubgroup N W)) [Simple U]
    (hU : LiesOver (N.subgroupOf (inertiaSubgroup N W))
      (transportToSubgroupOf (le_inertiaSubgroup N W) W) U) :
    (cliffordCorrespondenceEquiv N W
      ⟨Quotient.mk (simpleRepSetoid (inertiaSubgroup N W)) ⟨U, ‹Simple U›⟩, hU⟩).1 =
      Quotient.mk (simpleRepSetoid G)
        ⟨indFDRep (inertiaSubgroup N W) U, clifford_correspondence_simple N W U hU⟩ := by
  dsimp [cliffordCorrespondenceEquiv]
  exact dite_eq_left hU

end CliffordCorrespondence

end TruthMines.Core.RepresentationTheory.MackeyClifford
