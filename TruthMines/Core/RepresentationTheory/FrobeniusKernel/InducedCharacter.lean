/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.RepresentationTheory.Burnside.ClassFunctions
public import Mathlib.RepresentationTheory.Coinduced

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Character Inner Products, Induced Representations, and Frobenius Reciprocity

This module builds on Mathlib's `FDRep.character`, `FDRep.char_orthonormal`,
`FDRep.scalar_product_char_eq_finrank_equivariant`, and `Representation.coind`, together with the
complete complex character theory of `TruthMines.Core.RepresentationTheory.Burnside.ClassFunctions`,
to develop:

* `charInner`: the standard Hermitian inner product on complex functions of a finite group `G`,
  `⟪φ, ψ⟫_G = |G|⁻¹ ∑_{g : G} φ(g) * star (ψ(g))` (Serre §2.3; Isaacs §2.16).
* `resClassFun` and `indClassFun`: restriction and induction of class functions between `H ≤ G`
  and `G`, together with **Frobenius Reciprocity for class functions**
  (`frobenius_reciprocity_classFun`; Serre §7.2 Thm. 13; Isaacs Lemma 5.2).
* `resFDRep` and `indFDRep`: restriction and induction of finite-dimensional complex
  representations (`FDRep ℂ H` ↔ `FDRep ℂ G`) for arbitrary universe-polymorphic finite groups `G`,
  together with representation-level Frobenius reciprocity (`resIndHomEquiv`) and the
  **Induced Character Formula** (`character_indFDRep`; Serre §7.2 Thm. 12; Isaacs §5.1).
* `IsVirtualCharacter`: generalized (virtual) characters as differences of genuine characters,
  closure under linear operations and induction, and the **Irreducible Character Recognition
  Theorem** (`IsVirtualCharacter.exists_simple_character_eq`; Serre §2.5; Isaacs Ch. 2 & 7).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Module
open TruthMines.Core.RepresentationTheory.Burnside

namespace TruthMines.Core.RepresentationTheory.FrobeniusKernel

section CharInnerBasic

variable {G : Type*} [Fintype G]

/-- The Hermitian character inner product on complex-valued functions on a finite type `G`:
`charInner φ ψ = |G|⁻¹ * ∑ g : G, φ g * star (ψ g)` (Serre §2.3; Isaacs §2.16). -/
def charInner (φ ψ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, φ g * star (ψ g)

@[simp]
theorem charInner_zero_left (ψ : G → ℂ) : charInner (0 : G → ℂ) ψ = 0 := by
  simp [charInner]

@[simp]
theorem charInner_zero_right (φ : G → ℂ) : charInner φ (0 : G → ℂ) = 0 := by
  simp [charInner]

theorem charInner_add_left (φ₁ φ₂ ψ : G → ℂ) :
    charInner (φ₁ + φ₂) ψ = charInner φ₁ ψ + charInner φ₂ ψ := by
  simp only [charInner, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem charInner_add_right (φ ψ₁ ψ₂ : G → ℂ) :
    charInner φ (ψ₁ + ψ₂) = charInner φ ψ₁ + charInner φ ψ₂ := by
  simp only [charInner, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]

theorem charInner_neg_left (φ ψ : G → ℂ) : charInner (-φ) ψ = -charInner φ ψ := by
  simp [charInner]

theorem charInner_neg_right (φ ψ : G → ℂ) : charInner φ (-ψ) = -charInner φ ψ := by
  simp [charInner]

theorem charInner_sub_left (φ₁ φ₂ ψ : G → ℂ) :
    charInner (φ₁ - φ₂) ψ = charInner φ₁ ψ - charInner φ₂ ψ := by
  rw [sub_eq_add_neg, charInner_add_left, charInner_neg_left, ← sub_eq_add_neg]

theorem charInner_sub_right (φ ψ₁ ψ₂ : G → ℂ) :
    charInner φ (ψ₁ - ψ₂) = charInner φ ψ₁ - charInner φ ψ₂ := by
  rw [sub_eq_add_neg, charInner_add_right, charInner_neg_right, ← sub_eq_add_neg]

theorem charInner_smul_left (c : ℂ) (φ ψ : G → ℂ) :
    charInner (c • φ) ψ = c * charInner φ ψ := by
  simp only [charInner, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem charInner_smul_right (c : ℂ) (φ ψ : G → ℂ) :
    charInner φ (c • ψ) = star c * charInner φ ψ := by
  simp only [charInner, Pi.smul_apply, smul_eq_mul, star_mul']
  have h : ∑ g : G, φ g * (star c * star (ψ g)) = star c * ∑ g : G, φ g * star (ψ g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [h]
  ring

theorem charInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → G → ℂ) (ψ : G → ℂ) :
    charInner (fun g => ∑ i ∈ s, f i g) ψ = ∑ i ∈ s, charInner (f i) ψ := by
  simp only [charInner, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem charInner_sum_right {ι : Type*} (s : Finset ι) (φ : G → ℂ) (f : ι → G → ℂ) :
    charInner φ (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, charInner φ (f i) := by
  simp only [charInner, star_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem charInner_conj_symm (φ ψ : G → ℂ) : star (charInner φ ψ) = charInner ψ φ := by
  simp only [charInner, star_mul', star_inv₀, star_natCast, star_sum, star_star]
  congr 1
  refine Finset.sum_congr rfl fun g _ => mul_comm (star (φ g)) (ψ g)

end CharInnerBasic

section CharInnerGroup

variable {G : Type*} [Group G] [Fintype G]

/-- For characters of finite-dimensional complex representations, `charInner` agrees with the
dimension of the space of equivariant maps (Mathlib `FDRep.scalar_product_char_eq_finrank_equivariant`
combined with `Burnside.star_character_eq_character_inv`). -/
theorem charInner_character (V W : FDRep ℂ G) :
    charInner V.character W.character = (Module.finrank ℂ (W ⟶ V) : ℂ) := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  simp only [charInner, star_character_eq_character_inv]
  exact FDRep.scalar_product_char_eq_finrank_equivariant W V

open scoped Classical in
/-- Orthonormality of irreducible characters with respect to `charInner`. -/
theorem charInner_irr_orthonormal (V W : FDRep ℂ G) [Simple V] [Simple W] :
    charInner V.character W.character = if Nonempty (V ≅ W) then 1 else 0 := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  simp only [charInner, star_character_eq_character_inv]
  simpa using FDRep.char_orthonormal V W

theorem charInner_self_of_simple (V : FDRep ℂ G) [Simple V] :
    charInner V.character V.character = 1 := by
  rw [charInner_irr_orthonormal V V]
  simp [Nonempty.intro (Iso.refl V)]

/-- Fourier expansion of a class function in terms of `charInner` against a complete system of
irreducible characters. -/
theorem classFunction_expansion_charInner (S : CompleteIrrSystem G) (f : classFunctions G) (g : G) :
    f.1 g = ∑ i : Fin S.numIrr, charInner f.1 (S.rep i).character * (S.rep i).character g := by
  have h := S.classFunction_expansion f g
  simpa only [charInner, star_character_eq_character_inv] using h

/-- Parseval identity for complex class functions in terms of a complete irreducible system. -/
theorem charInner_eq_sum_irr (S : CompleteIrrSystem G) (f₁ f₂ : classFunctions G) :
    charInner f₁.1 f₂.1 =
      ∑ i : Fin S.numIrr,
        charInner f₁.1 (S.rep i).character * star (charInner f₂.1 (S.rep i).character) := by
  have hf₁ : f₁.1 = fun g =>
      ∑ i : Fin S.numIrr, charInner f₁.1 (S.rep i).character * (S.rep i).character g :=
    funext (classFunction_expansion_charInner S f₁)
  have hf₂ : f₂.1 = fun g =>
      ∑ j : Fin S.numIrr, charInner f₂.1 (S.rep j).character * (S.rep j).character g :=
    funext (classFunction_expansion_charInner S f₂)
  conv_lhs => rw [hf₁, hf₂]
  rw [charInner_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [charInner_sum_right]
  have hterm : ∀ j : Fin S.numIrr,
      charInner (fun g => charInner f₁.1 (S.rep i).character * (S.rep i).character g)
        (fun g => charInner f₂.1 (S.rep j).character * (S.rep j).character g) =
      if i = j then
        charInner f₁.1 (S.rep i).character * star (charInner f₂.1 (S.rep j).character)
      else 0 := by
    intro j
    change charInner (charInner f₁.1 (S.rep i).character • (S.rep i).character)
        (charInner f₂.1 (S.rep j).character • (S.rep j).character) = _
    rw [charInner_smul_left, charInner_smul_right, charInner_irr_orthonormal (S.rep i) (S.rep j)]
    by_cases hij : i = j
    · subst hij
      simp [Nonempty.intro (Iso.refl (S.rep i))]
    · have hnot : ¬ Nonempty (S.rep i ≅ S.rep j) := fun h => hij (S.pairwise_not_iso h)
      simp [hij, hnot]
  simp_rw [hterm]
  simp

/-- Two class functions with the same inner products against every irreducible character are equal. -/
theorem eq_of_forall_charInner_irr_eq (S : CompleteIrrSystem G) {f₁ f₂ : G → ℂ}
    (hf₁ : f₁ ∈ classFunctions G) (hf₂ : f₂ ∈ classFunctions G)
    (h : ∀ i : Fin S.numIrr, charInner f₁ (S.rep i).character = charInner f₂ (S.rep i).character) :
    f₁ = f₂ := by
  ext g
  have h1 : f₁ g = ∑ i : Fin S.numIrr, charInner f₁ (S.rep i).character * (S.rep i).character g :=
    classFunction_expansion_charInner S ⟨f₁, hf₁⟩ g
  have h2 : f₂ g = ∑ i : Fin S.numIrr, charInner f₂ (S.rep i).character * (S.rep i).character g :=
    classFunction_expansion_charInner S ⟨f₂, hf₂⟩ g
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i]

end CharInnerGroup

section ClassFunctionInduction

variable {G : Type*} [Group G]

/-- Restriction of a complex function on `G` to a subgroup `H ≤ G`. -/
def resClassFun (H : Subgroup G) (ψ : G → ℂ) : H → ℂ :=
  fun h => ψ h.1

theorem resClassFun_mem_classFunctions (H : Subgroup G) {ψ : G → ℂ} (hψ : ψ ∈ classFunctions G) :
    resClassFun H ψ ∈ classFunctions H := by
  intro g h
  exact hψ g.1 h.1

/-- Induction of a complex function `φ : H → ℂ` from a subgroup `H ≤ G` to `G`:
`(indClassFun H φ)(g) = |H|⁻¹ ∑_{x : G, x⁻¹ g x ∈ H} φ(x⁻¹ g x)`
(Serre §7.2; Isaacs Def. 5.1). -/
def indClassFun [Fintype G] (H : Subgroup G) (φ : H → ℂ) (g : G) : ℂ :=
  open scoped Classical in
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, h⟩ else 0

variable [Fintype G]

/-- The induced function `indClassFun H φ` is always a class function on `G`. -/
theorem indClassFun_mem_classFunctions (H : Subgroup G) (φ : H → ℂ) :
    indClassFun H φ ∈ classFunctions G := by
  classical
  intro g y
  simp only [indClassFun]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun x => ?_
  have heq : x⁻¹ * (y * g * y⁻¹) * x = (y⁻¹ * x)⁻¹ * g * (y⁻¹ * x) := by group
  change (if h : x⁻¹ * (y * g * y⁻¹) * x ∈ H then φ ⟨x⁻¹ * (y * g * y⁻¹) * x, h⟩ else 0) =
    if h : (y⁻¹ * x)⁻¹ * g * (y⁻¹ * x) ∈ H then φ ⟨(y⁻¹ * x)⁻¹ * g * (y⁻¹ * x), h⟩ else 0
  by_cases h₁ : x⁻¹ * (y * g * y⁻¹) * x ∈ H
  · have h₂ : (y⁻¹ * x)⁻¹ * g * (y⁻¹ * x) ∈ H := heq ▸ h₁
    rw [dite_eq_left h₁, dite_eq_left h₂]
    congr 1
    exact Subtype.ext heq
  · have h₂ : (y⁻¹ * x)⁻¹ * g * (y⁻¹ * x) ∉ H := fun h => h₁ (heq.symm ▸ h)
    rw [dite_eq_right h₁, dite_eq_right h₂]

@[simp]
theorem indClassFun_zero (H : Subgroup G) : indClassFun H (0 : H → ℂ) = 0 := by
  classical
  ext g
  simp [indClassFun]

theorem indClassFun_add (H : Subgroup G) (φ₁ φ₂ : H → ℂ) :
    indClassFun H (φ₁ + φ₂) = indClassFun H φ₁ + indClassFun H φ₂ := by
  classical
  ext g
  simp only [indClassFun, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem indClassFun_neg (H : Subgroup G) (φ : H → ℂ) :
    indClassFun H (-φ) = -indClassFun H φ := by
  classical
  ext g
  simp only [indClassFun, Pi.neg_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem indClassFun_sub (H : Subgroup G) (φ₁ φ₂ : H → ℂ) :
    indClassFun H (φ₁ - φ₂) = indClassFun H φ₁ - indClassFun H φ₂ := by
  rw [sub_eq_add_neg, indClassFun_add, indClassFun_neg, ← sub_eq_add_neg]

theorem indClassFun_smul (H : Subgroup G) (c : ℂ) (φ : H → ℂ) :
    indClassFun H (c • φ) = c • indClassFun H φ := by
  classical
  ext g
  simp only [indClassFun, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ x : G, if h : x⁻¹ * g * x ∈ H then c * φ ⟨x⁻¹ * g * x, h⟩ else 0) =
      c * ∑ x : G, if h : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, h⟩ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hsum]
  ring

/-- Value of an induced class function at the identity: `(indClassFun H φ) 1 = [G : H] * φ 1`. -/
theorem indClassFun_one (H : Subgroup G) (φ : H → ℂ) :
    indClassFun H φ 1 = (H.index : ℂ) * φ 1 := by
  classical
  have hH_ne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne'
  have hlag : (H.index : ℂ) * (Nat.card H : ℂ) = (Nat.card G : ℂ) := by
    exact_mod_cast Subgroup.index_mul_card H
  have hterm : ∀ x : G,
      (if h : x⁻¹ * 1 * x ∈ H then φ ⟨x⁻¹ * 1 * x, h⟩ else 0) = φ 1 := by
    intro x
    have hx1 : x⁻¹ * 1 * x = 1 := by group
    have hxH : x⁻¹ * 1 * x ∈ H := hx1.symm ▸ H.one_mem
    rw [dite_eq_left hxH]
    congr 1
    exact Subtype.ext hx1
  simp only [indClassFun]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← hlag]
  have hinv : (Nat.card H : ℂ)⁻¹ * ((H.index : ℂ) * (Nat.card H : ℂ)) = (H.index : ℂ) := by
    rw [mul_comm (H.index : ℂ), ← mul_assoc, inv_mul_cancel₀ hH_ne, one_mul]
  rw [← mul_assoc, hinv]

/-- **Frobenius Reciprocity for Class Functions** (Serre §7.2, Thm. 13; Isaacs, Lemma 5.2):
for any subgroup `H ≤ G`, function `φ : H → ℂ`, and class function `ψ` on `G`,
`⟪indClassFun H φ, ψ⟫_G = ⟪φ, resClassFun H ψ⟫_H`. -/
theorem frobenius_reciprocity_classFun (H : Subgroup G) [Fintype H]
    (φ : H → ℂ) {ψ : G → ℂ} (hψ : ψ ∈ classFunctions G) :
    charInner (indClassFun H φ) ψ = charInner φ (resClassFun H ψ) := by
  classical
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'
  have hinner : ∀ x : G,
      ∑ g : G, (if h : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, h⟩ else 0) * star (ψ g) =
        ∑ h : H, φ h * star (ψ h.1) := by
    intro x
    let F : G → ℂ := fun y => if h : y ∈ H then φ ⟨y, h⟩ * star (ψ y) else 0
    have hconj : ∑ g : G, (if h : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, h⟩ else 0) * star (ψ g) =
        ∑ y : G, F y := by
      refine Fintype.sum_equiv (MulAut.conj x⁻¹).toEquiv _ _ fun g => ?_
      have hψeq : ψ (x⁻¹ * g * x) = ψ g := by
        simpa using hψ g x⁻¹
      simp only [F, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, inv_inv, hψeq]
      split_ifs <;> simp
    rw [hconj]
    have hmap : ∑ y : G, F y =
        ∑ y ∈ Finset.univ.map (Function.Embedding.subtype (fun y : G => y ∈ H)), F y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      have hyH : y ∉ H := fun h => hy (Finset.mem_map.mpr ⟨⟨y, h⟩, Finset.mem_univ _, rfl⟩)
      exact dite_eq_right hyH
    rw [hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun h _ => ?_
    exact dite_eq_left h.2
  unfold charInner indClassFun
  have hexpand : ∑ g : G,
      ((Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, h⟩ else 0) *
        star (ψ g) =
      (Nat.card H : ℂ)⁻¹ * ∑ x : G,
        ∑ g : G, (if h : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, h⟩ else 0) * star (ψ g) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hexpand]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have hcancel : (Nat.card G : ℂ)⁻¹ * ((Nat.card H : ℂ)⁻¹ * ((Nat.card G : ℂ) *
      ∑ h : H, φ h * star (ψ h.1))) =
      (Nat.card H : ℂ)⁻¹ * ∑ h : H, φ h * star (resClassFun H ψ h) := by
    calc (Nat.card G : ℂ)⁻¹ * ((Nat.card H : ℂ)⁻¹ * ((Nat.card G : ℂ) *
            ∑ h : H, φ h * star (ψ h.1)))
        = ((Nat.card G : ℂ)⁻¹ * (Nat.card G : ℂ)) *
            ((Nat.card H : ℂ)⁻¹ * ∑ h : H, φ h * star (ψ h.1)) := by ring
      _ = 1 * ((Nat.card H : ℂ)⁻¹ * ∑ h : H, φ h * star (ψ h.1)) := by
          rw [inv_mul_cancel₀ hG_ne]
      _ = (Nat.card H : ℂ)⁻¹ * ∑ h : H, φ h * star (resClassFun H ψ h) := by
          rw [one_mul]; rfl
  exact hcancel

end ClassFunctionInduction

section RepresentationInduction

variable {G : Type*} [Group G]

/-- Restriction of a finite-dimensional complex representation of `G` to a subgroup `H ≤ G`. -/
def resFDRep (H : Subgroup G) (V : FDRep ℂ G) : FDRep ℂ H :=
  FDRep.of (V.ρ.comp H.subtype)

@[simp]
theorem character_resFDRep (H : Subgroup G) (V : FDRep ℂ G) :
    (resFDRep H V).character = resClassFun H V.character :=
  rfl

/-- Linear equivalence identifying `Representation.coindV H.subtype W.ρ` with a concrete
`Type 0` vector space `Fin d → ℂ`, enabling universe-polymorphic `indFDRep`. -/
def coindEquivFin [Finite G] (H : Subgroup G) (W : FDRep ℂ H) :
    Representation.coindV H.subtype W.ρ ≃ₗ[ℂ]
      (Fin (Module.finrank ℂ (Representation.coindV H.subtype W.ρ)) → ℂ) := by
  haveI : Fintype G := Fintype.ofFinite G
  exact (Module.finBasis ℂ (Representation.coindV H.subtype W.ρ)).equivFun

/-- The **induced finite-dimensional complex representation** `Ind_H^G(W) : FDRep ℂ G` of a
representation `W : FDRep ℂ H` of a subgroup `H ≤ G` of a finite group `G`, constructed via
Mathlib's `Representation.coind` (isomorphic to `Representation.ind` for finite-index subgroups). -/
def indFDRep [Finite G] (H : Subgroup G) (W : FDRep ℂ H) : FDRep ℂ G :=
  let e := coindEquivFin H W
  FDRep.of
    { toFun := fun g =>
        e.toLinearMap.comp ((Representation.coind H.subtype W.ρ g).comp e.symm.toLinearMap)
      map_one' := LinearMap.ext fun v => by
        simp [LinearMap.comp_apply, map_one]
      map_mul' := fun g₁ g₂ => LinearMap.ext fun v => by
        simp [LinearMap.comp_apply, map_mul] }

/-- **Frobenius Reciprocity for Finite-Dimensional Representations** (Serre §7.2; Isaacs Ch. 5):
`Hom_G(V, Ind_H^G(W)) ≃ₗ[ℂ] Hom_H(Res_H^G(V), W)`. -/
def resIndHomEquiv [Finite G] (H : Subgroup G) (V : FDRep ℂ G) (W : FDRep ℂ H) :
    (V ⟶ indFDRep H W) ≃ₗ[ℂ] (resFDRep H V ⟶ W) := by
  let eInd : Representation.coindV H.subtype W.ρ ≃ₗ[ℂ] indFDRep H W := coindEquivFin H W
  let eRes : resFDRep H V ≃ₗ[ℂ] V := LinearEquiv.refl ℂ V
  have hto_comm : ∀ (f : V ⟶ indFDRep H W) (g : G) (v : V),
      eInd.symm (f.hom.hom.hom (V.ρ g v)) =
        Representation.coind H.subtype W.ρ g (eInd.symm (f.hom.hom.hom v)) := by
    intro f g v
    have hcomm := congrArg (fun (ψ : V.V ⟶ (indFDRep H W).V) => ψ.hom.hom v) (f.comm g)
    have hcomm' : f.hom.hom.hom (V.ρ g v) = (indFDRep H W).ρ g (f.hom.hom.hom v) := by
      simpa [FDRep.hom_hom_action_ρ] using hcomm
    rw [hcomm']
    have hρ : (indFDRep H W).ρ g (f.hom.hom.hom v) =
        eInd (Representation.coind H.subtype W.ρ g (eInd.symm (f.hom.hom.hom v))) := rfl
    rw [hρ, eInd.symm_apply_apply]
  have hfrom_comm : ∀ (φ : resFDRep H V ⟶ W) (h : H) (v : V),
      φ.hom.hom.hom (eRes.symm (V.ρ h.1 v)) = W.ρ h (φ.hom.hom.hom (eRes.symm v)) := by
    intro φ h v
    have hcomm := congrArg (fun (ψ : (resFDRep H V).V ⟶ W.V) => ψ.hom.hom (eRes.symm v)) (φ.comm h)
    have hcomm' : φ.hom.hom.hom ((resFDRep H V).ρ h (eRes.symm v)) =
        W.ρ h (φ.hom.hom.hom (eRes.symm v)) := by
      simpa [FDRep.hom_hom_action_ρ] using hcomm
    exact hcomm'
  refine
    { toFun := fun f =>
        homOfEquivariant
          { toFun := fun v => (eInd.symm (f.hom.hom.hom (eRes v))).1 1
            map_add' := fun v₁ v₂ => by simp
            map_smul' := fun c v => by simp }
          (fun h => LinearMap.ext fun v => by
            change (eInd.symm (f.hom.hom.hom (V.ρ h.1 (eRes v)))).1 1 =
              W.ρ h ((eInd.symm (f.hom.hom.hom (eRes v))).1 1)
            rw [hto_comm f h.1 (eRes v)]
            have hmem := (Representation.mem_coindV H.subtype W.ρ _).mp
              (eInd.symm (f.hom.hom.hom (eRes v))).2
            change (eInd.symm (f.hom.hom.hom (eRes v))).1 (1 * h.1) = _
            simpa using hmem h 1)
      map_add' := fun f₁ f₂ => by
        ext v
        change (eInd.symm ((f₁ + f₂).hom.hom.hom (eRes v))).1 1 =
          (eInd.symm (f₁.hom.hom.hom (eRes v))).1 1 + (eInd.symm (f₂.hom.hom.hom (eRes v))).1 1
        have hadd : (f₁ + f₂).hom.hom.hom (eRes v) =
            f₁.hom.hom.hom (eRes v) + f₂.hom.hom.hom (eRes v) := rfl
        rw [hadd]
        simp
      map_smul' := fun c f => by
        ext v
        change (eInd.symm ((c • f).hom.hom.hom (eRes v))).1 1 =
          c • (eInd.symm (f.hom.hom.hom (eRes v))).1 1
        have hsmul : (c • f).hom.hom.hom (eRes v) = c • f.hom.hom.hom (eRes v) := rfl
        rw [hsmul]
        simp
      invFun := fun φ =>
        homOfEquivariant
          { toFun := fun v =>
              eInd ⟨fun g => φ.hom.hom.hom (eRes.symm (V.ρ g v)),
                (Representation.mem_coindV H.subtype W.ρ _).mpr
                  (fun h g => by simpa [map_mul] using hfrom_comm φ h (V.ρ g v))⟩
            map_add' := fun v₁ v₂ => by
              rw [← map_add]
              congr 1
              ext g
              simp
            map_smul' := fun c v => by
              change eInd ⟨fun g => φ.hom.hom.hom (eRes.symm (V.ρ g (c • v))), _⟩ =
                c • eInd ⟨fun g => φ.hom.hom.hom (eRes.symm (V.ρ g v)), _⟩
              rw [← map_smul]
              congr 1
              ext g
              simp }
          (fun x => LinearMap.ext fun v => by
            change eInd ⟨fun g => φ.hom.hom.hom (eRes.symm (V.ρ g (V.ρ x v))), _⟩ =
              eInd (Representation.coind H.subtype W.ρ x
                (eInd.symm (eInd ⟨fun g => φ.hom.hom.hom (eRes.symm (V.ρ g v)), _⟩)))
            rw [eInd.symm_apply_apply]
            congr 1
            ext g
            change φ.hom.hom.hom (eRes.symm (V.ρ g (V.ρ x v))) =
              φ.hom.hom.hom (eRes.symm (V.ρ (g * x) v))
            rw [map_mul]
            rfl)
      left_inv := fun f => by
        refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v => ?_)))
        refine (eInd.apply_symm_apply (f.hom.hom.hom v)).symm ▸ congrArg eInd (Subtype.ext (funext fun g => ?_))
        change (eInd.symm (f.hom.hom.hom (V.ρ g v))).1 1 = (eInd.symm (f.hom.hom.hom v)).1 g
        rw [hto_comm f g v]
        change (eInd.symm (f.hom.hom.hom v)).1 (1 * g) = (eInd.symm (f.hom.hom.hom v)).1 g
        rw [one_mul]
      right_inv := fun φ => by
        refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v => ?_)))
        change (eInd.symm (eInd ⟨fun g => φ.hom.hom.hom (eRes.symm (V.ρ g (eRes v))), _⟩)).1 1 =
          φ.hom.hom.hom v
        rw [eInd.symm_apply_apply]
        simp }

/-- **Induced Character Formula** (Serre §7.2, Thm. 12; Isaacs §5.1):
the character of the induced representation `indFDRep H W` equals `indClassFun H W.character`. -/
theorem character_indFDRep [Fintype G] (H : Subgroup G) (W : FDRep ℂ H) :
    (indFDRep H W).character = indClassFun H W.character := by
  classical
  have : Fintype H := Fintype.ofFinite H
  let S := completeIrrSystem G
  refine eq_of_forall_charInner_irr_eq S (fun g h => (indFDRep H W).char_conj g h)
    (indClassFun_mem_classFunctions H W.character) fun i => ?_
  rw [charInner_character, (resIndHomEquiv H (S.rep i) W).finrank_eq,
    ← charInner_character W (resFDRep H (S.rep i)), character_resFDRep,
    ← frobenius_reciprocity_classFun H W.character (fun g h => (S.rep i).char_conj g h)]

end RepresentationInduction

section VirtualCharacters

variable {G : Type*} [Group G]

/-- The zero finite-dimensional complex representation of `G`. -/
def zeroFDRep (G : Type*) [Group G] : FDRep ℂ G :=
  FDRep.of (Representation.trivial ℂ G (Fin 0 → ℂ))

@[simp]
theorem character_zeroFDRep (g : G) : (zeroFDRep G).character g = 0 := by
  change LinearMap.trace ℂ (Fin 0 → ℂ) LinearMap.id = 0
  simp

/-- The direct sum (product) of two finite-dimensional complex representations of `G`. -/
def prodFDRep (V W : FDRep ℂ G) : FDRep ℂ G :=
  FDRep.of
    { toFun := fun g => LinearMap.prodMap (V.ρ g) (W.ρ g)
      map_one' := LinearMap.ext fun ⟨v, w⟩ => by simp
      map_mul' := fun g₁ g₂ => LinearMap.ext fun ⟨v, w⟩ => by simp [map_mul] }

@[simp]
theorem character_prodFDRep (V W : FDRep ℂ G) :
    (prodFDRep V W).character = V.character + W.character := by
  ext g
  change LinearMap.trace ℂ (V × W) (LinearMap.prodMap (V.ρ g) (W.ρ g)) =
    V.character g + W.character g
  exact LinearMap.trace_prodMap' (V.ρ g) (W.ρ g)

/-- A complex function on `G` is a **virtual (generalized) character** if it is the difference of
characters of two finite-dimensional complex representations of `G` (Serre §2.5; Isaacs Ch. 2). -/
def IsVirtualCharacter (f : G → ℂ) : Prop :=
  ∃ V W : FDRep ℂ G, f = V.character - W.character

theorem isVirtualCharacter_character (V : FDRep ℂ G) : IsVirtualCharacter V.character :=
  ⟨V, zeroFDRep G, by ext g; simp⟩

theorem isVirtualCharacter_zero : IsVirtualCharacter (0 : G → ℂ) :=
  ⟨zeroFDRep G, zeroFDRep G, by ext g; simp⟩

namespace IsVirtualCharacter

theorem mem_classFunctions {f : G → ℂ} (hf : IsVirtualCharacter f) : f ∈ classFunctions G := by
  rcases hf with ⟨V, W, rfl⟩
  intro g h
  simp [FDRep.char_conj]

theorem add {f₁ f₂ : G → ℂ} (h₁ : IsVirtualCharacter f₁) (h₂ : IsVirtualCharacter f₂) :
    IsVirtualCharacter (f₁ + f₂) := by
  rcases h₁ with ⟨V₁, W₁, rfl⟩
  rcases h₂ with ⟨V₂, W₂, rfl⟩
  refine ⟨prodFDRep V₁ V₂, prodFDRep W₁ W₂, ?_⟩
  ext g
  simp only [character_prodFDRep, Pi.add_apply, Pi.sub_apply]
  ring

theorem neg {f : G → ℂ} (hf : IsVirtualCharacter f) : IsVirtualCharacter (-f) := by
  rcases hf with ⟨V, W, rfl⟩
  exact ⟨W, V, by ext g; simp⟩

theorem sub {f₁ f₂ : G → ℂ} (h₁ : IsVirtualCharacter f₁) (h₂ : IsVirtualCharacter f₂) :
    IsVirtualCharacter (f₁ - f₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem nsmul {f : G → ℂ} (hf : IsVirtualCharacter f) (n : ℕ) :
    IsVirtualCharacter ((n : ℂ) • f) := by
  induction n with
  | zero =>
    simpa using isVirtualCharacter_zero (G := G)
  | succ k ih =>
    have heq : (((k + 1 : ℕ) : ℂ) • f) = (k : ℂ) • f + f := by
      ext g
      simp only [Nat.cast_add, Nat.cast_one, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [heq]
    exact ih.add hf

theorem zsmul {f : G → ℂ} (hf : IsVirtualCharacter f) (n : ℤ) :
    IsVirtualCharacter ((n : ℂ) • f) := by
  cases n with
  | ofNat k =>
    simpa using hf.nsmul k
  | negSucc k =>
    have heq : ((Int.negSucc k : ℤ) : ℂ) • f = -(((k + 1 : ℕ) : ℂ) • f) := by
      ext g
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul]
      ring
    rw [heq]
    exact (hf.nsmul (k + 1)).neg

theorem resClassFun {f : G → ℂ} (hf : IsVirtualCharacter f) (H : Subgroup G) :
    IsVirtualCharacter (FrobeniusKernel.resClassFun H f) := by
  rcases hf with ⟨V, W, rfl⟩
  exact ⟨resFDRep H V, resFDRep H W, rfl⟩

theorem indClassFun [Fintype G] {H : Subgroup G} {φ : H → ℂ} (hφ : IsVirtualCharacter φ) :
    IsVirtualCharacter (FrobeniusKernel.indClassFun H φ) := by
  rcases hφ with ⟨V, W, rfl⟩
  refine ⟨indFDRep H V, indFDRep H W, ?_⟩
  rw [character_indFDRep, character_indFDRep, indClassFun_sub]

/-- Every virtual character has integer inner products with all irreducible characters. -/
theorem exists_int_charInner [Fintype G] (S : CompleteIrrSystem G) {f : G → ℂ}
    (hf : IsVirtualCharacter f) :
    ∃ n : Fin S.numIrr → ℤ, ∀ i : Fin S.numIrr, charInner f (S.rep i).character = (n i : ℂ) := by
  rcases hf with ⟨V, W, rfl⟩
  refine ⟨fun i => (Module.finrank ℂ (S.rep i ⟶ V) : ℤ) - (Module.finrank ℂ (S.rep i ⟶ W) : ℤ),
    fun i => ?_⟩
  rw [charInner_sub_left, charInner_character, charInner_character]
  push_cast
  rfl

/-- **Irreducible Character Recognition Theorem** (Serre §2.5; Isaacs Ch. 2 & 7):
a virtual character `f` on a finite group `G` with `⟪f, f⟫_G = 1` and `Re(f(1)) > 0` is the
character of an irreducible representation `V : FDRep ℂ G`. -/
theorem exists_simple_character_eq [Fintype G] {f : G → ℂ} (hf : IsVirtualCharacter f)
    (hnorm : charInner f f = 1) (hpos : 0 < (f 1).re) :
    ∃ V : FDRep ℂ G, Simple V ∧ V.character = f := by
  let S := completeIrrSystem G
  obtain ⟨n, hn⟩ := hf.exists_int_charInner S
  have hparseval : charInner f f = ∑ i : Fin S.numIrr, ((n i : ℂ) * star (n i : ℂ)) := by
    have h := charInner_eq_sum_irr S ⟨f, hf.mem_classFunctions⟩ ⟨f, hf.mem_classFunctions⟩
    simpa only [hn] using h
  have hsum_sq_C : ((∑ i : Fin S.numIrr, (n i) ^ 2 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    rw [Int.cast_one, ← hnorm, hparseval]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hsum_sq : ∑ i : Fin S.numIrr, (n i) ^ 2 = 1 := Int.cast_injective hsum_sq_C
  have hsq_nonneg : ∀ i : Fin S.numIrr, (0 : ℤ) ≤ (n i) ^ 2 := fun i => sq_nonneg (n i)
  have hex : ∃ i₀ : Fin S.numIrr, (n i₀) ^ 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin S.numIrr, (n i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => hall i
    omega
  obtain ⟨i₀, hi₀_ne⟩ := hex
  have hi₀_ge : 1 ≤ (n i₀) ^ 2 := by
    have := hsq_nonneg i₀
    omega
  have herase_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, (n i) ^ 2 :=
    Finset.sum_nonneg fun i _ => hsq_nonneg i
  have hsplit : (n i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (n i) ^ 2 = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun i => (n i) ^ 2) (Finset.mem_univ i₀)]
    exact hsum_sq
  have hi₀_sq : (n i₀) ^ 2 = 1 := by omega
  have herase_zero : ∑ i ∈ Finset.univ.erase i₀, (n i) ^ 2 = 0 := by omega
  have hother_zero : ∀ j : Fin S.numIrr, j ≠ i₀ → n j = 0 := by
    intro j hj
    have hj_sq : (n j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hsq_nonneg i)).mp herase_zero j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact sq_eq_zero_iff.mp hj_sq
  have hf_eq : ∀ g : G, f g = (n i₀ : ℂ) * (S.rep i₀).character g := by
    intro g
    have hexp : f g = ∑ i : Fin S.numIrr, charInner f (S.rep i).character * (S.rep i).character g :=
      classFunction_expansion_charInner S ⟨f, hf.mem_classFunctions⟩ g
    rw [hexp]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ j ∈ Finset.univ.erase i₀,
        charInner f (S.rep j).character * (S.rep j).character g = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hn j, hother_zero j (Finset.mem_erase.mp hj).1]
      simp
    rw [hrest, add_zero, hn i₀]
  have hn_cases : n i₀ = 1 ∨ n i₀ = -1 := sq_eq_one_iff.mp hi₀_sq
  rcases hn_cases with h1 | hm1
  · refine ⟨S.rep i₀, S.simple i₀, ?_⟩
    ext g
    rw [hf_eq g, h1]
    simp
  · exfalso
    have hf1 : f 1 = -((Module.finrank ℂ (S.rep i₀) : ℂ)) := by
      rw [hf_eq 1, hm1, FDRep.char_one]
      simp
    have hre : (f 1).re = -((Module.finrank ℂ (S.rep i₀) : ℝ)) := by
      rw [hf1]
      simp
    have hd_pos : (0 : ℝ) < (Module.finrank ℂ (S.rep i₀) : ℝ) :=
      Nat.cast_pos.mpr (finrank_pos_of_simple (S.rep i₀))
    linarith

end IsVirtualCharacter

end VirtualCharacters

end TruthMines.Core.RepresentationTheory.FrobeniusKernel
