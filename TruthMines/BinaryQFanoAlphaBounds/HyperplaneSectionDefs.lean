import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.BinaryQFanoAlphaBounds.ShadowDefectCertificates

/-!
# Binary `q`-Analogue of the Fano Plane (`2-(7, 3, 1)_2`) and Hyperplane Sections

This module defines the algebraic and projective-geometric structures studied by Kiermaier
(*Des. Codes Cryptogr.* **90** (2022), 1335–1345) and Kurz (`arXiv:2611.30333v1`, Nov 2026)
directly on `(ZMod 2)`-vector spaces via `Submodule (ZMod 2)`:

1. **`BinaryQFanoDesign`** (`2-(7, 3, 1)_2` subspace design on a `7`-dimensional `(ZMod 2)`-space
   `V₇`), **`derivedSpread`** on `V₇ ⧸ ⟨p⟩`, **`IsGeometricLineSpread`**, and **`IsAlphaPoint`**
   (Kurz Section 2.1).
2. **`HyperplaneSection`** on a `6`-dimensional `(ZMod 2)`-space `H`, **`IsBetaFlatWithFocus`**,
   **`IsBetaFlat`**, **`betaFlats`**, **`focalPoints`** (`𝒜'_H`), and **`nonFocalPoints`**
   (`𝒳_H`) (Kurz Definitions 3.1 and 3.3).
3. **Basic Structural Lemmas (Kurz Lemma 3.2 & Kiermaier Lemma 2.2)**:
   - `|𝒦.blocks| = 45`, `5` inner blocks and `40` outer blocks per `5`-subspace `F ≤ H`,
     pairwise inner-block intersection in a single projective point, and at most `1` block in any
     `4`-subspace (solid).
   - Uniqueness of focal points and `β`-flats, the bijection `|betaFlats 𝒦| = |focalPoints 𝒦|`,
     `|nonFocalPoints 𝒦| + |betaFlats 𝒦| = 63`, and `|nonBetaFlats 𝒦| = |nonFocalPoints 𝒦|`.
   - Restriction of a `BinaryQFanoDesign` to any hyperplane `H` (`finrank H = 6`) and Kiermaier's
     Focal Point Theorem (`IsAlphaPoint 𝒟 p → p ∈ H → ⟨p, hpH⟩ ∈ focalPoints (𝒟.restrict H hH)`).
   - Soundness of `fortyEightNonFocalSection_valid` constructing an explicit `HyperplaneSection`
     on `Fin 6 → ZMod 2` with `15` `β`-flats and `48` non-focal points.
-/

set_option autoImplicit false

namespace TruthMines.BinaryQFanoAlphaBounds

open scoped BigOperators
open Classical

noncomputable instance instFintypeSubmoduleZMod2 {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] : Fintype (Submodule (ZMod 2) W) :=
  Fintype.ofInjective (fun U : Submodule (ZMod 2) W => (U : Set W)) SetLike.coe_injective

noncomputable instance instFintypeLinearMapZMod2 {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] : Fintype (W →ₗ[ZMod 2] ZMod 2) :=
  Fintype.ofInjective (fun f : W →ₗ[ZMod 2] ZMod 2 => (f : W → ZMod 2)) DFunLike.coe_injective

/-! ## Section 1: `(ZMod 2)`-Vector Space Cardinality and Low-Dimensional Subspace Lemmas -/

lemma zmod2_add_self {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (x : W) :
    x + x = 0 := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = (1 + 1 : ZMod 2) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h2, zero_smul]

lemma zmod2_neg_eq_self {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (x : W) :
    -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  exact zmod2_add_self x

lemma zmod2_sub_eq_add {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (x y : W) :
    x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg_eq_self]

lemma zmod2_smul_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

lemma card_eq_two_pow_finrank (W : Type*) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] :
    Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
  let b := Module.Free.chooseBasis (ZMod 2) W
  have : Fintype (Module.Free.ChooseBasisIndex (ZMod 2) W) := Fintype.ofFinite _
  have h := Module.card_fintype b
  rw [ZMod.card, ← Module.finrank_eq_card_basis b] at h
  exact h

lemma card_submodule_nonzero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    [DecidableEq W] (U : Submodule (ZMod 2) W) :
    ((Finset.univ.erase (0 : W)).filter (· ∈ U)).card =
      2 ^ Module.finrank (ZMod 2) U - 1 := by
  have hU_card : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U :=
    card_eq_two_pow_finrank U
  have hbij :
      ((Finset.univ.erase (0 : W)).filter (· ∈ U)).card =
        ((Finset.univ : Finset U).erase 0).card := by
    apply Finset.card_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : U))
    · intro x hx
      obtain ⟨hx_ne, _⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      exact (Finset.mem_erase.mp hx_ne).1 (congrArg Subtype.val h0)
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val h
    · intro y hy
      refine ⟨y.1, ?_, by ext; rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, y.2⟩
      intro h0
      exact (Finset.mem_erase.mp hy).1 (Subtype.ext h0)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ (0 : U)), Finset.card_univ, hU_card]

lemma mem_span_singleton_zmod2 {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {x y : W} :
    y ∈ Submodule.span (ZMod 2) ({x} : Set W) ↔ y = 0 ∨ y = x := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_smul_cases c with rfl | rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

lemma mem_span_pair_zmod2 {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {x y z : W} :
    z ∈ Submodule.span (ZMod 2) ({x, y} : Set W) ↔
      z = 0 ∨ z = x ∨ z = y ∨ z = x + y := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    rcases zmod2_smul_cases a with rfl | rfl <;> rcases zmod2_smul_cases b with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

lemma finrank_span_pair_eq_two {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    {x y : W} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({x, y} : Set W)) = 2 := by
  let L := Submodule.span (ZMod 2) ({x, y} : Set W)
  have hcard : ((Finset.univ.erase (0 : W)).filter (· ∈ L)).card = 3 := by
    have heq : (Finset.univ.erase (0 : W)).filter (· ∈ L) = {x, y, x + y} := by
      ext z
      simp only [L, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_span_pair_zmod2, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz0, rfl | rfl | rfl | rfl⟩
        · exact absurd rfl hz0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hx, Or.inr (Or.inl rfl)⟩
        · exact ⟨hy, Or.inr (Or.inr (Or.inl rfl))⟩
        · refine ⟨?_, Or.inr (Or.inr (Or.inr rfl))⟩
          intro h0
          apply hxy
          have h1 := congrArg (· + y) h0
          rw [add_assoc, zmod2_add_self, add_zero, zero_add] at h1
          exact h1
    rw [heq]
    have hxy_add : x ≠ x + y := by
      intro h
      have h1 := congrArg (x + ·) h
      rw [zmod2_add_self, ← add_assoc, zmod2_add_self, zero_add] at h1
      exact hy h1.symm
    have hy_add : y ≠ x + y := by
      intro h
      have h1 := congrArg (· + y) h
      rw [zmod2_add_self, add_assoc, zmod2_add_self, add_zero] at h1
      exact hx h1.symm
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxy_add]),
      Finset.card_insert_of_notMem (by simp [hy_add]), Finset.card_singleton]
  have hpow := card_submodule_nonzero L
  rw [hcard] at hpow
  -- `2 ^ finrank L - 1 = 3` implies `2 ^ finrank L = 4`, so `finrank L = 2`.
  have h4 : 2 ^ Module.finrank (ZMod 2) L = 4 := by omega
  have h4' : 2 ^ Module.finrank (ZMod 2) L = 2 ^ 2 := h4
  exact Nat.pow_right_injective (by decide : 1 < 2) h4'

lemma eq_of_finrank_le_one_of_ne_zero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    {U : Submodule (ZMod 2) W} (hU : Module.finrank (ZMod 2) U ≤ 1)
    {x y : W} (hxU : x ∈ U) (hyU : y ∈ U) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    x = y := by
  by_contra hxy
  have hle : Submodule.span (ZMod 2) ({x, y} : Set W) ≤ U := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl) <;> assumption
  have h2 := Submodule.finrank_mono hle
  rw [finrank_span_pair_eq_two hx0 hy0 hxy] at h2
  omega

lemma finrank_le_one_of_subsingleton_nonzero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] {U : Submodule (ZMod 2) W}
    (h : ∀ x ∈ U, ∀ y ∈ U, x ≠ 0 → y ≠ 0 → x = y) :
    Module.finrank (ZMod 2) U ≤ 1 := by
  have hcard_le : ((Finset.univ.erase (0 : W)).filter (· ∈ U)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    exact h x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2
      (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
      (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
  rw [card_submodule_nonzero U] at hcard_le
  have hpow : 2 ^ Module.finrank (ZMod 2) U ≤ 2 ^ 1 := by omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-! ## Section 2: `BinaryQFanoDesign`, `IsAlphaPoint`, `HyperplaneSection`, and `β`-Flats -/

/-- A line spread of a `(ZMod 2)`-vector space `W`: a finite set of `2`-dimensional subspaces
partitioning the nonzero vectors of `W`. -/
def IsLineSpread {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (𝒮 : Finset (Submodule (ZMod 2) W)) : Prop :=
  (∀ L ∈ 𝒮, Module.finrank (ZMod 2) L = 2) ∧
  (∀ w : W, w ≠ 0 → ∃! L, L ∈ 𝒮 ∧ w ∈ L)

/-- A line spread `𝒮` over `𝔽_2` is *geometric* (equivalently Desarguesian, Barlotti–Cofman 1974;
Kiermaier 2022, §2.3; Kurz 2026, §2.1) if every solid (`4`-subspace) spanned by two distinct lines
of `𝒮` contains exactly `2^2 + 1 = 5` lines of `𝒮`. -/
def IsGeometricLineSpread {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (𝒮 : Finset (Submodule (ZMod 2) W)) : Prop :=
  IsLineSpread 𝒮 ∧
  ∀ L₁ ∈ 𝒮, ∀ L₂ ∈ 𝒮, L₁ ≠ L₂ →
    (𝒮.filter (fun L => L ≤ L₁ ⊔ L₂)).card = 5

/-- A binary `q`-analogue of the Fano plane (`2-(7, 3, 1)_2` subspace design) on a `7`-dimensional
`(ZMod 2)`-vector space `V₇`: a finite set of `3`-dimensional subspaces (blocks) such that every
`2`-dimensional subspace (line) of `V₇` is contained in a unique block. -/
structure BinaryQFanoDesign (V₇ : Type*) [AddCommGroup V₇] [Module (ZMod 2) V₇]
    [Fintype V₇] [DecidableEq V₇] where
  dim_eq_seven : Module.finrank (ZMod 2) V₇ = 7
  blocks : Finset (Submodule (ZMod 2) V₇)
  block_finrank : ∀ B ∈ blocks, Module.finrank (ZMod 2) B = 3
  unique_block_of_line :
    ∀ L : Submodule (ZMod 2) V₇, Module.finrank (ZMod 2) L = 2 →
      ∃! B, B ∈ blocks ∧ L ≤ B

/-- The derived design `Der_p(𝒟) = {B / ⟨p⟩ : p ∈ B ∈ 𝒟.blocks}` in the `6`-dimensional quotient
space `V₇ ⧸ Submodule.span (ZMod 2) {p}` (Kurz 2026, §2.1). -/
noncomputable def derivedSpread {V₇ : Type*} [AddCommGroup V₇] [Module (ZMod 2) V₇]
    [Fintype V₇] [DecidableEq V₇] (𝒟 : BinaryQFanoDesign V₇) (p : V₇) :
    Finset (Submodule (ZMod 2) (V₇ ⧸ Submodule.span (ZMod 2) ({p} : Set V₇))) :=
  (𝒟.blocks.filter (fun B => p ∈ B)).image
    (Submodule.map (Submodule.mkQ (Submodule.span (ZMod 2) ({p} : Set V₇))))

/-- A nonzero point `p` of `V₇` is an *`α`-point* of `𝒟` if its derived design `derivedSpread 𝒟 p`
is a geometric (Desarguesian) line spread (Kiermaier 2022; Kurz 2026, §2.1). -/
def IsAlphaPoint {V₇ : Type*} [AddCommGroup V₇] [Module (ZMod 2) V₇]
    [Fintype V₇] [DecidableEq V₇] (𝒟 : BinaryQFanoDesign V₇) (p : V₇) : Prop :=
  p ≠ 0 ∧ IsGeometricLineSpread (derivedSpread 𝒟 p)

/-- The set `𝒜` of all `α`-points of `𝒟`. -/
noncomputable def alphaPoints {V₇ : Type*} [AddCommGroup V₇] [Module (ZMod 2) V₇]
    [Fintype V₇] [DecidableEq V₇] (𝒟 : BinaryQFanoDesign V₇) : Finset V₇ :=
  (Finset.univ.erase 0).filter (IsAlphaPoint 𝒟)

/-- The set `𝒩` of all non-`α`-points (`p ≠ 0` and `¬ IsAlphaPoint 𝒟 p`) of `𝒟`. -/
noncomputable def nonAlphaPoints {V₇ : Type*} [AddCommGroup V₇] [Module (ZMod 2) V₇]
    [Fintype V₇] [DecidableEq V₇] (𝒟 : BinaryQFanoDesign V₇) : Finset V₇ :=
  (Finset.univ.erase 0) \ alphaPoints 𝒟

/-- A `5`-subspace `F` of `V₇` is a *`β`-flat* of `𝒟` if all blocks of `𝒟` contained in `F` pass
through a common nonzero point `p ∈ F` (Definition 2.1 of Kurz 2026 / Kiermaier 2022). -/
def IsDesignBetaFlat {V₇ : Type*} [AddCommGroup V₇] [Module (ZMod 2) V₇]
    [Fintype V₇] [DecidableEq V₇] (𝒟 : BinaryQFanoDesign V₇)
    (F : Submodule (ZMod 2) V₇) : Prop :=
  Module.finrank (ZMod 2) F = 5 ∧
  ∃ p : V₇, p ≠ 0 ∧ p ∈ F ∧ ∀ B ∈ 𝒟.blocks, B ≤ F → p ∈ B

/-- An abstract *hyperplane section* on a `6`-dimensional `(ZMod 2)`-vector space `H`
(Kurz 2026, Definition 3.1): a finite set of `3`-subspaces (planes/blocks) of `H` such that no
`2`-subspace (line) lies in two distinct blocks and every nonzero point of `H` lies on exactly
`5` blocks. -/
structure HyperplaneSection (H : Type*) [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] where
  dim_eq_six : Module.finrank (ZMod 2) H = 6
  blocks : Finset (Submodule (ZMod 2) H)
  block_finrank : ∀ B ∈ blocks, Module.finrank (ZMod 2) B = 3
  line_at_most_one_block :
    ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ →
      Module.finrank (ZMod 2) (B₁ ⊓ B₂ : Submodule (ZMod 2) H) ≤ 1
  five_blocks_through_point :
    ∀ p : H, p ≠ 0 → (blocks.filter (fun B => p ∈ B)).card = 5

/-- Equivalence between `finrank (B₁ ⊓ B₂) ≤ 1` and the projective condition that no `2`-subspace
lies in two distinct blocks. -/
lemma no_line_in_two_blocks_iff {H : Type*} [AddCommGroup H] [Module (ZMod 2) H] [Fintype H]
    (B₁ B₂ : Submodule (ZMod 2) H) :
    Module.finrank (ZMod 2) (B₁ ⊓ B₂ : Submodule (ZMod 2) H) ≤ 1 ↔
      ∀ L : Submodule (ZMod 2) H, Module.finrank (ZMod 2) L = 2 → ¬ (L ≤ B₁ ∧ L ≤ B₂) := by
  constructor
  · intro hle L hL ⟨h1, h2⟩
    have hm := Submodule.finrank_mono (le_inf h1 h2)
    omega
  · intro hno
    apply finrank_le_one_of_subsingleton_nonzero
    intro x hx y hy hx0 hy0
    by_contra hxy
    let L := Submodule.span (ZMod 2) ({x, y} : Set H)
    have hL2 : Module.finrank (ZMod 2) L = 2 := finrank_span_pair_eq_two hx0 hy0 hxy
    have hL12 : L ≤ B₁ ⊓ B₂ := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl) <;> assumption
    exact hno L hL2 ⟨le_trans hL12 inf_le_left, le_trans hL12 inf_le_right⟩

/-- A `5`-subspace `F` of `H` is a *`β`-flat with focal point `p`* of `𝒦` if `p ≠ 0`, `p ∈ F`,
and every block of `𝒦` contained in `F` passes through `p` (Kurz Definition 3.1). -/
def IsBetaFlatWithFocus {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    (F : Submodule (ZMod 2) H) (p : H) : Prop :=
  Module.finrank (ZMod 2) F = 5 ∧ p ≠ 0 ∧ p ∈ F ∧
  ∀ B ∈ 𝒦.blocks, B ≤ F → p ∈ B

/-- A `5`-subspace `F` of `H` is a *`β`-flat* of `𝒦` if it admits a focal point. -/
def IsBetaFlat {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    (F : Submodule (ZMod 2) H) : Prop :=
  ∃ p : H, IsBetaFlatWithFocus 𝒦 F p

/-- The set of `β`-flats of `𝒦`. -/
noncomputable def betaFlats {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H) :
    Finset (Submodule (ZMod 2) H) :=
  Finset.univ.filter (IsBetaFlat 𝒦)

/-- The set `𝒴_H` of `5`-subspaces of `H` that are not `β`-flats of `𝒦` (Kurz Definition 3.3). -/
noncomputable def nonBetaFlats {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H) :
    Finset (Submodule (ZMod 2) H) :=
  (Finset.univ.filter (fun F : Submodule (ZMod 2) H => Module.finrank (ZMod 2) F = 5)) \
    betaFlats 𝒦

/-- The set `𝒜'_H` of focal points of `β`-flats of `𝒦` (Kurz Definition 3.3). -/
noncomputable def focalPoints {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H) : Finset H :=
  (Finset.univ.erase 0).filter (fun p => ∃ F, IsBetaFlatWithFocus 𝒦 F p)

/-- The set `𝒳_H` of nonzero points of `H` that are not focal points of `β`-flats of `𝒦`. -/
noncomputable def nonFocalPoints {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H) : Finset H :=
  (Finset.univ.erase 0) \ focalPoints 𝒦

/-! ## Section 3: Proof of Kurz Lemma 3.2 (Block Counts, `5`-Subspaces, Focal Bijection) -/

lemma card_nonzero_six_dim {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (h6 : Module.finrank (ZMod 2) H = 6) :
    (Finset.univ.erase (0 : H)).card = 63 := by
  have hc := card_eq_two_pow_finrank H
  rw [h6] at hc
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : H)), Finset.card_univ, hc]
  decide

/-- **Lemma 3.2(a), Part 1**: Every hyperplane section `𝒦` has exactly `45` blocks. -/
theorem HyperplaneSection.card_blocks {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H) :
    𝒦.blocks.card = 45 := by
  let P : Finset H := Finset.univ.erase 0
  have hP : P.card = 63 := card_nonzero_six_dim 𝒦.dim_eq_six
  have hdouble :
      (∑ p ∈ P, (𝒦.blocks.filter (fun B => p ∈ B)).card) =
        ∑ B ∈ 𝒦.blocks, (P.filter (fun p => p ∈ B)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlhs : (∑ p ∈ P, (𝒦.blocks.filter (fun B => p ∈ B)).card) = 63 * 5 := by
    calc (∑ p ∈ P, (𝒦.blocks.filter (fun B => p ∈ B)).card)
        = ∑ _p ∈ P, 5 := Finset.sum_congr rfl (fun p hp =>
            𝒦.five_blocks_through_point p (Finset.mem_erase.mp hp).1)
      _ = P.card * 5 := by simp
      _ = 63 * 5 := by rw [hP]
  have hrhs : (∑ B ∈ 𝒦.blocks, (P.filter (fun p => p ∈ B)).card) = 𝒦.blocks.card * 7 := by
    calc (∑ B ∈ 𝒦.blocks, (P.filter (fun p => p ∈ B)).card)
        = ∑ _B ∈ 𝒦.blocks, 7 := Finset.sum_congr rfl (fun B hB => by
            dsimp [P]
            rw [card_submodule_nonzero B, 𝒦.block_finrank B hB]; decide)
      _ = 𝒦.blocks.card * 7 := by simp
  omega

/-- Inner blocks of `𝒦` inside a subspace `F ≤ H`. -/
noncomputable def innerBlocks {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    (F : Submodule (ZMod 2) H) : Finset (Submodule (ZMod 2) H) :=
  𝒦.blocks.filter (fun B => B ≤ F)

/-- Outer blocks of `𝒦` with respect to `F ≤ H`. -/
noncomputable def outerBlocks {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    (F : Submodule (ZMod 2) H) : Finset (Submodule (ZMod 2) H) :=
  𝒦.blocks.filter (fun B => ¬ B ≤ F)

/-- Any subspace properly containing a hyperplane (`finrank = n - 1`) in an `n`-dimensional space
is `⊤`. -/
lemma sup_eq_top_of_not_le_of_finrank_codim_one {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] {B F : Submodule (ZMod 2) W} {n : ℕ}
    (hW : Module.finrank (ZMod 2) W = n + 1)
    (hF : Module.finrank (ZMod 2) F = n) (hnot : ¬ B ≤ F) :
    B ⊔ F = ⊤ := by
  have hlt : F < B ⊔ F := lt_of_le_of_ne le_sup_right (fun heq => hnot (heq ▸ le_sup_left))
  have hdim_lt : Module.finrank (ZMod 2) F < Module.finrank (ZMod 2) (B ⊔ F : Submodule (ZMod 2) W) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hdim_le : Module.finrank (ZMod 2) (B ⊔ F : Submodule (ZMod 2) W) ≤ Module.finrank (ZMod 2) W :=
    Submodule.finrank_le (B ⊔ F)
  have htop : Module.finrank (ZMod 2) (B ⊔ F : Submodule (ZMod 2) W) = Module.finrank (ZMod 2) W := by
    omega
  exact Submodule.eq_top_of_finrank_eq htop

/-- **Lemma 3.2(a), Part 2**: Every outer block `B ∉ innerBlocks 𝒦 F` meets a `5`-subspace `F` in
a `2`-subspace (its trace). -/
lemma outerBlock_inf_finrank_eq_two {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F B : Submodule (ZMod 2) H} (hF : Module.finrank (ZMod 2) F = 5)
    (hB : B ∈ 𝒦.blocks) (hnot : ¬ B ≤ F) :
    Module.finrank (ZMod 2) (B ⊓ F : Submodule (ZMod 2) H) = 2 := by
  have hsup : B ⊔ F = ⊤ := sup_eq_top_of_not_le_of_finrank_codim_one 𝒦.dim_eq_six hF hnot
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B F
  rw [hsup, finrank_top, 𝒦.dim_eq_six, 𝒦.block_finrank B hB, hF] at hgrass
  omega

/-- **Lemma 3.2(a), Part 3**: Every `5`-subspace `F ≤ H` contains exactly `5` inner blocks and has
exactly `40` outer blocks. -/
theorem card_inner_and_outer_blocks {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F : Submodule (ZMod 2) H} (hF : Module.finrank (ZMod 2) F = 5) :
    (innerBlocks 𝒦 F).card = 5 ∧ (outerBlocks 𝒦 F).card = 40 := by
  have h45 : (innerBlocks 𝒦 F).card + (outerBlocks 𝒦 F).card = 45 := by
    rw [← 𝒦.card_blocks]
    exact Finset.card_filter_add_card_filter_not (fun B => B ≤ F)
  let PF : Finset H := (Finset.univ.erase 0).filter (· ∈ F)
  have hPF : PF.card = 31 := by
    dsimp [PF]
    rw [card_submodule_nonzero F, hF]; decide
  have hdouble :
      (∑ p ∈ PF, (𝒦.blocks.filter (fun B => p ∈ B)).card) =
        ∑ B ∈ 𝒦.blocks, (PF.filter (fun p => p ∈ B)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlhs : (∑ p ∈ PF, (𝒦.blocks.filter (fun B => p ∈ B)).card) = 31 * 5 := by
    calc (∑ p ∈ PF, (𝒦.blocks.filter (fun B => p ∈ B)).card)
        = ∑ _p ∈ PF, 5 := Finset.sum_congr rfl (fun p hp =>
            𝒦.five_blocks_through_point p (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1)
      _ = PF.card * 5 := by simp
      _ = 31 * 5 := by rw [hPF]
  have hsplit_blocks : 𝒦.blocks = innerBlocks 𝒦 F ∪ outerBlocks 𝒦 F := by
    ext B
    simp only [innerBlocks, outerBlocks, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj_blocks : Disjoint (innerBlocks 𝒦 F) (outerBlocks 𝒦 F) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hPF_inter : ∀ B : Submodule (ZMod 2) H,
      (PF.filter (fun p => p ∈ B)).card = 2 ^ Module.finrank (ZMod 2) (B ⊓ F : Submodule (ZMod 2) H) - 1 := by
    intro B
    have heq : PF.filter (fun p => p ∈ B) = (Finset.univ.erase (0 : H)).filter (· ∈ (B ⊓ F : Submodule (ZMod 2) H)) := by
      ext x
      simp only [PF, Finset.mem_filter, Submodule.mem_inf]
      tauto
    rw [heq, card_submodule_nonzero (B ⊓ F)]
  have hrhs : (∑ B ∈ 𝒦.blocks, (PF.filter (fun p => p ∈ B)).card) =
      (innerBlocks 𝒦 F).card * 7 + (outerBlocks 𝒦 F).card * 3 := by
    conv_lhs => rw [hsplit_blocks]
    rw [Finset.sum_union hdisj_blocks]
    congr 1
    · calc (∑ B ∈ innerBlocks 𝒦 F, (PF.filter (fun p => p ∈ B)).card)
          = ∑ _B ∈ innerBlocks 𝒦 F, 7 := Finset.sum_congr rfl (fun B hB => by
              obtain ⟨hBk, hBF⟩ := Finset.mem_filter.mp hB
              rw [hPF_inter B, inf_of_le_left hBF, 𝒦.block_finrank B hBk]; decide)
        _ = (innerBlocks 𝒦 F).card * 7 := by simp
    · calc (∑ B ∈ outerBlocks 𝒦 F, (PF.filter (fun p => p ∈ B)).card)
          = ∑ _B ∈ outerBlocks 𝒦 F, 3 := Finset.sum_congr rfl (fun B hB => by
              obtain ⟨hBk, hBF⟩ := Finset.mem_filter.mp hB
              rw [hPF_inter B, outerBlock_inf_finrank_eq_two 𝒦 hF hBk hBF]; decide)
        _ = (outerBlocks 𝒦 F).card * 3 := by simp
  omega

/-- **Lemma 3.2(a), Part 4**: Any two distinct blocks inside a common `5`-subspace `F` meet in a
`1`-dimensional subspace (a single projective point). -/
lemma innerBlocks_inf_finrank_eq_one {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F B₁ B₂ : Submodule (ZMod 2) H} (hF : Module.finrank (ZMod 2) F = 5)
    (hB₁ : B₁ ∈ innerBlocks 𝒦 F) (hB₂ : B₂ ∈ innerBlocks 𝒦 F) (hne : B₁ ≠ B₂) :
    Module.finrank (ZMod 2) (B₁ ⊓ B₂ : Submodule (ZMod 2) H) = 1 := by
  obtain ⟨h1k, h1F⟩ := Finset.mem_filter.mp hB₁
  obtain ⟨h2k, h2F⟩ := Finset.mem_filter.mp hB₂
  have hle1 := 𝒦.line_at_most_one_block B₁ h1k B₂ h2k hne
  have hsup_le : Module.finrank (ZMod 2) (B₁ ⊔ B₂ : Submodule (ZMod 2) H) ≤ 5 := by
    rw [← hF]
    exact Submodule.finrank_mono (sup_le h1F h2F)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B₁ B₂
  rw [𝒦.block_finrank B₁ h1k, 𝒦.block_finrank B₂ h2k] at hgrass
  omega

/-- **Lemma 3.2(a), Part 5**: Any `4`-subspace (solid) `S ≤ H` contains at most one block of `𝒦`. -/
lemma at_most_one_block_le_solid {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {S B₁ B₂ : Submodule (ZMod 2) H} (hS : Module.finrank (ZMod 2) S ≤ 4)
    (hB₁ : B₁ ∈ 𝒦.blocks) (hB₂ : B₂ ∈ 𝒦.blocks) (h1S : B₁ ≤ S) (h2S : B₂ ≤ S) :
    B₁ = B₂ := by
  by_contra hne
  have hle1 := 𝒦.line_at_most_one_block B₁ hB₁ B₂ hB₂ hne
  have hsup_le : Module.finrank (ZMod 2) (B₁ ⊔ B₂ : Submodule (ZMod 2) H) ≤ 4 :=
    le_trans (Submodule.finrank_mono (sup_le h1S h2S)) hS
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B₁ B₂
  rw [𝒦.block_finrank B₁ hB₁, 𝒦.block_finrank B₂ hB₂] at hgrass
  omega

/-! ## Section 4: Proof of Kurz Lemma 3.2(b)–(c) and the Focal Bijection -/

/-- **Lemma 3.2(c), Part 1**: If `F` is a `β`-flat with focal point `p`, then the `5` inner blocks
of `F` are precisely the `5` blocks of `𝒦` passing through `p`. -/
lemma betaFlat_innerBlocks_eq_blocks_through {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F : Submodule (ZMod 2) H} {p : H} (hβ : IsBetaFlatWithFocus 𝒦 F p) :
    innerBlocks 𝒦 F = 𝒦.blocks.filter (fun B => p ∈ B) := by
  obtain ⟨hF5, hp0, _, hall⟩ := hβ
  have hsub : innerBlocks 𝒦 F ⊆ 𝒦.blocks.filter (fun B => p ∈ B) := by
    intro B hB
    obtain ⟨hBk, hBF⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨hBk, hall B hBk hBF⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [(card_inner_and_outer_blocks 𝒦 hF5).1, 𝒦.five_blocks_through_point p hp0]

/-- Every block through the focal point `p` of a `β`-flat `F` is contained in `F`. -/
lemma block_le_betaFlat_of_mem_focus {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F B : Submodule (ZMod 2) H} {p : H} (hβ : IsBetaFlatWithFocus 𝒦 F p)
    (hB : B ∈ 𝒦.blocks) (hpB : p ∈ B) :
    B ≤ F := by
  have hmem : B ∈ 𝒦.blocks.filter (fun B' => p ∈ B') := Finset.mem_filter.mpr ⟨hB, hpB⟩
  rw [← betaFlat_innerBlocks_eq_blocks_through 𝒦 hβ] at hmem
  exact (Finset.mem_filter.mp hmem).2

/-- **Lemma 3.2(b), Part 1**: The focal point of a `β`-flat is unique. -/
theorem betaFlat_focus_unique {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F : Submodule (ZMod 2) H} {p q : H}
    (hp : IsBetaFlatWithFocus 𝒦 F p) (hq : IsBetaFlatWithFocus 𝒦 F q) :
    p = q := by
  have hcard : 1 < (innerBlocks 𝒦 F).card := by
    rw [(card_inner_and_outer_blocks 𝒦 hp.1).1]
    decide
  obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := Finset.one_lt_card.mp hcard
  have h1k := (Finset.mem_filter.mp hB₁).1
  have h1F := (Finset.mem_filter.mp hB₁).2
  have h2k := (Finset.mem_filter.mp hB₂).1
  have h2F := (Finset.mem_filter.mp hB₂).2
  have hle1 := 𝒦.line_at_most_one_block B₁ h1k B₂ h2k hne
  exact eq_of_finrank_le_one_of_ne_zero hle1
    ⟨hp.2.2.2 B₁ h1k h1F, hp.2.2.2 B₂ h2k h2F⟩
    ⟨hq.2.2.2 B₁ h1k h1F, hq.2.2.2 B₂ h2k h2F⟩
    hp.2.1 hq.2.1

/-- **Lemma 3.2(b), Part 2**: Every nonzero point is the focal point of at most one `β`-flat. -/
theorem betaFlat_unique_of_focus {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F₁ F₂ : Submodule (ZMod 2) H} {p : H}
    (h1 : IsBetaFlatWithFocus 𝒦 F₁ p) (h2 : IsBetaFlatWithFocus 𝒦 F₂ p) :
    F₁ = F₂ := by
  by_contra hne
  have hnot_le : ¬ F₁ ≤ F₂ := by
    intro hle
    apply hne
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [h1.1, h2.1])
  have hsup : F₁ ⊔ F₂ = ⊤ := sup_eq_top_of_not_le_of_finrank_codim_one 𝒦.dim_eq_six h2.1 hnot_le
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq F₁ F₂
  rw [hsup, finrank_top, 𝒦.dim_eq_six, h1.1, h2.1] at hgrass
  have hinf4 : Module.finrank (ZMod 2) (F₁ ⊓ F₂ : Submodule (ZMod 2) H) ≤ 4 := by omega
  have hcard : 1 < (𝒦.blocks.filter (fun B => p ∈ B)).card := by
    rw [𝒦.five_blocks_through_point p h1.2.1]
    decide
  obtain ⟨B₁, hB₁, B₂, hB₂, hBne⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨hB₁k, hpB₁⟩ := Finset.mem_filter.mp hB₁
  obtain ⟨hB₂k, hpB₂⟩ := Finset.mem_filter.mp hB₂
  apply hBne
  exact at_most_one_block_le_solid 𝒦 hinf4 hB₁k hB₂k
    (le_inf (block_le_betaFlat_of_mem_focus 𝒦 h1 hB₁k hpB₁)
      (block_le_betaFlat_of_mem_focus 𝒦 h2 hB₁k hpB₁))
    (le_inf (block_le_betaFlat_of_mem_focus 𝒦 h1 hB₂k hpB₂)
      (block_le_betaFlat_of_mem_focus 𝒦 h2 hB₂k hpB₂))

/-- **Lemma 3.2(c), Part 2**: For a `β`-flat `F` with focal point `p`, the `5` inner blocks of `F`
partition `F \ {0, p}` (every `x ∈ F` with `x ≠ 0` lies on at least one, and if `x ≠ p` on a
unique, inner block of `F`, i.e., `F = N(p)` as in Lemma 5.1). -/
lemma betaFlat_exists_unique_innerBlock {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {F : Submodule (ZMod 2) H} {p x : H} (hβ : IsBetaFlatWithFocus 𝒦 F p)
    (hxF : x ∈ F) (hx0 : x ≠ 0) (hxp : x ≠ p) :
    ∃! B, B ∈ innerBlocks 𝒦 F ∧ x ∈ B := by
  let S : Finset H := ((Finset.univ.erase 0).filter (· ∈ F)).erase p
  have hS_card : S.card = 30 := by
    have hp_mem : p ∈ (Finset.univ.erase (0 : H)).filter (· ∈ F) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hβ.2.1, Finset.mem_univ p⟩, hβ.2.2.1⟩
    rw [Finset.card_erase_of_mem hp_mem, card_submodule_nonzero F, hβ.1]
    decide
  let piece : Submodule (ZMod 2) H → Finset H := fun B =>
    ((Finset.univ.erase 0).filter (· ∈ B)).erase p
  have hdisj : (innerBlocks 𝒦 F : Set (Submodule (ZMod 2) H)).PairwiseDisjoint piece := by
    intro B₁ hB₁ B₂ hB₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨hy_ne_p, hy₁_f⟩ := Finset.mem_erase.mp hy₁
    obtain ⟨hy_ne_0, hyB₁⟩ := Finset.mem_filter.mp hy₁_f
    have hyB₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hy₂).2).2
    have h1k := (Finset.mem_filter.mp hB₁).1
    have h1F := (Finset.mem_filter.mp hB₁).2
    have h2k := (Finset.mem_filter.mp hB₂).1
    have h2F := (Finset.mem_filter.mp hB₂).2
    have heq := eq_of_finrank_le_one_of_ne_zero
      (𝒦.line_at_most_one_block B₁ h1k B₂ h2k hne)
      ⟨hyB₁, hyB₂⟩
      ⟨hβ.2.2.2 B₁ h1k h1F, hβ.2.2.2 B₂ h2k h2F⟩
      (Finset.mem_erase.mp hy_ne_0).1 hβ.2.1
    exact hy_ne_p heq
  have hU_sub : (innerBlocks 𝒦 F).biUnion piece ⊆ S := by
    intro y hy
    obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hy_ne_p, hy_f⟩ := Finset.mem_erase.mp hyB
    obtain ⟨hy0, hy_in_B⟩ := Finset.mem_filter.mp hy_f
    exact Finset.mem_erase.mpr ⟨hy_ne_p,
      Finset.mem_filter.mpr ⟨hy0, (Finset.mem_filter.mp hB).2 hy_in_B⟩⟩
  have hU_card : ((innerBlocks 𝒦 F).biUnion piece).card = 30 := by
    rw [Finset.card_biUnion hdisj]
    calc (∑ B ∈ innerBlocks 𝒦 F, (piece B).card)
        = ∑ _B ∈ innerBlocks 𝒦 F, 6 := Finset.sum_congr rfl (fun B hB => by
            obtain ⟨hBk, hBF⟩ := Finset.mem_filter.mp hB
            have hp_in : p ∈ (Finset.univ.erase (0 : H)).filter (· ∈ B) :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hβ.2.1, Finset.mem_univ p⟩,
                hβ.2.2.2 B hBk hBF⟩
            dsimp [piece]
            rw [Finset.card_erase_of_mem hp_in, card_submodule_nonzero B, 𝒦.block_finrank B hBk]; decide)
      _ = (innerBlocks 𝒦 F).card * 6 := by simp
      _ = 30 := by rw [(card_inner_and_outer_blocks 𝒦 hβ.1).1]
  have hU_eq : (innerBlocks 𝒦 F).biUnion piece = S :=
    Finset.eq_of_subset_of_card_le hU_sub (by rw [hU_card, hS_card])
  have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxp,
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩, hxF⟩⟩
  rw [← hU_eq] at hxS
  obtain ⟨B, hB, hx_piece⟩ := Finset.mem_biUnion.mp hxS
  refine ⟨B, ⟨hB, (Finset.mem_filter.mp (Finset.mem_erase.mp hx_piece).2).2⟩, ?_⟩
  rintro B' ⟨hB', hxB'⟩
  by_contra hne
  have hdisj_BB' := hdisj hB' hB hne
  have hx_piece' : x ∈ piece B' := Finset.mem_erase.mpr ⟨hxp,
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩, hxB'⟩⟩
  exact Finset.disjoint_left.mp hdisj_BB' hx_piece' hx_piece

/-- Bijection between `betaFlats 𝒦` and `focalPoints 𝒦`. -/
theorem card_betaFlats_eq_card_focalPoints {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H) :
    (betaFlats 𝒦).card = (focalPoints 𝒦).card := by
  symm
  apply Finset.card_bij (fun p hp =>
    Classical.choose ((Finset.mem_filter.mp hp).2))
  · intro p hp
    have hspec := Classical.choose_spec ((Finset.mem_filter.mp hp).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hspec⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hs₁ := Classical.choose_spec ((Finset.mem_filter.mp hp₁).2)
    have hs₂ := Classical.choose_spec ((Finset.mem_filter.mp hp₂).2)
    rw [heq] at hs₁
    exact betaFlat_focus_unique 𝒦 hs₁ hs₂
  · intro F hF
    obtain ⟨_, p, hp⟩ := Finset.mem_filter.mp hF
    have hp_mem : p ∈ focalPoints 𝒦 :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp.2.1, Finset.mem_univ p⟩, ⟨F, hp⟩⟩
    refine ⟨p, hp_mem, ?_⟩
    exact betaFlat_unique_of_focus 𝒦 (Classical.choose_spec ((Finset.mem_filter.mp hp_mem).2)) hp

theorem card_nonFocalPoints_add_card_focalPoints {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H) :
    (nonFocalPoints 𝒦).card + (focalPoints 𝒦).card = 63 := by
  have hsub : focalPoints 𝒦 ⊆ Finset.univ.erase 0 := Finset.filter_subset _ _
  rw [nonFocalPoints, Finset.card_sdiff_add_card_eq_card hsub]
  exact card_nonzero_six_dim 𝒦.dim_eq_six

theorem card_nonFocalPoints_add_card_betaFlats {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H) :
    (nonFocalPoints 𝒦).card + (betaFlats 𝒦).card = 63 := by
  rw [card_betaFlats_eq_card_focalPoints]
  exact card_nonFocalPoints_add_card_focalPoints 𝒦

/-- Every `n`-dimensional `(ZMod 2)`-vector space has `2^n - 1` hyperplanes (`(n - 1)`-subspaces),
via the bijection `φ ↦ LinearMap.ker φ` with nonzero dual functionals `φ : W →ₗ[ZMod 2] ZMod 2`. -/
lemma card_hyperplanes_zmod2 {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    {n : ℕ} (hn : Module.finrank (ZMod 2) W = n + 1) :
    (Finset.univ.filter (fun F : Submodule (ZMod 2) W => Module.finrank (ZMod 2) F = n)).card =
      2 ^ (n + 1) - 1 := by
  let D : Finset (W →ₗ[ZMod 2] ZMod 2) := Finset.univ.erase 0
  have hD_card : D.card = 2 ^ (n + 1) - 1 := by
    have hdual_dim : Module.finrank (ZMod 2) (W →ₗ[ZMod 2] ZMod 2) = n + 1 := by
      calc Module.finrank (ZMod 2) (Module.Dual (ZMod 2) W)
          = Module.finrank (ZMod 2) W := Subspace.dual_finrank_eq
        _ = n + 1 := hn
    have hc := card_eq_two_pow_finrank (W →ₗ[ZMod 2] ZMod 2)
    rw [hdual_dim] at hc
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : W →ₗ[ZMod 2] ZMod 2)),
      Finset.card_univ, hc]
  rw [← hD_card]
  symm
  apply Finset.card_bij (fun φ _ => LinearMap.ker φ)
  · intro φ hφ
    have hφ0 : φ ≠ 0 := (Finset.mem_erase.mp hφ).1
    obtain ⟨v₀, hv₀⟩ : ∃ v : W, φ v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hφ0
      ext v
      exact hall v
    have hsurj : Function.Surjective φ := by
      intro c
      rcases zmod2_smul_cases c with rfl | rfl
      · exact ⟨0, map_zero φ⟩
      · refine ⟨v₀, ?_⟩
        rcases zmod2_smul_cases (φ v₀) with h0 | h1
        · exact absurd h0 hv₀
        · exact h1
    have hrng : Module.finrank (ZMod 2) (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
      exact Module.finrank_self (ZMod 2)
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrng, hn] at hrn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro φ₁ hφ₁ φ₂ hφ₂ hker
    have hφ₁0 : φ₁ ≠ 0 := (Finset.mem_erase.mp hφ₁).1
    obtain ⟨v₀, hv₀⟩ : ∃ v : W, φ₁ v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hφ₁0
      ext v
      exact hall v
    have hv₀_1 : φ₁ v₀ = 1 := by
      rcases zmod2_smul_cases (φ₁ v₀) with h0 | h1
      · exact absurd h0 hv₀
      · exact h1
    have hv₀_not_ker₂ : v₀ ∉ LinearMap.ker φ₂ := by
      rw [← hker, LinearMap.mem_ker]
      exact hv₀
    have hv₀_2 : φ₂ v₀ = 1 := by
      rcases zmod2_smul_cases (φ₂ v₀) with h0 | h1
      · exact absurd h0 hv₀_not_ker₂
      · exact h1
    ext x
    rcases zmod2_smul_cases (φ₁ x) with hx0 | hx1
    · have hx_ker₂ : x ∈ LinearMap.ker φ₂ := by
        rw [← hker, LinearMap.mem_ker]
        exact hx0
      rw [hx0, LinearMap.mem_ker.mp hx_ker₂]
    · have hsum_ker₁ : x + v₀ ∈ LinearMap.ker φ₁ := by
        rw [LinearMap.mem_ker, map_add, hx1, hv₀_1]
        decide
      have hsum_ker₂ : x + v₀ ∈ LinearMap.ker φ₂ := hker ▸ hsum_ker₁
      rw [LinearMap.mem_ker, map_add, hv₀_2] at hsum_ker₂
      rcases zmod2_smul_cases (φ₂ x) with hy0 | hy1
      · rw [hy0, zero_add] at hsum_ker₂
        exact absurd hsum_ker₂ one_ne_zero
      · rw [hx1, hy1]
  · intro F hF
    have hFn : Module.finrank (ZMod 2) F = n := (Finset.mem_filter.mp hF).2
    have hQ1 : Module.finrank (ZMod 2) (W ⧸ F) = 1 := by
      have hq := Submodule.finrank_quotient_add_finrank F
      omega
    have hQ_card : Fintype.card (W ⧸ F) = 2 := by
      rw [card_eq_two_pow_finrank (W ⧸ F), hQ1, pow_one]
    have hQ_nt : Nontrivial (W ⧸ F) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨q₀, hq₀⟩ := exists_ne (0 : W ⧸ F)
    have hspan_top : Submodule.span (ZMod 2) ({q₀} : Set (W ⧸ F)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hq₀, hQ1]
    let e : (ZMod 2) ≃ₗ[ZMod 2] (W ⧸ F) :=
      (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (W ⧸ F) q₀ hq₀).trans
        (LinearEquiv.ofTop _ hspan_top)
    let φ : W →ₗ[ZMod 2] ZMod 2 := e.symm.toLinearMap.comp (Submodule.mkQ F)
    refine ⟨φ, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ φ⟩, ?_⟩
    · intro h0
      obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective F q₀
      have hφw : φ w₀ = 0 := by rw [h0]; rfl
      dsimp [φ] at hφw
      have hmk0 : Submodule.mkQ F w₀ = 0 := (LinearEquiv.map_eq_zero_iff e.symm).mp hφw
      exact hq₀ hmk0
    · ext x
      simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- `|𝒴_H| = |𝒳_H|` (`(nonBetaFlats 𝒦).card = (nonFocalPoints 𝒦).card`). -/
theorem card_nonBetaFlats_eq_card_nonFocalPoints {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H) :
    (nonBetaFlats 𝒦).card = (nonFocalPoints 𝒦).card := by
  have hsub : betaFlats 𝒦 ⊆ Finset.univ.filter (fun F : Submodule (ZMod 2) H => Module.finrank (ZMod 2) F = 5) := by
    intro F hF
    obtain ⟨_, _, hβ⟩ := Finset.mem_filter.mp hF
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ.1⟩
  have hsum1 : (nonBetaFlats 𝒦).card + (betaFlats 𝒦).card = 63 := by
    rw [nonBetaFlats, Finset.card_sdiff_add_card_eq_card hsub]
    simpa using card_hyperplanes_zmod2 𝒦.dim_eq_six
  have hsum2 := card_nonFocalPoints_add_card_betaFlats 𝒦
  omega

/-! ## Section 5: Restriction of a `BinaryQFanoDesign` to a Hyperplane & Kiermaier's Focal Theorem -/

/-- Any two distinct blocks of a `BinaryQFanoDesign` meet in dimension at most `1`. -/
lemma BinaryQFanoDesign.blocks_inf_finrank_le_one {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) {B₁ B₂ : Submodule (ZMod 2) V₇}
    (h1 : B₁ ∈ 𝒟.blocks) (h2 : B₂ ∈ 𝒟.blocks) (hne : B₁ ≠ B₂) :
    Module.finrank (ZMod 2) (B₁ ⊓ B₂ : Submodule (ZMod 2) V₇) ≤ 1 := by
  apply finrank_le_one_of_subsingleton_nonzero
  intro x hx y hy hx0 hy0
  by_contra hxy
  let L := Submodule.span (ZMod 2) ({x, y} : Set V₇)
  have hL2 : Module.finrank (ZMod 2) L = 2 := finrank_span_pair_eq_two hx0 hy0 hxy
  have hL_le : L ≤ B₁ ⊓ B₂ := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl) <;> assumption
  obtain ⟨B, _, huniq⟩ := 𝒟.unique_block_of_line L hL2
  have e1 := huniq B₁ ⟨h1, le_trans hL_le inf_le_left⟩
  have e2 := huniq B₂ ⟨h2, le_trans hL_le inf_le_right⟩
  exact hne (e1.trans e2.symm)

/-- In a `BinaryQFanoDesign`, every nonzero point `p` lies on exactly `21` blocks, which partition
`V₇ \ {0, p}`. -/
lemma BinaryQFanoDesign.card_blocks_through_point {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) {p : V₇} (hp0 : p ≠ 0) :
    (𝒟.blocks.filter (fun B => p ∈ B)).card = 21 := by
  let Bp : Finset (Submodule (ZMod 2) V₇) := 𝒟.blocks.filter (fun B => p ∈ B)
  let S : Finset V₇ := (Finset.univ.erase 0).erase p
  have hS_card : S.card = 126 := by
    have hc := card_eq_two_pow_finrank V₇
    rw [𝒟.dim_eq_seven] at hc
    have hp_mem : p ∈ (Finset.univ.erase (0 : V₇)) :=
      Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩
    rw [Finset.card_erase_of_mem hp_mem,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : V₇)), Finset.card_univ, hc]
    decide
  let piece : Submodule (ZMod 2) V₇ → Finset V₇ := fun B =>
    ((Finset.univ.erase 0).filter (· ∈ B)).erase p
  have hdisj : (Bp : Set (Submodule (ZMod 2) V₇)).PairwiseDisjoint piece := by
    intro B₁ hB₁ B₂ hB₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨hxp, hxf₁⟩ := Finset.mem_erase.mp hx₁
    obtain ⟨hx0, hxB₁⟩ := Finset.mem_filter.mp hxf₁
    have hxB₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hx₂).2).2
    obtain ⟨h1k, hp1⟩ := Finset.mem_filter.mp hB₁
    obtain ⟨h2k, hp2⟩ := Finset.mem_filter.mp hB₂
    exact hxp (eq_of_finrank_le_one_of_ne_zero
      (𝒟.blocks_inf_finrank_le_one h1k h2k hne)
      ⟨hxB₁, hxB₂⟩ ⟨hp1, hp2⟩ (Finset.mem_erase.mp hx0).1 hp0)
  have hU_eq : Bp.biUnion piece = S := by
    ext x
    simp only [Bp, S, piece, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨B, _, hxp, hx0, _⟩
      exact ⟨hxp, hx0⟩
    · rintro ⟨hxp, hx0⟩
      let L := Submodule.span (ZMod 2) ({p, x} : Set V₇)
      have hL2 : Module.finrank (ZMod 2) L = 2 :=
        finrank_span_pair_eq_two hp0 hx0 (Ne.symm hxp)
      obtain ⟨B, ⟨hBk, hLB⟩, _⟩ := 𝒟.unique_block_of_line L hL2
      have hpB : p ∈ B := hLB (Submodule.subset_span (by simp))
      have hxB : x ∈ B := hLB (Submodule.subset_span (by simp))
      exact ⟨B, ⟨hBk, hpB⟩, hxp, hx0, hxB⟩
  have hcard_U : (Bp.biUnion piece).card = Bp.card * 6 := by
    rw [Finset.card_biUnion hdisj]
    calc (∑ B ∈ Bp, (piece B).card)
        = ∑ _B ∈ Bp, 6 := Finset.sum_congr rfl (fun B hB => by
            obtain ⟨hBk, hpB⟩ := Finset.mem_filter.mp hB
            have hp_in : p ∈ (Finset.univ.erase (0 : V₇)).filter (· ∈ B) :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩, hpB⟩
            dsimp [piece]
            rw [Finset.card_erase_of_mem hp_in, card_submodule_nonzero B, 𝒟.block_finrank B hBk]; decide)
      _ = Bp.card * 6 := by simp
  rw [hU_eq, hS_card] at hcard_U
  change Bp.card = 21
  omega

/-- For any hyperplane `H ≤ V₇` (`finrank H = 6`) and any nonzero `p ∈ H`, exactly `5` blocks of
`𝒟` are contained in `H` and pass through `p`. -/
lemma BinaryQFanoDesign.card_blocks_in_hyperplane_through_point {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) {H : Submodule (ZMod 2) V₇}
    (hH : Module.finrank (ZMod 2) H = 6) {p : V₇} (hp0 : p ≠ 0) (hpH : p ∈ H) :
    (𝒟.blocks.filter (fun B => B ≤ H ∧ p ∈ B)).card = 5 := by
  let Bp : Finset (Submodule (ZMod 2) V₇) := 𝒟.blocks.filter (fun B => p ∈ B)
  let Bin : Finset (Submodule (ZMod 2) V₇) := Bp.filter (fun B => B ≤ H)
  let Bout : Finset (Submodule (ZMod 2) V₇) := Bp.filter (fun B => ¬ B ≤ H)
  have hsum21 : Bin.card + Bout.card = 21 := by
    rw [← 𝒟.card_blocks_through_point hp0]
    exact Finset.card_filter_add_card_filter_not (fun B => B ≤ H)
  let SH : Finset V₇ := ((Finset.univ.erase 0).filter (· ∈ H)).erase p
  have hSH_card : SH.card = 62 := by
    have hp_in : p ∈ (Finset.univ.erase (0 : V₇)).filter (· ∈ H) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩, hpH⟩
    rw [Finset.card_erase_of_mem hp_in, card_submodule_nonzero H, hH]
    decide
  let pieceH : Submodule (ZMod 2) V₇ → Finset V₇ := fun B =>
    ((Finset.univ.erase 0).filter (· ∈ (B ⊓ H : Submodule (ZMod 2) V₇))).erase p
  have hdisj : (Bp : Set (Submodule (ZMod 2) V₇)).PairwiseDisjoint pieceH := by
    intro B₁ hB₁ B₂ hB₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨hxp, hxf₁⟩ := Finset.mem_erase.mp hx₁
    obtain ⟨hx0, hxBH₁⟩ := Finset.mem_filter.mp hxf₁
    have hxBH₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hx₂).2).2
    obtain ⟨h1k, hp1⟩ := Finset.mem_filter.mp hB₁
    obtain ⟨h2k, hp2⟩ := Finset.mem_filter.mp hB₂
    exact hxp (eq_of_finrank_le_one_of_ne_zero
      (𝒟.blocks_inf_finrank_le_one h1k h2k hne)
      ⟨hxBH₁.1, hxBH₂.1⟩ ⟨hp1, hp2⟩ (Finset.mem_erase.mp hx0).1 hp0)
  have hU_eq : Bp.biUnion pieceH = SH := by
    ext x
    simp only [Bp, SH, pieceH, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, Submodule.mem_inf, and_true]
    constructor
    · rintro ⟨B, _, hxp, hx0, _, hxH⟩
      exact ⟨hxp, hx0, hxH⟩
    · rintro ⟨hxp, hx0, hxH⟩
      let L := Submodule.span (ZMod 2) ({p, x} : Set V₇)
      have hL2 : Module.finrank (ZMod 2) L = 2 :=
        finrank_span_pair_eq_two hp0 hx0 (Ne.symm hxp)
      obtain ⟨B, ⟨hBk, hLB⟩, _⟩ := 𝒟.unique_block_of_line L hL2
      exact ⟨B, ⟨hBk, hLB (Submodule.subset_span (by simp))⟩, hxp, hx0,
        hLB (Submodule.subset_span (by simp)), hxH⟩
  have hBp_split : Bp = Bin ∪ Bout := by
    ext B
    simp only [Bin, Bout, Finset.mem_union, Finset.mem_filter]
    tauto
  have hBin_Bout_disj : Disjoint Bin Bout :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hcard_U : (Bp.biUnion pieceH).card = Bin.card * 6 + Bout.card * 2 := by
    rw [Finset.card_biUnion hdisj, hBp_split, Finset.sum_union hBin_Bout_disj]
    congr 1
    · calc (∑ B ∈ Bin, (pieceH B).card)
          = ∑ _B ∈ Bin, 6 := Finset.sum_congr rfl (fun B hB => by
              obtain ⟨hBp_m, hBH⟩ := Finset.mem_filter.mp hB
              obtain ⟨hBk, hpB⟩ := Finset.mem_filter.mp hBp_m
              have hp_in : p ∈ (Finset.univ.erase (0 : V₇)).filter (· ∈ (B ⊓ H : Submodule (ZMod 2) V₇)) :=
                Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩, ⟨hpB, hpH⟩⟩
              dsimp [pieceH]
              rw [Finset.card_erase_of_mem hp_in, card_submodule_nonzero (B ⊓ H),
                inf_of_le_left hBH, 𝒟.block_finrank B hBk]; norm_num)
        _ = Bin.card * 6 := by simp
    · calc (∑ B ∈ Bout, (pieceH B).card)
          = ∑ _B ∈ Bout, 2 := Finset.sum_congr rfl (fun B hB => by
              obtain ⟨hBp_m, hnotBH⟩ := Finset.mem_filter.mp hB
              obtain ⟨hBk, hpB⟩ := Finset.mem_filter.mp hBp_m
              have hsup : B ⊔ H = ⊤ :=
                sup_eq_top_of_not_le_of_finrank_codim_one 𝒟.dim_eq_seven hH hnotBH
              have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B H
              rw [hsup, finrank_top, 𝒟.dim_eq_seven, 𝒟.block_finrank B hBk, hH] at hgrass
              have hinf2 : Module.finrank (ZMod 2) (B ⊓ H : Submodule (ZMod 2) V₇) = 2 := by omega
              have hp_in : p ∈ (Finset.univ.erase (0 : V₇)).filter (· ∈ (B ⊓ H : Submodule (ZMod 2) V₇)) :=
                Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩, ⟨hpB, hpH⟩⟩
              dsimp [pieceH]
              rw [Finset.card_erase_of_mem hp_in, card_submodule_nonzero (B ⊓ H), hinf2]; decide)
        _ = Bout.card * 2 := by simp
  rw [hU_eq, hSH_card] at hcard_U
  have hBin_eq : Bin = 𝒟.blocks.filter (fun B => B ≤ H ∧ p ∈ B) := by
    ext B
    simp only [Bin, Bp, Finset.mem_filter]
    tauto
  rw [← hBin_eq]
  omega

/-- Linear equivalence `(B.comap H.subtype) ≃ₗ[ZMod 2] B` when `B ≤ H`. -/
noncomputable def comapSubtypeLinearEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {H B : Submodule (ZMod 2) V} (hBH : B ≤ H) :
    (B.comap H.subtype) ≃ₗ[ZMod 2] B where
  toFun x := ⟨x.1.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨y.1, hBH y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma map_subtype_comap_of_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {H B : Submodule (ZMod 2) V} (hBH : B ≤ H) :
    (B.comap H.subtype).map H.subtype = B := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨⟨y, _⟩, hyB, rfl⟩
    exact hyB
  · intro hxB
    exact ⟨⟨x, hBH hxB⟩, hxB, rfl⟩

/-- Restriction `𝒟|_H` of a `BinaryQFanoDesign` to any hyperplane `H ≤ V₇` (`finrank H = 6`),
forming a `HyperplaneSection H` (Kurz Section 3). -/
noncomputable def BinaryQFanoDesign.restrictToHyperplane {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) (H : Submodule (ZMod 2) V₇)
    (hH : Module.finrank (ZMod 2) H = 6) : HyperplaneSection H where
  dim_eq_six := hH
  blocks := (𝒟.blocks.filter (fun B => B ≤ H)).image (fun B => B.comap H.subtype)
  block_finrank := by
    intro B' hB'
    obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hB'
    obtain ⟨hBk, hBH⟩ := Finset.mem_filter.mp hBf
    rw [LinearEquiv.finrank_eq (comapSubtypeLinearEquiv hBH)]
    exact 𝒟.block_finrank B hBk
  line_at_most_one_block := by
    intro B₁' hB₁' B₂' hB₂' hne'
    obtain ⟨B₁, hB₁f, rfl⟩ := Finset.mem_image.mp hB₁'
    obtain ⟨B₂, hB₂f, rfl⟩ := Finset.mem_image.mp hB₂'
    obtain ⟨h1k, h1H⟩ := Finset.mem_filter.mp hB₁f
    obtain ⟨h2k, h2H⟩ := Finset.mem_filter.mp hB₂f
    have hne : B₁ ≠ B₂ := fun h => hne' (h ▸ rfl)
    have hinf_eq : (B₁.comap H.subtype) ⊓ (B₂.comap H.subtype) = (B₁ ⊓ B₂).comap H.subtype := rfl
    rw [hinf_eq, LinearEquiv.finrank_eq (comapSubtypeLinearEquiv (le_trans inf_le_left h1H))]
    exact 𝒟.blocks_inf_finrank_le_one h1k h2k hne
  five_blocks_through_point := by
    intro p' hp'0
    have hp0 : (p' : V₇) ≠ 0 := fun h => hp'0 (Subtype.ext h)
    have h5 := 𝒟.card_blocks_in_hyperplane_through_point hH hp0 p'.2
    rw [← h5]
    symm
    apply Finset.card_bij (fun B _ => B.comap H.subtype)
    · intro B hB
      obtain ⟨hBk, hBH, hpB⟩ := Finset.mem_filter.mp hB
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBk, hBH⟩), ?_⟩
      exact hpB
    · intro B₁ hB₁ B₂ hB₂ heq
      have h1H := (Finset.mem_filter.mp hB₁).2.1
      have h2H := (Finset.mem_filter.mp hB₂).2.1
      rw [← map_subtype_comap_of_le h1H, ← map_subtype_comap_of_le h2H, heq]
    · intro B' hB'
      obtain ⟨hB'img, hp'B'⟩ := Finset.mem_filter.mp hB'
      obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hB'img
      obtain ⟨hBk, hBH⟩ := Finset.mem_filter.mp hBf
      exact ⟨B, Finset.mem_filter.mpr ⟨hBk, hBH, hp'B'⟩, rfl⟩

/-- **Kiermaier's Focal Point Theorem (Kurz Lemma 2.2(c) for `q = 2`)**:
Every `α`-point `p` of `𝒟` contained in a hyperplane `H ≤ V₇` is the focal point of a `β`-flat
of `𝒟.restrictToHyperplane H hH`. -/
theorem alphaPoint_mem_focalPoints_of_mem_hyperplane {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) (H : Submodule (ZMod 2) V₇)
    (hH : Module.finrank (ZMod 2) H = 6) {p : V₇}
    (hα : IsAlphaPoint 𝒟 p) (hpH : p ∈ H) :
    (⟨p, hpH⟩ : H) ∈ focalPoints (𝒟.restrictToHyperplane H hH) := by
  obtain ⟨hp0, _, hgeom⟩ := hα
  let P0 : Submodule (ZMod 2) V₇ := Submodule.span (ZMod 2) ({p} : Set V₇)
  let mkQ : V₇ →ₗ[ZMod 2] (V₇ ⧸ P0) := Submodule.mkQ P0
  have h5_H := 𝒟.card_blocks_in_hyperplane_through_point hH hp0 hpH
  have hgt1 : 1 < (𝒟.blocks.filter (fun B => B ≤ H ∧ p ∈ B)).card := by omega
  obtain ⟨B₁, hB₁, B₂, hB₂, hBne⟩ := Finset.one_lt_card.mp hgt1
  obtain ⟨h1k, h1H, hp1⟩ := Finset.mem_filter.mp hB₁
  obtain ⟨h2k, h2H, hp2⟩ := Finset.mem_filter.mp hB₂
  have hP0_le1 : P0 ≤ B₁ := (Submodule.span_singleton_le_iff_mem p B₁).mpr hp1
  have hP0_le2 : P0 ≤ B₂ := (Submodule.span_singleton_le_iff_mem p B₂).mpr hp2
  have hinf_dim : Module.finrank (ZMod 2) (B₁ ⊓ B₂ : Submodule (ZMod 2) V₇) = 1 := by
    have hle := 𝒟.blocks_inf_finrank_le_one h1k h2k hBne
    have hge : 1 ≤ Module.finrank (ZMod 2) (B₁ ⊓ B₂ : Submodule (ZMod 2) V₇) := by
      have hP0_dim : Module.finrank (ZMod 2) P0 = 1 := finrank_span_singleton hp0
      rw [← hP0_dim]
      exact Submodule.finrank_mono (le_inf hP0_le1 hP0_le2)
    omega
  let F₀ : Submodule (ZMod 2) V₇ := B₁ ⊔ B₂
  have hF₀_H : F₀ ≤ H := sup_le h1H h2H
  have hF₀_dim : Module.finrank (ZMod 2) F₀ = 5 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B₁ B₂
    rw [𝒟.block_finrank B₁ h1k, 𝒟.block_finrank B₂ h2k, hinf_dim] at hgrass
    dsimp [F₀]
    omega
  -- Map `B ↦ B.map mkQ` is injective on `{B ∈ 𝒟.blocks | p ∈ B}` via `comap mkQ (map mkQ B) = B`.
  have hcomap_map : ∀ {B : Submodule (ZMod 2) V₇}, p ∈ B → (B.map mkQ).comap mkQ = B := by
    intro B hpB
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ]
    exact sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem p B).mpr hpB)
  let L₁ := B₁.map mkQ
  let L₂ := B₂.map mkQ
  have hL₁_mem : L₁ ∈ derivedSpread 𝒟 p :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h1k, hp1⟩)
  have hL₂_mem : L₂ ∈ derivedSpread 𝒟 p :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h2k, hp2⟩)
  have hLne : L₁ ≠ L₂ := by
    intro heq
    apply hBne
    rw [← hcomap_map hp1, ← hcomap_map hp2]
    change L₁.comap mkQ = L₂.comap mkQ
    rw [heq]
  have hgeom5 := hgeom L₁ hL₁_mem L₂ hL₂_mem hLne
  have hsup_map : L₁ ⊔ L₂ = F₀.map mkQ := (Submodule.map_sup B₁ B₂ mkQ).symm
  rw [hsup_map] at hgeom5
  -- Pull back those `5` spread lines to `5` blocks of `𝒟` contained in `F₀` passing through `p`.
  let BF₀p : Finset (Submodule (ZMod 2) V₇) :=
    𝒟.blocks.filter (fun B => B ≤ F₀ ∧ p ∈ B)
  have hBF₀p_card : BF₀p.card = 5 := by
    rw [← hgeom5]
    apply Finset.card_bij (fun B _ => B.map mkQ)
    · intro B hB
      obtain ⟨hBk, hBF₀, hpB⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBk, hpB⟩),
          Submodule.map_mono hBF₀⟩
    · intro Ba hBa Bb hBb heq
      have hpa := (Finset.mem_filter.mp hBa).2.2
      have hpb := (Finset.mem_filter.mp hBb).2.2
      rw [← hcomap_map hpa, ← hcomap_map hpb, heq]
    · intro L hL
      obtain ⟨hLd, hLF₀⟩ := Finset.mem_filter.mp hL
      obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hLd
      obtain ⟨hBk, hpB⟩ := Finset.mem_filter.mp hBf
      have hBF₀ : B ≤ F₀ := by
        rw [← hcomap_map hpB]
        exact le_trans (Submodule.comap_mono hLF₀)
          (le_of_eq (hcomap_map (Submodule.mem_sup_left hp1)))
      exact ⟨B, Finset.mem_filter.mpr ⟨hBk, hBF₀, hpB⟩, rfl⟩
  -- Now work in `𝒦 := 𝒟.restrictToHyperplane H hH` with `F := F₀.comap H.subtype`.
  let 𝒦 := 𝒟.restrictToHyperplane H hH
  let F : Submodule (ZMod 2) H := F₀.comap H.subtype
  have hF_dim : Module.finrank (ZMod 2) F = 5 := by
    rw [LinearEquiv.finrank_eq (comapSubtypeLinearEquiv hF₀_H), hF₀_dim]
  let p' : H := ⟨p, hpH⟩
  have hp'0 : p' ≠ 0 := fun h => hp0 (congrArg Subtype.val h)
  have hp'F : p' ∈ F := Submodule.mem_sup_left hp1
  -- The `5` blocks in `BF₀p` give `5` distinct elements of `innerBlocks 𝒦 F` containing `p'`.
  have h5_inner_p : ((innerBlocks 𝒦 F).filter (fun B' => p' ∈ B')).card = 5 := by
    have hle5 : ((innerBlocks 𝒦 F).filter (fun B' => p' ∈ B')).card ≤ 5 := by
      calc ((innerBlocks 𝒦 F).filter (fun B' => p' ∈ B')).card
          ≤ (innerBlocks 𝒦 F).card := Finset.card_filter_le _ _
        _ = 5 := (card_inner_and_outer_blocks 𝒦 hF_dim).1
    have hge5 : 5 ≤ ((innerBlocks 𝒦 F).filter (fun B' => p' ∈ B')).card := by
      rw [← hBF₀p_card]
      apply Finset.card_le_card_of_injOn (fun B => B.comap H.subtype)
      · intro B hB
        obtain ⟨hBk, hBF₀, hpB⟩ := Finset.mem_filter.mp hB
        have hBH : B ≤ H := le_trans hBF₀ hF₀_H
        have hB'k : B.comap H.subtype ∈ 𝒦.blocks :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBk, hBH⟩)
        have hB'F : B.comap H.subtype ≤ F := Submodule.comap_mono hBF₀
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hB'k, hB'F⟩, hpB⟩
      · intro Ba hBa Bb hBb heq
        have haH : Ba ≤ H := le_trans (Finset.mem_filter.mp hBa).2.1 hF₀_H
        have hbH : Bb ≤ H := le_trans (Finset.mem_filter.mp hBb).2.1 hF₀_H
        dsimp only at heq
        rw [← map_subtype_comap_of_le haH, ← map_subtype_comap_of_le hbH, heq]
    omega
  have hall_inner : (innerBlocks 𝒦 F).filter (fun B' => p' ∈ B') = innerBlocks 𝒦 F := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [h5_inner_p, (card_inner_and_outer_blocks 𝒦 hF_dim).1]
  have hβ : IsBetaFlatWithFocus 𝒦 F p' := by
    refine ⟨hF_dim, hp'0, hp'F, ?_⟩
    intro B' hB'k hB'F
    have hmem : B' ∈ innerBlocks 𝒦 F := Finset.mem_filter.mpr ⟨hB'k, hB'F⟩
    rw [← hall_inner] at hmem
    exact (Finset.mem_filter.mp hmem).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp'0, Finset.mem_univ p'⟩, ⟨F, hβ⟩⟩

/-- Consequently, `𝒳_H` injects into `(nonAlphaPoints 𝒟).filter (· ∈ H)`, so
`(nonFocalPoints (𝒟.restrictToHyperplane H hH)).card ≤ ((nonAlphaPoints 𝒟).filter (· ∈ H)).card`. -/
theorem card_nonFocalPoints_le_nonAlphaPoints_inter_hyperplane {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) (H : Submodule (ZMod 2) V₇)
    (hH : Module.finrank (ZMod 2) H = 6) :
    (nonFocalPoints (𝒟.restrictToHyperplane H hH)).card ≤
      ((nonAlphaPoints 𝒟).filter (· ∈ H)).card := by
  apply Finset.card_le_card_of_injOn (fun x : H => (x : V₇))
  · intro x hx
    obtain ⟨hx_er, hx_nf⟩ := Finset.mem_sdiff.mp hx
    have hx0 : (x : V₇) ≠ 0 := fun h => (Finset.mem_erase.mp hx_er).1 (Subtype.ext h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, ?_⟩, x.2⟩
    intro hα_mem
    have hα : IsAlphaPoint 𝒟 (x : V₇) := (Finset.mem_filter.mp hα_mem).2
    have hfocus := alphaPoint_mem_focalPoints_of_mem_hyperplane 𝒟 H hH hα x.2
    exact hx_nf hfocus
  · intro x _ y _ hxy
    exact Subtype.ext hxy

/-- Also, any `β`-flat `F₀ ≤ V₇` of `𝒟` contained in a hyperplane `H` restricts to a `β`-flat
`F₀.comap H.subtype` of `𝒟.restrictToHyperplane H hH`. -/
lemma designBetaFlat_comap_mem_betaFlats {V₇ : Type*} [AddCommGroup V₇]
    [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇) {H F₀ : Submodule (ZMod 2) V₇}
    (hH : Module.finrank (ZMod 2) H = 6)
    (hF₀ : IsDesignBetaFlat 𝒟 F₀) (hF₀H : F₀ ≤ H) :
    F₀.comap H.subtype ∈ betaFlats (𝒟.restrictToHyperplane H hH) := by
  obtain ⟨hdim5, p, hp0, hpF₀, hall⟩ := hF₀
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p, hF₀H hpF₀⟩, ?_⟩⟩
  refine ⟨?_, fun h => hp0 (congrArg Subtype.val h), hpF₀, ?_⟩
  · rw [LinearEquiv.finrank_eq (comapSubtypeLinearEquiv hF₀H), hdim5]
  · intro B' hB'k hB'F
    obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hB'k
    obtain ⟨hBk, hBH⟩ := Finset.mem_filter.mp hBf
    have hBF₀ : B ≤ F₀ := by
      rw [← map_subtype_comap_of_le hBH]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      exact hB'F hy
    exact hall B hBk hBF₀

/-! ## Section 6: Explicit Hyperplane Section on `𝔽_2^6` with `15` `β`-Flats (`|𝒳_H| = 48`) -/

/-- Dual characterization of `IsBetaFlatWithFocus` (Kurz Lemma 3.2(c) / Lemma 5.1):
a `5`-subspace `F` is a `β`-flat with focal point `p` (`p ≠ 0`) if and only if every block of `𝒦`
passing through `p` is contained in `F`. -/
lemma isBetaFlatWithFocus_iff_blocks_through_le {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    (F : Submodule (ZMod 2) H) (p : H) :
    IsBetaFlatWithFocus 𝒦 F p ↔
      Module.finrank (ZMod 2) F = 5 ∧ p ≠ 0 ∧ ∀ B ∈ 𝒦.blocks, p ∈ B → B ≤ F := by
  constructor
  · intro hβ
    exact ⟨hβ.1, hβ.2.1, fun B hBk hpB => block_le_betaFlat_of_mem_focus 𝒦 hβ hBk hpB⟩
  · rintro ⟨hF5, hp0, hall_le⟩
    have hsub : 𝒦.blocks.filter (fun B => p ∈ B) ⊆ innerBlocks 𝒦 F := by
      intro B hB
      obtain ⟨hBk, hpB⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨hBk, hall_le B hBk hpB⟩
    have heq : 𝒦.blocks.filter (fun B => p ∈ B) = innerBlocks 𝒦 F := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [(card_inner_and_outer_blocks 𝒦 hF5).1, 𝒦.five_blocks_through_point p hp0]
    have hne : (𝒦.blocks.filter (fun B => p ∈ B)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hc := 𝒦.five_blocks_through_point p hp0
      rw [hemp, Finset.card_empty] at hc
      omega
    obtain ⟨B₀, hB₀⟩ := hne
    obtain ⟨hB₀k, hpB₀⟩ := Finset.mem_filter.mp hB₀
    refine ⟨hF5, hp0, hall_le B₀ hB₀k hpB₀ hpB₀, ?_⟩
    intro B hBk hBF
    have hmem : B ∈ innerBlocks 𝒦 F := Finset.mem_filter.mpr ⟨hBk, hBF⟩
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2

lemma mem_span_triple_zmod2 {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] {u v w x : W} :
    x ∈ Submodule.span (ZMod 2) ({u, v, w} : Set W) ↔
      x = 0 ∨ x = u ∨ x = v ∨ x = w ∨ x = u + v ∨ x = u + w ∨ x = v + w ∨ x = u + v + w := by
  have hset : ({u, v, w} : Set W) = {u} ∪ {v, w} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  rw [hset, Submodule.span_union, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    rw [mem_span_singleton_zmod2] at hy
    rw [mem_span_pair_zmod2] at hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by abel)))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩
    · exact ⟨x, mem_span_singleton_zmod2.mpr (Or.inr rfl), 0, Submodule.zero_mem _, by simp⟩
    · exact ⟨0, Submodule.zero_mem _, x, mem_span_pair_zmod2.mpr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨0, Submodule.zero_mem _, x, mem_span_pair_zmod2.mpr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩
    · exact ⟨u, mem_span_singleton_zmod2.mpr (Or.inr rfl), v,
        mem_span_pair_zmod2.mpr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨u, mem_span_singleton_zmod2.mpr (Or.inr rfl), w,
        mem_span_pair_zmod2.mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨0, Submodule.zero_mem _, v + w,
        mem_span_pair_zmod2.mpr (Or.inr (Or.inr (Or.inr rfl))), by simp⟩
    · exact ⟨u, mem_span_singleton_zmod2.mpr (Or.inr rfl), v + w,
        mem_span_pair_zmod2.mpr (Or.inr (Or.inr (Or.inr rfl))), by abel⟩

def bit6ToVec (n : Nat) : Fin 6 → ZMod 2 :=
  fun i => (((n >>> i.val) &&& 1 : Nat) : ZMod 2)

def vecToBit6 (x : Fin 6 → ZMod 2) : Nat :=
  (x 0).val + 2 * (x 1).val + 4 * (x 2).val + 8 * (x 3).val + 16 * (x 4).val + 32 * (x 5).val

def planeMask64 (t : Nat × Nat × Nat) : Nat :=
  (planeSevenPoints t.1 t.2.1 t.2.2).foldl (fun m k => m ||| (1 <<< k)) 1

def fortyEightPlaneMasks : List Nat :=
  fortyEightNonFocalGenerators.map planeMask64

def dualOutMask6 (f : Nat) : Nat :=
  (List.range 63).foldl (fun m k =>
    let x := k + 1
    if bitParity6 (x &&& f) == 1 then m ||| (1 <<< x) else m) 0

lemma vecToBit6_roundtrip :
    (∀ x : Fin 6 → ZMod 2, bit6ToVec (vecToBit6 x) = x) ∧
    (∀ k : Fin 64, vecToBit6 (bit6ToVec k.val) = k.val) := by decide

private lemma vecToBit6_lt64 (x : Fin 6 → ZMod 2) : vecToBit6 x < 64 := by
  have h0 : (x 0).val < 2 := (x 0).val_lt
  have h1 : (x 1).val < 2 := (x 1).val_lt
  have h2 : (x 2).val < 2 := (x 2).val_lt
  have h3 : (x 3).val < 2 := (x 3).val_lt
  have h4 : (x 4).val < 2 := (x 4).val_lt
  have h5 : (x 5).val < 2 := (x 5).val_lt
  dsimp [vecToBit6]
  omega

private lemma vecToBit6_add_nat :
    (List.range 64).all (fun a =>
      (List.range 64).all (fun b =>
        vecToBit6 (bit6ToVec a + bit6ToVec b) == (a ^^^ b))) = true := by decide

private lemma vecToBit6_add (x y : Fin 6 → ZMod 2) :
    vecToBit6 (x + y) = vecToBit6 x ^^^ vecToBit6 y := by
  have ha : vecToBit6 x ∈ List.range 64 := List.mem_range.mpr (vecToBit6_lt64 x)
  have hb : vecToBit6 y ∈ List.range 64 := List.mem_range.mpr (vecToBit6_lt64 y)
  have h1 := List.all_eq_true.mp vecToBit6_add_nat (vecToBit6 x) ha
  have h2 := List.all_eq_true.mp h1 (vecToBit6 y) hb
  rw [beq_iff_eq, vecToBit6_roundtrip.1 x, vecToBit6_roundtrip.1 y] at h2
  exact h2

private lemma bitParity6_eq_dot_nat :
    (List.range 64).all (fun a =>
      let u := bit6ToVec a
      (List.range 64).all (fun b =>
        let x := bit6ToVec b
        (bitParity6 (b &&& a) == 0) ==
          decide (u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 + u 5 * x 5 = 0))) =
      true := by decide

lemma bitParity6_eq_dot (u x : Fin 6 → ZMod 2) :
    (bitParity6 (vecToBit6 x &&& vecToBit6 u) == 0) =
      decide (∑ i : Fin 6, u i * x i = 0) := by
  have ha : vecToBit6 u ∈ List.range 64 := List.mem_range.mpr (vecToBit6_lt64 u)
  have hb : vecToBit6 x ∈ List.range 64 := List.mem_range.mpr (vecToBit6_lt64 x)
  have h1 := List.all_eq_true.mp bitParity6_eq_dot_nat (vecToBit6 u) ha
  dsimp only at h1
  have h2 := List.all_eq_true.mp h1 (vecToBit6 x) hb
  rw [beq_iff_eq, vecToBit6_roundtrip.1 u, vecToBit6_roundtrip.1 x] at h2
  rw [Fin.sum_univ_six]
  exact h2

noncomputable def fortyEightBlock (idx : Fin 45) : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  let t := fortyEightNonFocalGenerators.getD idx.val (0, 0, 0)
  Submodule.span (ZMod 2) ({bit6ToVec t.1, bit6ToVec t.2.1, bit6ToVec t.2.2} : Set (Fin 6 → ZMod 2))

private lemma vecToBit6_zero : vecToBit6 0 = 0 := by decide

private lemma fortyEightBlock_mask_nat :
    ∀ idx : Fin 45, ∀ k : Fin 64,
      let t := fortyEightNonFocalGenerators.getD idx.val (0, 0, 0)
      (k.val == 0 || k.val == t.1 || k.val == t.2.1 || k.val == t.2.2 ||
       k.val == (t.1 ^^^ t.2.1) || k.val == (t.1 ^^^ t.2.2) ||
       k.val == (t.2.1 ^^^ t.2.2) || k.val == (t.1 ^^^ t.2.1 ^^^ t.2.2)) =
        (((fortyEightPlaneMasks.getD idx.val 0 >>> k.val) &&& 1) == 1) := by decide

private lemma fortyEightNonFocalGenerators_lt64 :
    ∀ idx : Fin 45,
      let t := fortyEightNonFocalGenerators.getD idx.val (0, 0, 0)
      t.1 < 64 ∧ t.2.1 < 64 ∧ t.2.2 < 64 := by decide

private lemma vecToBit6_inj (x y : Fin 6 → ZMod 2) (h : vecToBit6 x = vecToBit6 y) : x = y := by
  have hx := vecToBit6_roundtrip.1 x
  have hy := vecToBit6_roundtrip.1 y
  rw [h] at hx
  exact hx.symm.trans hy

lemma mem_fortyEightBlock_iff (idx : Fin 45) (x : Fin 6 → ZMod 2) :
    x ∈ fortyEightBlock idx ↔
      ((fortyEightPlaneMasks.getD idx.val 0 >>> vecToBit6 x) &&& 1) = 1 := by
  dsimp [fortyEightBlock]
  rw [mem_span_triple_zmod2]
  have hlt := fortyEightNonFocalGenerators_lt64 idx
  set t := fortyEightNonFocalGenerators.getD idx.val (0, 0, 0)
  have h1 : vecToBit6 (bit6ToVec t.1) = t.1 := vecToBit6_roundtrip.2 ⟨t.1, hlt.1⟩
  have h2 : vecToBit6 (bit6ToVec t.2.1) = t.2.1 := vecToBit6_roundtrip.2 ⟨t.2.1, hlt.2.1⟩
  have h3 : vecToBit6 (bit6ToVec t.2.2) = t.2.2 := vecToBit6_roundtrip.2 ⟨t.2.2, hlt.2.2⟩
  have hinj : ∀ y : Fin 6 → ZMod 2, x = y ↔ vecToBit6 x = vecToBit6 y :=
    fun y => ⟨fun h => h ▸ rfl, vecToBit6_inj x y⟩
  rw [hinj 0, hinj (bit6ToVec t.1), hinj (bit6ToVec t.2.1), hinj (bit6ToVec t.2.2),
    hinj (bit6ToVec t.1 + bit6ToVec t.2.1), hinj (bit6ToVec t.1 + bit6ToVec t.2.2),
    hinj (bit6ToVec t.2.1 + bit6ToVec t.2.2),
    hinj (bit6ToVec t.1 + bit6ToVec t.2.1 + bit6ToVec t.2.2)]
  simp only [vecToBit6_zero, vecToBit6_add, h1, h2, h3]
  have hnat := fortyEightBlock_mask_nat idx ⟨vecToBit6 x, vecToBit6_lt64 x⟩
  dsimp only at hnat
  have hiff : (((((((vecToBit6 x = 0 ∨ vecToBit6 x = t.1) ∨ vecToBit6 x = t.2.1) ∨
      vecToBit6 x = t.2.2) ∨ vecToBit6 x = t.1 ^^^ t.2.1) ∨ vecToBit6 x = t.1 ^^^ t.2.2) ∨
      vecToBit6 x = t.2.1 ^^^ t.2.2) ∨ vecToBit6 x = t.1 ^^^ t.2.1 ^^^ t.2.2) ↔
      ((fortyEightPlaneMasks.getD idx.val 0 >>> vecToBit6 x) &&& 1) = 1 := by
    have heq := congrArg (· = true) hnat
    simp only [Bool.or_eq_true, beq_iff_eq] at heq
    exact heq ▸ Iff.rfl
  tauto

private lemma fortyEightMasks_distinct :
    ∀ i j : Fin 45, i ≠ j →
      fortyEightPlaneMasks.getD i.val 0 ≠ fortyEightPlaneMasks.getD j.val 0 := by decide

private lemma fortyEightMasks_card_seven :
    ∀ idx : Fin 45,
      ((Finset.univ.erase (0 : Fin 6 → ZMod 2)).filter (fun x =>
        ((fortyEightPlaneMasks.getD idx.val 0 >>> vecToBit6 x) &&& 1) == 1)).card = 7 := by decide

private lemma fortyEightMasks_inter_le_one :
    ∀ i j : Fin 45, i ≠ j →
      ((Finset.univ.erase (0 : Fin 6 → ZMod 2)).filter (fun x =>
        (((fortyEightPlaneMasks.getD i.val 0 >>> vecToBit6 x) &&& 1) == 1) &&
        (((fortyEightPlaneMasks.getD j.val 0 >>> vecToBit6 x) &&& 1) == 1))).card ≤ 1 := by decide

private lemma fortyEightMasks_deg_five :
    ∀ x : Fin 6 → ZMod 2, x ≠ 0 →
      ((Finset.univ : Finset (Fin 45)).filter (fun idx =>
        ((fortyEightPlaneMasks.getD idx.val 0 >>> vecToBit6 x) &&& 1) == 1)).card = 5 := by decide

lemma fortyEightBlock_injective : Function.Injective fortyEightBlock := by
  intro i j hij
  by_contra hne
  have hmask_ne := fortyEightMasks_distinct i j hne
  apply hmask_ne
  have hlt : ∀ k : Fin 45, fortyEightPlaneMasks.getD k.val 0 < 2 ^ 64 := by decide
  have htb : ∀ m b : Nat, m.testBit b = (((m >>> b) &&& 1) == 1) := by
    intro m b
    simp only [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
    have hm : (m >>> b) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h01 : (m >>> b) % 2 = 0 ∨ (m >>> b) % 2 = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 64
  · let x := bit6ToVec b
    have hxb : vecToBit6 x = b := vecToBit6_roundtrip.2 ⟨b, hb⟩
    have hm1 := mem_fortyEightBlock_iff i x
    have hm2 := mem_fortyEightBlock_iff j x
    rw [hij, hxb] at hm1
    rw [hxb] at hm2
    rw [htb, htb]
    by_cases hmem : x ∈ fortyEightBlock j
    · rw [beq_iff_eq.mpr (hm1.mp hmem), beq_iff_eq.mpr (hm2.mp hmem)]
    · have h01 : (((fortyEightPlaneMasks.getD i.val 0 >>> b) &&& 1) == 1) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hmem (hm1.mpr h))
      have h02 : (((fortyEightPlaneMasks.getD j.val 0 >>> b) &&& 1) == 1) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hmem (hm2.mpr h))
      rw [h01, h02]
  · have h1 : fortyEightPlaneMasks.getD i.val 0 < 2 ^ b :=
      lt_of_lt_of_le (hlt i) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : fortyEightPlaneMasks.getD j.val 0 < 2 ^ b :=
      lt_of_lt_of_le (hlt j) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Explicit `HyperplaneSection (Fin 6 → ZMod 2)` from Kurz Appendix B. -/
noncomputable def fortyEightHyperplaneSection : HyperplaneSection (Fin 6 → ZMod 2) where
  dim_eq_six := Module.finrank_fin_fun (ZMod 2)
  blocks := (Finset.univ : Finset (Fin 45)).image fortyEightBlock
  block_finrank := by
    intro B hB
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hB
    have hc := card_submodule_nonzero (fortyEightBlock idx)
    have h7 := fortyEightMasks_card_seven idx
    have heq :
        (Finset.univ.erase (0 : Fin 6 → ZMod 2)).filter (· ∈ fortyEightBlock idx) =
          (Finset.univ.erase (0 : Fin 6 → ZMod 2)).filter (fun x =>
            ((fortyEightPlaneMasks.getD idx.val 0 >>> vecToBit6 x) &&& 1) == 1) := by
      ext x
      simp [mem_fortyEightBlock_iff]
    rw [heq, h7] at hc
    have h8 : 2 ^ Module.finrank (ZMod 2) (fortyEightBlock idx) = 2 ^ 3 := by omega
    exact Nat.pow_right_injective (by decide : 1 < 2) h8
  line_at_most_one_block := by
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB₂
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have hle1 := fortyEightMasks_inter_le_one i j hij
    have heq :
        (Finset.univ.erase (0 : Fin 6 → ZMod 2)).filter
            (· ∈ (fortyEightBlock i ⊓ fortyEightBlock j : Submodule (ZMod 2) (Fin 6 → ZMod 2))) =
          (Finset.univ.erase (0 : Fin 6 → ZMod 2)).filter (fun x =>
            (((fortyEightPlaneMasks.getD i.val 0 >>> vecToBit6 x) &&& 1) == 1) &&
            (((fortyEightPlaneMasks.getD j.val 0 >>> vecToBit6 x) &&& 1) == 1)) := by
      ext x
      simp [Submodule.mem_inf, mem_fortyEightBlock_iff]
    have hc := card_submodule_nonzero (fortyEightBlock i ⊓ fortyEightBlock j)
    rw [heq] at hc
    rw [hc] at hle1
    have hpow : 2 ^ Module.finrank (ZMod 2)
        (fortyEightBlock i ⊓ fortyEightBlock j : Submodule (ZMod 2) (Fin 6 → ZMod 2)) ≤ 2 ^ 1 := by
      omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  five_blocks_through_point := by
    intro p hp0
    have h5 := fortyEightMasks_deg_five p hp0
    rw [← h5]
    symm
    apply Finset.card_bij (fun idx _ => fortyEightBlock idx)
    · intro idx hidx
      have hm := (Finset.mem_filter.mp hidx).2
      rw [beq_iff_eq] at hm
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ idx), (mem_fortyEightBlock_iff idx p).mpr hm⟩
    · intro i₁ _ i₂ _ heq
      exact fortyEightBlock_injective heq
    · intro B hB
      obtain ⟨hBimg, hpB⟩ := Finset.mem_filter.mp hB
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hBimg
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ?_⟩, rfl⟩
      rw [beq_iff_eq]
      exact (mem_fortyEightBlock_iff idx p).mp hpB

def isFocalBitOfFortyEight (pBit : Nat) : Bool :=
  let unionM := fortyEightPlaneMasks.foldl (fun acc m =>
    if ((m >>> pBit) &&& 1) == 1 then acc ||| m else acc) 0
  (List.range 63).any (fun k =>
    let f := k + 1
    (unionM &&& dualOutMask6 f) == 0)

private lemma fortyEight_focalBit_count :
    ((Finset.univ.erase (0 : Fin 6 → ZMod 2)).filter
      (fun p => isFocalBitOfFortyEight (vecToBit6 p))).card = 15 := by decide

private lemma unionM_spec_bool :
    (List.range 64).all (fun pBit =>
      let unionM := fortyEightPlaneMasks.foldl (fun acc m =>
        if ((m >>> pBit) &&& 1) == 1 then acc ||| m else acc) 0
      (List.range 64).all (fun y =>
        (((unionM >>> y) &&& 1) == 1) ==
          (List.range 45).any (fun idx =>
            (((fortyEightPlaneMasks.getD idx 0 >>> pBit) &&& 1) == 1) &&
            (((fortyEightPlaneMasks.getD idx 0 >>> y) &&& 1) == 1)))) = true := by decide

private lemma unionM_disjoint_dual_bool :
    (List.range 64).all (fun pBit =>
      let unionM := fortyEightPlaneMasks.foldl (fun acc m =>
        if ((m >>> pBit) &&& 1) == 1 then acc ||| m else acc) 0
      (List.range 63).all (fun k =>
        let f := k + 1
        ((unionM &&& dualOutMask6 f) == 0) ==
          (List.range 64).all (fun y =>
            if ((unionM >>> y) &&& 1) == 1 then
              bitParity6 (y &&& f) == 0
            else true))) = true := by decide

private lemma isFocalBit_iff_exists_dual :
    ∀ p : Fin 6 → ZMod 2, p ≠ 0 →
      (isFocalBitOfFortyEight (vecToBit6 p) = true ↔
        ∃ u : Fin 6 → ZMod 2, u ≠ 0 ∧
          ∀ idx : Fin 45,
            ((fortyEightPlaneMasks.getD idx.val 0 >>> vecToBit6 p) &&& 1) = 1 →
            ∀ y : Fin 6 → ZMod 2,
              ((fortyEightPlaneMasks.getD idx.val 0 >>> vecToBit6 y) &&& 1) = 1 →
              bitParity6 (vecToBit6 y &&& vecToBit6 u) = 0) := by
  intro p _hp0
  dsimp [isFocalBitOfFortyEight]
  set pBit := vecToBit6 p
  have hp_mem : pBit ∈ List.range 64 := List.mem_range.mpr (vecToBit6_lt64 p)
  set unionM := fortyEightPlaneMasks.foldl (fun acc m =>
    if ((m >>> pBit) &&& 1) == 1 then acc ||| m else acc) 0
  have hunion_p := List.all_eq_true.mp unionM_spec_bool pBit hp_mem
  have hdisj_p := List.all_eq_true.mp unionM_disjoint_dual_bool pBit hp_mem
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hzero⟩
    have hk_lt : k < 63 := List.mem_range.mp hk
    have hdisj_k := List.all_eq_true.mp hdisj_p k hk
    rw [beq_iff_eq] at hdisj_k
    rw [hdisj_k] at hzero
    refine ⟨bit6ToVec (k + 1), ?_, ?_⟩
    · intro h0
      have hvb : vecToBit6 (bit6ToVec (k + 1)) = k + 1 := vecToBit6_roundtrip.2 ⟨k + 1, by omega⟩
      rw [h0, vecToBit6_zero] at hvb
      omega
    · intro idx hidx y hy
      have hu_eq : vecToBit6 (bit6ToVec (k + 1)) = k + 1 := vecToBit6_roundtrip.2 ⟨k + 1, by omega⟩
      rw [hu_eq]
      have hy_mem : vecToBit6 y ∈ List.range 64 := List.mem_range.mpr (vecToBit6_lt64 y)
      have hunion_y := List.all_eq_true.mp hunion_p (vecToBit6 y) hy_mem
      rw [beq_iff_eq] at hunion_y
      have hidx_any : ((List.range 45).any (fun j =>
          (((fortyEightPlaneMasks.getD j 0 >>> pBit) &&& 1) == 1) &&
          (((fortyEightPlaneMasks.getD j 0 >>> vecToBit6 y) &&& 1) == 1))) = true := by
        rw [List.any_eq_true]
        refine ⟨idx.val, List.mem_range.mpr idx.isLt, ?_⟩
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
        exact ⟨hidx, hy⟩
      have hy_u : (((fortyEightPlaneMasks.foldl (fun acc m =>
          if ((m >>> pBit) &&& 1) == 1 then acc ||| m else acc) 0 >>> vecToBit6 y) &&& 1) == 1) = true := by
        rw [hunion_y]
        exact hidx_any
      have hz_y := List.all_eq_true.mp hzero (vecToBit6 y) hy_mem
      split_ifs at hz_y
      rw [beq_iff_eq] at hz_y
      exact hz_y
  · rintro ⟨u, hu0, hall⟩
    have hu_pos : 0 < vecToBit6 u := by
      rcases Nat.eq_zero_or_pos (vecToBit6 u) with h0 | hpos
      · exact absurd (vecToBit6_inj u 0 (h0.trans vecToBit6_zero.symm)) hu0
      · exact hpos
    have hu_lt : vecToBit6 u < 64 := vecToBit6_lt64 u
    have hk_mem : vecToBit6 u - 1 ∈ List.range 63 := List.mem_range.mpr (by omega)
    refine ⟨vecToBit6 u - 1, hk_mem, ?_⟩
    have hdisj_k := List.all_eq_true.mp hdisj_p (vecToBit6 u - 1) hk_mem
    rw [beq_iff_eq] at hdisj_k
    rw [hdisj_k, List.all_eq_true]
    have hsub : vecToBit6 u - 1 + 1 = vecToBit6 u := by omega
    intro yBit hy_mem
    have hy_lt : yBit < 64 := List.mem_range.mp hy_mem
    split_ifs with hy_u
    · rw [hsub, beq_iff_eq]
      have hunion_y := List.all_eq_true.mp hunion_p yBit hy_mem
      rw [beq_iff_eq] at hunion_y
      rw [hunion_y, List.any_eq_true] at hy_u
      obtain ⟨idx, hidx_mem, hboth⟩ := hy_u
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hboth
      have hidx_lt : idx < 45 := List.mem_range.mp hidx_mem
      have hy_vec : vecToBit6 (bit6ToVec yBit) = yBit := vecToBit6_roundtrip.2 ⟨yBit, hy_lt⟩
      have hpar0 := hall ⟨idx, hidx_lt⟩ hboth.1 (bit6ToVec yBit) (by rw [hy_vec]; exact hboth.2)
      rw [hy_vec] at hpar0
      exact hpar0
    · rfl

/-- Every `5`-subspace of `Fin 6 → ZMod 2` is the kernel `{x | ∑ i, u i * x i = 0}` of a nonzero
vector `u : Fin 6 → ZMod 2`, and conversely. -/
lemma five_subspace_fin6_iff_exists_dual (F : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    Module.finrank (ZMod 2) F = 5 ↔
      ∃ u : Fin 6 → ZMod 2, u ≠ 0 ∧
        ∀ x : Fin 6 → ZMod 2, x ∈ F ↔ ∑ i : Fin 6, u i * x i = 0 := by
  have hdim6 : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 :=
    Module.finrank_fin_fun (ZMod 2)
  constructor
  · intro hF5
    have hQ1 : Module.finrank (ZMod 2) ((Fin 6 → ZMod 2) ⧸ F) = 1 := by
      have hq := Submodule.finrank_quotient_add_finrank F
      omega
    have hQ_card : Fintype.card ((Fin 6 → ZMod 2) ⧸ F) = 2 := by
      rw [card_eq_two_pow_finrank _, hQ1, pow_one]
    have hQ_nt : Nontrivial ((Fin 6 → ZMod 2) ⧸ F) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨q₀, hq₀⟩ := exists_ne (0 : (Fin 6 → ZMod 2) ⧸ F)
    have hspan_top : Submodule.span (ZMod 2) ({q₀} : Set ((Fin 6 → ZMod 2) ⧸ F)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hq₀, hQ1]
    let e : (ZMod 2) ≃ₗ[ZMod 2] ((Fin 6 → ZMod 2) ⧸ F) :=
      (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ q₀ hq₀).trans
        (LinearEquiv.ofTop _ hspan_top)
    let φ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := e.symm.toLinearMap.comp (Submodule.mkQ F)
    let u : Fin 6 → ZMod 2 := fun i => φ (Pi.single i 1)
    have hφ_eq : ∀ x : Fin 6 → ZMod 2, φ x = ∑ i : Fin 6, u i * x i := by
      intro x
      have hx_sum : x = ∑ i : Fin 6, x i • Pi.single i (1 : ZMod 2) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hx_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨u, ?_, ?_⟩
    · intro hu0
      obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective F q₀
      have hw : φ w₀ = 0 := by
        rw [hφ_eq, hu0]
        simp
      have hmk0 : Submodule.mkQ F w₀ = 0 := (LinearEquiv.map_eq_zero_iff e.symm).mp hw
      exact hq₀ hmk0
    · intro x
      rw [← hφ_eq]
      simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · rintro ⟨u, hu0, hker⟩
    let φ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ i : Fin 6, u i * x i
        map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring }
    have hF_eq : F = LinearMap.ker φ := by
      ext x
      exact hker x
    obtain ⟨i₀, hui₀⟩ : ∃ i : Fin 6, u i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu0 (funext hall)
    have hsurj : Function.Surjective φ := by
      intro c
      rcases zmod2_smul_cases c with rfl | rfl
      · exact ⟨0, map_zero φ⟩
      · refine ⟨Pi.single i₀ 1, ?_⟩
        dsimp [φ]
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rcases zmod2_smul_cases (u i₀) with h0 | h1
        · exact absurd h0 hui₀
        · exact h1
    have hrng : Module.finrank (ZMod 2) (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
      exact Module.finrank_self (ZMod 2)
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrng, hdim6, ← hF_eq] at hrn
    omega

/-- **Sharpness Theorem for Problem 8.2 (Kurz Appendix B)**:
`fortyEightHyperplaneSection` is a hyperplane section on `Fin 6 → ZMod 2` with exactly `15`
`β`-flats and `48` non-focal points. -/
theorem fortyEightHyperplaneSection_betaFlats_and_nonFocalPoints :
    (betaFlats fortyEightHyperplaneSection).card = 15 ∧
    (nonFocalPoints fortyEightHyperplaneSection).card = 48 := by
  have hfocal :
      focalPoints fortyEightHyperplaneSection =
        (Finset.univ.erase (0 : Fin 6 → ZMod 2)).filter
          (fun p => isFocalBitOfFortyEight (vecToBit6 p)) := by
    ext p
    simp only [focalPoints, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hp0 : p = 0
    · simp [hp0]
    · simp only [ne_eq, hp0, not_false_eq_true, true_and]
      rw [isFocalBit_iff_exists_dual p hp0]
      constructor
      · rintro ⟨F, hβ⟩
        rw [isBetaFlatWithFocus_iff_blocks_through_le] at hβ
        obtain ⟨hF5, _, hall_le⟩ := hβ
        obtain ⟨u, hu0, hker⟩ := (five_subspace_fin6_iff_exists_dual F).mp hF5
        refine ⟨u, hu0, ?_⟩
        intro idx hidx_p y hy
        have hBk : fortyEightBlock idx ∈ fortyEightHyperplaneSection.blocks :=
          Finset.mem_image_of_mem _ (Finset.mem_univ idx)
        have hpB : p ∈ fortyEightBlock idx := (mem_fortyEightBlock_iff idx p).mpr hidx_p
        have hyB : y ∈ fortyEightBlock idx := (mem_fortyEightBlock_iff idx y).mpr hy
        have hyF : y ∈ F := hall_le (fortyEightBlock idx) hBk hpB hyB
        have hdot0 : ∑ i : Fin 6, u i * y i = 0 := (hker y).mp hyF
        have hpar := bitParity6_eq_dot u y
        simp only [hdot0, decide_true, beq_iff_eq] at hpar
        exact hpar
      · rintro ⟨u, hu0, hall_u⟩
        let φ_u : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
            { toFun := fun x => ∑ i : Fin 6, u i * x i
              map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
              map_smul' := fun c x => by
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                ring }
        let F : Submodule (ZMod 2) (Fin 6 → ZMod 2) := LinearMap.ker φ_u
        have hF5 : Module.finrank (ZMod 2) F = 5 :=
          (five_subspace_fin6_iff_exists_dual F).mpr ⟨u, hu0, fun _ => Iff.rfl⟩
        refine ⟨F, (isBetaFlatWithFocus_iff_blocks_through_le _ F p).mpr ⟨hF5, hp0, ?_⟩⟩
        intro B hBk hpB
        obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hBk
        intro y hyB
        have hpar0 := hall_u idx ((mem_fortyEightBlock_iff idx p).mp hpB)
          y ((mem_fortyEightBlock_iff idx y).mp hyB)
        have hpar := bitParity6_eq_dot u y
        rw [hpar0] at hpar
        simpa [F, φ_u] using of_decide_eq_true hpar.symm
  have h15 : (focalPoints fortyEightHyperplaneSection).card = 15 := by
    rw [hfocal, fortyEight_focalBit_count]
  have hβ15 : (betaFlats fortyEightHyperplaneSection).card = 15 := by
    rw [card_betaFlats_eq_card_focalPoints, h15]
  have hsum := card_nonFocalPoints_add_card_betaFlats fortyEightHyperplaneSection
  exact ⟨hβ15, by omega⟩

end TruthMines.BinaryQFanoAlphaBounds
