module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Statements for Hyperplane Sections and `α`-Points of Binary `q`-Fano Designs

Defines binary line spreads (`IsLineSpread`, `IsGeometricLineSpread`), binary `q`-analogues of the
Fano plane (`BinaryQFanoDesign`, `derivedSpread`, `IsAlphaPoint`, `alphaPoints`, `nonAlphaPoints`,
`IsDesignBetaFlat`), hyperplane sections (`HyperplaneSection`, `IsBetaFlatWithFocus`, `IsBetaFlat`,
`betaFlats`, `nonBetaFlats`, `focalPoints`, `nonFocalPoints`), alternating `(ZMod 2)`-bilinear
forms (`AltForm`), and the marked-star reduction interface (`AnchoredStars.Coord`,
`AnchoredStars.left`, `AnchoredStars.right`, `AnchoredStars.Star`, `AnchoredStars.StarBounds`),
together with the settled unconditional and conditional headline claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BinaryQFanoAlphaBounds

open scoped BigOperators
open Classical

noncomputable instance instFintypeSubmoduleZMod2 {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] : Fintype (Submodule (ZMod 2) W) :=
  Fintype.ofInjective (fun U : Submodule (ZMod 2) W => (U : Set W)) SetLike.coe_injective

noncomputable instance instFintypeLinearMapZMod2 {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] : Fintype (W →ₗ[ZMod 2] ZMod 2) :=
  Fintype.ofInjective (fun f : W →ₗ[ZMod 2] ZMod 2 => (f : W → ZMod 2)) DFunLike.coe_injective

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
  dim_eq_7 : Module.finrank (ZMod 2) V₇ = 7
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
  dim_eq_6 : Module.finrank (ZMod 2) H = 6
  blocks : Finset (Submodule (ZMod 2) H)
  block_finrank : ∀ B ∈ blocks, Module.finrank (ZMod 2) B = 3
  line_at_most_one_block :
    ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ →
      Module.finrank (ZMod 2) (B₁ ⊓ B₂ : Submodule (ZMod 2) H) ≤ 1
  five_blocks_through_point :
    ∀ p : H, p ≠ 0 → (blocks.filter (fun B => p ∈ B)).card = 5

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

/-- An alternating `(ZMod 2)`-bilinear form `ω : W →ₗ (W →ₗ ZMod 2)` (`ω u u = 0`). -/
structure AltForm (W : Type*) [AddCommGroup W] [Module (ZMod 2) W] where
  toFun : W →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2)
  alt : ∀ w : W, toFun w w = 0

namespace AnchoredStars

abbrev Coord := ZMod 2 × ZMod 2 × (Fin 4 → ZMod 2)

def left : Coord := (1, 0, 0)
def right : Coord := (0, 1, 0)

/-- The five planes at `x` fit in the kernel of the nonzero row `f`. -/
def Star (K : HyperplaneSection Coord) (x : Coord) (f : Coord →ₗ[ZMod 2] ZMod 2) : Prop :=
  x ≠ 0 ∧ f ≠ 0 ∧ ∀ B ∈ K.blocks, x ∈ B → B ≤ LinearMap.ker f

/-- Finite certificate interface characterizing the maximum number of `β`-flats in a hyperplane
section of `PG(5, 2)`. -/
def StarBounds : Prop :=
  ∀ (K : HyperplaneSection Coord) (A : Finset Coord)
    (f : Coord → (Coord →ₗ[ZMod 2] ZMod 2)),
    12 ≤ A.card → left ∈ A → right ∈ A →
    (∀ x, f left x = x.2.1) → (∀ x, f right x = x.1) →
    Set.InjOn f (A : Set Coord) →
    (∀ x ∈ A, Star K x (f x)) →
    (let F := Submodule.span (ZMod 2) (A : Set Coord)
     ∃ ω : AltForm F, ∀ x (hx : x ∈ A) (y : F),
       ω.toFun ⟨x, Submodule.subset_span hx⟩ y = f x y) →
    A.card ≤ 15 ∧ Submodule.span (ZMod 2) (A : Set Coord) ≠ ⊤

end AnchoredStars

/-- **Advances on Kurz (2026) Problems 8.1 and 8.2 for Hyperplane Sections in `PG(5, 2)`**:
every hyperplane section `𝒦` on a `6`-dimensional `𝔽_2`-vector space `H` has at least `44`
non-focal points and at most `19` `β`-flats, has at least `45` non-focal points and at most `18`
`β`-flats whenever its focal points do not span `H`, and there exists an explicit hyperplane
section on `Fin 6 → ZMod 2` attaining `15` `β`-flats and `48` non-focal points. -/
def Claim.hyperplaneSectionNonFocal44AndBetaFlat19Bound.{u} : Prop :=
  (∀ (H : Type u) [AddCommGroup H] [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H),
    44 ≤ (nonFocalPoints 𝒦).card ∧
    (betaFlats 𝒦).card ≤ 19 ∧
    44 ≤ (nonBetaFlats 𝒦).card) ∧
  (∀ (H : Type u) [AddCommGroup H] [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H),
    Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H) ≠ ⊤ →
    45 ≤ (nonFocalPoints 𝒦).card ∧ (betaFlats 𝒦).card ≤ 18) ∧
  (∃ 𝒦 : HyperplaneSection (Fin 6 → ZMod 2),
    (betaFlats 𝒦).card = 15 ∧ (nonFocalPoints 𝒦).card = 48)

/-- **Improved Global `α`-Point, Non-`α`-Point, and `β`-Flat Bounds for Binary `q`-Fano Designs
(`2-(7, 3, 1)_2`)**:
every binary `q`-analogue of the Fano plane `𝒟 : BinaryQFanoDesign V₇` has at least `44`
non-`α`-points and at most `19` `α`-points in every hyperplane `H` (`dim H = 6`), at least `92`
non-`α`-points and at most `35` `α`-points globally, and at least `1863` five-subspaces that are
not design `β`-flats (at most `804` design `β`-flats). -/
def Claim.binaryQFanoAlpha35AndNonAlpha92Bound.{u} : Prop :=
  ∀ (V₇ : Type u) [AddCommGroup V₇] [Module (ZMod 2) V₇] [Fintype V₇] [DecidableEq V₇]
    (𝒟 : BinaryQFanoDesign V₇),
    (∀ H : Submodule (ZMod 2) V₇,
      Module.finrank (ZMod 2) H = 6 →
      44 ≤ ((nonAlphaPoints 𝒟).filter (· ∈ H)).card ∧
      ((alphaPoints 𝒟).filter (· ∈ H)).card ≤ 19) ∧
    92 ≤ (nonAlphaPoints 𝒟).card ∧
    (alphaPoints 𝒟).card ≤ 35 ∧
    1863 ≤ (Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ =>
      Module.finrank (ZMod 2) F = 5 ∧ ¬ IsDesignBetaFlat 𝒟 F)).card ∧
    (Finset.univ.filter (fun F : Submodule (ZMod 2) V₇ =>
      IsDesignBetaFlat 𝒟 F)).card ≤ 804

/-- **Conditional Exclusion of `16` `β`-Flats from `AnchoredStars.StarBounds`**:
assuming the finite marked-star assertion `AnchoredStars.StarBounds`, no hyperplane section in
`PG(5, 2)` has `16` or more `β`-flats. -/
def Claim.no16BetaFlatsOfStarBounds : Prop :=
  AnchoredStars.StarBounds →
    ¬ ∃ 𝒦 : HyperplaneSection (Fin 6 → ZMod 2), 16 ≤ (betaFlats 𝒦).card

/-- **Conditional Sharp Global `2-(7, 3, 1)_2` Bounds from `AnchoredStars.StarBounds`**:
assuming `AnchoredStars.StarBounds`, every `BinaryQFanoDesign V` has at least `48` non-`α`-points
and at most `15` `α`-points in every hyperplane, at least `108` non-`α`-points and at most `19`
`α`-points globally, and at least `2032` non-`β`-flats (at most `635` design `β`-flats). -/
def Claim.globalBoundsOfStarBounds.{u} : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (𝒟 : BinaryQFanoDesign V),
    AnchoredStars.StarBounds →
      (∀ H : Submodule (ZMod 2) V, Module.finrank (ZMod 2) H = 6 →
        48 ≤ ((nonAlphaPoints 𝒟).filter (· ∈ H)).card ∧
        ((alphaPoints 𝒟).filter (· ∈ H)).card ≤ 15) ∧
      108 ≤ (nonAlphaPoints 𝒟).card ∧
      (alphaPoints 𝒟).card ≤ 19 ∧
      2032 ≤ (Finset.univ.filter (fun F : Submodule (ZMod 2) V =>
        Module.finrank (ZMod 2) F = 5 ∧ ¬ IsDesignBetaFlat 𝒟 F)).card ∧
      (Finset.univ.filter (fun F : Submodule (ZMod 2) V => IsDesignBetaFlat 𝒟 F)).card ≤ 635

end TruthMines.Results.BinaryQFanoAlphaBounds
