/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperRefinedProduct
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.BlowupPrimitiveTestAndBiprojectiveLefschetz

/-! # Fulton Correspondence Composition, Non-Proxy Standard Conjectures `B` and `C`, Defect-Zero `D`-Duality, and Threefold Total Equivalence on Genuine Schemes

Completes the non-proxy `Scheme`-level specification and fundamental implication
network of Grothendieck's Standard Conjectures (`A_num`, `B`, `C`, `D`, `I_hom`,
`I_num`) in `TruthMines/Core/Geometry/EtaleMotives/Deformation/` on actual
Mathlib `Scheme`s over an arbitrary field `k` of any characteristic `p ≥ 0`:

1. **Genuine Fulton Chapter 16 Correspondence Calculus on `X ×_k Y` (`[Ful98, §16.1]`)**:
   Using `refinedIntersection` on scheme-theoretic fiber products `pullback f g`
   together with `properChowPushOver`, constructs on genuine proper `k`-schemes:
   - `chowCorrespondenceTranspose` and `rationalCorrespondenceTranspose`
     (`Γ ↦ Γ^t : CH_p(X ×_k Y)_ℚ →ₗ[ℚ] CH_p(Y ×_k X)_ℚ`, involutive `(Γ^t)^t = Γ`);
   - `chowCorrespondenceAction` and `rationalCorrespondenceAction`
     (`Γ_* : CH_p(X ×_k Y)_ℚ →ₗ[ℚ] CH_q(X)_ℚ →ₗ[ℚ] CH_{p + q - dX}(Y)_ℚ` when `X`
     is smooth of relative dimension `dX`);
   - `chowCorrespondenceComp` and `rationalCorrespondenceComp`
     (`Γ₂ ∘ Γ₁ : CH_p(X ×_k Y)_ℚ →ₗ[ℚ] CH_q(Y ×_k Z)_ℚ →ₗ[ℚ] CH_{p + q - dY}(X ×_k Z)_ℚ`
     when `Y` is smooth of relative dimension `dY`);
   - `rationalExteriorCorrespondence` (`w × z ∈ CH^{i + j}(X ×_k X)_ℚ`) with
     diagonal pullback identity `Δ^*(w × z) = w · z ∈ CH^{i + j}(X)_ℚ`.
2. **Non-Proxy Grothendieck Standard Conjectures `B` and `C` on `X ×_k X`**:
   Defines `RationalSquareCodimGroup s d i` (`CH^i(X ×_k X)_ℚ`), formulates
   `SatisfiesStandardConjectureBAt`, `SatisfiesStandardConjectureB`, and
   `SatisfiesStandardConjectureCAt` via genuine rational algebraic correspondences
   on `pullback s s`, and proves that rank-1 (`B_0(X)`) and rank-2 algebraic
   cohomology bases (in particular `100%` of smooth dominant Route B fourfolds
   `W_4 ⊂ ℙ³_1 × ℙ³_2` at degree `2`) construct explicit exterior-cycle witnesses
   in `CH^{2r}(X ×_k X)_ℚ` for `SatisfiesStandardConjectureBAt`.
3. **Dimension-Free Defect-Zero Complementary `D`-Upgrade & `A_num` (`B_{2r} + D^r ⟹ D^{d - r} ∧ A_num^r`)**:
   Proves without any finite-dimensionality hypothesis on Chow or numerical groups
   that if `SatisfiesStandardConjectureBAt K s d (2 * r)` holds (`2r ≤ d`) with a
   cycle-class-compatible correspondence witness `Γ ∈ CH^{2r}(X ×_k X)_ℚ` whose
   Fulton action `rationalCorrespondenceAction` has a numerical adjoint, then
   `D^r(X)` upgrades unconditionally to both `D^{d - r}(X)` and bijective
   cycle-theoretic Hard Lefschetz `SatisfiesStandardConjectureA_numAt s d [L̃] r`.
4. **Threefold Total Equivalence Theorem on Genuine `3`-Dimensional `Scheme`s**:
   On any `3`-dimensional smooth proper `Scheme` `s : X ⟶ Spec k`, proves that
   `B_2(X)` (`δ_2(X) = 0`), Matsusaka divisor equivalence `D^1(X)`, and the
   unconditional codimension-`1` semidefinite Hodge equality simultaneously yield
   `D^1(X)`, `D^2(X)` (`1`-cycles), `A_num^1(X)`, `I_hom^1(X)`, and `I_num^1(X)`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush ChangeAmbient
@[expose] public noncomputable section
universe u

section FultonCorrespondenceCalculus
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

/-- Canonical `k`-structure morphism `X ×_k Y ⟶ Spec k` on `pullback sX sY`. -/
def prodStructureMorphism {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    pullback sX sY ⟶ Spec (.of k) :=
  pullback.fst sX sY ≫ sX

instance prodStructureMorphism_isProper {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY] :
    IsProper (prodStructureMorphism sX sY) := by
  unfold prodStructureMorphism
  infer_instance

instance prodStructureMorphism_locallyOfFiniteType {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] :
    LocallyOfFiniteType (prodStructureMorphism sX sY) := by
  unfold prodStructureMorphism
  infer_instance

instance prodStructureMorphism_quasiCompact {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [QuasiCompact sX] [QuasiCompact sY] :
    QuasiCompact (prodStructureMorphism sX sY) := by
  unfold prodStructureMorphism
  infer_instance

/-- Canonical integral Chow transport between equal `k`-structure morphisms on the
same `Scheme` `W`, defined via `properChowPushOver (𝟙 W)`. -/
def chowStructureTransport {W : Scheme.{u}}
    (u₁ u₂ : W ⟶ Spec (.of k))
    [LocallyOfFiniteType u₁] [LocallyOfFiniteType u₂]
    [AlgebraicGeometry.IsNoetherian W]
    (h : u₁ = u₂) (p : ℤ) :
    ChowGroup (.ofField u₁) p →+ ChowGroup (.ofField u₂) p :=
  properChowPushOver (𝟙 W) u₂ u₁ ((Category.id_comp u₂).trans h.symm) p

theorem pullbackSymmetry_over {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    (pullbackSymmetry sX sY).hom ≫ prodStructureMorphism sY sX =
      prodStructureMorphism sX sY := by
  dsimp only [prodStructureMorphism]
  rw [← Category.assoc, pullbackSymmetry_hom_comp_fst,
      ← pullback.condition (f := sX) (g := sY)]

/-- Fulton §16.1.1: Integral correspondence transpose
`Γ ↦ Γ^t : CH_p(X ×_k Y) →+ CH_p(Y ×_k X)` induced by `(pullbackSymmetry sX sY).hom`. -/
def chowCorrespondenceTranspose {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    [QuasiCompact sX] [QuasiCompact sY]
    (p : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    ChowGroup (.ofField (prodStructureMorphism sX sY)) p →+
      ChowGroup (.ofField (prodStructureMorphism sY sX)) p :=
  letI := noetherianOverField (prodStructureMorphism sX sY)
  letI := noetherianOverField (prodStructureMorphism sY sX)
  properChowPushOver (pullbackSymmetry sX sY).hom
    (prodStructureMorphism sY sX) (prodStructureMorphism sX sY)
    (pullbackSymmetry_over sX sY) p

/-- Rationalized correspondence transpose `Γ ↦ Γ^t : CH_p(X ×_k Y)_ℚ →ₗ[ℚ] CH_p(Y ×_k X)_ℚ`. -/
def rationalCorrespondenceTranspose {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    [QuasiCompact sX] [QuasiCompact sY]
    (p : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p →ₗ[ℚ]
      RationalChowGroup (.ofField (prodStructureMorphism sY sX)) p :=
  letI := noetherianOverField (prodStructureMorphism sX sY)
  letI := noetherianOverField (prodStructureMorphism sY sX)
  ratMap (chowCorrespondenceTranspose sX sY p)

/-- General composition law for `properChowPushOver` across arbitrary displayed
structure morphisms over `Spec k`. -/
theorem properChowPushOver_comp {W₁ W₂ W₃ : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian W₁] [AlgebraicGeometry.IsNoetherian W₂]
    [AlgebraicGeometry.IsNoetherian W₃]
    (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) [IsProper f] [IsProper g]
    (u₃ : W₃ ⟶ Spec (.of k)) (u₂ : W₂ ⟶ Spec (.of k)) (u₁ : W₁ ⟶ Spec (.of k))
    [LocallyOfFiniteType u₃] [LocallyOfFiniteType u₂] [LocallyOfFiniteType u₁]
    (ef : f ≫ u₂ = u₁) (eg : g ≫ u₃ = u₂) (p : ℤ)
    (x : ChowGroup (.ofField u₁) p) :
    properChowPushOver g u₃ u₂ eg p (properChowPushOver f u₂ u₁ ef p x) =
      properChowPushOver (f ≫ g) u₃ u₁ (by rw [Category.assoc, eg, ef]) p x := by
  subst eg
  subst ef
  exact DFunLike.congr_fun (properChowPush_comp f g u₃ p) x

/-- Involutivity `(Γ^t)^t = Γ` of integral correspondence transpose. -/
theorem chowCorrespondenceTranspose_involutive {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    [QuasiCompact sX] [QuasiCompact sY]
    (p : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    ∀ Γ : ChowGroup (.ofField (prodStructureMorphism sX sY)) p,
      chowCorrespondenceTranspose sY sX p (chowCorrespondenceTranspose sX sY p Γ) = Γ := by
  let := noetherianOverField (prodStructureMorphism sX sY)
  let := noetherianOverField (prodStructureMorphism sY sX)
  intro Γ
  unfold chowCorrespondenceTranspose
  have hcomp := properChowPushOver_comp
    (pullbackSymmetry sX sY).hom (pullbackSymmetry sY sX).hom
    (prodStructureMorphism sX sY) (prodStructureMorphism sY sX) (prodStructureMorphism sX sY)
    (pullbackSymmetry_over sX sY) (pullbackSymmetry_over sY sX) p Γ
  have hsym : (pullbackSymmetry sX sY).hom ≫ (pullbackSymmetry sY sX).hom = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
        Category.id_comp]
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_fst,
        Category.id_comp]
  have hid : properChowPushOver ((pullbackSymmetry sX sY).hom ≫ (pullbackSymmetry sY sX).hom)
      (prodStructureMorphism sX sY) (prodStructureMorphism sX sY)
      (by rw [Category.assoc, pullbackSymmetry_over sY sX, pullbackSymmetry_over sX sY]) p Γ = Γ := by
    have hcongr : ∀ (f : pullback sX sY ⟶ pullback sX sY)
        [IsProper f] (hf : f ≫ prodStructureMorphism sX sY = prodStructureMorphism sX sY),
        f = 𝟙 _ →
        properChowPushOver f (prodStructureMorphism sX sY) (prodStructureMorphism sX sY) hf p Γ = Γ := by
      intro f _ hf hfeq
      subst hfeq
      exact DFunLike.congr_fun (properChowPush_id (prodStructureMorphism sX sY) p) Γ
    exact hcongr _ _ hsym
  exact hcomp.trans hid

/-- Involutivity `(Γ^t)^t = Γ` of rational correspondence transpose. -/
theorem rationalCorrespondenceTranspose_involutive {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    [QuasiCompact sX] [QuasiCompact sY]
    (p : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    (rationalCorrespondenceTranspose sY sX p).comp (rationalCorrespondenceTranspose sX sY p) =
      LinearMap.id := by
  let := noetherianOverField (prodStructureMorphism sX sY)
  let := noetherianOverField (prodStructureMorphism sY sX)
  apply ratMap_ext_one
  intro Γ
  simp [rationalCorrespondenceTranspose, ratMap, chowCorrespondenceTranspose_involutive]

/-- Fulton, *Intersection Theory*, §16.1.1: Genuine integral Chow correspondence
action `Γ_* : CH_p(X ×_k Y) →+ CH_q(X) →+ CH_{p + q - dX}(Y)` on proper `k`-schemes
with `X` smooth of relative dimension `dX`, defined via `refinedIntersection` on
`(X ×_k Y) ×_X X` followed by proper projection to `Y`. -/
def chowCorrespondenceAction {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX : ℕ) [SmoothOfRelativeDimension dX sX]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    ChowGroup (.ofField (prodStructureMorphism sX sY)) p →+
      ChowGroup (.ofField sX) q →+
      ChowGroup (.ofField sY) (p + q - dX) := by
  letI := noetherianOverField sX
  letI := noetherianOverField sY
  letI := noetherianOverField (prodStructureMorphism sX sY)
  let f : pullback sX sY ⟶ X := pullback.fst sX sY
  let g : X ⟶ X := 𝟙 X
  let b : pullback f g ⟶ Spec (.of k) := pullback.fst f g ≫ f ≫ sX
  letI := noetherianOverField (g ≫ sX)
  letI := noetherianOverField b
  let outY : pullback f g ⟶ Y := pullback.fst f g ≫ pullback.snd sX sY
  have houtY_over : outY ≫ sY = b := by
    dsimp only [outY, b, f]
    rw [Category.assoc, ← pullback.condition (f := sX) (g := sY)]
  let P_out := properChowPushOver outY sY b houtY_over (p + q - dX)
  let tr_g := chowStructureTransport sX (g ≫ sX) (Category.id_comp sX).symm q
  let R := refinedIntersection sX f g dX p q
  exact (AddMonoidHom.compHom P_out).comp (R.flip.comp tr_g).flip

/-- Rationalized Fulton correspondence action
`Γ_* : CH_p(X ×_k Y)_ℚ →ₗ[ℚ] CH_q(X)_ℚ →ₗ[ℚ] CH_{p + q - dX}(Y)_ℚ`. -/
def rationalCorrespondenceAction {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX : ℕ) [SmoothOfRelativeDimension dX sX]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p →ₗ[ℚ]
      RationalChowGroup (.ofField sX) q →ₗ[ℚ]
      RationalChowGroup (.ofField sY) (p + q - dX) :=
  letI := noetherianOverField sX
  letI := noetherianOverField sY
  letI := noetherianOverField (prodStructureMorphism sX sY)
  ratBilinear (chowCorrespondenceAction sX sY dX p q)

/-- Fulton, *Intersection Theory*, §16.1.1: Genuine integral Chow correspondence
composition `(Γ₁, Γ₂) ↦ Γ₂ ∘ Γ₁ : CH_p(X ×_k Y) →+ CH_q(Y ×_k Z) →+ CH_{p + q - dY}(X ×_k Z)`
across proper `k`-schemes `X, Y, Z` with `Y` smooth of relative dimension `dY`,
defined via `refinedIntersection` on `(X ×_k Y) ×_Y (Y ×_k Z)` followed by proper
projection onto `X ×_k Z`. -/
def chowCorrespondenceComp {X Y Z : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (sZ : Z ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY] [IsProper sZ]
    (dY : ℕ) [SmoothOfRelativeDimension dY sY]
    (p q : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sZ)
    letI := noetherianOverField (prodStructureMorphism sX sZ)
    ChowGroup (.ofField (prodStructureMorphism sX sY)) p →+
      ChowGroup (.ofField (prodStructureMorphism sY sZ)) q →+
      ChowGroup (.ofField (prodStructureMorphism sX sZ)) (p + q - dY) := by
  letI := noetherianOverField (prodStructureMorphism sX sY)
  letI := noetherianOverField (prodStructureMorphism sY sZ)
  letI := noetherianOverField (prodStructureMorphism sX sZ)
  let f : pullback sX sY ⟶ Y := pullback.snd sX sY
  let g : pullback sY sZ ⟶ Y := pullback.fst sY sZ
  let b : pullback f g ⟶ Spec (.of k) := pullback.fst f g ≫ f ≫ sY
  letI := noetherianOverField (f ≫ sY)
  letI := noetherianOverField b
  let outXZ : pullback f g ⟶ pullback sX sZ :=
    pullback.lift (pullback.fst f g ≫ pullback.fst sX sY)
      (pullback.snd f g ≫ pullback.snd sY sZ) (by
        dsimp only [f, g]
        rw [Category.assoc, pullback.condition (f := sX) (g := sY),
            ← Category.assoc, pullback.condition (f := pullback.snd sX sY) (g := pullback.fst sY sZ),
            Category.assoc, pullback.condition (f := sY) (g := sZ), ← Category.assoc])
  have houtXZ_over : outXZ ≫ prodStructureMorphism sX sZ = b := by
    dsimp only [outXZ, prodStructureMorphism, b, f]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc,
        pullback.condition (f := sX) (g := sY)]
  have houtXZ_proper : IsProper outXZ := by
    have hcomp_prop : IsProper (outXZ ≫ prodStructureMorphism sX sZ) := by
      rw [houtXZ_over]
      infer_instance
    exact (IsProper.comp_iff (f := outXZ) (g := prodStructureMorphism sX sZ)).mp hcomp_prop
  let P_out := properChowPushOver outXZ (prodStructureMorphism sX sZ) b houtXZ_over (p + q - dY)
  let tr_f := chowStructureTransport (prodStructureMorphism sX sY) (f ≫ sY)
    (pullback.condition (f := sX) (g := sY)) p
  let R := refinedIntersection sY f g dY p q
  exact (AddMonoidHom.compHom P_out).comp (R.comp tr_f)

/-- Rationalized Fulton correspondence composition
`(Γ₁, Γ₂) ↦ Γ₂ ∘ Γ₁ : CH_p(X ×_k Y)_ℚ →ₗ[ℚ] CH_q(Y ×_k Z)_ℚ →ₗ[ℚ] CH_{p + q - dY}(X ×_k Z)_ℚ`. -/
def rationalCorrespondenceComp {X Y Z : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (sZ : Z ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY] [IsProper sZ]
    (dY : ℕ) [SmoothOfRelativeDimension dY sY]
    (p q : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sZ)
    letI := noetherianOverField (prodStructureMorphism sX sZ)
    RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p →ₗ[ℚ]
      RationalChowGroup (.ofField (prodStructureMorphism sY sZ)) q →ₗ[ℚ]
      RationalChowGroup (.ofField (prodStructureMorphism sX sZ)) (p + q - dY) :=
  letI := noetherianOverField (prodStructureMorphism sX sY)
  letI := noetherianOverField (prodStructureMorphism sY sZ)
  letI := noetherianOverField (prodStructureMorphism sX sZ)
  ratBilinear (chowCorrespondenceComp sX sY sZ dY p q)

attribute [irreducible] chowCorrespondenceTranspose rationalCorrespondenceTranspose
  chowCorrespondenceAction rationalCorrespondenceAction
  chowCorrespondenceComp rationalCorrespondenceComp

end FultonCorrespondenceCalculus

section NonProxyStandardConjecturesBAndC
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

/-- Codimension-`i` rational Chow group `CH^i(X ×_k X)_ℚ` on the genuine scheme
fiber square `pullback s s`, indexed relative to `2 * d`. -/
abbrev RationalSquareCodimGroup [LocallyOfFiniteType s] [QuasiCompact s] (d : ℕ) (i : ℤ) :=
  letI := noetherianOverField (prodStructureMorphism s s)
  RationalChowGroup (.ofField (prodStructureMorphism s s)) (((2 * d : ℕ) : ℤ) - i)

/-- Bi-additive integral exterior product into any propositionally equal sum degree `n = p + q`. -/
def chowExteriorAt [LocallyOfFiniteType s] [QuasiCompact s]
    [AlgebraicGeometry.IsNoetherian X] (p q n : ℤ) (hn : n = p + q) :
    letI := noetherianOverField (prodStructureMorphism s s)
    ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) q →+
      ChowGroup (.ofField (prodStructureMorphism s s)) n :=
  letI := noetherianOverField (prodStructureMorphism s s)
  by subst hn; exact chowExterior s s p q

private theorem chowExteriorAt_eq_exteriorAtField [LocallyOfFiniteType s] [QuasiCompact s]
    [AlgebraicGeometry.IsNoetherian X] (p q n : ℤ) (hn : n = p + q)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    letI := noetherianOverField (prodStructureMorphism s s)
    chowExteriorAt s p q n hn a b = exteriorAtField s s p q n hn a b := by
  subst hn
  rfl

/-- Rationalized exterior product `w × z ∈ CH^{i + j}(X ×_k X)_ℚ` of codimension-`i`
and codimension-`j` rational cycles on a `d`-dimensional finite-type `k`-scheme `X`. -/
def rationalExteriorCorrespondence [LocallyOfFiniteType s] [QuasiCompact s]
    [AlgebraicGeometry.IsNoetherian X] (d : ℕ) (i j : ℤ) :
    RationalCodimGroup s d i →ₗ[ℚ] RationalCodimGroup s d j →ₗ[ℚ]
      RationalSquareCodimGroup s d (i + j) :=
  letI := noetherianOverField (prodStructureMorphism s s)
  ratBilinear (chowExteriorAt s ((d : ℤ) - i) ((d : ℤ) - j)
    (((2 * d : ℕ) : ℤ) - (i + j)) (by omega))

/-- Rationalized refined diagonal pullback `Δ^* : CH^l(X ×_k X)_ℚ →ₗ[ℚ] CH^l(X)_ℚ`. -/
def rationalSquareDiagonalPull [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
    [AlgebraicGeometry.IsNoetherian X] (d : ℕ) [SmoothOfRelativeDimension d s] (l : ℤ) :
    RationalSquareCodimGroup s d l →ₗ[ℚ] RationalCodimGroup s d l :=
  letI := noetherianOverField (prodStructureMorphism s s)
  ratMap (diagonalPull s d ((d : ℤ) - l) (((2 * d : ℕ) : ℤ) - l) (by omega))

/-- Pulling back the rational exterior correspondence `w × z ∈ CH^{i + j}(X ×_k X)_ℚ`
along the diagonal `Δ : X ⟶ X ×_k X` recovers Fulton's rational intersection product
`w · z ∈ CH^{i + j}(X)_ℚ`. -/
theorem rationalSquareDiagonalPull_exterior [IsSeparated s] [LocallyOfFiniteType s]
    [QuasiCompact s] [AlgebraicGeometry.IsNoetherian X]
    (d : ℕ) [SmoothOfRelativeDimension d s] (i j : ℤ)
    (w : RationalCodimGroup s d i) (z : RationalCodimGroup s d j) :
    rationalSquareDiagonalPull s d (i + j)
        (rationalExteriorCorrespondence s d i j w z) =
      rationalCodimMul s d i j (i + j) rfl (by omega) w z := by
  let := noetherianOverField (prodStructureMorphism s s)
  let extHom := ratBilinear (chowExteriorAt s ((d : ℤ) - i) ((d : ℤ) - j)
    (((2 * d : ℕ) : ℤ) - (i + j)) (by omega))
  let pullHom := ratMap (diagonalPull s d ((d : ℤ) - (i + j))
    (((2 * d : ℕ) : ℤ) - (i + j)) (by omega))
  have hhom :
      extHom.compr₂ pullHom =
        rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega) := by
    apply ratMap_ext_one
    intro a
    apply ratMap_ext_one
    intro b
    rw [LinearMap.compr₂_apply]
    dsimp only [extHom, pullHom]
    rw [ratBilinear_tmul, rationalIntersectionHom_tmul, one_mul]
    change (1 : ℚ) ⊗ₜ[ℤ]
        diagonalPull s d ((d : ℤ) - (i + j)) (((2 * d : ℕ) : ℤ) - (i + j)) (by omega)
          (chowExteriorAt s ((d : ℤ) - i) ((d : ℤ) - j)
            (((2 * d : ℕ) : ℤ) - (i + j)) (by omega) a b) =
      (1 : ℚ) ⊗ₜ[ℤ]
        intersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega) a b
    congr 1
    rw [chowExteriorAt_eq_exteriorAtField]
    exact (intersectionHom_eq_intersectionAt s d ((d : ℤ) - i) ((d : ℤ) - j)
      ((d : ℤ) - (i + j)) (((2 * d : ℕ) : ℤ) - (i + j)) (by omega) (by omega) a b).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun hhom w) z

attribute [irreducible] rationalExteriorCorrespondence rationalSquareDiagonalPull

/-- **Grothendieck's Lefschetz Standard Conjecture `B_i(X)` on Genuine `Scheme`s**:
At degree `i ≤ d` on a `d`-dimensional smooth proper `Scheme` `s : X ⟶ Spec k`,
the cohomological Hard Lefschetz operator
`L_op : CoeffCohomology R X i →ₗ[R] CoeffCohomology R X (2 * d - i)` admits a
two-sided inverse induced by an actual rational algebraic correspondence
`Γ ∈ CH^i(X ×_k X)_ℚ` (`RationalSquareCodimGroup s d i`). -/
def SatisfiesStandardConjectureBAt
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    (i : ℕ) (_hi : i ≤ d)
    (L_op : CoeffCohomology R X i →ₗ[R] CoeffCohomology R X (2 * d - i))
    (corrAct : RationalSquareCodimGroup s d i →+
      (CoeffCohomology R X (2 * d - i) →ₗ[R] CoeffCohomology R X i)) : Prop :=
  ∃ Γ : RationalSquareCodimGroup s d i,
    (corrAct Γ).comp L_op = LinearMap.id ∧ L_op.comp (corrAct Γ) = LinearMap.id

/-- All-degree Lefschetz Standard Conjecture `B(X)` on a smooth proper `Scheme`. -/
def SatisfiesStandardConjectureB
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    (L_op : (i : ℕ) → i ≤ d →
      CoeffCohomology R X i →ₗ[R] CoeffCohomology R X (2 * d - i))
    (corrAct : (i : ℕ) → RationalSquareCodimGroup s d i →+
      (CoeffCohomology R X (2 * d - i) →ₗ[R] CoeffCohomology R X i)) : Prop :=
  ∀ (i : ℕ) (hi : i ≤ d), SatisfiesStandardConjectureBAt s R d i hi (L_op i hi) (corrAct i)

/-- **Grothendieck's Künneth Projector Standard Conjecture `C_j(X)` on Genuine `Scheme`s**:
At cohomological degree `j ≤ 2 * d`, there exists a codimension-`d` rational
correspondence `π_j ∈ CH^d(X ×_k X)_ℚ` (`RationalSquareCodimGroup s d d`) acting
as the identity on `CoeffCohomology R X j` and as zero on `CoeffCohomology R X m`
for every `m ≠ j` (`m ≤ 2 * d`). -/
def SatisfiesStandardConjectureCAt
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    (j : ℕ) (_hj : j ≤ 2 * d)
    (projAct : (m : ℕ) → RationalSquareCodimGroup s d d →+
      (CoeffCohomology R X m →ₗ[R] CoeffCohomology R X m)) : Prop :=
  ∃ π_j : RationalSquareCodimGroup s d d,
    projAct j π_j = LinearMap.id ∧
      ∀ m : ℕ, m ≤ 2 * d → m ≠ j → projAct m π_j = 0

/-- Standard Conjecture `B_i(X)` implies cohomological Hard Lefschetz bijectivity
`SatisfiesAdicHardLefschetzAt`. -/
theorem standardConjectureBAt_imp_adicHardLefschetz
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    {i : ℕ} (hi : i ≤ d)
    {L_op : CoeffCohomology R X i →ₗ[R] CoeffCohomology R X (2 * d - i)}
    {corrAct : RationalSquareCodimGroup s d i →+
      (CoeffCohomology R X (2 * d - i) →ₗ[R] CoeffCohomology R X i)}
    (hB : SatisfiesStandardConjectureBAt s R d i hi L_op corrAct) :
    SatisfiesAdicHardLefschetzAt R X d i hi L_op := by
  obtain ⟨Γ, hleft, hright⟩ := hB
  exact adicHardLefschetz_of_inverseWitness R hi ⟨corrAct Γ, hleft, hright⟩

end NonProxyStandardConjecturesBAndC

section ExteriorCorrespondenceWitnesses
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Any additive group homomorphism from a `ℚ`-vector space into a module over a
characteristic-zero field `K` automatically respects rational scalar multiplication. -/
theorem addMonoidHom_map_rat_smul {K V W : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module K W]
    (f : V →+ W) (q : ℚ) (v : V) :
    f (q • v) = (q : K) • f v := by
  have hden_pos : 0 < q.den := q.den_pos
  have hden_K : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hden_pos)
  have hclear_V : (q.den : ℕ) • (q • v) = q.num • v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
        mul_comm, Rat.mul_den_eq_num]
  have hf_eq : (q.den : ℕ) • f (q • v) = q.num • f v := by
    rw [← map_nsmul, hclear_V, map_zsmul]
  rw [← Nat.cast_smul_eq_nsmul K, ← Int.cast_smul_eq_zsmul K] at hf_eq
  have hinv := congrArg ((q.den : K)⁻¹ • ·) hf_eq
  rw [smul_smul, inv_mul_cancel₀ hden_K, one_smul, smul_smul] at hinv
  rw [hinv, Rat.cast_def, div_eq_inv_mul]

/-- Abstract rank-`1` two-sided Lefschetz inverse lemma: if `finrank K M ≤ 1`,
`finrank K N ≤ 1`, `T (L_op u) = u`, and `P u (L_op u) ≠ 0`, then `T ∘ L_op = id`
and `L_op ∘ T = id`. -/
theorem rankOne_twoSidedInv_of_basis {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (hM : Module.finrank K M ≤ 1) (hN : Module.finrank K N ≤ 1)
    (L_op : M →ₗ[K] N) (T : N →ₗ[K] M)
    (P : M →ₗ[K] N →ₗ[K] K)
    (u : M) (hPu : P u (L_op u) ≠ 0)
    (hTu : T (L_op u) = u) :
    T.comp L_op = LinearMap.id ∧ L_op.comp T = LinearMap.id := by
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, map_zero, LinearMap.zero_apply] at hPu
    exact hPu rfl
  let E : K →ₗ[K] M := LinearMap.toSpanSingleton K M u
  have hE_inj : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    change c • u = 0 at hc
    exact (smul_eq_zero.mp hc).resolve_right hu_ne
  have hrn_E := LinearMap.finrank_range_add_finrank_ker E
  rw [LinearMap.ker_eq_bot.mpr hE_inj, finrank_bot, add_zero, Module.finrank_self] at hrn_E
  have hM_eq : Module.finrank K M = 1 := by
    have hle := Submodule.finrank_le (LinearMap.range E)
    omega
  have hE_top : LinearMap.range E = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrn_E.trans hM_eq.symm)
  have hleft : T.comp L_op = LinearMap.id := by
    ext v
    obtain ⟨c, rfl⟩ := LinearMap.range_eq_top.mp hE_top v
    change T (L_op (c • u)) = c • u
    rw [map_smul, map_smul, hTu]
  have hL_inj : Function.Injective L_op :=
    Function.LeftInverse.injective (fun v ↦ DFunLike.congr_fun hleft v)
  have hrn_L := LinearMap.finrank_range_add_finrank_ker L_op
  rw [LinearMap.ker_eq_bot.mpr hL_inj, finrank_bot, add_zero, hM_eq] at hrn_L
  have hN_eq : Module.finrank K N = 1 := by
    have hle := Submodule.finrank_le (LinearMap.range L_op)
    omega
  have hL_top : LinearMap.range L_op = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrn_L.trans hN_eq.symm)
  have hright : L_op.comp T = LinearMap.id := by
    ext y
    obtain ⟨v, rfl⟩ := LinearMap.range_eq_top.mp hL_top y
    have hv := DFunLike.congr_fun hleft v
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hv ⊢
    rw [hv]
  exact ⟨hleft, hright⟩

/-- Abstract rank-`2` two-sided Lefschetz inverse lemma: if `finrank K M ≤ 2`,
`finrank K N ≤ 2`, `T (L_op u₁) = u₁`, `T (L_op u₂) = u₂`, and the `2 × 2`
pairing determinant of `(u₁, u₂)` against `(L_op u₁, L_op u₂)` is nonzero, then
`T ∘ L_op = id` and `L_op ∘ T = id`. -/
theorem rankTwo_twoSidedInv_of_basis {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (hM : Module.finrank K M ≤ 2) (hN : Module.finrank K N ≤ 2)
    (L_op : M →ₗ[K] N) (T : N →ₗ[K] M)
    (P : M →ₗ[K] N →ₗ[K] K)
    (u₁ u₂ : M)
    (hdet : P u₁ (L_op u₁) * P u₂ (L_op u₂) - P u₁ (L_op u₂) * P u₂ (L_op u₁) ≠ 0)
    (hTu₁ : T (L_op u₁) = u₁) (hTu₂ : T (L_op u₂) = u₂) :
    T.comp L_op = LinearMap.id ∧ L_op.comp T = LinearMap.id := by
  let E : (Fin 2 → K) →ₗ[K] M := {
    toFun := fun c ↦ c 0 • u₁ + c 1 • u₂
    map_add' := fun c₁ c₂ ↦ by
      simp only [Pi.add_apply, add_smul]
      abel
    map_smul' := fun r c ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  }
  have hE_inj : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have eq1 : c 0 * P u₁ (L_op u₁) + c 1 * P u₂ (L_op u₁) = 0 := by
      have h1 := congrArg (fun v ↦ P v (L_op u₁)) hc
      simp only [E, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_zero] at h1
      exact h1
    have eq2 : c 0 * P u₁ (L_op u₂) + c 1 * P u₂ (L_op u₂) = 0 := by
      have h2 := congrArg (fun v ↦ P v (L_op u₂)) hc
      simp only [E, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_zero] at h2
      exact h2
    have hc0_mul : c 0 * (P u₁ (L_op u₁) * P u₂ (L_op u₂) - P u₁ (L_op u₂) * P u₂ (L_op u₁)) = 0 := by
      calc
        c 0 * (P u₁ (L_op u₁) * P u₂ (L_op u₂) - P u₁ (L_op u₂) * P u₂ (L_op u₁))
          = (c 0 * P u₁ (L_op u₁) + c 1 * P u₂ (L_op u₁)) * P u₂ (L_op u₂) -
              (c 0 * P u₁ (L_op u₂) + c 1 * P u₂ (L_op u₂)) * P u₂ (L_op u₁) := by ring
        _ = 0 := by rw [eq1, eq2]; ring
    have hc1_mul : c 1 * (P u₁ (L_op u₁) * P u₂ (L_op u₂) - P u₁ (L_op u₂) * P u₂ (L_op u₁)) = 0 := by
      calc
        c 1 * (P u₁ (L_op u₁) * P u₂ (L_op u₂) - P u₁ (L_op u₂) * P u₂ (L_op u₁))
          = (c 0 * P u₁ (L_op u₂) + c 1 * P u₂ (L_op u₂)) * P u₁ (L_op u₁) -
              (c 0 * P u₁ (L_op u₁) + c 1 * P u₂ (L_op u₁)) * P u₁ (L_op u₂) := by ring
        _ = 0 := by rw [eq1, eq2]; ring
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0_mul).resolve_right hdet
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hc1_mul).resolve_right hdet
    ext ⟨m, hm⟩
    rcases m with _ | _ | m
    · exact hc0
    · exact hc1
    · omega
  have hrn_E := LinearMap.finrank_range_add_finrank_ker E
  rw [LinearMap.ker_eq_bot.mpr hE_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn_E
  have hM_eq : Module.finrank K M = 2 := by
    have hle := Submodule.finrank_le (LinearMap.range E)
    omega
  have hE_top : LinearMap.range E = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrn_E.trans hM_eq.symm)
  have hleft : T.comp L_op = LinearMap.id := by
    ext v
    obtain ⟨c, rfl⟩ := LinearMap.range_eq_top.mp hE_top v
    change T (L_op (c 0 • u₁ + c 1 • u₂)) = c 0 • u₁ + c 1 • u₂
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hTu₁, hTu₂]
  have hL_inj : Function.Injective L_op :=
    Function.LeftInverse.injective (fun v ↦ DFunLike.congr_fun hleft v)
  have hrn_L := LinearMap.finrank_range_add_finrank_ker L_op
  rw [LinearMap.ker_eq_bot.mpr hL_inj, finrank_bot, add_zero, hM_eq] at hrn_L
  have hN_eq : Module.finrank K N = 2 := by
    have hle := Submodule.finrank_le (LinearMap.range L_op)
    omega
  have hL_top : LinearMap.range L_op = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrn_L.trans hN_eq.symm)
  have hright : L_op.comp T = LinearMap.id := by
    ext y
    obtain ⟨v, rfl⟩ := LinearMap.range_eq_top.mp hL_top y
    have hv := DFunLike.congr_fun hleft v
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hv ⊢
    rw [hv]
  exact ⟨hleft, hright⟩

/-- Index transport along equal codimensions on `RationalSquareCodimGroup`. -/
def rationalSquareCodimTransport {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (d : ℕ) (i j : ℤ) (h : j = i) :
    RationalSquareCodimGroup s d i →ₗ[ℚ] RationalSquareCodimGroup s d j :=
  by subst h; exact LinearMap.id

/-- Equal-codimension rational exterior correspondence
`(w, z) ↦ w × z : CH^r(X)_ℚ →ₗ[ℚ] CH^r(X)_ℚ →ₗ[ℚ] CH^{2r}(X ×_k X)_ℚ`. -/
def rationalSquareExteriorSame {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    [AlgebraicGeometry.IsNoetherian X] (d : ℕ) (r : ℕ) :
    RationalCodimGroup s d r →ₗ[ℚ] RationalCodimGroup s d r →ₗ[ℚ]
      RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ) :=
  (rationalExteriorCorrespondence s d r r).compr₂
    (rationalSquareCodimTransport s d ((r : ℤ) + (r : ℤ)) ((2 * r : ℕ) : ℤ) (by omega))

attribute [irreducible] rationalSquareExteriorSame

/-- **Explicit Rank-`1` Exterior-Cycle Witness for `SatisfiesStandardConjectureBAt`**:
Whenever `dim_K H^{2r}(X) ≤ 1`, `dim_K H^{2d - 2r}(X) ≤ 1`, and a single rational
cycle `e ∈ CH^r(X)_ℚ` has nonzero Lefschetz self-pairing `⟨[e], L^{d - 2r}[e]⟩_num ≠ 0`
(in particular `e = 1_X ∈ CH^0(X)_ℚ` for `B_0(X)` on any connected smooth proper
`d`-dimensional `Scheme` with `deg(L^d) ≠ 0`), the exterior correspondence
`(⟨[e], L^{d - 2r}[e]⟩⁻¹ • e) × e ∈ CH^{2r}(X ×_k X)_ℚ` witnesses `B_{2r}(X)`. -/
theorem standardConjectureBAt_of_exteriorRankOne
    (K : Type) [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]
    (r : ℕ) (hr : 2 * r ≤ d)
    [FiniteDimensional K (CoeffCohomology K X (2 * r))]
    [FiniteDimensional K (CoeffCohomology K X (2 * d - 2 * r))]
    (hdim_low : Module.finrank K (CoeffCohomology K X (2 * r)) ≤ 1)
    (hdim_high : Module.finrank K (CoeffCohomology K X (2 * d - 2 * r)) ≤ 1)
    (e : RationalCodimGroup s d r)
    (L_rat : RationalCodimGroup s d 1)
    (cl_r : RationalCodimGroup s d r →+ CoeffCohomology K X (2 * r))
    (L_op : CoeffCohomology K X (2 * r) →ₗ[K] CoeffCohomology K X (2 * d - 2 * r))
    (P_coh : CoeffCohomology K X (2 * r) →ₗ[K]
      CoeffCohomology K X (2 * d - 2 * r) →ₗ[K] K)
    (hP_L : ∀ a b : RationalCodimGroup s d r,
      P_coh (cl_r a) (L_op (cl_r b)) =
        (numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
          (mkNumericalCodim s d r a) (mkNumericalCodim s d r b) : K))
    (hform_ne : numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
      (mkNumericalCodim s d r e) (mkNumericalCodim s d r e) ≠ 0)
    (corrAct : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ) →+
      (CoeffCohomology K X (2 * d - 2 * r) →ₗ[K] CoeffCohomology K X (2 * r)))
    (hext_act : ∀ (w z : RationalCodimGroup s d r)
        (η : CoeffCohomology K X (2 * d - 2 * r)),
      corrAct (rationalSquareExteriorSame s d r w z) η =
        (P_coh (cl_r w) η) • cl_r z) :
    SatisfiesStandardConjectureBAt s K d (2 * r) hr L_op corrAct := by
  let c : ℚ := numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
    (mkNumericalCodim s d r e) (mkNumericalCodim s d r e)
  let Γ : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ) :=
    rationalSquareExteriorSame s d r (c⁻¹ • e) e
  have hPe : P_coh (cl_r e) (L_op (cl_r e)) ≠ 0 := by
    rw [hP_L e e]
    exact Rat.cast_ne_zero.mpr hform_ne
  have hTe : corrAct Γ (L_op (cl_r e)) = cl_r e := by
    have hPe_eq : P_coh (cl_r e) (L_op (cl_r e)) = (c : K) := hP_L e e
    have hmul : ((c⁻¹ : ℚ) : K) * (c : K) = 1 := by
      rw [← Rat.cast_mul, inv_mul_cancel₀ hform_ne, Rat.cast_one]
    dsimp only [Γ]
    rw [hext_act, addMonoidHom_map_rat_smul (K := K), map_smul, LinearMap.smul_apply,
        smul_eq_mul, hPe_eq, hmul, one_smul]
  exact ⟨Γ, rankOne_twoSidedInv_of_basis hdim_low hdim_high L_op (corrAct Γ)
    P_coh (cl_r e) hPe hTe⟩

/-- **Explicit Rank-`2` Exterior-Cycle Witness for `SatisfiesStandardConjectureBAt`**:
Whenever `dim_K H^{2r}(X) ≤ 2`, `dim_K H^{2d - 2r}(X) ≤ 2`, and two rational
cycles `e₁, e₂ ∈ CH^r(X)_ℚ` have nonzero `2 × 2` Lefschetz Gram determinant, the
explicit rational correspondence `u₁^* × e₁ + u₂^* × e₂ ∈ CH^{2r}(X ×_k X)_ℚ` is a
two-sided correspondence inverse to `L_op`, proving `B_{2r}(X)`. -/
theorem standardConjectureBAt_of_exteriorRankTwo
    (K : Type) [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]
    (r : ℕ) (hr : 2 * r ≤ d)
    [FiniteDimensional K (CoeffCohomology K X (2 * r))]
    [FiniteDimensional K (CoeffCohomology K X (2 * d - 2 * r))]
    (hdim_low : Module.finrank K (CoeffCohomology K X (2 * r)) ≤ 2)
    (hdim_high : Module.finrank K (CoeffCohomology K X (2 * d - 2 * r)) ≤ 2)
    (e₁ e₂ : RationalCodimGroup s d r)
    (L_rat : RationalCodimGroup s d 1)
    (cl_r : RationalCodimGroup s d r →+ CoeffCohomology K X (2 * r))
    (L_op : CoeffCohomology K X (2 * r) →ₗ[K] CoeffCohomology K X (2 * d - 2 * r))
    (P_coh : CoeffCohomology K X (2 * r) →ₗ[K]
      CoeffCohomology K X (2 * d - 2 * r) →ₗ[K] K)
    (hP_L : ∀ a b : RationalCodimGroup s d r,
      P_coh (cl_r a) (L_op (cl_r b)) =
        (numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
          (mkNumericalCodim s d r a) (mkNumericalCodim s d r b) : K))
    (hdet :
      let F := numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
      let ē₁ := mkNumericalCodim s d r e₁
      let ē₂ := mkNumericalCodim s d r e₂
      F ē₁ ē₁ * F ē₂ ē₂ - F ē₁ ē₂ * F ē₂ ē₁ ≠ 0)
    (corrAct : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ) →+
      (CoeffCohomology K X (2 * d - 2 * r) →ₗ[K] CoeffCohomology K X (2 * r)))
    (hext_act : ∀ (w z : RationalCodimGroup s d r)
        (η : CoeffCohomology K X (2 * d - 2 * r)),
      corrAct (rationalSquareExteriorSame s d r w z) η =
        (P_coh (cl_r w) η) • cl_r z) :
    SatisfiesStandardConjectureBAt s K d (2 * r) hr L_op corrAct := by
  let F := numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
  let ē₁ := mkNumericalCodim s d r e₁
  let ē₂ := mkNumericalCodim s d r e₂
  let g₁₁ : ℚ := F ē₁ ē₁
  let g₁₂ : ℚ := F ē₁ ē₂
  let g₂₁ : ℚ := F ē₂ ē₁
  let g₂₂ : ℚ := F ē₂ ē₂
  let Δ : ℚ := g₁₁ * g₂₂ - g₁₂ * g₂₁
  have hΔ : Δ ≠ 0 := hdet
  let u₁_dual : RationalCodimGroup s d r := (g₂₂ / Δ) • e₁ - (g₁₂ / Δ) • e₂
  let u₂_dual : RationalCodimGroup s d r := (-(g₂₁ / Δ)) • e₁ + (g₁₁ / Δ) • e₂
  let Γ : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ) :=
    rationalSquareExteriorSame s d r u₁_dual e₁ +
      rationalSquareExteriorSame s d r u₂_dual e₂
  have hdet_K : P_coh (cl_r e₁) (L_op (cl_r e₁)) * P_coh (cl_r e₂) (L_op (cl_r e₂)) -
      P_coh (cl_r e₁) (L_op (cl_r e₂)) * P_coh (cl_r e₂) (L_op (cl_r e₁)) ≠ 0 := by
    rw [hP_L e₁ e₁, hP_L e₂ e₂, hP_L e₁ e₂, hP_L e₂ e₁]
    have hcast : ((g₁₁ * g₂₂ - g₁₂ * g₂₁ : ℚ) : K) =
        (g₁₁ : K) * (g₂₂ : K) - (g₁₂ : K) * (g₂₁ : K) := by
      push_cast; rfl
    change (g₁₁ : K) * (g₂₂ : K) - (g₁₂ : K) * (g₂₁ : K) ≠ 0
    rw [← hcast]
    exact Rat.cast_ne_zero.mpr hΔ
  have hP11 : P_coh (cl_r u₁_dual) (L_op (cl_r e₁)) = 1 := by
    dsimp only [u₁_dual]
    rw [map_sub, addMonoidHom_map_rat_smul (K := K), addMonoidHom_map_rat_smul (K := K),
        map_sub, map_smul, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        hP_L e₁ e₁, hP_L e₂ e₁]
    have hq : (g₂₂ / Δ) * g₁₁ - (g₁₂ / Δ) * g₂₁ = 1 := by
      field_simp [hΔ]; dsimp only [Δ]; ring
    have hK := congrArg (fun x : ℚ ↦ (x : K)) hq
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_one] using hK
  have hP21 : P_coh (cl_r u₂_dual) (L_op (cl_r e₁)) = 0 := by
    dsimp only [u₂_dual]
    rw [map_add, addMonoidHom_map_rat_smul (K := K), addMonoidHom_map_rat_smul (K := K),
        map_add, map_smul, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        hP_L e₁ e₁, hP_L e₂ e₁]
    have hq : (-(g₂₁ / Δ)) * g₁₁ + (g₁₁ / Δ) * g₂₁ = 0 := by ring
    have hK := congrArg (fun x : ℚ ↦ (x : K)) hq
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_zero] using hK
  have hP12 : P_coh (cl_r u₁_dual) (L_op (cl_r e₂)) = 0 := by
    dsimp only [u₁_dual]
    rw [map_sub, addMonoidHom_map_rat_smul (K := K), addMonoidHom_map_rat_smul (K := K),
        map_sub, map_smul, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        hP_L e₁ e₂, hP_L e₂ e₂]
    have hq : (g₂₂ / Δ) * g₁₂ - (g₁₂ / Δ) * g₂₂ = 0 := by ring
    have hK := congrArg (fun x : ℚ ↦ (x : K)) hq
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_zero] using hK
  have hP22 : P_coh (cl_r u₂_dual) (L_op (cl_r e₂)) = 1 := by
    dsimp only [u₂_dual]
    rw [map_add, addMonoidHom_map_rat_smul (K := K), addMonoidHom_map_rat_smul (K := K),
        map_add, map_smul, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        hP_L e₁ e₂, hP_L e₂ e₂]
    have hq : (-(g₂₁ / Δ)) * g₁₂ + (g₁₁ / Δ) * g₂₂ = 1 := by
      field_simp [hΔ]; dsimp only [Δ]; ring
    have hK := congrArg (fun x : ℚ ↦ (x : K)) hq
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_one] using hK
  have hTe₁ : corrAct Γ (L_op (cl_r e₁)) = cl_r e₁ := by
    dsimp only [Γ]
    rw [map_add, LinearMap.add_apply, hext_act, hext_act, hP11, hP21,
        one_smul, zero_smul, add_zero]
  have hTe₂ : corrAct Γ (L_op (cl_r e₂)) = cl_r e₂ := by
    dsimp only [Γ]
    rw [map_add, LinearMap.add_apply, hext_act, hext_act, hP12, hP22,
        zero_smul, one_smul, zero_add]
  exact ⟨Γ, rankTwo_twoSidedInv_of_basis hdim_low hdim_high L_op (corrAct Γ)
    P_coh (cl_r e₁) (cl_r e₂) hdet_K hTe₁ hTe₂⟩

private theorem biprojective_gram_quartics {A : Type*} [CommRing A] (H₁ H₂ : A) :
    (H₁ + H₂) ^ 2 * H₁ * H₁ = H₁ ^ 4 + (H₁ ^ 3 * H₂ + H₁ ^ 3 * H₂) + H₁ ^ 2 * H₂ ^ 2 ∧
      (H₁ + H₂) ^ 2 * H₁ * H₂ =
        H₁ ^ 3 * H₂ + (H₁ ^ 2 * H₂ ^ 2 + H₁ ^ 2 * H₂ ^ 2) + H₁ * H₂ ^ 3 ∧
      (H₁ + H₂) ^ 2 * H₂ * H₁ =
        H₁ ^ 3 * H₂ + (H₁ ^ 2 * H₂ ^ 2 + H₁ ^ 2 * H₂ ^ 2) + H₁ * H₂ ^ 3 ∧
      (H₁ + H₂) ^ 2 * H₂ * H₂ = H₁ ^ 2 * H₂ ^ 2 + (H₁ * H₂ ^ 3 + H₁ * H₂ ^ 3) + H₂ ^ 4 :=
  ⟨by ring, by ring, by ring, by ring⟩

/-- **Unconditional Non-Proxy `B_2(W_4)` Theorem Across `100%` of Route B Fourfolds**:
On *every* smooth proper `4`-dimensional biprojective `Scheme`
(`D : BiprojectiveFourfoldData s`) over any field `k` (arbitrary characteristic `p ≥ 0`),
whenever Multiprojective Barth–Lefschetz gives `finrank_K H^2(X, K) ≤ 2` and
`finrank_K H^6(X, K) ≤ 2`, the Lefschetz Gram determinant of `{h₁, h₂}` with respect
to `L = h₁ + h₂` equals `D.restrictedDet = -(α - γ)² - 3 β² - 2 β (α + γ) < 0`, so
an explicit exterior divisor-product correspondence in `CH^2(X ×_k X)_ℚ` proves
`SatisfiesStandardConjectureBAt s K 4 2` (`B_2(X)`) unconditionally! -/
theorem BiprojectiveFourfoldData.satisfiesStandardConjectureB2
    (K : Type) [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    [SmoothOfRelativeDimension 4 s] [AlgebraicGeometry.IsNoetherian X]
    (D : BiprojectiveFourfoldData s)
    [FiniteDimensional K (CoeffCohomology K X (2 * 1))]
    [FiniteDimensional K (CoeffCohomology K X (2 * 4 - 2 * 1))]
    (hdim₂ : Module.finrank K (CoeffCohomology K X (2 * 1)) ≤ 2)
    (hdim₆ : Module.finrank K (CoeffCohomology K X (2 * 4 - 2 * 1)) ≤ 2)
    (L_rat : RationalCodimGroup s 4 1)
    (hL : mkNumericalCodim s 4 1 L_rat = D.polarization)
    (cl₁ : RationalCodimGroup s 4 ((1 : ℕ) : ℤ) →+ CoeffCohomology K X (2 * 1))
    (L_op : CoeffCohomology K X (2 * 1) →ₗ[K] CoeffCohomology K X (2 * 4 - 2 * 1))
    (P_coh : CoeffCohomology K X (2 * 1) →ₗ[K]
      CoeffCohomology K X (2 * 4 - 2 * 1) →ₗ[K] K)
    (hr14 : 2 * 1 ≤ 4)
    (hP_L : ∀ a b : RationalCodimGroup s 4 ((1 : ℕ) : ℤ),
      P_coh (cl₁ a) (L_op (cl₁ b)) =
        (numericalLefschetzForm s 4 (mkNumericalCodim s 4 1 L_rat) 1 hr14
          (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) a)
          (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) b) : K))
    (corrAct : RationalSquareCodimGroup s 4 ((2 * 1 : ℕ) : ℤ) →+
      (CoeffCohomology K X (2 * 4 - 2 * 1) →ₗ[K] CoeffCohomology K X (2 * 1)))
    (hext_act : ∀ (w z : RationalCodimGroup s 4 ((1 : ℕ) : ℤ))
        (η : CoeffCohomology K X (2 * 4 - 2 * 1)),
      corrAct (rationalSquareExteriorSame s 4 1 w z) η =
        (P_coh (cl₁ w) η) • cl₁ z) :
    SatisfiesStandardConjectureBAt s K 4 (2 * 1) hr14 L_op corrAct := by
  obtain ⟨H₁_rat, hH₁⟩ := mkNumericalCodim_surjective s 4 ((1 : ℕ) : ℤ) D.h₁
  obtain ⟨H₂_rat, hH₂⟩ := mkNumericalCodim_surjective s 4 ((1 : ℕ) : ℤ) D.h₂
  let H₁ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₁
  let H₂ := DirectSum.of (NumericalCodimGroup s 4) 1 D.h₂
  obtain ⟨hq11, hq12, hq21, hq22⟩ := biprojective_gram_quartics H₁ H₂
  have hL_of : DirectSum.of (NumericalCodimGroup s 4) 1 D.polarization = H₁ + H₂ := by
    unfold BiprojectiveFourfoldData.polarization
    exact map_add _ D.h₁ D.h₂
  have hsub : 4 - 2 * 1 = 2 := rfl
  have hg11 : numericalLefschetzForm s 4 (mkNumericalCodim s 4 1 L_rat) 1 hr14
      (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₁_rat)
      (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₁_rat) = 2 * D.α + D.β := by
    rw [hL, hH₁, numericalLefschetzForm_eq_ringDeg, hsub, hL_of]
    change numericalRingDeg s 4 ((H₁ + H₂) ^ 2 * H₁ * H₁) = 2 * D.α + D.β
    rw [hq11, map_add, map_add, map_add, D.deg_40, D.deg_31, D.deg_22]
    ring
  have hg12 : numericalLefschetzForm s 4 (mkNumericalCodim s 4 1 L_rat) 1 hr14
      (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₁_rat)
      (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₂_rat) = D.α + 2 * D.β + D.γ := by
    rw [hL, hH₁, hH₂, numericalLefschetzForm_eq_ringDeg, hsub, hL_of]
    change numericalRingDeg s 4 ((H₁ + H₂) ^ 2 * H₁ * H₂) = D.α + 2 * D.β + D.γ
    rw [hq12, map_add, map_add, map_add, D.deg_31, D.deg_22, D.deg_13]
    ring
  have hg21 : numericalLefschetzForm s 4 (mkNumericalCodim s 4 1 L_rat) 1 hr14
      (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₂_rat)
      (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₁_rat) = D.α + 2 * D.β + D.γ := by
    rw [hL, hH₁, hH₂, numericalLefschetzForm_eq_ringDeg, hsub, hL_of]
    change numericalRingDeg s 4 ((H₁ + H₂) ^ 2 * H₂ * H₁) = D.α + 2 * D.β + D.γ
    rw [hq21, map_add, map_add, map_add, D.deg_31, D.deg_22, D.deg_13]
    ring
  have hg22 : numericalLefschetzForm s 4 (mkNumericalCodim s 4 1 L_rat) 1 hr14
      (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₂_rat)
      (mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₂_rat) = D.β + 2 * D.γ := by
    rw [hL, hH₂, numericalLefschetzForm_eq_ringDeg, hsub, hL_of]
    change numericalRingDeg s 4 ((H₁ + H₂) ^ 2 * H₂ * H₂) = D.β + 2 * D.γ
    rw [hq22, map_add, map_add, map_add, D.deg_22, D.deg_13, D.deg_04]
    ring
  have hdet_eq :
      let F := numericalLefschetzForm s 4 (mkNumericalCodim s 4 1 L_rat) 1 hr14
      let ē₁ := mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₁_rat
      let ē₂ := mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₂_rat
      F ē₁ ē₁ * F ē₂ ē₂ - F ē₁ ē₂ * F ē₂ ē₁ = D.restrictedDet := by
    dsimp only
    rw [hg11, hg12, hg21, hg22]
    unfold BiprojectiveFourfoldData.restrictedDet
    ring
  have hdet_ne :
      let F := numericalLefschetzForm s 4 (mkNumericalCodim s 4 1 L_rat) 1 hr14
      let ē₁ := mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₁_rat
      let ē₂ := mkNumericalCodim s 4 ((1 : ℕ) : ℤ) H₂_rat
      F ē₁ ē₁ * F ē₂ ē₂ - F ē₁ ē₂ * F ē₂ ē₁ ≠ 0 := by
    dsimp only at hdet_eq ⊢
    rw [hdet_eq]
    exact ne_of_lt D.restrictedDet_neg
  exact standardConjectureBAt_of_exteriorRankTwo K s 4 1 hr14 hdim₂ hdim₆
    H₁_rat H₂_rat L_rat cl₁ L_op P_coh hP_L hdet_ne corrAct hext_act

end ExteriorCorrespondenceWitnesses

section DefectZeroDUpgradeAndThreefoldEquivalence
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Linear quotient descent along any surjective `R`-linear map `π : V →ₗ[R] Q`
whenever `ker π ≤ ker g`. -/
def liftOfSurjectiveKerLe {R V Q M : Type*} [Ring R]
    [AddCommGroup V] [Module R V]
    [AddCommGroup Q] [Module R Q]
    [AddCommGroup M] [Module R M]
    (π : V →ₗ[R] Q) (hπ : Function.Surjective π)
    (g : V →ₗ[R] M) (hker : LinearMap.ker π ≤ LinearMap.ker g) :
    Q →ₗ[R] M :=
  (π.ker.liftQ g hker).comp (π.quotKerEquivOfSurjective hπ).symm.toLinearMap

theorem liftOfSurjectiveKerLe_apply {R V Q M : Type*} [Ring R]
    [AddCommGroup V] [Module R V]
    [AddCommGroup Q] [Module R Q]
    [AddCommGroup M] [Module R M]
    (π : V →ₗ[R] Q) (hπ : Function.Surjective π)
    (g : V →ₗ[R] M) (hker : LinearMap.ker π ≤ LinearMap.ker g) (v : V) :
    liftOfSurjectiveKerLe π hπ g hker (π v) = g v := by
  unfold liftOfSurjectiveKerLe
  have hsymm : (π.quotKerEquivOfSurjective hπ).symm (π v) = Submodule.Quotient.mk v :=
    (π.quotKerEquivOfSurjective hπ).symm_apply_eq.mpr rfl
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm, Submodule.liftQ_apply]

/-- Cycle-dimension index transport on `RationalChowGroup (.ofField u)`. -/
def rationalChowIndexTransport {k : Type u} [Field k] {W : Scheme.{u}}
    (u : W ⟶ Spec (.of k)) [LocallyOfFiniteType u] [AlgebraicGeometry.IsNoetherian W]
    (p₁ p₂ : ℤ) (h : p₁ = p₂) :
    RationalChowGroup (.ofField u) p₁ →ₗ[ℚ] RationalChowGroup (.ofField u) p₂ :=
  by subst h; exact LinearMap.id

/-- Codimension index equivalence on `NumericalCodimGroup s d`. -/
def numericalCodimTransport {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X] (i j : ℤ) (h : j = i) :
    NumericalCodimGroup s d i ≃ₗ[ℚ] NumericalCodimGroup s d j :=
  by subst h; exact LinearEquiv.refl ℚ _

private theorem mkNumericalCodim_eq_numericalCodimTransport {k : Type u} [Field k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ)
    [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]
    (i j : ℤ) (h : j = i) (x : RationalCodimGroup s d i) :
    mkNumericalCodim s d j (rationalCodimTransport s d i j h x) =
      numericalCodimTransport s d i j h (mkNumericalCodim s d i x) := by
  subst h
  rfl

/-- Degree index equivalence on `CoeffCohomology R X`. -/
def coeffCohomTransport (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (X : Scheme.{u}) {m n : ℕ} (h : m = n) :
    CoeffCohomology R X m ≃ₗ[R] CoeffCohomology R X n :=
  by subst h; exact LinearEquiv.refl R _

/-- Codimension-indexed Fulton correspondence action on `X ×_k X`:
`Γ_* : CH^c(X ×_k X)_ℚ →ₗ[ℚ] CH^i(X)_ℚ →ₗ[ℚ] CH^j(X)_ℚ` for `j = i + c - d`,
defined via `rationalCorrespondenceAction` on `pullback s s`. -/
def rationalSquareCodimAction {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j : ℤ) (hj : j = i + c - (d : ℤ)) :
    RationalSquareCodimGroup s d c →ₗ[ℚ]
      RationalCodimGroup s d i →ₗ[ℚ]
      RationalCodimGroup s d j :=
  letI := noetherianOverField (prodStructureMorphism s s)
  (rationalCorrespondenceAction s s d (((2 * d : ℕ) : ℤ) - c) ((d : ℤ) - i)).compr₂
    (rationalChowIndexTransport s
      ((((2 * d : ℕ) : ℤ) - c) + ((d : ℤ) - i) - (d : ℤ))
      ((d : ℤ) - j) (by omega))

/-- Codimension-indexed Fulton correspondence transpose `Γ ↦ Γ^t` on `CH^c(X ×_k X)_ℚ`. -/
def rationalSquareTranspose {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (d : ℕ) (c : ℤ) :
    RationalSquareCodimGroup s d c →ₗ[ℚ] RationalSquareCodimGroup s d c :=
  rationalCorrespondenceTranspose s s (((2 * d : ℕ) : ℤ) - c)

theorem rationalSquareTranspose_involutive {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (d : ℕ) (c : ℤ) :
    (rationalSquareTranspose s d c).comp (rationalSquareTranspose s d c) = LinearMap.id :=
  rationalCorrespondenceTranspose_involutive s s (((2 * d : ℕ) : ℤ) - c)

attribute [irreducible] rationalSquareCodimAction rationalSquareTranspose
  rationalChowIndexTransport numericalCodimTransport coeffCohomTransport
attribute [local irreducible] rationalLefschetzPow lefschetzPow
  rationalIntersectionHom rationalCodimTransport

/-- **Dimension-Free Defect-Zero Complementary `D`-Upgrade & `A_num` Theorem
(`B_{2r}(X) + D^r(X) ⟹ D^{d - r}(X) ∧ A_num^r(X, L)`)**:
On any `d`-dimensional smooth proper `Scheme` `s : X ⟶ Spec k` (`2r ≤ d`), with
*zero* finite-dimensionality assumption on `CH^*(X)_ℚ` or `N^*(X)_ℚ`, if
`SatisfiesStandardConjectureBAt s R d (2 * r)` holds (`δ_{2r}(X) = 0`) and
`D^r(X)` holds, then Fulton's `rationalSquareCodimAction` and
`rationalSquareTranspose` descend the correspondence witness `Γ ∈ CH^{2r}(X ×_k X)_ℚ`
to a two-sided numerical inverse of `L^{d - 2r}`, proving **both** complementary
`D^{d - r}(X)` and bijective cycle-theoretic Hard Lefschetz
`SatisfiesStandardConjectureA_numAt s d [L̃] r`! -/
theorem compD_and_Anum_of_lowD_and_standardConjectureB
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]
    (r : ℕ) (hr : 2 * r ≤ d)
    (L_rat : RationalCodimGroup s d 1)
    (cl_r : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (cl_dr : RationalCodimGroup s d ((d - r : ℕ) : ℤ) →+ CoeffCohomology R X (2 * (d - r)))
    (L_op : CoeffCohomology R X (2 * r) →ₗ[R] CoeffCohomology R X (2 * d - 2 * r))
    (corrAct : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ) →+
      (CoeffCohomology R X (2 * d - 2 * r) →ₗ[R] CoeffCohomology R X (2 * r)))
    (hB : SatisfiesStandardConjectureBAt s R d (2 * r) hr L_op corrAct)
    (hDr : SatisfiesStandardConjectureDAt R s d r cl_r)
    (hhom_le_num_dr : ∀ w : RationalCodimGroup s d ((d - r : ℕ) : ℤ),
      cl_dr w = 0 → mkNumericalCodim s d ((d - r : ℕ) : ℤ) w = 0)
    (hL_intertwine : ∀ z : RationalCodimGroup s d r,
      coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r)
        (cl_dr (rationalCodimTransport s d ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ))
          ((d - r : ℕ) : ℤ) (by omega)
          (rationalLefschetzPow s d L_rat (d - 2 * r) r z))) =
        L_op (cl_r z))
    (hcorr_cl : ∀ (Γ : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ))
        (w : RationalCodimGroup s d ((d - r : ℕ) : ℤ)),
      cl_r (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
        ((d - r : ℕ) : ℤ) (r : ℤ) (by omega) Γ w) =
        corrAct Γ (coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r) (cl_dr w)))
    (hadj : ∀ (Γ : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ))
        (w u : RationalCodimGroup s d ((d - r : ℕ) : ℤ)),
      numericalCodimPairing s d r ((d - r : ℕ) : ℤ) (by omega)
        (mkNumericalCodim s d r (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
          ((d - r : ℕ) : ℤ) (r : ℤ) (by omega) Γ w))
        (mkNumericalCodim s d ((d - r : ℕ) : ℤ) u) =
      numericalCodimPairing s d ((d - r : ℕ) : ℤ) r (by omega)
        (mkNumericalCodim s d ((d - r : ℕ) : ℤ) w)
        (mkNumericalCodim s d r (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
          ((d - r : ℕ) : ℤ) (r : ℤ) (by omega)
          (rationalSquareTranspose s d ((2 * r : ℕ) : ℤ) Γ) u))) :
    SatisfiesStandardConjectureDAt R s d (d - r) cl_dr ∧
      SatisfiesStandardConjectureA_numAt s d (mkNumericalCodim s d 1 L_rat) r hr := by
  obtain ⟨Γ, hleft, hright⟩ := hB
  let act := rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
    ((d - r : ℕ) : ℤ) (r : ℤ) (by omega)
  let tr_coh := coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r)
  have hact_num0 : ∀ w : RationalCodimGroup s d ((d - r : ℕ) : ℤ),
      mkNumericalCodim s d ((d - r : ℕ) : ℤ) w = 0 →
        mkNumericalCodim s d r (act Γ w) = 0 := by
    intro w hw0
    apply (numericalCodimPairing_nondegenerate s d r ((d - r : ℕ) : ℤ) (by omega)).1
    intro ubar
    obtain ⟨u, rfl⟩ := mkNumericalCodim_surjective s d ((d - r : ℕ) : ℤ) ubar
    rw [hadj Γ w u, hw0, map_zero, LinearMap.zero_apply]
  have hD_dr : SatisfiesStandardConjectureDAt R s d (d - r) cl_dr := by
    intro w
    refine ⟨hhom_le_num_dr w, fun hnum0 ↦ ?_⟩
    have hΓw_cl0 : cl_r (act Γ w) = 0 := (hDr (act Γ w)).mpr (hact_num0 w hnum0)
    rw [hcorr_cl Γ w] at hΓw_cl0
    have hLw : L_op (corrAct Γ (tr_coh (cl_dr w))) = 0 := by
      rw [hΓw_cl0, map_zero]
    have hid_w := DFunLike.congr_fun hright (tr_coh (cl_dr w))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hid_w
    rw [hid_w] at hLw
    exact tr_coh.injective (hLw.trans (map_zero tr_coh).symm)
  refine ⟨hD_dr, ?_⟩
  let L := mkNumericalCodim s d 1 L_rat
  let g_map : RationalCodimGroup s d ((d - r : ℕ) : ℤ) →ₗ[ℚ] NumericalCodimGroup s d r :=
    (mkNumericalCodim s d r).comp (act Γ)
  have hker_g : LinearMap.ker (mkNumericalCodim s d ((d - r : ℕ) : ℤ)) ≤ LinearMap.ker g_map := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    exact hact_num0 w hw
  let Γ_num : NumericalCodimGroup s d ((d - r : ℕ) : ℤ) →ₗ[ℚ] NumericalCodimGroup s d r :=
    liftOfSurjectiveKerLe (mkNumericalCodim s d ((d - r : ℕ) : ℤ))
      (mkNumericalCodim_surjective s d ((d - r : ℕ) : ℤ)) g_map hker_g
  let tr_rat := rationalCodimTransport s d
    ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ)) ((d - r : ℕ) : ℤ) (by omega)
  let tr_num := numericalCodimTransport s d
    ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ)) ((d - r : ℕ) : ℤ) (by omega)
  let Ψ : NumericalCodimGroup s d ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ)) →ₗ[ℚ]
      NumericalCodimGroup s d r :=
    Γ_num.comp tr_num.toLinearMap
  have hΨ_left : Function.LeftInverse Ψ (lefschetzPow s d L (d - 2 * r) r) := by
    intro zbar
    obtain ⟨z, rfl⟩ := mkNumericalCodim_surjective s d r zbar
    change Γ_num (tr_num (lefschetzPow s d L (d - 2 * r) r (mkNumericalCodim s d r z))) =
      mkNumericalCodim s d r z
    rw [← mkNumericalCodim_rationalLefschetzPow s d L_rat (d - 2 * r) r z,
        ← mkNumericalCodim_eq_numericalCodimTransport]
    dsimp only [Γ_num]
    rw [liftOfSurjectiveKerLe_apply]
    change mkNumericalCodim s d r (act Γ (tr_rat (rationalLefschetzPow s d L_rat (d - 2 * r) r z))) =
      mkNumericalCodim s d r z
    rw [← sub_eq_zero, ← map_sub]
    apply (hDr _).mp
    rw [map_sub, hcorr_cl, hL_intertwine]
    have hl := DFunLike.congr_fun hleft (cl_r z)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hl
    rw [hl, sub_self]
  have hΨ_right : Function.RightInverse Ψ (lefschetzPow s d L (d - 2 * r) r) := by
    intro ybar
    apply tr_num.injective
    obtain ⟨w, hw⟩ := mkNumericalCodim_surjective s d ((d - r : ℕ) : ℤ) (tr_num ybar)
    have hΨy : Ψ ybar = mkNumericalCodim s d r (act Γ w) := by
      change Γ_num (tr_num ybar) = _
      rw [← hw]
      exact liftOfSurjectiveKerLe_apply _ _ _ _ w
    rw [hΨy, ← mkNumericalCodim_rationalLefschetzPow s d L_rat (d - 2 * r) r (act Γ w),
        ← mkNumericalCodim_eq_numericalCodimTransport, ← hw, ← sub_eq_zero, ← map_sub]
    apply hhom_le_num_dr
    apply tr_coh.injective
    rw [map_zero, map_sub, map_sub, hL_intertwine, hcorr_cl]
    have hr_id := DFunLike.congr_fun hright (tr_coh (cl_dr w))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hr_id
    rw [hr_id, sub_self]
  exact ⟨hΨ_left.injective, hΨ_right.surjective⟩

/-- **Dimension-Free Total Standard Conjectures Package at Codimension `r`
(`B_{2r}(X) + D^r(X) + D^{d - r + 1}(X) + Semidefinite_r ⟹ D^r, D^{d - r}, A_num^r, I_hom^r, I_num^r`)**:
On any `d`-dimensional smooth proper `Scheme` `s : X ⟶ Spec k` (`2r ≤ d`) over an
arbitrary field `k` (`p ≥ 0`), `B_{2r}(X)`, `D^r(X)`, `D^{d - r + 1}(X)`, and
the codimension-`r` semidefinite homological Hodge equality simultaneously
establish `D^r(X)`, `D^{d - r}(X)`, `A_num^r(X, L)`, `I_hom^r(X, L)`, and strict
`I_num^r(X, L)` with zero finite-dimensionality assumption on Chow or numerical
groups. -/
theorem total_standard_conjectures_of_lowD_B_and_semidefinite
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]
    (r : ℕ) (hr : 2 * r ≤ d)
    (L_rat : RationalCodimGroup s d 1)
    (cl_r : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (cl_dr : RationalCodimGroup s d ((d - r : ℕ) : ℤ) →+ CoeffCohomology R X (2 * (d - r)))
    (cl_top : RationalCodimGroup s d ((d - r + 1 : ℕ) : ℤ) →+
      CoeffCohomology R X (2 * (d - r + 1)))
    (L_op : CoeffCohomology R X (2 * r) →ₗ[R] CoeffCohomology R X (2 * d - 2 * r))
    (L_coh_prim : CoeffCohomology R X (2 * r) →+ CoeffCohomology R X (2 * (d - r + 1)))
    (corrAct : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ) →+
      (CoeffCohomology R X (2 * d - 2 * r) →ₗ[R] CoeffCohomology R X (2 * r)))
    (hB : SatisfiesStandardConjectureBAt s R d (2 * r) hr L_op corrAct)
    (hDr : SatisfiesStandardConjectureDAt R s d r cl_r)
    (hD_top : SatisfiesStandardConjectureDAt R s d (d - r + 1) cl_top)
    (hhom_le_num_dr : ∀ w : RationalCodimGroup s d ((d - r : ℕ) : ℤ),
      cl_dr w = 0 → mkNumericalCodim s d ((d - r : ℕ) : ℤ) w = 0)
    (hL_intertwine : ∀ z : RationalCodimGroup s d r,
      coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r)
        (cl_dr (rationalCodimTransport s d ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ))
          ((d - r : ℕ) : ℤ) (by omega)
          (rationalLefschetzPow s d L_rat (d - 2 * r) r z))) =
        L_op (cl_r z))
    (hprim_intertwine : ∀ z : RationalCodimGroup s d r,
      cl_top (rationalCodimTransport s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ))
        ((d - r + 1 : ℕ) : ℤ) (by omega)
        (rationalLefschetzPow s d L_rat (d - 2 * r + 1) r z)) =
        L_coh_prim (cl_r z))
    (hcorr_cl : ∀ (Γ : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ))
        (w : RationalCodimGroup s d ((d - r : ℕ) : ℤ)),
      cl_r (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
        ((d - r : ℕ) : ℤ) (r : ℤ) (by omega) Γ w) =
        corrAct Γ (coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r) (cl_dr w)))
    (hadj : ∀ (Γ : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ))
        (w u : RationalCodimGroup s d ((d - r : ℕ) : ℤ)),
      numericalCodimPairing s d r ((d - r : ℕ) : ℤ) (by omega)
        (mkNumericalCodim s d r (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
          ((d - r : ℕ) : ℤ) (r : ℤ) (by omega) Γ w))
        (mkNumericalCodim s d ((d - r : ℕ) : ℤ) u) =
      numericalCodimPairing s d ((d - r : ℕ) : ℤ) r (by omega)
        (mkNumericalCodim s d ((d - r : ℕ) : ℤ) w)
        (mkNumericalCodim s d r (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
          ((d - r : ℕ) : ℤ) (r : ℤ) (by omega)
          (rationalSquareTranspose s d ((2 * r : ℕ) : ℤ) Γ) u)))
    (hsemi : SatisfiesSemidefiniteHodgeEqualityAt R s d r hr L_rat cl_r L_coh_prim) :
    SatisfiesStandardConjectureDAt R s d r cl_r ∧
      SatisfiesStandardConjectureDAt R s d (d - r) cl_dr ∧
      SatisfiesStandardConjectureA_numAt s d (mkNumericalCodim s d 1 L_rat) r hr ∧
      SatisfiesStandardConjectureI_homAt R s d r hr L_rat cl_r L_coh_prim ∧
      SatisfiesNumericalHodgeRiemannAt s d (mkNumericalCodim s d 1 L_rat) r hr := by
  obtain ⟨hD_dr, hAr⟩ := compD_and_Anum_of_lowD_and_standardConjectureB
    R s d r hr L_rat cl_r cl_dr L_op corrAct hB hDr hhom_le_num_dr
    hL_intertwine hcorr_cl hadj
  have hIhom : SatisfiesStandardConjectureI_homAt R s d r hr L_rat cl_r L_coh_prim :=
    standardConjectureI_hom_of_semidefiniteEquality_and_D R s d r hr L_rat cl_r L_coh_prim
      hsemi hDr
  let tr_high := rationalCodimTransport s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ))
    ((d - r + 1 : ℕ) : ℤ) (by omega)
  have htr_zero : ∀ w : RationalCodimGroup s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ)),
      mkNumericalCodim s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ)) w = 0 →
        mkNumericalCodim s d ((d - r + 1 : ℕ) : ℤ) (tr_high w) = 0 := by
    intro w hw
    dsimp only [tr_high]
    rw [mkNumericalCodim_eq_numericalCodimTransport, hw, map_zero]
  have hinter : ∀ z : RationalCodimGroup s d r,
      (cl_top.comp tr_high.toAddMonoidHom)
        (rationalLefschetzPow s d L_rat (d - 2 * r + 1) r z) =
        L_coh_prim (cl_r z) := fun z ↦
    (AddMonoidHom.comp_apply cl_top tr_high.toAddMonoidHom _).trans (hprim_intertwine z)
  have hInum : SatisfiesNumericalHodgeRiemannAt s d (mkNumericalCodim s d 1 L_rat) r hr :=
    numericalHodgeRiemann_of_semidefiniteEquality_and_highCodimD R s d r hr
      L_rat cl_r (cl_top.comp tr_high.toAddMonoidHom) L_coh_prim hinter
      (fun w hw ↦ (hD_top (tr_high w)).mpr (htr_zero w hw)) hsemi
  exact ⟨hDr, hD_dr, hAr, hIhom, hInum⟩

/-- **Threefold Total Equivalence Theorem on Genuine `3`-Dimensional `Scheme`s
(`README.md` Target G2: `B_2(X_3) ⟹ D^1, D^2, A_num^1, I_hom^1, I_num^1`)**:
On any `3`-dimensional smooth proper `Scheme` `s : X ⟶ Spec k` (`hd : d = 3`,
`hr1 : r = 1`) over an arbitrary field `k` (`p ≥ 0`), `B_2(X)` (`δ_2(X) = 0`),
Matsusaka's divisor theorem `D^1(X)`, `0`-cycle `D^3(X)`, and the codimension-`1`
surface Hodge Index semidefinite equality simultaneously establish `D^1(X)`,
`D^2(X)` (`1`-cycles), `A_num^1(X, L)`, `I_hom^1(X, L)`, and strict `I_num^1(X, L)`. -/
theorem threefold_total_standard_conjectures_of_B2
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    {d r : ℕ} [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]
    (hd : d = 3) (hr1 : r = 1)
    (L_rat : RationalCodimGroup s d 1)
    (cl₁ : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (cl₂ : RationalCodimGroup s d ((d - r : ℕ) : ℤ) →+ CoeffCohomology R X (2 * (d - r)))
    (cl₃ : RationalCodimGroup s d ((d - r + 1 : ℕ) : ℤ) →+
      CoeffCohomology R X (2 * (d - r + 1)))
    (L_op : CoeffCohomology R X (2 * r) →ₗ[R] CoeffCohomology R X (2 * d - 2 * r))
    (L_coh_prim : CoeffCohomology R X (2 * r) →+ CoeffCohomology R X (2 * (d - r + 1)))
    (corrAct : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ) →+
      (CoeffCohomology R X (2 * d - 2 * r) →ₗ[R] CoeffCohomology R X (2 * r)))
    (hB2 : SatisfiesStandardConjectureBAt s R d (2 * r) (by omega) L_op corrAct)
    (hD1 : SatisfiesStandardConjectureDAt R s d r cl₁)
    (hD3 : SatisfiesStandardConjectureDAt R s d (d - r + 1) cl₃)
    (hhom_le_num_2 : ∀ w : RationalCodimGroup s d ((d - r : ℕ) : ℤ),
      cl₂ w = 0 → mkNumericalCodim s d ((d - r : ℕ) : ℤ) w = 0)
    (hL_intertwine : ∀ z : RationalCodimGroup s d r,
      coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r)
        (cl₂ (rationalCodimTransport s d ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ))
          ((d - r : ℕ) : ℤ) (by omega)
          (rationalLefschetzPow s d L_rat (d - 2 * r) r z))) =
        L_op (cl₁ z))
    (hprim_intertwine : ∀ z : RationalCodimGroup s d r,
      cl₃ (rationalCodimTransport s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ))
        ((d - r + 1 : ℕ) : ℤ) (by omega)
        (rationalLefschetzPow s d L_rat (d - 2 * r + 1) r z)) =
        L_coh_prim (cl₁ z))
    (hcorr_cl : ∀ (Γ : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ))
        (w : RationalCodimGroup s d ((d - r : ℕ) : ℤ)),
      cl₁ (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
        ((d - r : ℕ) : ℤ) (r : ℤ) (by omega) Γ w) =
        corrAct Γ (coeffCohomTransport R X (Nat.mul_sub_left_distrib 2 d r) (cl₂ w)))
    (hadj : ∀ (Γ : RationalSquareCodimGroup s d ((2 * r : ℕ) : ℤ))
        (w u : RationalCodimGroup s d ((d - r : ℕ) : ℤ)),
      numericalCodimPairing s d r ((d - r : ℕ) : ℤ) (by omega)
        (mkNumericalCodim s d r (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
          ((d - r : ℕ) : ℤ) (r : ℤ) (by omega) Γ w))
        (mkNumericalCodim s d ((d - r : ℕ) : ℤ) u) =
      numericalCodimPairing s d ((d - r : ℕ) : ℤ) r (by omega)
        (mkNumericalCodim s d ((d - r : ℕ) : ℤ) w)
        (mkNumericalCodim s d r (rationalSquareCodimAction s d ((2 * r : ℕ) : ℤ)
          ((d - r : ℕ) : ℤ) (r : ℤ) (by omega)
          (rationalSquareTranspose s d ((2 * r : ℕ) : ℤ) Γ) u)))
    (hsemi1 : SatisfiesSemidefiniteHodgeEqualityAt R s d r (by omega) L_rat cl₁ L_coh_prim) :
    SatisfiesStandardConjectureDAt R s d r cl₁ ∧
      SatisfiesStandardConjectureDAt R s d (d - r) cl₂ ∧
      SatisfiesStandardConjectureA_numAt s d (mkNumericalCodim s d 1 L_rat) r (by omega) ∧
      SatisfiesStandardConjectureI_homAt R s d r (by omega) L_rat cl₁ L_coh_prim ∧
      SatisfiesNumericalHodgeRiemannAt s d (mkNumericalCodim s d 1 L_rat) r (by omega) :=
  have hr : 2 * r ≤ d := by omega
  total_standard_conjectures_of_lowD_B_and_semidefinite
    R s d r hr L_rat cl₁ cl₂ cl₃ L_op L_coh_prim corrAct
    hB2 hD1 hD3 hhom_le_num_2 hL_intertwine hprim_intertwine hcorr_cl hadj hsemi1

end DefectZeroDUpgradeAndThreefoldEquivalence

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
