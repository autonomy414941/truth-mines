/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperRefinedProduct
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RationalChowRing

/-! # Fulton correspondence operations on genuine Chow groups

For smooth proper schemes over a field, the correspondence action
and transpose use the actual scheme fiber products and
Fulton diagonal refined intersection. The transpose is involutive.
See Fulton, Intersection Theory, second edition, Definitions 16.1.1--2
and Proposition 16.1.1(b). These are operations on Chow groups, not a
construction of the action on etale cohomology. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open NormalDeformation NormalDeformation.ChangeAmbient ChowPush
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
    [_root_.AlgebraicGeometry.IsNoetherian W]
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
  have hcomp := DFunLike.congr_fun (ChangeAmbient.properComp
    (pullbackSymmetry sX sY).hom (pullbackSymmetry sY sX).hom
    (prodStructureMorphism sX sY) (prodStructureMorphism sY sX) (prodStructureMorphism sX sY)
    (pullbackSymmetry_over sX sY) (pullbackSymmetry_over sY sX)
    (by rw [Category.assoc, pullbackSymmetry_over sY sX, pullbackSymmetry_over sX sY]) p) Γ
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

/-- Refined-support form of the integral Chow correspondence action
(Fulton, *Intersection Theory*, Definition 8.1.1, and Stacks §42.62):
`Γ_* : CH_p(X ×_k Y) →+ CH_q(X) →+ CH_{p + q - dX}(Y)` on proper `k`-schemes
with `X` smooth of relative dimension `dX`, defined via `refinedIntersection` on
`(X ×_k Y) ×_X X` followed by proper projection to `Y`. The comparison with the formula using
ordinary multiplication after flat pullback to the smooth product, the classical
form of Fulton Definition 16.1.2, has not been formalized here. -/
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

attribute [irreducible] chowCorrespondenceTranspose rationalCorrespondenceTranspose
  chowCorrespondenceAction rationalCorrespondenceAction

end FultonCorrespondenceCalculus

section SquareCycleGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

/-- Codimension-`i` rational Chow group `CH^i(X ×_k X)_ℚ` on the genuine scheme
fiber square `pullback s s`, indexed relative to `2 * d`. This is the
usual codimension group when `d` is the constant dimension of `X`. -/
abbrev RationalSquareCodimGroup [LocallyOfFiniteType s] [QuasiCompact s] (d : ℕ) (i : ℤ) :=
  letI := noetherianOverField (prodStructureMorphism s s)
  RationalChowGroup (.ofField (prodStructureMorphism s s)) (((2 * d : ℕ) : ℤ) - i)

end SquareCycleGroups

/-- Cycle-dimension index transport on `RationalChowGroup (.ofField u)`. -/
def rationalChowIndexTransport {k : Type u} [Field k] {W : Scheme.{u}}
    (u : W ⟶ Spec (.of k)) [LocallyOfFiniteType u] [_root_.AlgebraicGeometry.IsNoetherian W]
    (p₁ p₂ : ℤ) (h : p₁ = p₂) :
    RationalChowGroup (.ofField u) p₁ →ₗ[ℚ] RationalChowGroup (.ofField u) p₂ :=
  by subst h; exact LinearMap.id


/-- Codimension-indexed Fulton correspondence action on `X ×_k X`:
`Γ_* : CH^c(X ×_k X)_ℚ →ₗ[ℚ] CH^i(X)_ℚ →ₗ[ℚ] CH^j(X)_ℚ` for `j = i + c - d`,
defined via `rationalCorrespondenceAction` on `pullback s s`. -/
def rationalSquareCodimAction {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [_root_.AlgebraicGeometry.IsNoetherian X]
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

attribute [irreducible] rationalSquareCodimAction rationalSquareTranspose rationalChowIndexTransport

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
