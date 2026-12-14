/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.DisjointUnionKunnethChainMap

/-!
# Pillar XXII-A3 — All-Degree Disjoint-Union Cohomology Künneth Product & Oriented Writhe Additivity

Descends `disjointUnionCochainBilin` via `disjointUnionCochainBilin_leibniz` to an `R`-linear
all-degree cohomology Künneth product across `D₁.disjointUnion D₂` over *every* commutative ring `R`
and arbitrary `(h, t) ∈ R × R`, together with oriented `(n₊, n₋, writhe)` additivity across
`OrientedCheckerboardLinkDiagram.disjointUnion`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u v

section AllDegreeCohomologyKunneth

/-- Uniform coboundary submodule `B^p(C) ≤ ker(d^p)` (`⊥` for `p = 0`, `im(d^n)` for `p = n + 1`). -/
def NatCochainComplex.coboundarySubmodule {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) : ∀ p : ℕ, Submodule R (LinearMap.ker (C.d p))
  | 0 => ⊥
  | n + 1 => C.BSuccSubmodule n

/-- Uniform all-degree cohomology `H^p(C) = ker(d^p) ⧸ B^p(C)` (`natH 0 ≃ₗ[R] HZero`,
`natH (n + 1) = HSucc n` definitionally). -/
abbrev NatCochainComplex.natH {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) (p : ℕ) : Type v :=
  (LinearMap.ker (C.d p)) ⧸ C.coboundarySubmodule p

/-- Canonical `R`-linear identification `C.natH 0 ≃ₗ[R] C.HZero`. -/
noncomputable def NatCochainComplex.natHZeroEquiv {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) : C.natH 0 ≃ₗ[R] C.HZero :=
  Submodule.quotEquivOfEqBot (⊥ : Submodule R (LinearMap.ker (C.d 0))) rfl

/-- Canonical `R`-linear identification `C.natH (n + 1) ≃ₗ[R] C.HSucc n`. -/
def NatCochainComplex.natHSuccEquiv {R : Type u} [CommRing R]
    (C : NatCochainComplex.{u, v} R) (n : ℕ) : C.natH (n + 1) ≃ₗ[R] C.HSucc n :=
  LinearEquiv.refl R _

private theorem diagram_mem_coboundarySubmodule_of_recast_d
    {R : Type u} [CommRing R] (h t : R) {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    {r s : ℕ} (hrs : s = r + 1) (u : (D.toNatCochainComplex R h t).obj r)
    (z : LinearMap.ker ((D.toNatCochainComplex R h t).d s))
    (hz : z.1 = recastDiagramDegObj h t D (by omega : r + 1 = s)
      ((D.toNatCochainComplex R h t).d r u)) :
    z ∈ (D.toNatCochainComplex R h t).coboundarySubmodule s := by
  subst hrs; exact ⟨u, hz.symm⟩

/-- Cocycle-level `R`-bilinear product `ker(d₁^p) →ₗ[R] ker(d₂^q) →ₗ[R] H^{p+q}(D₁ ⊔ D₂)`. -/
def disjointUnionCocycleToNatH (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (p q : ℕ) :
    LinearMap.ker ((D₁.toNatCochainComplex R h t).d p) →ₗ[R]
      LinearMap.ker ((D₂.toNatCochainComplex R h t).d q) →ₗ[R]
        ((D₁.disjointUnion D₂).toNatCochainComplex R h t).natH (p + q) where
  toFun z₁ :=
    { toFun := fun z₂ =>
        Submodule.Quotient.mk ⟨disjointUnionCochainBilin R h t D₁ D₂ p q z₁.1 z₂.1, by
          rw [LinearMap.mem_ker, disjointUnionCochainBilin_leibniz, z₁.2, z₂.2]
          simp⟩
      map_add' := fun z₂ w₂ => by
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp
      map_smul' := fun r z₂ => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext; simp }
  map_add' z₁ w₁ := by
    apply LinearMap.ext; intro z₂
    dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp
  map_smul' r z₁ := by
    apply LinearMap.ext; intro z₂
    dsimp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext; simp

/-- `R`-bilinear all-degree cohomology product
`H^p(D₁; R, h, t) →ₗ[R] H^q(D₂; R, h, t) →ₗ[R] H^{p + q}(D₁ ⊔ D₂; R, h, t)`. -/
def disjointUnionNatCohomologyBilin (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (p q : ℕ) :
    (D₁.toNatCochainComplex R h t).natH p →ₗ[R]
      (D₂.toNatCochainComplex R h t).natH q →ₗ[R]
        ((D₁.disjointUnion D₂).toNatCochainComplex R h t).natH (p + q) :=
  let rightLift : LinearMap.ker ((D₁.toNatCochainComplex R h t).d p) →ₗ[R]
      ((D₂.toNatCochainComplex R h t).natH q →ₗ[R]
        ((D₁.disjointUnion D₂).toNatCochainComplex R h t).natH (p + q)) :=
    { toFun := fun z₁ =>
        Submodule.liftQ ((D₂.toNatCochainComplex R h t).coboundarySubmodule q)
          (disjointUnionCocycleToNatH R h t D₁ D₂ p q z₁)
          (by
            intro z₂ hz₂
            rw [LinearMap.mem_ker]
            change Submodule.Quotient.mk _ = 0
            rw [Submodule.Quotient.mk_eq_zero]
            cases q with
            | zero =>
                have hz0 : z₂.1 = 0 := congrArg Subtype.val ((Submodule.mem_bot R).mp hz₂)
                convert Submodule.zero_mem _
                simp [hz0]
            | succ q' =>
                obtain ⟨u₂, hu₂⟩ := hz₂
                refine diagram_mem_coboundarySubmodule_of_recast_d h t (D₁.disjointUnion D₂)
                  rfl ((-1 : R) ^ p • disjointUnionCochainBilin R h t D₁ D₂ p q' z₁.1 u₂) _ ?_
                have hleib := disjointUnionCochainBilin_leibniz R h t D₁ D₂ p q' z₁.1 u₂
                rw [z₁.2, hu₂] at hleib
                simp only [LinearMap.zero_apply, map_zero, zero_add] at hleib
                change _ = ((D₁.disjointUnion D₂).toNatCochainComplex R h t).d (p + q')
                    ((-1 : R) ^ p • disjointUnionCochainBilin R h t D₁ D₂ p q' z₁.1 u₂)
                rw [map_smul, hleib, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
                rfl)
      map_add' := fun z₁ w₁ => by
        apply LinearMap.ext; intro q₂
        refine Submodule.Quotient.induction_on _ q₂ (fun z₂ => ?_)
        simp only [Submodule.liftQ_apply, LinearMap.add_apply, map_add]
      map_smul' := fun r z₁ => by
        apply LinearMap.ext; intro q₂
        refine Submodule.Quotient.induction_on _ q₂ (fun z₂ => ?_)
        simp only [Submodule.liftQ_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul] }
  Submodule.liftQ ((D₁.toNatCochainComplex R h t).coboundarySubmodule p) rightLift
    (by
      intro z₁ hz₁
      rw [LinearMap.mem_ker]
      apply LinearMap.ext; intro q₂
      refine Submodule.Quotient.induction_on _ q₂ (fun z₂ => ?_)
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      cases p with
      | zero =>
          have hz0 : z₁.1 = 0 := congrArg Subtype.val ((Submodule.mem_bot R).mp hz₁)
          convert Submodule.zero_mem _
          simp [hz0]
      | succ p' =>
          obtain ⟨u₁, hu₁⟩ := hz₁
          refine diagram_mem_coboundarySubmodule_of_recast_d h t (D₁.disjointUnion D₂)
            (by omega : (p' + 1) + q = (p' + q) + 1)
            (disjointUnionCochainBilin R h t D₁ D₂ p' q u₁ z₂.1) _ ?_
          have hleib := disjointUnionCochainBilin_leibniz R h t D₁ D₂ p' q u₁ z₂.1
          rw [hu₁, z₂.2] at hleib
          simp only [map_zero, smul_zero, add_zero] at hleib
          apply (recastDiagramDegObj h t (D₁.disjointUnion D₂)
            (by omega : (p' + 1) + q = (p' + q) + 1)).injective
          rw [hleib]
          funext w; rfl)

/-- **All-Degree Disjoint-Union Cohomology Künneth Product**:
`H^p(D₁; R, h, t) ⊗_R H^q(D₂; R, h, t) →ₗ[R] H^{p + q}(D₁ ⊔ D₂; R, h, t)`. -/
def disjointUnionNatCohomologyKunneth (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (p q : ℕ) :
    TensorProduct R ((D₁.toNatCochainComplex R h t).natH p)
      ((D₂.toNatCochainComplex R h t).natH q) →ₗ[R]
        ((D₁.disjointUnion D₂).toNatCochainComplex R h t).natH (p + q) :=
  TensorProduct.lift (disjointUnionNatCohomologyBilin R h t D₁ D₂ p q)

@[simp]
theorem disjointUnionNatCohomologyKunneth_tmul (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (p q : ℕ)
    (z₁ : LinearMap.ker ((D₁.toNatCochainComplex R h t).d p))
    (z₂ : LinearMap.ker ((D₂.toNatCochainComplex R h t).d q)) :
    disjointUnionNatCohomologyKunneth R h t D₁ D₂ p q
        (TensorProduct.tmul R (Submodule.Quotient.mk z₁) (Submodule.Quotient.mk z₂)) =
      disjointUnionCocycleToNatH R h t D₁ D₂ p q z₁ z₂ :=
  rfl

/-- Oriented disjoint union of two oriented checkerboard link diagrams. -/
def OrientedCheckerboardLinkDiagram.disjointUnion {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : OrientedCheckerboardLinkDiagram n₁ m₁) (D₂ : OrientedCheckerboardLinkDiagram n₂ m₂) :
    OrientedCheckerboardLinkDiagram (n₁ + n₂) (m₁ + m₂) where
  diagram := D₁.diagram.disjointUnion D₂.diagram
  isPositive := appendVertex D₁.isPositive D₂.isPositive

/-- Additivity of `(posCount, negCount, writhe)` across `OrientedCheckerboardLinkDiagram.disjointUnion`. -/
theorem OrientedCheckerboardLinkDiagram.disjointUnion_counts_and_writhe {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : OrientedCheckerboardLinkDiagram n₁ m₁) (D₂ : OrientedCheckerboardLinkDiagram n₂ m₂) :
    (D₁.disjointUnion D₂).posCount = D₁.posCount + D₂.posCount ∧
      (D₁.disjointUnion D₂).negCount = D₁.negCount + D₂.negCount ∧
      (D₁.disjointUnion D₂).writhe = D₁.writhe + D₂.writhe := by
  have hpos : (D₁.disjointUnion D₂).posCount = D₁.posCount + D₂.posCount := by
    change cubeWeight (appendVertex D₁.isPositive D₂.isPositive) =
      cubeWeight D₁.isPositive + cubeWeight D₂.isPositive
    rw [cubeWeight_eq_left_add_right, leftCubeVertex_append, rightCubeVertex_append]
  have hneg : (D₁.disjointUnion D₂).negCount = D₁.negCount + D₂.negCount := by
    have hflip : ∀ {n : ℕ} (s : Fin n → Bool),
        (Finset.univ.filter (fun i : Fin n => s i = false)).card =
          cubeWeight (fun i => !s i) := by
      intro n s; simp [cubeWeight]
    dsimp [OrientedCheckerboardLinkDiagram.negCount, OrientedCheckerboardLinkDiagram.disjointUnion]
    rw [hflip, hflip, hflip]
    have happ : (fun k => !appendVertex D₁.isPositive D₂.isPositive k) =
        appendVertex (fun i => !D₁.isPositive i) (fun j => !D₂.isPositive j) := by
      funext k; rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;> simp
    rw [happ, cubeWeight_eq_left_add_right, leftCubeVertex_append, rightCubeVertex_append]
  refine ⟨hpos, hneg, ?_⟩
  dsimp [OrientedCheckerboardLinkDiagram.writhe]
  rw [hpos, hneg]; omega

end AllDegreeCohomologyKunneth

end TruthMines.SmoothPoincare4D
