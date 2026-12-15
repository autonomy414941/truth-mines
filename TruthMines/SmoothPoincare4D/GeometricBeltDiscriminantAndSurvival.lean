/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.TwoCableCohomologyAndBeltEvalInjection

/-!
# Pillar XXIV-E — Geometric Belt-Quotient Evaluation via `hopfHTwoEquiv` & Exact Frobenius Discriminant `-(h² + 4t)`

Directly fulfills Early Draft Feedback #16 (`#issuecomment-7718903710`) Risk 5 and Suggestion 4:

1. **Genuine Geometric Belt-Disk Split Quotient vs. Abstract `R² ≃ R²` Basis Transport**:
   - Defines the `1 → 2` belt-disk split cobordism map
     `twoUnlinkBeltSplitMap R h t : H⁰(oneUnknotDiagram) →ₗ[R] H⁰(twoUnlinkDiagram)` directly from
     `frobeniusComulCoeff h t` (`1 ↦ Δ(1) = X ⊗ 1 + 1 ⊗ X - h(1 ⊗ 1)`, `X ↦ Δ(X) = X ⊗ X + t(1 ⊗ 1)`)
     and its geometric quotient
     `TwoUnlinkGeometricBeltQuotient R h t := H⁰(twoUnlinkDiagram) ⧸ im(twoUnlinkBeltSplitMap R h t)`.
   - Identifies `TwoUnlinkGeometricBeltQuotient R h t ≃ₗ[R] H²(hopfLinkDiagram; R, h, t) ≃ₗ[R] (Fin 2 → R)`
     directly via `hopfHTwoEquiv` (`(v₁ - v₂, v₀ + h v₂ - t v₃)`).
   - Defines the direct `0`-smoothing geometric transfer
     `hopfGeometricBeltQuotientEval R h t : H⁰(hopfLinkDiagram) →ₗ[R] TwoUnlinkGeometricBeltQuotient R h t`
     (with **zero** abstract `beltUnknotHZeroEquiv` basis transport!).
2. **Exact Frobenius Discriminant Theorem (`det = -(h² + 4t)`)**:
   - Under `hopfHZeroEquiv` and `hopfHTwoEquiv`, `hopfGeometricBeltQuotientEval` is represented over
     *every* commutative ring `R` by `beltDiscriminantMatrix R h t = !![2, -h; -h, -(2 * t)]` of
     determinant **`-(h ^ 2 + 4 * t)`**.
   - At `h = 0, t = 0` (undeformed Khovanov homology), `hopfQuadraticPairClass` (`X ⊗ X = Δ(X)`)
     vanishes identically in `TwoUnlinkGeometricBeltQuotient R 0 0` over *every* commutative ring `R`.
   - Over *every* field `k` and `(h, t) ∈ k × k`, the concrete cocycles `hopfOppositePairClass` and
     `hopfQuadraticPairClass` remain `k`-linearly independent in `TwoUnlinkGeometricBeltQuotient k h t`
     (equivalently, `hopfGeometricBeltQuotientEval k h t` has trivial kernel on their span)
     **if and only if `h ^ 2 + 4 * t ≠ 0`** — isolating why étale Lee / Bar-Natan / Ren quadratic-cover
     parameters (`h = 0, t = F ≠ 0`, `char(k) ≠ 2`) are both necessary and sufficient for survival.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u

/-- Direct `0`-smoothing state transfer `H⁰(hopfLinkDiagram; R, h, t) →ₗ[R] H⁰(twoUnlinkDiagram; R, h, t)`
copying the `2`-circle `0`-smoothing cochain values `(1⊗1, X⊗1, 1⊗X, X⊗X)` verbatim (with zero
abstract basis transport). -/
def hopfToTwoUnlinkZeroStateMap (R : Type u) [CommRing R] (h t : R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).HZero →ₗ[R]
      (twoUnlinkDiagram.toNatCochainComplex R h t).HZero where
  toFun z :=
    let f := diagramObjZeroEquiv R h t hopfLinkDiagram z.1
    (twoUnlinkHZeroEquiv R h t).symm
      ![f (fun c => if c.1 = 0 then false else false),
        f (fun c => if c.1 = 0 then true else false),
        f (fun c => if c.1 = 0 then false else true),
        f (fun c => if c.1 = 0 then true else true)]
  map_add' x y := by
    apply (twoUnlinkHZeroEquiv R h t).injective
    simp only [map_add, LinearEquiv.apply_symm_apply]
    have hm : diagramObjZeroEquiv R h t hopfLinkDiagram (x + y).1 =
        diagramObjZeroEquiv R h t hopfLinkDiagram x.1 +
          diagramObjZeroEquiv R h t hopfLinkDiagram y.1 := map_add _ x.1 y.1
    funext i; fin_cases i <;> (dsimp only; rw [hm]; rfl)
  map_smul' r x := by
    apply (twoUnlinkHZeroEquiv R h t).injective
    simp only [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply]
    have hm : diagramObjZeroEquiv R h t hopfLinkDiagram (r • x).1 =
        r • diagramObjZeroEquiv R h t hopfLinkDiagram x.1 := map_smul _ r x.1
    funext i; fin_cases i <;> (dsimp only; rw [hm]; rfl)

theorem hopfToTwoUnlinkZeroStateMap_coords (R : Type u) [CommRing R] (h t : R) :
    twoUnlinkHZeroEquiv R h t
        (hopfToTwoUnlinkZeroStateMap R h t (hopfOppositePairClass R h t)) =
      ![0, 1, -1, 0] ∧
    twoUnlinkHZeroEquiv R h t
        (hopfToTwoUnlinkZeroStateMap R h t (hopfQuadraticPairClass R h t)) =
      ![-t, -h, 0, 1] := by
  constructor
  · dsimp only [hopfToTwoUnlinkZeroStateMap, hopfOppositePairClass, hopfOppositePairCochain,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [(twoUnlinkHZeroEquiv R h t).apply_symm_apply,
        (diagramObjZeroEquiv R h t hopfLinkDiagram).apply_symm_apply]
    funext i; fin_cases i <;> rfl
  · dsimp only [hopfToTwoUnlinkZeroStateMap, hopfQuadraticPairClass, hopfQuadraticPairCochain,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [(twoUnlinkHZeroEquiv R h t).apply_symm_apply,
        (diagramObjZeroEquiv R h t hopfLinkDiagram).apply_symm_apply]
    funext i; fin_cases i <;> rfl

private def oneUnknotHZeroCoords (R : Type u) [CommRing R] (h t : R) :
    (oneUnknotDiagram.toNatCochainComplex R h t).HZero ≃ₗ[R] (Fin 2 → R) where
  toFun z :=
    let f := diagramObjZeroEquiv R h t oneUnknotDiagram z.1
    ![f (fun _ => false), f (fun _ => true)]
  map_add' x y := by
    have hm : diagramObjZeroEquiv R h t oneUnknotDiagram (x + y).1 =
        diagramObjZeroEquiv R h t oneUnknotDiagram x.1 +
          diagramObjZeroEquiv R h t oneUnknotDiagram y.1 := map_add _ x.1 y.1
    funext i; fin_cases i <;> (dsimp only; rw [hm]; rfl)
  map_smul' r x := by
    have hm : diagramObjZeroEquiv R h t oneUnknotDiagram (r • x).1 =
        r • diagramObjZeroEquiv R h t oneUnknotDiagram x.1 := map_smul _ r x.1
    funext i; fin_cases i <;> (dsimp only; rw [hm]; rfl)
  invFun v :=
    ⟨(diagramObjZeroEquiv R h t oneUnknotDiagram).symm
      (fun σ => if σ ⟨0, by decide⟩ = false then v 0 else v 1), by
      rw [LinearMap.mem_ker]
      change ((oneUnknotDiagram.toNatCochainComplex R h t).d 0 _ :
        DiagramDegObj R oneUnknotDiagram 1) = 0
      funext w; have hw := w.2; have h0 : cubeWeight w.1 = 0 := by simp [cubeWeight]
      omega⟩
  left_inv z := by
    apply Subtype.ext; apply (diagramObjZeroEquiv R h t oneUnknotDiagram).injective
    dsimp only; rw [(diagramObjZeroEquiv R h t oneUnknotDiagram).apply_symm_apply]
    funext σ
    have hσ : σ = (fun _ => σ ⟨0, by decide⟩) := by
      funext ⟨x, hx⟩; fin_cases x; rfl
    cases hb : σ ⟨0, by decide⟩ <;>
      exact congrArg (diagramObjZeroEquiv R h t oneUnknotDiagram z.1) (hσ.trans (by simp [hb])).symm
  right_inv v := by
    funext i; dsimp only
    simp only [(diagramObjZeroEquiv R h t oneUnknotDiagram).apply_symm_apply]
    fin_cases i <;> rfl

/-- `4 × 2` Frobenius comultiplication matrix (`Δ(1) = [-h, 1, 1, 0]ᵀ`, `Δ(X) = [t, 0, 0, 1]ᵀ`)
built directly from `frobeniusComulCoeff h t`. -/
def beltSplitComulMatrix (R : Type u) [CommRing R] (h t : R) : Matrix (Fin 4) (Fin 2) R :=
  !![frobeniusComulCoeff h t false false false, frobeniusComulCoeff h t true false false;
     frobeniusComulCoeff h t false true  false, frobeniusComulCoeff h t true true  false;
     frobeniusComulCoeff h t false false true,  frobeniusComulCoeff h t true false true;
     frobeniusComulCoeff h t false true  true,  frobeniusComulCoeff h t true true  true]

/-- Geometric `1 → 2` belt-disk split cobordism map
`H⁰(oneUnknotDiagram; R, h, t) →ₗ[R] H⁰(twoUnlinkDiagram; R, h, t)` (`Δ(1)` and `Δ(X)`). -/
def twoUnlinkBeltSplitMap (R : Type u) [CommRing R] (h t : R) :
    (oneUnknotDiagram.toNatCochainComplex R h t).HZero →ₗ[R]
      (twoUnlinkDiagram.toNatCochainComplex R h t).HZero :=
  (twoUnlinkHZeroEquiv R h t).symm.toLinearMap.comp
    ((beltSplitComulMatrix R h t).mulVecLin.comp (oneUnknotHZeroCoords R h t).toLinearMap)

/-- Genuine geometric 2-handle belt-disk quotient `H⁰(twoUnlinkDiagram) ⧸ im(Δ_belt)`. -/
abbrev TwoUnlinkGeometricBeltQuotient (R : Type u) [CommRing R] (h t : R) : Type u :=
  (twoUnlinkDiagram.toNatCochainComplex R h t).HZero ⧸ LinearMap.range (twoUnlinkBeltSplitMap R h t)

/-- Direct geometric evaluation of `H⁰(hopfLinkDiagram)` into `TwoUnlinkGeometricBeltQuotient`. -/
def hopfGeometricBeltQuotientEval (R : Type u) [CommRing R] (h t : R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).HZero →ₗ[R]
      TwoUnlinkGeometricBeltQuotient R h t :=
  (Submodule.mkQ (LinearMap.range (twoUnlinkBeltSplitMap R h t))).comp
    (hopfToTwoUnlinkZeroStateMap R h t)

private def beltQuotientProjMatrix (R : Type u) [CommRing R] (h t : R) : Matrix (Fin 2) (Fin 4) R :=
  !![0, 1, -1, 0;
     1, 0,  h, -t]

private def twoUnlinkBeltQuotientProjAux (R : Type u) [CommRing R] (h t : R) :
    (twoUnlinkDiagram.toNatCochainComplex R h t).HZero →ₗ[R] (Fin 2 → R) :=
  (beltQuotientProjMatrix R h t).mulVecLin.comp (twoUnlinkHZeroEquiv R h t).toLinearMap

/-- Universal `R`-linear equivalence `TwoUnlinkGeometricBeltQuotient R h t ≃ₗ[R] (Fin 2 → R)`
matching the functional `(v₁ - v₂, v₀ + h v₂ - t v₃)` of `hopfHTwoEquiv`. -/
def twoUnlinkGeometricBeltQuotientEquiv (R : Type u) [CommRing R] (h t : R) :
    TwoUnlinkGeometricBeltQuotient R h t ≃ₗ[R] (Fin 2 → R) :=
  let B := LinearMap.range (twoUnlinkBeltSplitMap R h t)
  have hvan : B ≤ LinearMap.ker (twoUnlinkBeltQuotientProjAux R h t) := by
    rintro z ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    dsimp only [twoUnlinkBeltQuotientProjAux, twoUnlinkBeltSplitMap, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.apply_symm_apply]
    funext i; fin_cases i <;>
      (simp [beltQuotientProjMatrix, beltSplitComulMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_two, frobeniusComulCoeff])
  { toFun := Submodule.liftQ B (twoUnlinkBeltQuotientProjAux R h t) hvan
    map_add' := map_add _
    map_smul' := map_smul _
    invFun := fun w =>
      Submodule.Quotient.mk ((twoUnlinkHZeroEquiv R h t).symm ![w 1, w 0, 0, 0])
    left_inv := fun q => by
      refine Submodule.Quotient.induction_on _ q (fun z => ?_)
      dsimp only
      rw [Submodule.liftQ_apply, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_eq_zero]
      let v := twoUnlinkHZeroEquiv R h t z
      refine ⟨(oneUnknotHZeroCoords R h t).symm ![v 2, v 3], ?_⟩
      apply (twoUnlinkHZeroEquiv R h t).injective
      rw [map_sub]
      dsimp only [twoUnlinkBeltSplitMap, twoUnlinkBeltQuotientProjAux, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      funext i; fin_cases i <;>
        (simp [beltQuotientProjMatrix, beltSplitComulMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four, Fin.sum_univ_two, frobeniusComulCoeff, v]; try ring)
    right_inv := fun w => by
      dsimp only
      rw [Submodule.liftQ_apply]
      dsimp only [twoUnlinkBeltQuotientProjAux, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [LinearEquiv.apply_symm_apply]
      funext i; fin_cases i <;>
        (simp [beltQuotientProjMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]) }

/-- Direct `R`-linear identification between `TwoUnlinkGeometricBeltQuotient R h t` and
`H²(hopfLinkDiagram; R, h, t)` via `hopfHTwoEquiv` (Feedback #16 Suggestion 4). -/
noncomputable def twoUnlinkGeometricBeltQuotientEquivHopfHTwo
    (R : Type u) [CommRing R] (h t : R) :
    TwoUnlinkGeometricBeltQuotient R h t ≃ₗ[R]
      (hopfLinkDiagram.toNatCochainComplex R h t).HSucc 1 :=
  (twoUnlinkGeometricBeltQuotientEquiv R h t).trans (hopfHTwoEquiv R h t).symm

/-- `2 × 2` Frobenius discriminant pairing matrix representing `hopfGeometricBeltQuotientEval`
from `(hopfOppositePairClass, hopfQuadraticPairClass)` to `hopfHTwoEquiv`. -/
def beltDiscriminantMatrix (R : Type u) [CommRing R] (h t : R) : Matrix (Fin 2) (Fin 2) R :=
  !![(2 : R), -h; -h, -(2 * t)]

theorem beltDiscriminantMatrix_det (R : Type u) [CommRing R] (h t : R) :
    (beltDiscriminantMatrix R h t).det = -(h ^ 2 + 4 * t) := by
  dsimp [beltDiscriminantMatrix]
  rw [Matrix.det_fin_two_of]
  ring

theorem hopfGeometricBeltQuotientEval_coords (R : Type u) [CommRing R] (h t : R) :
    twoUnlinkGeometricBeltQuotientEquiv R h t
        (hopfGeometricBeltQuotientEval R h t (hopfOppositePairClass R h t)) =
      ![(2 : R), -h] ∧
    twoUnlinkGeometricBeltQuotientEquiv R h t
        (hopfGeometricBeltQuotientEval R h t (hopfQuadraticPairClass R h t)) =
      ![-h, -(2 * t)] ∧
    hopfHTwoEquiv R h t
        (twoUnlinkGeometricBeltQuotientEquivHopfHTwo R h t
          (hopfGeometricBeltQuotientEval R h t (hopfOppositePairClass R h t))) =
      ![(2 : R), -h] ∧
    hopfHTwoEquiv R h t
        (twoUnlinkGeometricBeltQuotientEquivHopfHTwo R h t
          (hopfGeometricBeltQuotientEval R h t (hopfQuadraticPairClass R h t))) =
      ![-h, -(2 * t)] := by
  obtain ⟨hc0, hc1⟩ := hopfToTwoUnlinkZeroStateMap_coords R h t
  have h0 : twoUnlinkGeometricBeltQuotientEquiv R h t
      (hopfGeometricBeltQuotientEval R h t (hopfOppositePairClass R h t)) = ![(2 : R), -h] := by
    change twoUnlinkBeltQuotientProjAux R h t
      (hopfToTwoUnlinkZeroStateMap R h t (hopfOppositePairClass R h t)) = ![(2 : R), -h]
    dsimp only [twoUnlinkBeltQuotientProjAux, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hc0]
    funext i; fin_cases i <;>
      (simp [beltQuotientProjMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)
  have h1 : twoUnlinkGeometricBeltQuotientEquiv R h t
      (hopfGeometricBeltQuotientEval R h t (hopfQuadraticPairClass R h t)) = ![-h, -(2 * t)] := by
    change twoUnlinkBeltQuotientProjAux R h t
      (hopfToTwoUnlinkZeroStateMap R h t (hopfQuadraticPairClass R h t)) = ![-h, -(2 * t)]
    dsimp only [twoUnlinkBeltQuotientProjAux, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hc1]
    funext i; fin_cases i <;>
      (simp [beltQuotientProjMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)
  refine ⟨h0, h1, ?_, ?_⟩
  · dsimp only [twoUnlinkGeometricBeltQuotientEquivHopfHTwo, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply, h0]
  · dsimp only [twoUnlinkGeometricBeltQuotientEquivHopfHTwo, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply, h1]

/-- **Undeformed Khovanov Collapse (`h = 0, t = 0`)**:
over *every* commutative ring `R`, `hopfQuadraticPairClass` (`X ⊗ X = Δ(X)`) vanishes identically
in the genuine geometric belt-disk quotient `TwoUnlinkGeometricBeltQuotient R 0 0` (and in
characteristic `2`, `hopfOppositePairClass` vanishes as well). -/
theorem hopfGeometricBeltQuotient_undeformed_collapse (R : Type u) [CommRing R] :
    hopfGeometricBeltQuotientEval R 0 0 (hopfQuadraticPairClass R 0 0) = 0 ∧
    ((2 : R) = 0 → hopfGeometricBeltQuotientEval R 0 0 (hopfOppositePairClass R 0 0) = 0) := by
  obtain ⟨h0, h1, _, _⟩ := hopfGeometricBeltQuotientEval_coords R 0 0
  refine ⟨?_, fun h2 => ?_⟩
  · apply (twoUnlinkGeometricBeltQuotientEquiv R 0 0).injective
    rw [h1, map_zero]; funext i; fin_cases i <;> simp
  · apply (twoUnlinkGeometricBeltQuotientEquiv R 0 0).injective
    rw [h0, map_zero]; funext i; fin_cases i <;> simp [h2]

/-- **Universal Unit-Discriminant Survival**: over *every* commutative ring `R`, whenever
`IsUnit (h ^ 2 + 4 * t)`, the images of `hopfOppositePairClass` and `hopfQuadraticPairClass` in
`TwoUnlinkGeometricBeltQuotient R h t` are `R`-linearly independent. -/
theorem hopfGeometricBeltQuotient_linearIndependent_of_isUnit_discriminant
    (R : Type u) [CommRing R] (h t : R) (hu : IsUnit (h ^ 2 + 4 * t)) :
    LinearIndependent R
      ![hopfGeometricBeltQuotientEval R h t (hopfOppositePairClass R h t),
        hopfGeometricBeltQuotientEval R h t (hopfQuadraticPairClass R h t)] := by
  obtain ⟨u, hu_eq⟩ := hu
  obtain ⟨hc0, hc1, _, _⟩ := hopfGeometricBeltQuotientEval_coords R h t
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hm := congrArg (twoUnlinkGeometricBeltQuotientEquiv R h t) hg
  rw [map_sum, map_zero, Fin.sum_univ_two, map_smul, map_smul] at hm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  rw [hc0, hc1] at hm
  have heq0 : (2 : R) * g 0 - h * g 1 = 0 := by
    have h_i := congrFun hm 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Pi.zero_apply] at h_i
    linear_combination h_i
  have heq1 : -h * g 0 - 2 * t * g 1 = 0 := by
    have h_i := congrFun hm 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, Pi.zero_apply] at h_i
    linear_combination h_i
  have hd0 : (h ^ 2 + 4 * t) * g 0 = 0 := by
    linear_combination (2 * t) * heq0 - h * heq1
  have hd1 : (h ^ 2 + 4 * t) * g 1 = 0 := by
    linear_combination (-h) * heq0 - 2 * heq1
  intro i; fin_cases i
  · calc
      g 0 = ((↑(u⁻¹) : R) * (↑u : R)) * g 0 := by rw [Units.inv_mul, one_mul]
      _ = (↑(u⁻¹) : R) * ((h ^ 2 + 4 * t) * g 0) := by rw [hu_eq]; ring
      _ = 0 := by rw [hd0, mul_zero]
  · calc
      g 1 = ((↑(u⁻¹) : R) * (↑u : R)) * g 1 := by rw [Units.inv_mul, one_mul]
      _ = (↑(u⁻¹) : R) * ((h ^ 2 + 4 * t) * g 1) := by rw [hu_eq]; ring
      _ = 0 := by rw [hd1, mul_zero]

/-- **Necessary and Sufficient Frobenius Discriminant Criterion for Geometric Belt Survival**
(Feedback #16 Risk 5 & Suggestion 4): over *every* field `k` and `(h, t) ∈ k × k`,
`hopfGeometricBeltQuotientEval k h t` has trivial kernel on
`Submodule.span k {hopfOppositePairClass k h t, hopfQuadraticPairClass k h t}` (equivalently,
their images in `TwoUnlinkGeometricBeltQuotient k h t` are `k`-linearly independent)
**if and only if `h ^ 2 + 4 * t ≠ 0`**. -/
theorem hopfGeometricBeltQuotient_span_injective_iff_discriminant
    (k : Type u) [Field k] (h t : k) :
    (Disjoint
      (Submodule.span k {hopfOppositePairClass k h t, hopfQuadraticPairClass k h t})
      (LinearMap.ker (hopfGeometricBeltQuotientEval k h t)) ↔ h ^ 2 + 4 * t ≠ 0) ∧
    (LinearIndependent k
      ![hopfGeometricBeltQuotientEval k h t (hopfOppositePairClass k h t),
        hopfGeometricBeltQuotientEval k h t (hopfQuadraticPairClass k h t)] ↔
      h ^ 2 + 4 * t ≠ 0) := by
  have hli_pair := (hopfBeltSlideMap_span_injective k h t).2.2.1
  have himp_not : h ^ 2 + 4 * t = 0 →
      ¬ Disjoint
          (Submodule.span k {hopfOppositePairClass k h t, hopfQuadraticPairClass k h t})
          (LinearMap.ker (hopfGeometricBeltQuotientEval k h t)) ∧
      ¬ LinearIndependent k
          ![hopfGeometricBeltQuotientEval k h t (hopfOppositePairClass k h t),
            hopfGeometricBeltQuotientEval k h t (hopfQuadraticPairClass k h t)] := by
    intro hdisc
    obtain ⟨hc0, hc1, _, _⟩ := hopfGeometricBeltQuotientEval_coords k h t
    by_cases h2 : (2 : k) = 0
    · have hh0 : h = 0 := by
        have h4 : (4 : k) = (2 : k) * 2 := by norm_num
        have hh2 : h * h = 0 := by linear_combination hdisc - t * h4 - (2 * t) * h2
        exact mul_self_eq_zero.mp hh2
      have hev0 : hopfGeometricBeltQuotientEval k h t (hopfOppositePairClass k h t) = 0 := by
        apply (twoUnlinkGeometricBeltQuotientEquiv k h t).injective
        rw [hc0, map_zero]; funext i; fin_cases i <;> simp [h2, hh0]
      refine ⟨fun hdisj => ?_, fun hli => ?_⟩
      · have hli_ev := linearIndependent_pair_of_disjoint_span_ker
          (hopfGeometricBeltQuotientEval k h t) hli_pair hdisj
        exact hli_ev.ne_zero 0 hev0
      · exact hli.ne_zero 0 hev0
    · let g : Fin 2 → k := ![h, 2]
      have hrel : g 0 • hopfGeometricBeltQuotientEval k h t (hopfOppositePairClass k h t) +
          g 1 • hopfGeometricBeltQuotientEval k h t (hopfQuadraticPairClass k h t) = 0 := by
        apply (twoUnlinkGeometricBeltQuotientEquiv k h t).injective
        rw [map_add, map_smul, map_smul, map_zero, hc0, hc1]
        funext i; fin_cases i
        · simp [g]; ring
        · simp [g]; linear_combination -hdisc
      refine ⟨fun hdisj => ?_, fun hli => ?_⟩
      · have hli_ev := linearIndependent_pair_of_disjoint_span_ker
          (hopfGeometricBeltQuotientEval k h t) hli_pair hdisj
        have hg1 : g 1 = 0 := Fintype.linearIndependent_iff.mp hli_ev g
          (by rw [Fin.sum_univ_two]; exact hrel) 1
        exact h2 hg1
      · have hg1 : g 1 = 0 := Fintype.linearIndependent_iff.mp hli g
          (by rw [Fin.sum_univ_two]; exact hrel) 1
        exact h2 hg1
  refine ⟨⟨fun hdisj hdisc => (himp_not hdisc).1 hdisj, fun hne => ?_⟩,
          ⟨fun hli hdisc => (himp_not hdisc).2 hli,
           fun hne => hopfGeometricBeltQuotient_linearIndependent_of_isUnit_discriminant k h t
             (Ne.isUnit hne)⟩⟩
  have hli_ev := hopfGeometricBeltQuotient_linearIndependent_of_isUnit_discriminant k h t
    (Ne.isUnit hne)
  rw [Submodule.disjoint_def]
  intro x hx_span hx_ker
  rw [Submodule.mem_span_pair] at hx_span
  obtain ⟨a, b, rfl⟩ := hx_span
  rw [LinearMap.mem_ker, map_add, map_smul, map_smul] at hx_ker
  have hab := Fintype.linearIndependent_iff.mp hli_ev ![a, b]
    (by rw [Fin.sum_univ_two]; exact hx_ker)
  have ha : a = 0 := hab 0
  have hb : b = 0 := hab 1
  rw [ha, hb, zero_smul, zero_smul, add_zero]

end TruthMines.SmoothPoincare4D
