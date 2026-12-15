/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.BijectiveStrandAndSaddleParity

/-!
# Pillar XXIV-A2 — All-Degree `ℕ`- and `ℤ`-Graded 3D Band-Sum Saddle, Cone & Unit/Cap Chain Maps

Constructs:
1. **`bandSumSaddleChainMap` & `addSaddleCrossing`**: all-degree `ℕ`-graded 3D band-sum saddle
   cobordism cochain map `C*(D) → C*(D.saddleSwap a b)` across distinct crossing-free darts `a ≠ b`,
   the `(n + 1)`-crossing saddle diagram `D.addSaddleCrossing a b ...`, and its exact mapping-cone
   `NatChainIso` (`addSaddleCrossing_coneIso`).
2. **`ZChainMap` & `bandSumSaddleZChainMap`**: degree-`0` writhe-normalized `ℤ`-graded cochain maps
   and induced cohomology maps `ZChainMap.ZHMap (i : ℤ)`, lifting `bandSumSaddleChainMap` across
   `StrandOrientation.liftSaddleSwap`.
3. **Frobenius Isolated-Circle Creation & Disk-Cap Chain Maps**: `adjoinIsolatedCircleUnitMap` (`1`),
   `adjoinIsolatedCircleDottedMap` (`X`), and `capIsolatedCircleCounitMap` (`1 ↦ 0, X ↦ 1`) with
   `cap ∘ dottedUnit = id` and `cap ∘ unit = 0`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

noncomputable section

universe u

/-- All-degree `ℕ`-graded 3D band-sum saddle cobordism cochain map
`C*(D; R, h, t) → C*(D.saddleSwap a b; R, h, t)` across distinct crossing-free darts `a ≠ b`. -/
def bandSumSaddleChainMap {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    NatChainMap (D.toNatCochainComplex R h t) ((D.saddleSwap a b).toNatCochainComplex R h t) :=
  disjointSwapChainMap R h t D (D.saddleSwap a b) a b hab rfl rfl
    (smoothedPerm_saddleSwap D a b ha hb)

/-- Adjoins a new `(n + 1)`-st crossing connecting distinct crossing-free darts `a ≠ b` of `D`,
whose `0`-resolution is `D` and whose `1`-resolution is `D.saddleSwap a b`. -/
def CheckerboardLinkDiagram.addSaddleCrossing {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    CheckerboardLinkDiagram (n + 1) m where
  basePerm := D.basePerm
  dartA := Fin.lastCases a D.dartA
  dartB := Fin.lastCases b D.dartB
  dart_ne i := by
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · simpa using hab
    · simpa using D.dart_ne i₀
  disjoint_crossings {i j} hij := by
    revert hij
    refine Fin.lastCases ?_ (fun i₀ => ?_) i <;>
      refine Fin.lastCases ?_ (fun j₀ => ?_) j <;> intro hij
    · exact absurd rfl hij
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨(ha j₀).1.symm, (ha j₀).2.symm, (hb j₀).1.symm, (hb j₀).2.symm⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨(ha i₀).1, (hb i₀).1, (ha i₀).2, (hb i₀).2⟩
    · simp only [Fin.lastCases_castSucc]
      exact D.disjoint_crossings (fun h => hij (congrArg Fin.castSucc h))

private theorem checkerDiagram_ext {n m : ℕ} {D₁ D₂ : CheckerboardLinkDiagram n m}
    (hb : D₁.basePerm = D₂.basePerm) (hA : D₁.dartA = D₂.dartA) (hB : D₁.dartB = D₂.dartB) :
    D₁ = D₂ := by
  cases D₁; cases D₂; simp only [CheckerboardLinkDiagram.mk.injEq]; exact ⟨hb, hA, hB⟩

theorem addSaddleCrossing_resolveLast_false {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    (D.addSaddleCrossing a b hab ha hb).resolveLast false = D :=
  checkerDiagram_ext (by simp [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.addSaddleCrossing])
    (funext fun i => by simp [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.addSaddleCrossing])
    (funext fun i => by simp [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.addSaddleCrossing])

theorem addSaddleCrossing_resolveLast_true {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    (D.addSaddleCrossing a b hab ha hb).resolveLast true = D.saddleSwap a b :=
  checkerDiagram_ext
    (by simp [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.addSaddleCrossing,
      CheckerboardLinkDiagram.saddleSwap])
    (funext fun i => by simp [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.addSaddleCrossing,
      CheckerboardLinkDiagram.saddleSwap])
    (funext fun i => by simp [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.addSaddleCrossing,
      CheckerboardLinkDiagram.saddleSwap])

/-- Exact `NatChainIso` identifying `(D.addSaddleCrossing a b ...).toNatCochainComplex` with the
mapping cone of its `(n + 1)`-st saddle differential `lastCrossingChainMap`. -/
def addSaddleCrossing_coneIso {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    NatChainIso
      ((D.addSaddleCrossing a b hab ha hb).toNatCochainComplex R h t)
      (twoStateOuterCone ((D.addSaddleCrossing a b hab ha hb).lastCrossingChainMap R h t)) :=
  (diagramSuccConeIso R h t (D.addSaddleCrossing a b hab ha hb)).symm

/-- Degree-`0` `R`-linear cochain map between `ℤ`-graded cochain complexes. -/
structure ZChainMap {R : Type u} [CommRing R] (C D : ZCochainComplex R) where
  f : ∀ i : ℤ, C.obj i →ₗ[R] D.obj i
  comm : ∀ i j : ℤ, (D.d i j).comp (f i) = (f j).comp (C.d i j)

def ZChainMap.comp {R : Type u} [CommRing R] {A B C : ZCochainComplex R}
    (Ψ : ZChainMap B C) (Φ : ZChainMap A B) : ZChainMap A C where
  f i := (Ψ.f i).comp (Φ.f i)
  comm i j := by
    rw [← LinearMap.comp_assoc, Ψ.comm, LinearMap.comp_assoc, Φ.comm, LinearMap.comp_assoc]

/-- Induced `R`-linear map `H^i(C) →ₗ[R] H^i(D)` in every integer cohomological degree `i : ℤ`. -/
def ZChainMap.ZHMap {R : Type u} [CommRing R] {C D : ZCochainComplex R}
    (Φ : ZChainMap C D) (i : ℤ) : C.ZH i →ₗ[R] D.ZH i :=
  let B_C := (LinearMap.range (C.d (i - 1) i)).comap (LinearMap.ker (C.d i (i + 1))).subtype
  let B_D := (LinearMap.range (D.d (i - 1) i)).comap (LinearMap.ker (D.d i (i + 1))).subtype
  let fKer : LinearMap.ker (C.d i (i + 1)) →ₗ[R] LinearMap.ker (D.d i (i + 1)) :=
    { toFun := fun z => ⟨Φ.f i z.1, by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.congr_fun (Φ.comm i (i + 1)) z.1
        simp only [LinearMap.comp_apply] at hc
        rw [hc, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (Φ.f i) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (Φ.f i) r x.1) }
  Submodule.mapQ B_C B_D fKer (by
    rintro z ⟨u, hu⟩
    refine ⟨Φ.f (i - 1) u, ?_⟩
    have hc := LinearMap.congr_fun (Φ.comm (i - 1) i) u
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hu]; rfl)

/-- Functorial lift of any `NatChainMap A B` to `ZChainMap (A.shiftZ nNeg) (B.shiftZ nNeg)`. -/
def NatChainMap.toZShift {R : Type u} [CommRing R] {A B : NatCochainComplex.{u, u} R}
    (Φ : NatChainMap A B) (nNeg : ℕ) : ZChainMap (A.shiftZ nNeg) (B.shiftZ nNeg) where
  f i :=
    { toFun := fun x q => Φ.f (i + (nNeg : ℤ)).toNat (x q)
      map_add' := fun x y => by funext q; exact map_add _ (x q) (y q)
      map_smul' := fun r x => by funext q; exact map_smul _ r (x q) }
  comm i j := by
    apply LinearMap.ext; intro x; funext q
    simp only [LinearMap.comp_apply, shiftZDiff_apply]
    change (if h : 0 ≤ i + (nNeg : ℤ) ∧ j = i + 1 then
        castComplexObj B (by omega) (B.d (i + (nNeg : ℤ)).toNat (Φ.f (i + (nNeg : ℤ)).toNat (x ⟨h.1⟩)))
      else 0) =
      Φ.f (j + (nNeg : ℤ)).toNat
        (if h : 0 ≤ i + (nNeg : ℤ) ∧ j = i + 1 then
          castComplexObj A (by omega) (A.d (i + (nNeg : ℤ)).toNat (x ⟨h.1⟩))
        else 0)
    split_ifs with h
    · have hgen : ∀ (k₀ k₁ : ℕ) (hk : k₀ + 1 = k₁) (z : A.obj k₀),
          castComplexObj B hk (B.d k₀ (Φ.f k₀ z)) = Φ.f k₁ (castComplexObj A hk (A.d k₀ z)) := by
        rintro k₀ _ rfl z
        exact LinearMap.congr_fun (Φ.comm k₀) z
      exact hgen (i + (nNeg : ℤ)).toNat (j + (nNeg : ℤ)).toNat (by omega) (x ⟨h.1⟩)
    · exact (map_zero _).symm

/-- Degree-`0` writhe-normalized `ℤ`-graded 3D band-sum saddle cobordism chain map between
`(D, O)` and `(D.saddleSwap a b, O.liftSaddleSwap a b ha hb horient)`. -/
def bandSumSaddleZChainMap {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D)
    (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b)
    (horient : O.orient (a, true) = O.orient (b, true)) :
    ZChainMap
      (O.toOrientedDiagram.toZKhovanovComplex R h t)
      ((O.liftSaddleSwap a b ha hb horient).toOrientedDiagram.toZKhovanovComplex R h t) :=
  let Φ := (bandSumSaddleChainMap R h t D a b hab ha hb).toZShift O.toOrientedDiagram.negCount
  let E_shift := shiftZNatCongrEquiv ((D.saddleSwap a b).toNatCochainComplex R h t)
    (O.negCount_liftSaddleSwap a b ha hb horient).symm
  ZChainMap.comp ⟨E_shift.f, E_shift.f_comm⟩ Φ

/-- Frobenius unit cochain map `C*(D) → C*(D.addIsolatedCircle)` adjoining an undotted (`1`) circle. -/
def adjoinIsolatedCircleUnitMap {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) :
    NatChainMap (D.toNatCochainComplex R h t) (D.addIsolatedCircle.toNatCochainComplex R h t) :=
  (addIsolatedCircle_natChainIso_inv R h t D).toNatChainMap.comp
    { f := fun _ =>
        { toFun := fun x idx => if idx.down = 0 then x else 0
          map_add' := fun x y => by funext idx; dsimp; split_ifs <;> simp
          map_smul' := fun r x => by funext idx; dsimp; split_ifs <;> simp }
      comm := fun _ => by
        apply LinearMap.ext; intro x; funext idx
        dsimp [indexedTensorNatComplex]; split_ifs <;> simp }

/-- Dotted-disk cochain map `C*(D) → C*(D.addIsolatedCircle)` adjoining a dotted (`X`) circle. -/
def adjoinIsolatedCircleDottedMap {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) :
    NatChainMap (D.toNatCochainComplex R h t) (D.addIsolatedCircle.toNatCochainComplex R h t) :=
  (addIsolatedCircle_natChainIso_inv R h t D).toNatChainMap.comp
    { f := fun _ =>
        { toFun := fun x idx => if idx.down = 1 then x else 0
          map_add' := fun x y => by funext idx; dsimp; split_ifs <;> simp
          map_smul' := fun r x => by funext idx; dsimp; split_ifs <;> simp }
      comm := fun _ => by
        apply LinearMap.ext; intro x; funext idx
        dsimp [indexedTensorNatComplex]; split_ifs <;> simp }

private def tensorCounitProjMap {R : Type u} [CommRing R] (C : NatCochainComplex.{u, u} R) :
    NatChainMap (indexedTensorNatComplex (ULift.{u} (Fin 2)) C) C where
  f _ :=
    { toFun := fun φ => φ (ULift.up 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm _ := rfl

/-- Frobenius counit / 3D disk-cap cochain map `C*(D.addIsolatedCircle) → C*(D)` (`1 ↦ 0, X ↦ 1`). -/
def capIsolatedCircleCounitMap {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) :
    NatChainMap (D.addIsolatedCircle.toNatCochainComplex R h t) (D.toNatCochainComplex R h t) :=
  (tensorCounitProjMap (D.toNatCochainComplex R h t)).comp
    (addIsolatedCircle_natChainIso R h t D).toNatChainMap

theorem capIsolatedCircle_comp_dotted_and_unit {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (k : ℕ) :
    ((capIsolatedCircleCounitMap R h t D).comp (adjoinIsolatedCircleDottedMap R h t D)).f k =
      LinearMap.id ∧
    ((capIsolatedCircleCounitMap R h t D).comp (adjoinIsolatedCircleUnitMap R h t D)).f k = 0 := by
  constructor
  · apply LinearMap.ext; intro x
    dsimp [capIsolatedCircleCounitMap, tensorCounitProjMap, adjoinIsolatedCircleDottedMap,
      addIsolatedCircle_natChainIso, NatChainMap.comp, NatChainIso.toNatChainMap]
    have hinv := ((addIsolatedCircle_natChainIso_inv R h t D).equiv k).left_inv
      (fun idx : ULift.{u} (Fin 2) => if idx.down = 1 then x else 0)
    exact congrFun hinv (ULift.up 1)
  · apply LinearMap.ext; intro x
    dsimp [capIsolatedCircleCounitMap, tensorCounitProjMap, adjoinIsolatedCircleUnitMap,
      addIsolatedCircle_natChainIso, NatChainMap.comp, NatChainIso.toNatChainMap]
    have hinv := ((addIsolatedCircle_natChainIso_inv R h t D).equiv k).left_inv
      (fun idx : ULift.{u} (Fin 2) => if idx.down = 0 then x else 0)
    exact congrFun hinv (ULift.up 1)

end

end TruthMines.SmoothPoincare4D
