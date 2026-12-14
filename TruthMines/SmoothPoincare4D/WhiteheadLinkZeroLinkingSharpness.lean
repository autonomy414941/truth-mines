/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.GeometricStrandOrientationAndLinking

/-!
# Pillar XXII-D — Whitehead Link (`lk = 0`, `2` Components) Non-Unlink Sharpness

Addresses Early Draft Feedback #14 Risk 1 (`lk = 0` alone never identifies `twoUnlinkDiagram`):

1. **`whiteheadLinkDiagram : CheckerboardLinkDiagram 5 10`**:
   explicit `5`-crossing Whitehead link (`3`-strand braid closure `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹ σ₁`,
   `3` `0`-smoothing circles `(0 1 2)(8 4 3)(9 7 6 5)`), equipped with `2`-component geometric
   strand coloring `whiteheadTwoComponents` and geometric strand orientation
   `whiteheadStrandOrientation` giving `2 · lk = 0`, `posCount = 3`, `negCount = 2`, `writhe = 1`.
2. **Universal All-Merge Degree-`0` All-`X` Cocycle (`allXZeroCochain_mem_HZero_of_allMerge`)**:
   for every diagram whose crossings connect distinct `0`-smoothing circles, the all-`X` state is a
   nontrivial cocycle in `H⁰(D; R, 0, 0)` over every `[CommRing R]`.
3. **Cohomological Separation (`whitehead_not_zGraded_equiv_twoUnlink`)**:
   over every nontrivial commutative ring `R`, `ZH (-2)(Whitehead; R, 0, 0)` is nontrivial whereas
   `ZH (-2)(orientedTwoUnlinkDiagram; R, 0, 0)` is `0`, certifying that diagonalized `lk = 0` alone
   cannot reduce a `2`-component link diagram to `twoUnlinkDiagram` without an explicit link-isotopy /
   Kirby-slide bridge.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u

section WhiteheadZeroLinkingSharpness

/-- Concrete `1`-component coloring and strand orientation of `trefoilKnotDiagram`. -/
def trefoilOneComponent : StrandComponentColoring trefoilKnotDiagram 1 where
  comp _ := 0
  comp_step _ := rfl
  comp_surj c := by fin_cases c; exact ⟨0, rfl⟩

def trefoilStrandOrientation : StrandOrientation trefoilKnotDiagram :=
  mkStrandOrientationOfDart trefoilKnotDiagram
    ![true, true, true, false, false, false] (by decide)

theorem trefoilStrandOrientation_writhe_three :
    trefoilStrandOrientation.toOrientedDiagram.posCount = 3 ∧
      trefoilStrandOrientation.toOrientedDiagram.negCount = 0 ∧
      trefoilStrandOrientation.toOrientedDiagram.writhe = 3 := by
  decide

/-- Concrete `5`-crossing **Whitehead link** (`3`-strand braid closure `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹ σ₁`,
`3` `0`-smoothing circles `(0 1 2)(8 4 3)(9 7 6 5)`, `2` link components, `lk = 0`). -/
def whiteheadLinkDiagram : CheckerboardLinkDiagram 5 10 where
  basePerm :=
    (Equiv.swap 0 1 * Equiv.swap 1 2) *
      (Equiv.swap 8 4 * Equiv.swap 4 3) *
      (Equiv.swap 9 7 * Equiv.swap 7 6 * Equiv.swap 6 5)
  dartA := ![0, 8, 1, 3, 2]
  dartB := ![7, 5, 4, 9, 6]
  dart_ne i := by fin_cases i <;> decide
  disjoint_crossings {i j} hij := by fin_cases i <;> fin_cases j <;> simp_all

/-- Boundary smoothing circle counts (`3` at `00000`, `4` at `11111`) and unconditional `d² = 0`
for `whiteheadLinkDiagram` over every commutative ring `R`. -/
theorem whiteheadLinkDiagram_circleCounts_and_d_sq_zero {R : Type*} [CommRing R] (h t : R) :
    smoothedCircleCount whiteheadLinkDiagram ![false, false, false, false, false] = 3 ∧
      smoothedCircleCount whiteheadLinkDiagram ![true, true, true, true, true] = 4 ∧
      (whiteheadLinkDiagram.toSymmetricCube.differential (R := R) h t).comp
        (whiteheadLinkDiagram.toSymmetricCube.differential (R := R) h t) = 0 := by
  simp only [smoothedCircleCount_eq_filter_card]
  refine ⟨by decide, by decide, compiledDiagramDifferential_sq_zero h t whiteheadLinkDiagram⟩

def whiteheadTwoComponents : StrandComponentColoring whiteheadLinkDiagram 2 where
  comp := ![0, 1, 1, 1, 1, 0, 1, 0, 0, 1]
  comp_step := by decide
  comp_surj c := by fin_cases c; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩

def whiteheadStrandOrientation : StrandOrientation whiteheadLinkDiagram :=
  mkStrandOrientationOfDart whiteheadLinkDiagram
    ![true, true, true, false, false, false, false, false, true, true] (by decide)

/-- Geometrically derived linking number and crossing counts of `whiteheadLinkDiagram`:
`2 · lk(0, 1) = 0`, `posCount = 3`, `negCount = 2`, `writhe = 1`. -/
theorem whitehead_derivedLinking_and_counts :
    twiceDerivedLinking whiteheadStrandOrientation whiteheadTwoComponents 0 1 = 0 ∧
      whiteheadStrandOrientation.toOrientedDiagram.posCount = 3 ∧
      whiteheadStrandOrientation.toOrientedDiagram.negCount = 2 ∧
      whiteheadStrandOrientation.toOrientedDiagram.writhe = 1 := by
  decide

/-- Symmetric `2 × 2` linking matrix of `whiteheadLinkDiagram` with `0`-framings on both components:
literally the `0` matrix (identical to `twoUnlinkDiagram` with `0`-framings). -/
theorem whitehead_zeroFramed_linkingMatrix_eq_zero :
    Matrix.of (fun a b : Fin 2 =>
      if a = b then (0 : ℤ)
      else twiceDerivedLinking whiteheadStrandOrientation whiteheadTwoComponents a b / 2) = 0 := by
  have h01 : twiceDerivedLinking whiteheadStrandOrientation whiteheadTwoComponents 0 1 = 0 :=
    whitehead_derivedLinking_and_counts.1
  have h10 : twiceDerivedLinking whiteheadStrandOrientation whiteheadTwoComponents 1 0 = 0 := by
    decide
  ext a b; simp only [Matrix.of_apply, Matrix.zero_apply]
  fin_cases a <;> fin_cases b
  · rfl
  · simp [h01]
  · simp [h10]
  · rfl

/-- Explicit `0`-smoothing circle coloring `(0 1 2) ↦ 0`, `(8 4 3) ↦ 1`, `(9 7 6 5) ↦ 2`. -/
private def whiteheadZeroCircle : Fin 10 → Fin 3 := ![0, 0, 0, 1, 1, 2, 2, 2, 1, 2]

private theorem whiteheadZeroCircle_perm (x : Fin 10) :
    whiteheadZeroCircle (whiteheadLinkDiagram.basePerm x) = whiteheadZeroCircle x := by
  revert x; decide

private theorem whiteheadZeroCircle_iter : ∀ (k : ℕ) (x : Fin 10),
    whiteheadZeroCircle (iterApply whiteheadLinkDiagram.basePerm k x) = whiteheadZeroCircle x
  | 0, _ => rfl
  | k + 1, x => by
      dsimp [iterApply]; rw [whiteheadZeroCircle_perm, whiteheadZeroCircle_iter k x]

/-- All `5` crossings of `whiteheadLinkDiagram` merge distinct `0`-smoothing circles. -/
theorem whitehead_allCrossings_merge :
    ∀ i : Fin 5,
      cycleRepOf whiteheadLinkDiagram.basePerm (whiteheadLinkDiagram.dartA i) ≠
        cycleRepOf whiteheadLinkDiagram.basePerm (whiteheadLinkDiagram.dartB i) := by
  have hneq : ∀ i : Fin 5,
      whiteheadZeroCircle (whiteheadLinkDiagram.dartA i) ≠
        whiteheadZeroCircle (whiteheadLinkDiagram.dartB i) := by
    intro i; fin_cases i <;> decide
  intro i heq
  have hmem : whiteheadLinkDiagram.dartB i ∈
      permOrbit whiteheadLinkDiagram.basePerm (whiteheadLinkDiagram.dartA i) := by
    rw [(cycleRepOf_eq_iff _ _ _).mp heq]
    exact Finset.mem_image.mpr ⟨0, by decide, rfl⟩
  unfold permOrbit at hmem
  rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
  exact hneq i ((whiteheadZeroCircle_iter k _).symm.trans (congrArg whiteheadZeroCircle hk))

/-- General degree-`0` differential formula on any all-merge diagram `D` with `z` opaque (preventing
`whnf` unfolding of concrete cochains across open `Eq.rec` casts). -/
theorem d_zero_apply_of_allMerge {R : Type u} [CommRing R] (h t : R) {n m : ℕ}
    (D : CheckerboardLinkDiagram n m)
    (hmerge : ∀ i : Fin n, cycleRepOf D.basePerm (D.dartA i) ≠ cycleRepOf D.basePerm (D.dartB i))
    (z : (D.toNatCochainComplex R h t).obj 0)
    (w : { v : CubeVertex n // cubeWeight v = 1 }) :
    ∃ i₀ : Fin n,
      ((D.toNatCochainComplex R h t).d 0 z : DiagramDegObj R D 1) w =
        koszulEdgeSign R (Function.update w.1 i₀ false) i₀ •
          multiCircleMerge h t (cycleFwd D.basePerm (smoothedPerm D w.1))
            (cycleRepOf D.basePerm (D.dartA i₀)) (cycleRepOf D.basePerm (D.dartB i₀))
            (cycleRepOf (smoothedPerm D w.1) (D.dartA i₀))
            (diagramObjZeroEquiv R h t D z) := by
  let z' : DiagramDegObj R D 0 := z
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp w.2
  refine ⟨i₀, ?_⟩
  have hmem : ∀ j : Fin n, w.1 j = true ↔ j = i₀ := by
    intro j; simpa using Finset.ext_iff.mp hi₀ j
  have hwi : w.1 i₀ = true := (hmem i₀).mpr rfl
  have hother : ∀ j : Fin n, j ≠ i₀ → w.1 j = false := fun j hj =>
    Bool.eq_false_iff.mpr (mt (hmem j).mp hj)
  have hupd : Function.update w.1 i₀ false = (fun _ => false) := by
    funext j; by_cases hj : j = i₀
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact hother j hj
  change ((D.toNatCochainComplex R h t).d 0 z' : DiagramDegObj R D 1) w = _
  rw [diagramToNatComplex_d_apply D h t 0 z' w, Finset.sum_eq_single i₀
    (fun j _ hji => by simp only [hother j hji, Bool.false_eq_true, ↓reduceDIte])
    (fun hm => absurd (Finset.mem_univ i₀) hm)]
  have hw0 : cubeWeight (Function.update w.1 i₀ false) = 0 := by rw [hupd]; simp [cubeWeight]
  have hz0 : z' ⟨Function.update w.1 i₀ false, hw0⟩ =
      castPermState
        ((congrArg (smoothedPerm D) hupd).trans (smoothedPerm_zeroCubeVertex D)).symm
        (diagramObjZeroEquiv R h t D z) := by
    funext τ; dsimp only [z', diagramObjZeroEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, castPermState_apply]
    exact diagramDegObj_congr_eval D z' hupd _ _ (fun _ _ _ => rfl)
  simp only [hwi, ↓reduceDIte, hw0]; rw [hz0]
  have hcast : ∀ {P₁ : Equiv.Perm (Fin m)} (e : P₁ = D.basePerm)
      (hs₁ : smoothedPerm D w.1 = P₁ * Equiv.swap (D.dartA i₀) (D.dartB i₀))
      (hs₀ : smoothedPerm D w.1 = D.basePerm * Equiv.swap (D.dartA i₀) (D.dartB i₀))
      (g : MultiCircleState R (CycleRep D.basePerm)),
      (permSwapValidSaddle P₁ (smoothedPerm D w.1) (D.dartA i₀) (D.dartB i₀) (D.dart_ne i₀) hs₁).toPlanarSaddleEdge.eval
        h t (castPermState e.symm g) =
      (permSwapValidSaddle D.basePerm (smoothedPerm D w.1) (D.dartA i₀) (D.dartB i₀) (D.dart_ne i₀) hs₀).toPlanarSaddleEdge.eval
        h t g := by intro _ e _ _ _; subst e; rfl
  rw [hcast ((congrArg (smoothedPerm D) hupd).trans (smoothedPerm_zeroCubeVertex D)) _
    (by have hs := smoothedPerm_step D w.1 i₀ hwi; rwa [hupd, smoothedPerm_zeroCubeVertex] at hs)]
  rw [(permSwapEdge_sameSaddle_merge D.basePerm (smoothedPerm D w.1)
    (D.dartA i₀) (D.dartB i₀) (D.dart_ne i₀) _ (hmerge i₀)
    (cycleRepOf D.basePerm (D.dartA i₀)) (cycleRepOf D.basePerm (D.dartB i₀))
    (cycleRepOf (smoothedPerm D w.1) (D.dartA i₀)) (Or.inl ⟨rfl, rfl⟩) rfl).eval_eq h t]
  rfl

/-- For *any* diagram `D` whose crossings all connect distinct `0`-smoothing circles, the all-`X`
degree-`0` state `σ ↦ ∏ X` is a cocycle in `H⁰(D; R, 0, 0)`. -/
def allXZeroCochain (R : Type u) [CommRing R] {n m : ℕ} (D : CheckerboardLinkDiagram n m) :
    (D.toNatCochainComplex R 0 0).obj 0 :=
  (diagramObjZeroEquiv R 0 0 D).symm (fun σ => if (∀ c, σ c = true) then 1 else 0)

theorem allXZeroCochain_mem_HZero_of_allMerge (R : Type u) [CommRing R] {n m : ℕ}
    (D : CheckerboardLinkDiagram n m)
    (hmerge : ∀ i : Fin n, cycleRepOf D.basePerm (D.dartA i) ≠ cycleRepOf D.basePerm (D.dartB i)) :
    allXZeroCochain R D ∈ (D.toNatCochainComplex R 0 0).HZero := by
  rw [LinearMap.mem_ker]
  change ((D.toNatCochainComplex R 0 0).d 0 (allXZeroCochain R D) : DiagramDegObj R D 1) = 0
  funext w
  obtain ⟨i₀, hi₀⟩ := d_zero_apply_of_allMerge (R := R) 0 0 D hmerge (allXZeroCochain R D) w
  rw [hi₀]
  have hf_eq : diagramObjZeroEquiv R 0 0 D (allXZeroCochain R D) =
      (fun τ => if (∀ c, τ c = true) then (1 : R) else 0) :=
    (diagramObjZeroEquiv R 0 0 D).apply_symm_apply _
  rw [hf_eq]; funext σ
  change koszulEdgeSign R (Function.update w.1 i₀ false) i₀ •
    (multiCircleMerge 0 0 (cycleFwd D.basePerm (smoothedPerm D w.1))
      (cycleRepOf D.basePerm (D.dartA i₀)) (cycleRepOf D.basePerm (D.dartB i₀))
      (cycleRepOf (smoothedPerm D w.1) (D.dartA i₀))
      (fun τ => if (∀ c, τ c = true) then (1 : R) else 0) σ) = 0
  dsimp only [multiCircleMerge_apply, boolSum]
  have hF1 : ∀ b₂, ¬ (∀ c, liftMergeState (cycleFwd D.basePerm (smoothedPerm D w.1))
      (cycleRepOf D.basePerm (D.dartA i₀)) (cycleRepOf D.basePerm (D.dartB i₀)) σ false b₂ c = true) := by
    intro b₂ hall; have := hall (cycleRepOf D.basePerm (D.dartA i₀))
    unfold liftMergeState at this; simp at this
  have hF2 : ¬ (∀ c, liftMergeState (cycleFwd D.basePerm (smoothedPerm D w.1))
      (cycleRepOf D.basePerm (D.dartA i₀)) (cycleRepOf D.basePerm (D.dartB i₀)) σ true false c = true) := by
    intro hall; have := hall (cycleRepOf D.basePerm (D.dartB i₀))
    unfold liftMergeState at this; simp [(hmerge i₀).symm] at this
  have hTT : frobeniusMulCoeff (0 : R) 0 true true (σ (cycleRepOf (smoothedPerm D w.1) (D.dartA i₀))) = 0 := by
    cases σ (cycleRepOf (smoothedPerm D w.1) (D.dartA i₀)) <;> rfl
  simp only [hF1, hF2, ↓reduceIte, zero_mul, hTT, mul_zero, add_zero, smul_zero]

/-- Polymorphic bottom-degree separation lemma for writhe-shifted Khovanov cohomology via
`shiftZ_ZH_bottom_equiv_HZero` and `shiftZ_ZH_eq_zero_of_lt`. -/
theorem not_zGraded_equiv_of_bottom_HZero {R : Type u} [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (DO₁ : OrientedCheckerboardLinkDiagram n₁ m₁)
    (DO₂ : OrientedCheckerboardLinkDiagram n₂ m₂) (q : ℤ)
    (hq₁ : q = -(DO₁.negCount : ℤ)) (hq₂ : q + (DO₂.negCount : ℤ) < 0)
    (z₀ : (DO₁.diagram.toNatCochainComplex R h t).obj 0)
    (hz₀ : z₀ ∈ (DO₁.diagram.toNatCochainComplex R h t).HZero) (hne : z₀ ≠ 0) :
    IsEmpty (((DO₁.toZKhovanovComplex R h t).ZH q) ≃ₗ[R]
      ((DO₂.toZKhovanovComplex R h t).ZH q)) := by
  subst hq₁
  refine ⟨fun e => ?_⟩
  let e₀ :=
    (shiftZ_ZH_bottom_equiv_HZero (DO₁.diagram.toNatCochainComplex R h t) DO₁.negCount).symm.trans e
  have hzero : e₀ ⟨z₀, hz₀⟩ = 0 :=
    shiftZ_ZH_eq_zero_of_lt (DO₂.diagram.toNatCochainComplex R h t) DO₂.negCount hq₂ _
  have hz_eq : (⟨z₀, hz₀⟩ : (DO₁.diagram.toNatCochainComplex R h t).HZero) = 0 :=
    e₀.injective (hzero.trans (map_zero e₀).symm)
  exact hne (congrArg Subtype.val hz_eq)

/-- **Sharpness of Diagram-Level Reduction vs. `lk = 0` Alone (Feedback #14 Risk 1)**:
over every nontrivial commutative ring `R`, `whiteheadStrandOrientation.toOrientedDiagram` (`2` components,
`lk = 0`) has nonvanishing `ZH (-2)` at `(h, t) = (0, 0)`, whereas `orientedTwoUnlinkDiagram` has
`ZH (-2) = 0`, proving `whiteheadLinkDiagram` is not oriented-Reidemeister equivalent to `twoUnlinkDiagram`. -/
theorem whitehead_not_zGraded_equiv_twoUnlink (R : Type u) [CommRing R] [Nontrivial R] :
    IsEmpty
      (((whiteheadStrandOrientation.toOrientedDiagram).toZKhovanovComplex R 0 0).ZH (-2) ≃ₗ[R]
        ((orientedTwoUnlinkDiagram).toZKhovanovComplex R 0 0).ZH (-2)) := by
  let DOw := whiteheadStrandOrientation.toOrientedDiagram
  have hnw : DOw.negCount = 2 := by decide
  have hn0 : orientedTwoUnlinkDiagram.negCount = 0 := rfl
  refine not_zGraded_equiv_of_bottom_HZero (R := R) 0 0
    DOw orientedTwoUnlinkDiagram (-2)
    (by rw [hnw]; norm_num) (by rw [hn0]; norm_num)
    (allXZeroCochain R DOw.diagram)
    (allXZeroCochain_mem_HZero_of_allMerge R DOw.diagram whitehead_allCrossings_merge) ?_
  intro h0
  have hev : diagramObjZeroEquiv R 0 0 DOw.diagram (allXZeroCochain R DOw.diagram) = 0 := by
    rw [h0, map_zero]
  have hevT := congrFun hev (fun _ => true)
  simp [allXZeroCochain] at hevT

end WhiteheadZeroLinkingSharpness

end TruthMines.SmoothPoincare4D
