/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.DottedOneHandleWordAndCellularBoundary
import TruthMines.SmoothPoincare4D.GeometricBeltDiscriminantAndSurvival

/-!
# Pillar XXV-A — Planar `7`-Crossing Mazur `(1, 2)` Dotted Handlebody Diagram & Undeformed Separation

Constructs the first concrete **non-cancelling** geometric-winding-`3` planar dotted `(1, 2)`
handlebody diagram (`mazurLinkDiagram` / `dottedMazurWindingThree12Diagram`, realizing the classical
`7`-crossing alternating Mazur link `L7a3` / `7^2_2` with attaching word `x₀ x₀ x₀⁻¹`) and proves:

1. **Planar `7`-Crossing Mazur Link (`mazurLinkDiagram`)**:
   - Satisfies Turaev-surface planar checkerboard Euler characteristic `V₀ - E + V₁ = 3 - 7 + 6 = 2`
     (genus `0`), `d² = 0`, `2` bijective strand components (`mazurBijectiveTwoComponents`) where
     component `0` (the dotted `1`-handle unknot) has **zero self-crossings**, `6` mixed crossings
     (`3` geometric passes `+1, +1, -1`), `2 · lk(0, 1) = +2`, `posCount = 5`, `negCount = 2`, `writhe = +3`.
2. **Non-Cancelling Dotted `(1, 2)` Mazur Handlebody (`dottedMazurWindingThree12Diagram`)**:
   - Realizes `mazurWindingThreeWord = [(0, true), (0, true), (0, false)]` (geometric length `3 ≠ 1`)
     while sharing **identical** `IsSimplyConnectedPresentation` (`π₁ = 1`), `cellularH1 = cellularH2 = 0`,
     `derivedIncidence12 = !![1]`, and `dotZeroBoundarySurgeryMatrix = !![0, 1; 1, f]` (`det = -1`)
     with the cancelling Hopf `(1, 2)` pair `dottedHopfCancelling12Diagram f`.
3. **Undeformed Khovanov Separation (`mazur_not_zGraded_equiv_orientedPosHopf`)**:
   - Over every nontrivial commutative ring `R`, `ZH (-2)` of `mazurStrandOrientation` at `(0, 0)`
     is nontrivial, whereas **every** `StrandOrientation` `O` on `hopfLinkDiagram` with
     `2 · lk(0, 1) = +2` (`lk = +1`) has `negCount = 0` and `ZH (-2) = 0`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u

/-! ## Section 1: Concrete Planar `7`-Crossing Alternating Mazur Link `L7a3` (`7^2_2`) -/

private def mazurBasePerm : Equiv.Perm (Fin 14) where
  toFun := ![1, 2, 10, 8, 3, 9, 5, 13, 4, 7, 11, 0, 6, 12]
  invFun := ![11, 0, 1, 4, 8, 6, 12, 9, 3, 5, 2, 10, 13, 7]
  left_inv := by decide
  right_inv := by decide

/-- Planar `7`-crossing, `14`-dart checkerboard diagram of the classical alternating **Mazur link**
`L7a3` (`7^2_2`), whose `0`-smoothing has `3` circles `(0 1 2 10 11)`, `(3 8 4)`, `(5 9 7 13 12 6)`
and whose `1`-smoothing has `6` circles (`V₀ - E + V₁ = 3 - 7 + 6 = 2`, planar genus `0`). -/
def mazurLinkDiagram : CheckerboardLinkDiagram 7 14 where
  basePerm := mazurBasePerm
  dartA := ![0, 8, 1, 3, 2, 10, 11]
  dartB := ![7, 5, 4, 9, 6, 12, 13]
  dart_ne := by decide
  disjoint_crossings {i j} hij := by revert hij; fin_cases i <;> fin_cases j <;> decide

/-- Planar checkerboard Euler characteristic (`3 - 7 + 6 = 2`, genus `0`) and unconditional `d² = 0`
for `mazurLinkDiagram` over every commutative ring `R`. -/
theorem mazurLinkDiagram_planarEuler_and_d_sq_zero {R : Type*} [CommRing R] (h t : R) :
    smoothedCircleCount mazurLinkDiagram (fun _ => false) = 3 ∧
    smoothedCircleCount mazurLinkDiagram (fun _ => true) = 6 ∧
    (mazurLinkDiagram.toSymmetricCube.differential (R := R) h t).comp
      (mazurLinkDiagram.toSymmetricCube.differential (R := R) h t) = 0 := by
  simp only [smoothedCircleCount_eq_filter_card]
  refine ⟨by decide, by decide, compiledDiagramDifferential_sq_zero h t mazurLinkDiagram⟩

/-- Exact `2`-component bijective strand coloring of `mazurLinkDiagram`:
component `0` is the dotted `1`-handle unknot `U`, and component `1` is the `2`-handle curve `K`. -/
def mazurBijectiveTwoComponents : BijectiveStrandComponentColoring mazurLinkDiagram 2 where
  comp := ![0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1]
  comp_step := by decide
  comp_surj c := by fin_cases c; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
  same_strand_of_comp_eq := by decide

/-- Geometric half-edge strand orientation of `mazurLinkDiagram` giving `lk(0, 1) = +1`. -/
def mazurStrandOrientation : StrandOrientation mazurLinkDiagram :=
  mkStrandOrientationOfDart mazurLinkDiagram
    ![false, false, false, true, true, true, true, true, false, false, false, false, true, true]
    (by decide)

/-- Component `0` (the dotted `1`-handle curve `U`) has **zero self-crossings** in `mazurLinkDiagram`
(every crossing involves at least one strand of component `1`), certifying unknottedness directly,
while `6` of the `7` crossings are mixed `(0, 1)` crossings (`3` geometric passes `+1, +1, -1`). -/
theorem mazur_componentZero_no_selfCrossings_and_six_mixed :
    (∀ i : Fin 7,
      ¬ (mazurBijectiveTwoComponents.comp (mazurLinkDiagram.dartA i) = 0 ∧
         mazurBijectiveTwoComponents.comp (mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA i)) = 0)) ∧
    (Finset.univ.filter (fun i : Fin 7 =>
      mazurBijectiveTwoComponents.comp (mazurLinkDiagram.dartA i) ≠
        mazurBijectiveTwoComponents.comp (mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA i)))).card = 6 := by
  decide

/-- Geometrically derived linking number and crossing counts of `mazurLinkDiagram`:
`2 · lk(0, 1) = +2`, `posCount = 5`, `negCount = 2`, `writhe = +3`. -/
theorem mazur_derivedLinking_and_counts :
    twiceDerivedLinking mazurStrandOrientation
      mazurBijectiveTwoComponents.toStrandComponentColoring 0 1 = 2 ∧
    mazurStrandOrientation.toOrientedDiagram.posCount = 5 ∧
    mazurStrandOrientation.toOrientedDiagram.negCount = 2 ∧
    mazurStrandOrientation.toOrientedDiagram.writhe = 3 := by
  decide

/-! ## Section 2: Non-Cancelling Dotted `(1, 2)` Mazur Handlebody Diagram & Undeformed Separation -/

/-- **Non-Cancelling Geometric-Winding-`3` Dotted `(1, 2)` Handlebody Diagram (`W_Mazur(f)`)**:
`1` dotted `1`-handle unknot (component `0`) and `1` `f`-framed `2`-handle unknot (component `1`)
clasped along `mazurLinkDiagram` (`7` crossings) with `attachingWord = mazurWindingThreeWord`
(`x₀ · x₀ · x₀⁻¹`, length `3`, algebraic winding `+1`). -/
def dottedMazurWindingThree12Diagram (f : ℤ) : DottedKirby12HandlebodyDiagram where
  crossings := 7
  darts := 14
  numOneHandles := 1
  numTwoHandles := 1
  diagram := mazurLinkDiagram
  bijectiveColoring := mazurBijectiveTwoComponents
  strandOrient := mazurStrandOrientation
  dottedCirclesUnlinked i₁ i₂ hne := by fin_cases i₁; fin_cases i₂; exact absurd rfl hne
  attachingWord := fun _ => mazurWindingThreeWord
  word_matches_diagram_linking i j := by fin_cases i; fin_cases j; decide
  twoHandlePresentation :=
    { writhe := fun _ => 1
      framing := fun _ => f
      linking := !![f]
      diag_eq_framing := fun i => by fin_cases i; rfl
      linking_symm := by ext i j; fin_cases i; fin_cases j; rfl }
  twoHandle_linking_consistent j₁ j₂ hne := by fin_cases j₁; fin_cases j₂; exact absurd rfl hne

/-- `dottedMazurWindingThree12Diagram f` has **identical** algebraic `(1, 2)` handle-chain data,
`π₁ = 1`, `H₁ = H₂ = 0`, and dot-zero boundary 3-manifold surgery matrix (`!![0, 1; 1, f]`, `det = -1`)
to the cancelling Hopf `(1, 2)` pair `dottedHopfCancelling12Diagram f`, while having geometric
attaching word length `3 ≠ 1`. -/
theorem dottedMazurWindingThree12_topology_and_hopf_comparison (f : ℤ) :
    (dottedMazurWindingThree12Diagram f).IsSimplyConnectedPresentation ∧
    Subsingleton (dottedMazurWindingThree12Diagram f).cellularH1 ∧
    Subsingleton (dottedMazurWindingThree12Diagram f).cellularH2 ∧
    (dottedMazurWindingThree12Diagram f).derivedIncidence12 =
      (dottedHopfCancelling12Diagram f).derivedIncidence12 ∧
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (dottedMazurWindingThree12Diagram f).dotZeroBoundarySurgeryMatrix =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (dottedHopfCancelling12Diagram f).dotZeroBoundarySurgeryMatrix ∧
    ((dottedMazurWindingThree12Diagram f).attachingWord ⟨0, Nat.zero_lt_one⟩).length = 3 := by
  have hpi1 : (dottedMazurWindingThree12Diagram f).IsSimplyConnectedPresentation := by
    intro G _ ρ hrel
    have h0 : ρ (FreeGroup.of ⟨0, Nat.zero_lt_one⟩) = 1 := by
      have hr := hrel ⟨0, Nat.zero_lt_one⟩
      simpa [dottedMazurWindingThree12Diagram, mazurWindingThreeWord, wordToFreeGroup] using hr
    have hhom : ρ = 1 := by
      apply FreeGroup.lift.symm.injective
      funext (i : Fin 1); fin_cases i
      exact h0
    intro w; rw [hhom]; rfl
  have hinc : (dottedMazurWindingThree12Diagram f).derivedIncidence12 =
      (dottedHopfCancelling12Diagram f).derivedIncidence12 := by
    ext i j; fin_cases i; fin_cases j; rfl
  have huni : IsUnit ((dottedMazurWindingThree12Diagram f).derivedIncidence12.det) := by
    have hd : (dottedMazurWindingThree12Diagram f).derivedIncidence12.det = 1 := by
      change (Matrix.of (fun (_ _ : Fin 1) => (1 : ℤ))).det = 1
      simp
    rw [hd]; exact isUnit_one
  obtain ⟨hh1, hh2, _⟩ :=
    (dottedMazurWindingThree12Diagram f).cellularH1_H2_subsingleton_of_unimodular rfl huni
  refine ⟨hpi1, hh1, hh2, hinc, ?_, rfl⟩
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit `0`-smoothing circle coloring of `mazurLinkDiagram`:
`(0 1 2 10 11) ↦ 0`, `(3 8 4) ↦ 1`, `(5 9 7 13 12 6) ↦ 2`. -/
private def mazurZeroCircle : Fin 14 → Fin 3 :=
  ![0, 0, 0, 1, 1, 2, 2, 2, 1, 2, 0, 0, 2, 2]

private theorem mazurZeroCircle_perm (x : Fin 14) :
    mazurZeroCircle (mazurLinkDiagram.basePerm x) = mazurZeroCircle x := by
  revert x; decide

private theorem mazurZeroCircle_iter : ∀ (k : ℕ) (x : Fin 14),
    mazurZeroCircle (iterApply mazurLinkDiagram.basePerm k x) = mazurZeroCircle x
  | 0, _ => rfl
  | k + 1, x => by
      dsimp [iterApply]; rw [mazurZeroCircle_perm, mazurZeroCircle_iter k x]

/-- All `7` crossings of `mazurLinkDiagram` merge distinct `0`-smoothing circles. -/
theorem mazur_allCrossings_merge :
    ∀ i : Fin 7,
      cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA i) ≠
        cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartB i) := by
  have hneq : ∀ i : Fin 7,
      mazurZeroCircle (mazurLinkDiagram.dartA i) ≠
        mazurZeroCircle (mazurLinkDiagram.dartB i) := by
    intro i; fin_cases i <;> decide
  intro i heq
  have hmem : mazurLinkDiagram.dartB i ∈
      permOrbit mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA i) := by
    rw [(cycleRepOf_eq_iff _ _ _).mp heq]
    exact Finset.mem_image.mpr ⟨0, by decide, rfl⟩
  unfold permOrbit at hmem
  rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
  exact hneq i ((mazurZeroCircle_iter k _).symm.trans (congrArg mazurZeroCircle hk))

/-- Every `StrandOrientation` on `hopfLinkDiagram` with `2 · lk(0, 1) = +2` (`lk = +1`) has
`negCount = 0` (`posCount = 2`), whereas flipping either component gives `2 · lk(0, 1) = -2` and
`negCount = 2`. -/
theorem hopfLinkDiagram_negCount_eq_zero_of_posLinking
    (O : StrandOrientation hopfLinkDiagram)
    (hlk : twiceDerivedLinking O hopfBijectiveTwoComponents.toStrandComponentColoring 0 1 = 2) :
    O.toOrientedDiagram.negCount = 0 := by
  have heq := hopfLinkDiagram_derivedIsPositive_eq O
  cases hp0 : O.derivedIsPositive 0
  · have hp1 : O.derivedIsPositive 1 = false := heq.symm.trans hp0
    have hlk_neg :
        twiceDerivedLinking O hopfBijectiveTwoComponents.toStrandComponentColoring 0 1 = -2 := by
      dsimp [twiceDerivedLinking]
      rw [Fin.sum_univ_two, hp0, hp1]
      decide
    omega
  · have hall : ∀ i : Fin 2, O.derivedIsPositive i = true := by
      intro i; fin_cases i
      · exact hp0
      · exact heq.symm.trans hp0
    have hdo : O.toOrientedDiagram = ⟨hopfLinkDiagram, fun _ => true⟩ :=
      congrArg (OrientedCheckerboardLinkDiagram.mk hopfLinkDiagram) (funext hall)
    rw [hdo]; decide

/-- **Undeformed Khovanov Separation of Mazur `(1, 2)` Link from Cancelling Hopf `(1, 2)` Link**:
over every nontrivial commutative ring `R`, `mazurStrandOrientation` (`lk = +1`) has nonvanishing
`ZH (-2)` at `(h, t) = (0, 0)`, whereas **every** `StrandOrientation` `O` on `hopfLinkDiagram`
with `2 · lk(0, 1) = +2` (`lk = +1`, including `(dottedHopfCancelling12Diagram f).strandOrient`)
has `ZH (-2) = 0`, proving `mazurLinkDiagram` is not oriented-Reidemeister equivalent to `hopfLinkDiagram`. -/
theorem mazur_not_zGraded_equiv_orientedPosHopf (R : Type u) [CommRing R] [Nontrivial R]
    (O : StrandOrientation hopfLinkDiagram)
    (hlk : twiceDerivedLinking O hopfBijectiveTwoComponents.toStrandComponentColoring 0 1 = 2) :
    IsEmpty
      (((mazurStrandOrientation.toOrientedDiagram).toZKhovanovComplex R 0 0).ZH (-2) ≃ₗ[R]
        ((O.toOrientedDiagram).toZKhovanovComplex R 0 0).ZH (-2)) := by
  let DOm := mazurStrandOrientation.toOrientedDiagram
  have hnm : DOm.negCount = 2 := by decide
  have hnh : O.toOrientedDiagram.negCount = 0 :=
    hopfLinkDiagram_negCount_eq_zero_of_posLinking O hlk
  refine not_zGraded_equiv_of_bottom_HZero (R := R) 0 0
    DOm O.toOrientedDiagram (-2)
    (by rw [hnm]; norm_num) (by rw [hnh]; norm_num)
    (allXZeroCochain R DOm.diagram)
    (allXZeroCochain_mem_HZero_of_allMerge R DOm.diagram mazur_allCrossings_merge) ?_
  intro h0
  have hev : diagramObjZeroEquiv R 0 0 DOm.diagram (allXZeroCochain R DOm.diagram) = 0 := by
    rw [h0, map_zero]
  have hevT := congrFun hev (fun _ => true)
  simp [allXZeroCochain] at hevT

end TruthMines.SmoothPoincare4D
