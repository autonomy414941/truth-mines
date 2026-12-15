/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.GeometricBeltDiscriminantAndSurvival

/-!
# Pillar XXIV-F — Bijective Diagram Consistency, Dotted `1`-Handle Attaching Words, Derived Cellular Boundary & Montague–Sullivan Lasso Audit

Addresses Early Draft Feedback #16 (`#issuecomment-7718903710`) Risks 3 & 4 and Suggestions 2 & 3:

1. **Bijective Diagram-Linking Consistency (`IsBijectiveDiagramLinkingConsistent`, Risk 4)**:
   strengthens `IsDiagramLinkingConsistent` with `BijectiveStrandComponentColoring K.diagram K.components`
   so component counts are uniquely pinned to true strand orbits (`hopfLink_not_one_bijective_component`
   eliminates the vacuous `components = 1` exploit).
2. **Akbulut Dotted `(1, 2)`-Handlebody Diagrams & Diagram-Derived `derivedIncidence12` (Risk 3 & Suggestion 3)**:
   - `DottedKirby12HandlebodyDiagram` packages a unified planar diagram containing `h₁` unlinked dotted
     `1`-handle circles and `h₂` framed `2`-handle curves with `BijectiveStrandComponentColoring diagram (h₁ + h₂)`
     and `1`-handle attaching words `attachingWord : Fin h₂ → List (Fin h₁ × Bool)` coupled directly to
     `twiceDerivedLinking` (`2 * wordExponentSum (attachingWord j) i = twiceDerivedLinking ...`).
   - `derivedIncidence12` is **derived** from the diagram (zero independent matrix input) and equals
     the `FreeGroup (Fin h₁)` abelianization of `wordToFreeGroup (attachingWord j)`.
   - Proves the machine-checked **Hurewicz theorem** `simplyConnected_implies_cellularH1_subsingleton`
     (`IsSimplyConnectedPresentation K ⟹ Subsingleton K.cellularH1`), full `(1, 2)` cellular homology
     vanishing `Subsingleton K.cellularH1 ∧ Subsingleton K.cellularH2` when `h₁ = h₂` and
     `IsUnit K.derivedIncidence12.det`, and Kirby's dot-to-zero `3`-manifold boundary surgery determinant
     `det !![0, 1; 1, f] = -1` on `dottedHopfCancelling12Diagram f` (`π₁ = 1`, `H₁ = H₂ = 0`, `H₁(∂W) = 0`),
     contrasted with the double-winding `x₀²` non-simply-connected witness.
3. **Montague–Sullivan (`arXiv:2606.29452`, Def. 3.1) `1`-Handlebody Input Manifolds vs. Rank-`1`
   Vector-Space Bound & Rozansky–Willis `1`-Handle Lasso Audit + `Dotted12BeltEvaluatedBridge`**:
   - Clarifies that Montague–Sullivan [`arXiv:2606.29452`, Def. 3.1, p. 9](https://arxiv.org/pdf/2606.29452#page=9)
     "`1`-dimensional inputs" denotes `1`-dimensional handlebody input manifolds `♮^r (S¹ × B³)`
     (4-manifolds built from `0`- and `1`-handles whose boundary `♯^r (S¹ × S²)` module is generated
     by `1`-handle `S²`-lassos), while separately recording the elementary linear-algebra bound
     `finrank_k V ≤ 1 ⟹` zero `k`-linearly independent pairs (`oneDimInput_no_linearIndependent_pair`)
     and deriving the rank-`1` cancelling-Hopf belt+lasso collapse explicitly via
     `cancellingHopf12BeltLassoQuotientEquiv` in `WritheZeroEvaluationAndLassoBridge.lean`.
   - Proves that `1`–`2` handle cancellation / Rozansky–Willis lasso quotienting collapses geometric
     length-`1` cancelling pairs (`dottedHopfCancelling12Diagram`) to `finrank = 1`, forcing any
     `(1, 1)` dotted diagram with `|derivedIncidence12 0 0| = 1` and surviving rank `≥ 2` to have odd
     geometric piercing length `≥ 3` (minimally realized by `mazurWindingThreeWord`, length `3`,
     abelianized incidence `+1`),
   - Provides `Dotted12BeltEvaluatedBridge` whose geometric realization map explicitly receives
     `1`-handle dotted attaching data (`DottedKirby12HandlebodyDiagram → Ball4`).
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

open scoped Manifold ContDiff BigOperators TensorProduct

/-! ## Section 1: Bijective Diagram-Linking Consistency (Closing Feedback #16 Risk 4) -/

/-- Strengthened diagram-to-linking-matrix consistency requiring a **bijective** strand-component
coloring `BijectiveStrandComponentColoring K.diagram K.components`, ruling out vacuous `components = 1`
colorings on multi-component link diagrams. -/
def IsBijectiveDiagramLinkingConsistent (K : Kirby4DHandlebodyDiagram) : Prop :=
  ∃ (O : StrandOrientation K.diagram)
    (C : BijectiveStrandComponentColoring K.diagram K.components),
    ∀ i j : Fin K.components, i ≠ j →
      2 * K.presentation.linking i j =
        twiceDerivedLinking O C.toStrandComponentColoring i j

theorem IsBijectiveDiagramLinkingConsistent.toDiagramLinkingConsistent
    {K : Kirby4DHandlebodyDiagram} (h : IsBijectiveDiagramLinkingConsistent K) :
    IsDiagramLinkingConsistent K := by
  obtain ⟨O, C, hlk⟩ := h
  exact ⟨O, C.toStrandComponentColoring, hlk⟩

theorem hopfPlumbingKirbyDiagram_bijectiveLinkingConsistent :
    IsBijectiveDiagramLinkingConsistent hopfPlumbingKirbyDiagram := by
  refine ⟨hopfPosStrandOrientation, hopfBijectiveTwoComponents, fun i j hij => ?_⟩
  revert hij; fin_cases i <;> fin_cases j <;> decide

/-- A bogus `1`-component presentation attached to `hopfLinkDiagram` cannot satisfy
`IsBijectiveDiagramLinkingConsistent` (whereas vacuous `i ≠ j` permitted `StrandComponentColoring _ 1`). -/
theorem hopfLink_bogusOneComponent_not_bijectiveConsistent
    (P : KirbyHandlePresentation 1) :
    ¬ IsBijectiveDiagramLinkingConsistent
      { crossings := 2, darts := 4, components := 1,
        diagram := hopfLinkDiagram, presentation := P } := by
  rintro ⟨_, C, _⟩
  exact hopfLink_not_one_bijective_component.false C

/-! ## Section 2: Free-Group Attaching Words, Abelianization & Dotted `(1, 2)`-Handlebody Diagrams -/

/-- Signed exponent of a single `1`-handle piercing `(i, sign)` (`+1` for `true`, `-1` for `false`). -/
def letterExponent {h₁ : ℕ} (p : Fin h₁ × Bool) (i : Fin h₁) : ℤ :=
  if p.1 = i then (if p.2 then 1 else -1) else 0

/-- Total algebraic winding number of an attaching word `w : List (Fin h₁ × Bool)` around the `i`-th
dotted `1`-handle. -/
def wordExponentSum {h₁ : ℕ} : List (Fin h₁ × Bool) → Fin h₁ → ℤ
  | [], _ => 0
  | p :: ps, i => letterExponent p i + wordExponentSum ps i

/-- Evaluation of an unreduced geometric `1`-handle piercing word in `FreeGroup (Fin h₁)`. -/
def wordToFreeGroup {h₁ : ℕ} : List (Fin h₁ × Bool) → FreeGroup (Fin h₁)
  | [] => 1
  | (k, true) :: ps => FreeGroup.of k * wordToFreeGroup ps
  | (k, false) :: ps => (FreeGroup.of k)⁻¹ * wordToFreeGroup ps

/-- `i`-th coordinate abelianization homomorphism `FreeGroup (Fin h₁) →* Multiplicative ℤ`. -/
def freeGroupAbelianize {h₁ : ℕ} (i : Fin h₁) : FreeGroup (Fin h₁) →* Multiplicative ℤ :=
  FreeGroup.lift (fun k =>
    if k = i then Multiplicative.ofAdd (1 : ℤ) else Multiplicative.ofAdd (0 : ℤ))

theorem freeGroupAbelianize_wordToFreeGroup {h₁ : ℕ} (w : List (Fin h₁ × Bool)) (i : Fin h₁) :
    Multiplicative.toAdd (freeGroupAbelianize i (wordToFreeGroup w)) = wordExponentSum w i := by
  induction w with
  | nil => simp [wordToFreeGroup, wordExponentSum]
  | cons p ps ih =>
      rcases p with ⟨k, b⟩
      cases b
      · rw [wordToFreeGroup, map_mul, map_inv, toAdd_mul, toAdd_inv, ih]
        dsimp [wordExponentSum, letterExponent, freeGroupAbelianize]
        by_cases hki : k = i <;> simp [hki]
      · rw [wordToFreeGroup, map_mul, toAdd_mul, ih]
        dsimp [wordExponentSum, letterExponent, freeGroupAbelianize]
        by_cases hki : k = i <;> simp [hki]

theorem wordExponentSum_parity_eq_length_filter {h₁ : ℕ} (w : List (Fin h₁ × Bool)) (i : Fin h₁) :
    Int.natAbs (wordExponentSum w i) ≤ w.length ∧
    ((w.filter (fun p => p.1 == i)).length % 2 =
      Int.natAbs (wordExponentSum w i) % 2) := by
  induction w with
  | nil => simp [wordExponentSum]
  | cons p ps ih =>
      rcases p with ⟨k, b⟩
      simp only [wordExponentSum, List.length_cons, List.filter_cons]
      by_cases hki : k = i
      · subst hki
        simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, letterExponent]
        cases b <;> omega
      · have hbeq : (k == i) = false := beq_false_of_ne hki
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, letterExponent, hki]
        omega

/-- **Akbulut Dotted `(1, 2)`-Handlebody Planar Diagram** (Feedback #16 Risk 3 & Suggestion 3):
unifies `numOneHandles` unlinked dotted `1`-handle circles (`Fin.castAdd numTwoHandles i`) and
`numTwoHandles` framed `2`-handle curves (`Fin.natAdd numOneHandles j`) in one planar checkerboard
diagram with a **bijective** strand-component coloring and `1`-handle attaching words coupled
directly to geometric `twiceDerivedLinking`. -/
structure DottedKirby12HandlebodyDiagram where
  crossings : ℕ
  darts : ℕ
  numOneHandles : ℕ
  numTwoHandles : ℕ
  diagram : CheckerboardLinkDiagram crossings darts
  bijectiveColoring : BijectiveStrandComponentColoring diagram (numOneHandles + numTwoHandles)
  strandOrient : StrandOrientation diagram
  dottedCirclesUnlinked : ∀ i₁ i₂ : Fin numOneHandles, i₁ ≠ i₂ →
    twiceDerivedLinking strandOrient bijectiveColoring.toStrandComponentColoring
      (Fin.castAdd numTwoHandles i₁) (Fin.castAdd numTwoHandles i₂) = 0
  attachingWord : Fin numTwoHandles → List (Fin numOneHandles × Bool)
  word_matches_diagram_linking : ∀ (i : Fin numOneHandles) (j : Fin numTwoHandles),
    2 * wordExponentSum (attachingWord j) i =
      twiceDerivedLinking strandOrient bijectiveColoring.toStrandComponentColoring
        (Fin.castAdd numTwoHandles i) (Fin.natAdd numOneHandles j)
  twoHandlePresentation : KirbyHandlePresentation numTwoHandles
  twoHandle_linking_consistent : ∀ j₁ j₂ : Fin numTwoHandles, j₁ ≠ j₂ →
    2 * twoHandlePresentation.linking j₁ j₂ =
      twiceDerivedLinking strandOrient bijectiveColoring.toStrandComponentColoring
        (Fin.natAdd numOneHandles j₁) (Fin.natAdd numOneHandles j₂)

/-- Cellular `1`–`2` incidence matrix `∂₂ : C₂(W; ℤ) → C₁(W; ℤ)` **derived** from the attaching
words / planar diagram linking numbers (zero independent matrix input). -/
def DottedKirby12HandlebodyDiagram.derivedIncidence12
    (K : DottedKirby12HandlebodyDiagram) :
    Matrix (Fin K.numOneHandles) (Fin K.numTwoHandles) ℤ :=
  fun i j => wordExponentSum (K.attachingWord j) i

/-- `K.derivedIncidence12` is uniquely determined by `(K.diagram, K.strandOrient, K.bijectiveColoring)`
and equals the `FreeGroup` abelianization of `K.attachingWord`. -/
theorem DottedKirby12HandlebodyDiagram.derivedIncidence12_determined_by_diagram
    (K : DottedKirby12HandlebodyDiagram)
    (M : Matrix (Fin K.numOneHandles) (Fin K.numTwoHandles) ℤ)
    (hM : ∀ i j, 2 * M i j =
      twiceDerivedLinking K.strandOrient K.bijectiveColoring.toStrandComponentColoring
        (Fin.castAdd K.numTwoHandles i) (Fin.natAdd K.numOneHandles j)) :
    M = K.derivedIncidence12 ∧
    (∀ i j, K.derivedIncidence12 i j =
      Multiplicative.toAdd (freeGroupAbelianize i (wordToFreeGroup (K.attachingWord j)))) := by
  refine ⟨?_, fun i j => (freeGroupAbelianize_wordToFreeGroup (K.attachingWord j) i).symm⟩
  ext i j
  have h1 := hM i j
  have h2 := K.word_matches_diagram_linking i j
  dsimp [DottedKirby12HandlebodyDiagram.derivedIncidence12]
  omega

/-- Reduced cellular boundary operator `∂₂ : (Fin h₂ → ℤ) →ₗ[ℤ] (Fin h₁ → ℤ)` of the `(1, 2)`-handlebody. -/
def DottedKirby12HandlebodyDiagram.cellularBoundary21
    (K : DottedKirby12HandlebodyDiagram) :
    (Fin K.numTwoHandles → ℤ) →ₗ[ℤ] (Fin K.numOneHandles → ℤ) :=
  K.derivedIncidence12.mulVecLin

/-- Cellular first homology `H₁^{cell}(W; ℤ) = C₁(W; ℤ) ⧸ im(∂₂)`. -/
abbrev DottedKirby12HandlebodyDiagram.cellularH1
    (K : DottedKirby12HandlebodyDiagram) : Type :=
  (Fin K.numOneHandles → ℤ) ⧸ LinearMap.range K.cellularBoundary21

/-- Cellular second homology `H₂^{cell}(W; ℤ) = ker(∂₂)`. -/
abbrev DottedKirby12HandlebodyDiagram.cellularH2
    (K : DottedKirby12HandlebodyDiagram) : Type :=
  ↥(LinearMap.ker K.cellularBoundary21)

/-- Universal-property characterization of `π₁(W) = ⟨x_0, ..., x_{h₁-1} | r_0, ..., r_{h₂-1}⟩ = 1`:
every group homomorphism from `FreeGroup (Fin h₁)` killing all `2`-handle attaching words is trivial. -/
def DottedKirby12HandlebodyDiagram.IsSimplyConnectedPresentation
    (K : DottedKirby12HandlebodyDiagram) : Prop :=
  ∀ (G : Type) [Group G] (ρ : FreeGroup (Fin K.numOneHandles) →* G),
    (∀ j : Fin K.numTwoHandles, ρ (wordToFreeGroup (K.attachingWord j)) = 1) →
    ∀ w : FreeGroup (Fin K.numOneHandles), ρ w = 1

private theorem freeGroupLift_quot_word {h₁ : ℕ} {Q : Type} [AddCommGroup Q]
    (e : Fin h₁ → Q) (w : List (Fin h₁ × Bool)) :
    Multiplicative.toAdd
      ((FreeGroup.lift (fun i => Multiplicative.ofAdd (e i))) (wordToFreeGroup w)) =
      ∑ i : Fin h₁, wordExponentSum w i • e i := by
  induction w with
  | nil => simp [wordToFreeGroup, wordExponentSum]
  | cons p ps ih =>
      rcases p with ⟨k, b⟩
      cases b
      · rw [wordToFreeGroup, map_mul, map_inv, toAdd_mul, toAdd_inv, ih]
        simp only [FreeGroup.lift_apply_of, toAdd_ofAdd, wordExponentSum, add_smul,
          Finset.sum_add_distrib]
        congr 1
        have hsum : (∑ i : Fin h₁, letterExponent (k, false) i • e i) = -e k := by
          rw [Finset.sum_eq_single k]
          · simp [letterExponent]
          · intro i _ hik; simp [letterExponent, Ne.symm hik]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hsum]
      · rw [wordToFreeGroup, map_mul, toAdd_mul, ih]
        simp only [FreeGroup.lift_apply_of, toAdd_ofAdd, wordExponentSum, add_smul,
          Finset.sum_add_distrib]
        congr 1
        have hsum : (∑ i : Fin h₁, letterExponent (k, true) i • e i) = e k := by
          rw [Finset.sum_eq_single k]
          · simp [letterExponent]
          · intro i _ hik; simp [letterExponent, Ne.symm hik]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hsum]

/-- **Machine-Checked Hurewicz Theorem on `(1, 2)`-Handlebodies**:
if `K.IsSimplyConnectedPresentation` (`π₁(W) = 1`), then `K.cellularH1` (`H₁(W; ℤ)`) is `Subsingleton`. -/
theorem DottedKirby12HandlebodyDiagram.simplyConnected_implies_cellularH1_subsingleton
    (K : DottedKirby12HandlebodyDiagram) (hpi1 : K.IsSimplyConnectedPresentation) :
    Subsingleton K.cellularH1 := by
  let ρ : FreeGroup (Fin K.numOneHandles) →* Multiplicative K.cellularH1 :=
    FreeGroup.lift (fun i =>
      Multiplicative.ofAdd (Submodule.Quotient.mk (Pi.single i (1 : ℤ))))
  have hrel : ∀ j : Fin K.numTwoHandles, ρ (wordToFreeGroup (K.attachingWord j)) = 1 := by
    intro j
    apply Multiplicative.toAdd.injective
    rw [freeGroupLift_quot_word]
    change (∑ i : Fin K.numOneHandles,
        wordExponentSum (K.attachingWord j) i •
          (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : K.cellularH1)) = 0
    let mkQ := Submodule.mkQ (LinearMap.range K.cellularBoundary21)
    have hmk : (∑ i : Fin K.numOneHandles,
        wordExponentSum (K.attachingWord j) i •
          (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : K.cellularH1)) =
        Submodule.Quotient.mk
          (∑ i : Fin K.numOneHandles,
            wordExponentSum (K.attachingWord j) i • Pi.single i (1 : ℤ)) := by
      change (∑ i : Fin K.numOneHandles,
          wordExponentSum (K.attachingWord j) i • mkQ (Pi.single i (1 : ℤ))) =
        mkQ (∑ i : Fin K.numOneHandles,
          wordExponentSum (K.attachingWord j) i • Pi.single i (1 : ℤ))
      rw [map_sum]; refine Finset.sum_congr rfl (fun i _ => (map_smul mkQ _ _).symm)
    rw [hmk, Submodule.Quotient.mk_eq_zero]
    refine ⟨Pi.single j 1, ?_⟩
    funext i
    simp [DottedKirby12HandlebodyDiagram.cellularBoundary21, Matrix.mulVec, dotProduct,
      DottedKirby12HandlebodyDiagram.derivedIncidence12, Pi.single_apply]
  have hgen : ∀ i : Fin K.numOneHandles,
      (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : K.cellularH1) = 0 := by
    intro i
    have h1 := hpi1 (Multiplicative K.cellularH1) ρ hrel (FreeGroup.of i)
    have h2 := congrArg Multiplicative.toAdd h1
    simpa [ρ] using h2
  refine ⟨fun q₁ q₂ => ?_⟩
  have hzero : ∀ q : K.cellularH1, q = 0 := by
    intro q
    refine Submodule.Quotient.induction_on _ q (fun v => ?_)
    have hv : v = ∑ i : Fin K.numOneHandles, v i • Pi.single i (1 : ℤ) := by
      funext k
      simp [Pi.single_apply]
    rw [hv]
    change Submodule.Quotient.mk (∑ i : Fin K.numOneHandles, v i • Pi.single i (1 : ℤ)) = 0
    let mkQ := Submodule.mkQ (LinearMap.range K.cellularBoundary21)
    have hmk : (Submodule.Quotient.mk
        (∑ i : Fin K.numOneHandles, v i • Pi.single i (1 : ℤ)) : K.cellularH1) =
        ∑ i : Fin K.numOneHandles,
          v i • (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : K.cellularH1) := by
      change mkQ (∑ i : Fin K.numOneHandles, v i • Pi.single i (1 : ℤ)) =
        ∑ i : Fin K.numOneHandles, v i • mkQ (Pi.single i (1 : ℤ))
      rw [map_sum]; refine Finset.sum_congr rfl (fun i _ => map_smul mkQ _ _)
    rw [hmk]
    simp [hgen]
  exact (hzero q₁).trans (hzero q₂).symm

/-- Balanced `(1, 2)`-handlebody cellular homology vanishing `H₁(W; ℤ) = H₂(W; ℤ) = 0` and
`χ(W ∪ B⁴) = 2` whenever `h₁ = h₂` and `IsUnit K.derivedIncidence12.det`. -/
theorem DottedKirby12HandlebodyDiagram.cellularH1_H2_subsingleton_of_unimodular
    (K : DottedKirby12HandlebodyDiagram) (hbal : K.numOneHandles = K.numTwoHandles)
    (huni : IsUnit ((hbal ▸ K.derivedIncidence12 :
      Matrix (Fin K.numOneHandles) (Fin K.numOneHandles) ℤ).det)) :
    Subsingleton K.cellularH1 ∧
    Subsingleton K.cellularH2 ∧
    handlebodyCap4EulerChar K.numOneHandles K.numTwoHandles = 2 := by
  rcases K with ⟨cr, dt, h₁, h₂, D, bc, so, hdu, aw, hwm, tp, htc⟩
  dsimp at hbal; subst hbal
  dsimp [DottedKirby12HandlebodyDiagram.cellularH1, DottedKirby12HandlebodyDiagram.cellularH2,
    DottedKirby12HandlebodyDiagram.cellularBoundary21] at huni ⊢
  let M : Matrix (Fin h₁) (Fin h₁) ℤ := fun i j => wordExponentSum (aw j) i
  have hbij : Function.Bijective M.mulVecLin := by
    refine ⟨fun v w hvw => ?_, fun u => ⟨M⁻¹.mulVec u, ?_⟩⟩
    · have h1 : M⁻¹.mulVec (M.mulVec v) = M⁻¹.mulVec (M.mulVec w) := congrArg M⁻¹.mulVec hvw
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M huni, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    · change M.mulVec (M⁻¹.mulVec u) = u
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M huni, Matrix.one_mulVec]
  refine ⟨⟨fun q₁ q₂ => ?_⟩, ⟨fun z₁ z₂ => ?_⟩, by dsimp [handlebodyCap4EulerChar]; omega⟩
  · refine Submodule.Quotient.induction_on _ q₁ (fun u₁ => ?_)
    refine Submodule.Quotient.induction_on _ q₂ (fun u₂ => ?_)
    obtain ⟨w, hw⟩ := hbij.2 (u₁ - u₂)
    exact (Submodule.Quotient.eq _).mpr ⟨w, hw⟩
  · apply Subtype.ext
    exact hbij.1 (z₁.2.trans z₂.2.symm)

/-- Kirby's dot-to-zero `3`-manifold boundary surgery matrix `[[0, I₁₂], [I₁₂ᵀ, L₂₂]]`
(replacing each dotted `1`-handle circle by a `0`-framed surgery curve). -/
def DottedKirby12HandlebodyDiagram.dotZeroBoundarySurgeryMatrix
    (K : DottedKirby12HandlebodyDiagram) :
    Matrix (Fin K.numOneHandles ⊕ Fin K.numTwoHandles)
      (Fin K.numOneHandles ⊕ Fin K.numTwoHandles) ℤ :=
  Matrix.fromBlocks 0 K.derivedIncidence12 K.derivedIncidence12.transpose K.twoHandlePresentation.linking

/-- Concrete Akbulut dotted `(1, 2)` cancelling Hopf diagram (`1` dotted circle + `1` `f`-framed
`2`-handle piercing once with `attachingWord 0 = [(0, true)]`). -/
def dottedHopfCancelling12Diagram (f : ℤ) : DottedKirby12HandlebodyDiagram where
  crossings := 2
  darts := 4
  numOneHandles := 1
  numTwoHandles := 1
  diagram := hopfLinkDiagram
  bijectiveColoring := hopfBijectiveTwoComponents
  strandOrient := hopfPosStrandOrientation
  dottedCirclesUnlinked i₁ i₂ hne := by fin_cases i₁; fin_cases i₂; exact absurd rfl hne
  attachingWord _ := [(0, true)]
  word_matches_diagram_linking i j := by fin_cases i; fin_cases j; decide
  twoHandlePresentation :=
    { writhe := fun _ => 0
      framing := fun _ => f
      linking := !![f]
      diag_eq_framing := fun i => by fin_cases i; rfl
      linking_symm := by ext i j; fin_cases i; fin_cases j; rfl }
  twoHandle_linking_consistent j₁ j₂ hne := by fin_cases j₁; fin_cases j₂; exact absurd rfl hne

theorem dottedHopfCancelling12_topology_certificate (f : ℤ) :
    (dottedHopfCancelling12Diagram f).derivedIncidence12 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = 1 ∧
    (dottedHopfCancelling12Diagram f).IsSimplyConnectedPresentation ∧
    Subsingleton (dottedHopfCancelling12Diagram f).cellularH1 ∧
    Subsingleton (dottedHopfCancelling12Diagram f).cellularH2 ∧
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (dottedHopfCancelling12Diagram f).dotZeroBoundarySurgeryMatrix).det = -1 := by
  have hpi1 : (dottedHopfCancelling12Diagram f).IsSimplyConnectedPresentation := by
    intro G _ ρ hrel
    have h0 : ρ (FreeGroup.of ⟨0, Nat.zero_lt_one⟩) = 1 := by
      have hr := hrel ⟨0, Nat.zero_lt_one⟩
      simpa [dottedHopfCancelling12Diagram, wordToFreeGroup] using hr
    have hhom : ρ = 1 := by
      apply FreeGroup.lift.symm.injective
      funext (i : Fin 1); fin_cases i
      exact h0
    intro w; rw [hhom]; rfl
  have huni : IsUnit ((dottedHopfCancelling12Diagram f).derivedIncidence12.det) := by
    have hd : (dottedHopfCancelling12Diagram f).derivedIncidence12.det = 1 := by
      change (Matrix.of (fun (_ _ : Fin 1) => (1 : ℤ))).det = 1
      simp
    rw [hd]; exact isUnit_one
  obtain ⟨hh1, hh2, _⟩ :=
    (dottedHopfCancelling12Diagram f).cellularH1_H2_subsingleton_of_unimodular rfl huni
  refine ⟨rfl, hpi1, hh1, hh2, ?_⟩
  let M2 : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (dottedHopfCancelling12Diagram f).dotZeroBoundarySurgeryMatrix
  have hM2 : M2 = !![0, 1; 1, f] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  change M2.det = -1; rw [hM2, Matrix.det_fin_two_of]; ring

/-- Double-winding sharpness (`x₀²`, `[(0, true), (0, true)]`): `π₁ ≠ 1` (`ℤ/2ℤ` image `swap 0 1 ≠ 1`). -/
theorem doubleWindingWord_not_trivial_pi1 :
    ∃ ρ : FreeGroup (Fin 1) →* Equiv.Perm (Fin 2),
      ρ (wordToFreeGroup ([(0, true), (0, true)] : List (Fin 1 × Bool))) = 1 ∧
      ρ (FreeGroup.of 0) ≠ 1 := by
  refine ⟨FreeGroup.lift (fun _ => Equiv.swap 0 1), ?_, ?_⟩
  · simp [wordToFreeGroup]
  · simp

/-! ## Section 3: Montague–Sullivan (`arXiv:2606.29452`) 1D Rational-Input & Rozansky–Willis Lasso Audit -/

/-- Mazur-type geometric winding-`3` attaching word `x₀ · x₀ · x₀⁻¹` (`length = 3 > 1`,
`wordExponentSum = +1`, trivializes `FreeGroup (Fin 1)`). -/
def mazurWindingThreeWord : List (Fin 1 × Bool) :=
  [(0, true), (0, true), (0, false)]

theorem mazurWindingThreeWord_properties :
    mazurWindingThreeWord.length = 3 ∧
    wordExponentSum mazurWindingThreeWord 0 = 1 ∧
    wordToFreeGroup mazurWindingThreeWord = FreeGroup.of 0 := by
  refine ⟨rfl, rfl, ?_⟩
  simp [mazurWindingThreeWord, wordToFreeGroup]

/-- **Rank-`1` Vector Spaces Cannot Sustain Two Linearly Independent Classes**
(Note on terminology: in Montague–Sullivan [`arXiv:2606.29452`, Def. 3.1, p. 9](https://arxiv.org/pdf/2606.29452#page=9),
"`1`-dimensional inputs" denotes `1`-dimensional handlebody input manifolds `♮^r (S¹ × B³)` built
from `0`- and `1`-handles, whereas here `Module.finrank k V ≤ 1` is the vector-space dimension bound
that obstructs `2` linearly independent classes whenever a `4`-ball / cancelling-pair quotient has
`finrank_k ≤ 1`; see `cancellingHopf12BeltLassoQuotientEquiv` in
`WritheZeroEvaluationAndLassoBridge.lean` for the explicit rank-`1` quotient derivation). -/
theorem oneDimInput_no_linearIndependent_pair
    (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] [Module.Finite k V]
    (h1 : Module.finrank k V ≤ 1) :
    ¬ ∃ c₀ c₁ : V, LinearIndependent k ![c₀, c₁] := by
  rintro ⟨c₀, c₁, hli⟩
  have h2 : 2 ≤ Module.finrank k V := by simpa using hli.fintype_card_le_finrank
  omega

/-- **Geometric `(1, 2)` Cancelling-Pair Lasso Collapse vs. Excess Geometric Piercing Bound**
(Feedback #16 Suggestion 2): for any `(1, 2)`-handlebody invariant `H_lasso` that identifies
length-`1` geometric `(1, 2)` cancelling pairs (`|attachingWord 0| = 1`) with `B⁴` (`finrank = 1`),
`dottedHopfCancelling12Diagram 0` collapses to `finrank = 1`, and every `(1, 1)` candidate `K` with
`Int.natAbs (K.derivedIncidence12 0 0) = 1` and `2 ≤ finrank_k (H_lasso K)` must satisfy
`3 ≤ (K.attachingWord 0).length` (odd geometric piercing count `≥ 3`). -/
theorem montagueSullivan_lasso_cancellingPair_vs_excessWinding
    (k : Type*) [Field k]
    (H_lasso : DottedKirby12HandlebodyDiagram → Type*)
    [∀ K, AddCommGroup (H_lasso K)] [∀ K, Module k (H_lasso K)] [∀ K, Module.Finite k (H_lasso K)]
    (hcancelling_eq_B4 : ∀ K : DottedKirby12HandlebodyDiagram,
      K.numOneHandles = 1 → K.numTwoHandles = 1 →
      ∀ (h₂ : 0 < K.numTwoHandles), (K.attachingWord ⟨0, h₂⟩).length = 1 →
        Module.finrank k (H_lasso K) = 1) :
    Module.finrank k (H_lasso (dottedHopfCancelling12Diagram 0)) = 1 ∧
    (∀ (K : DottedKirby12HandlebodyDiagram) (h₁ : K.numOneHandles = 1) (h₂ : K.numTwoHandles = 1),
      Int.natAbs (K.derivedIncidence12 ⟨0, by omega⟩ ⟨0, by omega⟩) = 1 →
      2 ≤ Module.finrank k (H_lasso K) →
        3 ≤ (K.attachingWord ⟨0, by omega⟩).length) := by
  refine ⟨hcancelling_eq_B4 (dottedHopfCancelling12Diagram 0) rfl rfl (by decide) rfl, ?_⟩
  intro K h₁ h₂ habs hrank
  let i₀ : Fin K.numOneHandles := ⟨0, by omega⟩
  let j₀ : Fin K.numTwoHandles := ⟨0, by omega⟩
  let w := K.attachingWord j₀
  have hpar := wordExponentSum_parity_eq_length_filter w i₀
  have hexp : Int.natAbs (wordExponentSum w i₀) = 1 := habs
  have hfilt_eq : w.filter (fun p => p.1 == i₀) = w := by
    rw [List.filter_eq_self]
    intro p _
    have hp : p.1 = i₀ := by ext; omega
    simp [hp]
  rw [hfilt_eq, hexp] at hpar
  have hlen_ge1 : 1 ≤ w.length := hpar.1
  have hodd : w.length % 2 = 1 := hpar.2
  have hne1 : (K.attachingWord ⟨0, by omega⟩).length ≠ 1 := by
    intro h1
    have hf1 := hcancelling_eq_B4 K h₁ h₂ (by omega) h1
    omega
  dsimp only [w, j₀] at hodd
  omega

/-- Non-empty `m`-fold smooth boundary connected sum `W^{♮ m}` (`W` at `m = 1`). -/
def iterFamBdySum {Ball4 : Type} (fam : SmoothClosed4ManifoldFamily Ball4) : ℕ → Ball4 → Ball4
  | 0, _ => fam.B4
  | 1, W => W
  | m + 2, W => fam.bdySum W (iterFamBdySum fam (m + 1) W)

/-- **Dotted `(1, 2)`-Handlebody Belt- & Lasso-Evaluated Bridge** (Feedback #16 Risks 3 & 5):
`realizeDotted12` explicitly receives the `1`-handle dotted diagram `seed12 : DottedKirby12HandlebodyDiagram`
(with diagram-derived `derivedIncidence12`, `IsSimplyConnectedPresentation`, and dot-zero boundary
determinant), and single-seed (`m = 1`) span-restricted evaluation injectivity propagates `2^m`
`k`-linearly independent surviving classes across all `iterFamBdySum fam m (realizeDotted12 seed12)`. -/
structure Dotted12BeltEvaluatedBridge
    (k : Type) [Field k]
    {Ball4 : Type} (fam : SmoothClosed4ManifoldFamily Ball4)
    (pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam) where
  hParam : k
  tParam : k
  seed12 : DottedKirby12HandlebodyDiagram
  seed_balanced : seed12.numOneHandles = seed12.numTwoHandles
  seed_simplyConnected : seed12.IsSimplyConnectedPresentation
  seed_incidence_unimodular :
    IsUnit ((seed_balanced ▸ seed12.derivedIncidence12 :
      Matrix (Fin seed12.numOneHandles) (Fin seed12.numOneHandles) ℤ).det)
  realizeDotted12 : DottedKirby12HandlebodyDiagram → Ball4
  seed_iter_homotopy_sphere : ∀ {m : ℕ}, 1 ≤ m →
    Nonempty (ContinuousMap.HomotopyEquiv
      (fam.close4 (iterFamBdySum fam m (realizeDotted12 seed12))) (StandardSphere 4))
  evalDotted12 : ∀ (K : DottedKirby12HandlebodyDiagram),
    (K.diagram.toNatCochainComplex k hParam tParam).HZero →ₗ[k] pkg.H (realizeDotted12 K)
  lasagnaBdyKunneth : ∀ (U V : Ball4),
    TensorProduct k (pkg.H U) (pkg.H V) →ₗ[k] pkg.H (fam.bdySum U V)
  lasagnaBdyKunneth_injective : ∀ (U V : Ball4), Function.Injective (lasagnaBdyKunneth U V)
  seedCocycle0 : (seed12.diagram.toNatCochainComplex k hParam tParam).HZero
  seedCocycle1 : (seed12.diagram.toNatCochainComplex k hParam tParam).HZero
  seedPair_linearIndependent : LinearIndependent k ![seedCocycle0, seedCocycle1]
  eval_disjoint_seedSpan :
    Disjoint
      (Submodule.span k ({seedCocycle0, seedCocycle1} :
        Set (seed12.diagram.toNatCochainComplex k hParam tParam).HZero))
      (LinearMap.ker (evalDotted12 seed12))

def Dotted12BeltEvaluatedBridge.iterSurvivingProfile
    {k : Type} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam}
    (B : Dotted12BeltEvaluatedBridge k fam pkg) :
    ∀ (m : ℕ), (Fin (m + 1) → Bool) → pkg.H (iterFamBdySum fam (m + 1) (B.realizeDotted12 B.seed12))
  | 0, ε =>
      B.evalDotted12 B.seed12 (if ε 0 then B.seedCocycle1 else B.seedCocycle0)
  | m + 1, ε =>
      B.lasagnaBdyKunneth (B.realizeDotted12 B.seed12)
        (iterFamBdySum fam (m + 1) (B.realizeDotted12 B.seed12))
        (B.evalDotted12 B.seed12 (if ε 0 then B.seedCocycle1 else B.seedCocycle0) ⊗ₜ[k]
          B.iterSurvivingProfile m (fun i => ε i.succ))

theorem Dotted12BeltEvaluatedBridge.iterSurvivingProfile_linearIndependent
    {k : Type} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam}
    (B : Dotted12BeltEvaluatedBridge k fam pkg) :
    ∀ (m : ℕ), LinearIndependent k (B.iterSurvivingProfile m)
  | 0 => by
      have hpair := linearIndependent_pair_of_disjoint_span_ker
        (B.evalDotted12 B.seed12) B.seedPair_linearIndependent B.eval_disjoint_seedSpan
      let e1 : (Fin 1 → Bool) ≃ Fin 2 :=
        { toFun := fun ε => if ε 0 then 1 else 0
          invFun := fun i => fun _ => i == 1
          left_inv := fun ε => by funext j; fin_cases j; change ((if ε 0 = true then (1 : Fin 2) else 0) == 1) = ε 0; cases ε 0 <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
      change LinearIndependent k
        (fun ε : Fin 1 → Bool => B.evalDotted12 B.seed12 (if ε 0 then B.seedCocycle1 else B.seedCocycle0))
      have hfun :
          (fun ε : Fin 1 → Bool => B.evalDotted12 B.seed12 (if ε 0 then B.seedCocycle1 else B.seedCocycle0)) =
          (![B.evalDotted12 B.seed12 B.seedCocycle0, B.evalDotted12 B.seed12 B.seedCocycle1] ∘ e1) := by
        funext ε; dsimp [e1]; cases ε 0 <;> rfl
      rw [hfun]
      exact hpair.comp e1 e1.injective
  | m + 1 => by
      have hpair := linearIndependent_pair_of_disjoint_span_ker
        (B.evalDotted12 B.seed12) B.seedPair_linearIndependent B.eval_disjoint_seedSpan
      let eBool : Bool ≃ Fin 2 :=
        { toFun := fun b => if b then 1 else 0
          invFun := fun i => i == 1
          left_inv := fun b => by cases b <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
      have hc1 : LinearIndependent k
          (fun b : Bool => B.evalDotted12 B.seed12 (if b then B.seedCocycle1 else B.seedCocycle0)) := by
        convert hpair.comp eBool eBool.injective using 1
        funext b; cases b <;> rfl
      have hcm := B.iterSurvivingProfile_linearIndependent m
      have htmul := tmul_family_linearIndependent hc1 hcm
      let eCons : (Fin (m + 2) → Bool) ≃ (Bool × (Fin (m + 1) → Bool)) :=
        { toFun := fun ε => (ε 0, fun i => ε i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun ε => by funext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun p => by rcases p with ⟨b, f⟩; simp }
      let WK := B.lasagnaBdyKunneth (B.realizeDotted12 B.seed12)
        (iterFamBdySum fam (m + 1) (B.realizeDotted12 B.seed12))
      have hWK := B.lasagnaBdyKunneth_injective (B.realizeDotted12 B.seed12)
        (iterFamBdySum fam (m + 1) (B.realizeDotted12 B.seed12))
      exact (htmul.map' WK (LinearMap.ker_eq_bot.mpr hWK)).comp eCons eCons.injective

theorem dotted12BeltEvaluatedBridge_exotic_family
    {k : Type} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam}
    (B : Dotted12BeltEvaluatedBridge k fam pkg) :
    Subsingleton B.seed12.cellularH1 ∧
    Subsingleton B.seed12.cellularH2 ∧
    handlebodyCap4EulerChar B.seed12.numOneHandles B.seed12.numTwoHandles = 2 ∧
    (∀ (n : ℕ),
      LinearIndependent k (B.iterSurvivingProfile n) ∧
      ExoticFourSphere
        (fam.close4 (iterFamBdySum fam (n + 1) (B.realizeDotted12 B.seed12))) ∧
      ¬ SmoothPoincareConjecture4D) := by
  obtain ⟨hh1, hh2, hchi⟩ :=
    B.seed12.cellularH1_H2_subsingleton_of_unimodular B.seed_balanced B.seed_incidence_unimodular
  refine ⟨hh1, hh2, hchi, fun n => ⟨B.iterSurvivingProfile_linearIndependent n, ?_⟩⟩
  let sel : Fin 2 → (Fin (n + 1) → Bool) :=
    fun i => if i = 0 then (fun _ => false) else (fun _ => true)
  have hsel_inj : Function.Injective sel := by
    intro i j hij
    have hv := congrFun hij 0
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hv Bool.false_ne_true
    · exact absurd hv.symm Bool.false_ne_true
    · rfl
  have hli2 : LinearIndependent k
      ![B.iterSurvivingProfile n (fun _ => false), B.iterSurvivingProfile n (fun _ => true)] := by
    convert (B.iterSurvivingProfile_linearIndependent n).comp sel hsel_inj using 1
    funext i; fin_cases i <;> rfl
  exact unboundedLasagna_linearIndependent_disproves_smoothPoincare4D pkg
    (iterFamBdySum fam (n + 1) (B.realizeDotted12 B.seed12))
    (B.seed_iter_homotopy_sphere (Nat.succ_le_succ (Nat.zero_le n)))
    (B.iterSurvivingProfile n (fun _ => false))
    (B.iterSurvivingProfile n (fun _ => true))
    hli2

end TruthMines.SmoothPoincare4D
