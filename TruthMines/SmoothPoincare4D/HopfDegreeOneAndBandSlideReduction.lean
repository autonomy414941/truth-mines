/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.DisjointUnionKunnethCohomology

/-!
# Pillar XXII-B1 — Diagram-Level Hopf-to-2-Unlink Band-Sum + Reidemeister II Reduction & Hopf `H¹ = 0`

1. **`hopfSwap23Diagram` & `hopfSwap23_HZeroEquiv`**: relabels darts `2 ↔ 3` on circle `(2 3)` of
   `hopfLinkDiagram` and constructs `H⁰(hopfLinkDiagram) ≃ₗ[R] H⁰(hopfSwap23Diagram)`.
2. **`hopfSwap23_saddleSwap_eq_twoUnlink_r2BigonPoke`**: proves attaching the inter-component Kirby
   2-handle band saddle `saddleSwap 1 2` to `hopfSwap23Diagram` yields *identically*
   `twoUnlinkDiagram.r2BigonPoke 0 1`, giving explicit `ℕ`-graded and writhe-normalized `ℤ`-graded
   chain-homotopy equivalences to `twoUnlinkDiagram` (Feedback #14 Risk 1 / Suggestion 1).
3. **`hopfHOne_subsingleton` & `hopfHSucc_ge_two_subsingleton`**: proves `H¹(hopfLinkDiagram) = 0`
   and `H^{k+3}(hopfLinkDiagram) = 0` unconditionally over every `CommRing R` and all `h, t : R`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u

section HopfBandSlideAndHigherCohomology

/-- Planar dart-relabeled Hopf link diagram (`2 ↔ 3` on circle `(2 3)` of `hopfLinkDiagram`). -/
def hopfSwap23Diagram : CheckerboardLinkDiagram 2 4 where
  basePerm := hopfLinkDiagram.basePerm
  dartA := ![0, 1]
  dartB := ![3, 2]
  dart_ne i := by fin_cases i <;> decide
  disjoint_crossings {i j} hij := by fin_cases i <;> fin_cases j <;> simp_all

theorem twoUnlink_ne_01 : (0 : Fin 2) ≠ 1 := by decide
theorem twoUnlink_cf_0 : IsCrossingFreeDart twoUnlinkDiagram 0 := fun i => Fin.elim0 i
theorem twoUnlink_cf_1 : IsCrossingFreeDart twoUnlinkDiagram 1 := fun i => Fin.elim0 i

private theorem checkerDiagram_eq_of_fields {n m : ℕ} {D₁ D₂ : CheckerboardLinkDiagram n m}
    (hb : D₁.basePerm = D₂.basePerm) (hA : D₁.dartA = D₂.dartA) (hB : D₁.dartB = D₂.dartB) :
    D₁ = D₂ := by
  cases D₁; cases D₂; simp only [CheckerboardLinkDiagram.mk.injEq]; exact ⟨hb, hA, hB⟩

/-- **Exact Diagram-Level 4D Kirby Band-Sum Identity**:
`hopfSwap23Diagram.saddleSwap 1 2 = twoUnlinkDiagram.r2BigonPoke 0 1`. -/
theorem hopfSwap23_saddleSwap_eq_twoUnlink_r2BigonPoke :
    hopfSwap23Diagram.saddleSwap 1 2 =
      twoUnlinkDiagram.r2BigonPoke 0 1 twoUnlink_ne_01 twoUnlink_cf_0 twoUnlink_cf_1 :=
  checkerDiagram_eq_of_fields (by ext x; fin_cases x <;> decide)
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)

/-- Explicit `ℕ`-graded chain-homotopy equivalence from `hopfSwap23Diagram.saddleSwap 1 2`
to `shiftSuccNatComplex (twoUnlinkDiagram)`. -/
noncomputable def hopfBandSlide_shifted_natChainHomotopyEquiv (R : Type u) [CommRing R] (h t : R) :
    NatChainHomotopyEquiv
      ((hopfSwap23Diagram.saddleSwap 1 2).toNatCochainComplex R h t)
      (shiftSuccNatComplex (twoUnlinkDiagram.toNatCochainComplex R h t)) :=
  (diagramCongrIso R h t hopfSwap23_saddleSwap_eq_twoUnlink_r2BigonPoke).toNatChainHomotopyEquiv.trans
    (diagram_reidemeister2_bigon_shifted_natChainHomotopyEquiv R h t
      twoUnlinkDiagram 0 1 twoUnlink_ne_01 twoUnlink_cf_0 twoUnlink_cf_1)

/-- Oriented `2`-unlink diagram (`0` crossings, `writhe = 0`). -/
def orientedTwoUnlinkDiagram : OrientedCheckerboardLinkDiagram 0 2 := ⟨twoUnlinkDiagram, Fin.elim0⟩

/-- Oriented band-slid Hopf diagram (`![true, false]`, `n₊ = 1, n₋ = 1, writhe = 0`). -/
def orientedHopfBandSlideDiagram : OrientedCheckerboardLinkDiagram 2 4 :=
  ⟨hopfSwap23Diagram.saddleSwap 1 2, ![true, false]⟩

theorem orientedHopfBandSlide_eq_orientedR2Bigon :
    orientedHopfBandSlideDiagram =
      orientedTwoUnlinkDiagram.orientedR2Bigon 0 1 twoUnlink_ne_01 twoUnlink_cf_0 twoUnlink_cf_1 := by
  cases h : orientedTwoUnlinkDiagram.orientedR2Bigon 0 1 twoUnlink_ne_01 twoUnlink_cf_0 twoUnlink_cf_1 with
  | mk diag pos =>
      have hd := hopfSwap23_saddleSwap_eq_twoUnlink_r2BigonPoke.trans
        (congrArg OrientedCheckerboardLinkDiagram.diagram h)
      have hp : (![true, false] : Fin 2 → Bool) = pos :=
        (by funext i; fin_cases i <;> rfl :
          (![true, false] : Fin 2 → Bool) =
            (orientedTwoUnlinkDiagram.orientedR2Bigon 0 1
              twoUnlink_ne_01 twoUnlink_cf_0 twoUnlink_cf_1).isPositive).trans
          (congrArg OrientedCheckerboardLinkDiagram.isPositive h)
      dsimp [orientedHopfBandSlideDiagram]; rw [hd, hp]

/-- Unshifted writhe-normalized `ℤ`-graded cohomology equivalence in every integer degree `i ∈ ℤ`
between `orientedHopfBandSlideDiagram` and `orientedTwoUnlinkDiagram`. -/
theorem orientedHopfBandSlide_zGraded_equiv_twoUnlink
    (R : Type u) [CommRing R] (h t : R) (i : ℤ) :
    Nonempty (((orientedHopfBandSlideDiagram).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
      ((orientedTwoUnlinkDiagram).toZKhovanovComplex R h t).ZH i) := by
  rw [orientedHopfBandSlide_eq_orientedR2Bigon]
  exact (orientedDiagram_reidemeister123_zGraded_invariance R h t).2.2.1
    orientedTwoUnlinkDiagram 0 1 twoUnlink_ne_01 twoUnlink_cf_0 twoUnlink_cf_1 i

private def hopfBaseState (b₀ b₂ : Bool) : CycleRep hopfLinkDiagram.basePerm → Bool :=
  fun c => if c.1 = 0 then b₀ else b₂

private theorem hopfBase_rep_cases (c : CycleRep hopfLinkDiagram.basePerm) :
    c = hopfBaseCircle0 ∨ c = hopfBaseCircle2 := by
  rcases c with ⟨x, hx⟩; fin_cases x
  · exact Or.inl rfl
  · exact absurd ((by decide : cycleMin hopfLinkDiagram.basePerm 1 = 0).symm.trans hx) (by decide)
  · exact Or.inr rfl
  · exact absurd ((by decide : cycleMin hopfLinkDiagram.basePerm 3 = 2).symm.trans hx) (by decide)

private theorem hopfWeight1_cases (w : { v : CubeVertex 2 // cubeWeight v = 1 }) :
    w.1 = ![true, false] ∨ w.1 = ![false, true] := by
  have hw := w.2
  have h01 : w.1 = ![w.1 0, w.1 1] := by funext i; fin_cases i <;> rfl
  cases hb0 : w.1 0 <;> cases hb1 : w.1 1 <;> rw [h01, hb0, hb1] at hw ⊢
  · exact absurd hw (by decide)
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact absurd hw (by decide)

private theorem eval_permSwap_cast_symm {R : Type u} [CommRing R] (h t : R) {m : ℕ}
    {P₀ P₁ P' : Equiv.Perm (Fin m)} (e : P₁ = P₀) (da db : Fin m) (hdab : da ≠ db)
    (hs₁ : P' = P₁ * Equiv.swap da db) (hs₀ : P' = P₀ * Equiv.swap da db)
    (g : MultiCircleState R (CycleRep P₀)) :
    (permSwapValidSaddle P₁ P' da db hdab hs₁).toPlanarSaddleEdge.eval h t (castPermState e.symm g) =
    (permSwapValidSaddle P₀ P' da db hdab hs₀).toPlanarSaddleEdge.eval h t g := by
  subst e; rfl

private theorem twoCircleMerge2_edge_eval {R : Type u} [CommRing R] (h t : R)
    (D' : CheckerboardLinkDiagram 2 4)
    (c₀ c₂ : CycleRep D'.basePerm) (hc0 : c₀.1 = 0) (hc2 : c₂.1 = 2)
    (hrep : ∀ c : CycleRep D'.basePerm, c = c₀ ∨ c = c₂)
    (i₀ : Fin 2) (w : { v : CubeVertex 2 // cubeWeight v = 1 })
    (hwi : w.1 i₀ = true) (hother : ∀ i : Fin 2, i ≠ i₀ → w.1 i = false)
    (hupd : Function.update w.1 i₀ false = (fun _ => false))
    (hrA : cycleRepOf D'.basePerm (D'.dartA i₀) = c₀)
    (hrB : cycleRepOf D'.basePerm (D'.dartB i₀) = c₂)
    (hout : cycleMin (smoothedPerm D' w.1) 0 = 0)
    (hOutA : cycleRepOf (smoothedPerm D' w.1) (D'.dartA i₀) = ⟨0, hout⟩)
    (z : (D'.toNatCochainComplex R h t).obj 0) (σ : CycleRep (smoothedPerm D' w.1) → Bool) :
    let f := diagramObjZeroEquiv R h t D' z
    let st : Bool → Bool → (CycleRep D'.basePerm → Bool) := fun b₀ b₂ c => if c.1 = 0 then b₀ else b₂
    (((D'.toNatCochainComplex R h t).d 0 z : DiagramDegObj R D' 1) w) σ =
      if σ ⟨0, hout⟩ = false then f (st false false) + t * f (st true true)
      else f (st false true) + f (st true false) + h * f (st true true) := by
  intro f st; let z' : DiagramDegObj R D' 0 := z
  have hc20 : c₂ ≠ c₀ := fun h20 =>
    absurd (hc2.symm.trans ((congrArg Subtype.val h20).trans hc0)) (by decide)
  rw [diagramToNatComplex_d_apply D' h t 0 z' w,
      Finset.sum_eq_single i₀ (fun j _ hji => by simp [hother j hji])
        (fun hmem => absurd (Finset.mem_univ i₀) hmem)]
  have hw0 : cubeWeight (Function.update w.1 i₀ false) = 0 := by rw [hupd]; rfl
  have hks0 : koszulEdgeSign R (Function.update w.1 i₀ false) i₀ = 1 := by
    rw [hupd]; unfold koszulEdgeSign
    have : koszulPrefixSet (fun _ : Fin 2 => false) i₀ = ∅ := by ext j; simp [koszulPrefixSet]
    rw [this, Finset.card_empty, pow_zero]
  have hz0 : z' ⟨Function.update w.1 i₀ false, hw0⟩ =
      castPermState
        ((congrArg (smoothedPerm D') hupd).trans (smoothedPerm_zeroCubeVertex D')).symm f := by
    funext τ; dsimp only [f, diagramObjZeroEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, castPermState_apply]
    exact diagramDegObj_congr_eval D' z' hupd _ _ (fun _ _ _ => rfl)
  simp only [hwi, ↓reduceDIte, hw0, hks0, one_smul]
  rw [hz0, eval_permSwap_cast_symm h t
    ((congrArg (smoothedPerm D') hupd).trans (smoothedPerm_zeroCubeVertex D'))
    (D'.dartA i₀) (D'.dartB i₀) (D'.dart_ne i₀) _
    (by have hs := smoothedPerm_step D' w.1 i₀ hwi; rwa [hupd, smoothedPerm_zeroCubeVertex] at hs)]
  rw [(permSwapEdge_sameSaddle_merge D'.basePerm (smoothedPerm D' w.1)
    (D'.dartA i₀) (D'.dartB i₀) (D'.dart_ne i₀) _
    (by rw [hrA, hrB]; exact hc20.symm) c₀ c₂ ⟨0, hout⟩
    (Or.inl ⟨hrA.symm, hrB.symm⟩) hOutA.symm).eval_eq h t]
  dsimp only [PlanarSaddleEdge.eval, multiCircleMerge_apply, boolSum]
  have hlift : ∀ b₁ b₂ : Bool,
      liftMergeState (cycleFwd D'.basePerm (smoothedPerm D' w.1)) c₀ c₂ σ b₁ b₂ = st b₁ b₂ := by
    intro b₁ b₂; funext c; rcases hrep c with rfl | rfl
    · unfold liftMergeState; simp [st, hc0]
    · unfold liftMergeState; simp [st, hc2, hc20]
  simp_rw [hlift]
  cases hσ : σ ⟨0, hout⟩ <;>
    (dsimp only [frobeniusMulCoeff]; simp only [↓reduceIte, Bool.true_eq_false]; ring)

private theorem hopf_cmin_10 : cycleMin (smoothedPerm hopfLinkDiagram ![true, false]) 0 = 0 := by decide
private theorem hopf_cmin_01 : cycleMin (smoothedPerm hopfLinkDiagram ![false, true]) 0 = 0 := by decide
private theorem swap23_cmin_10 : cycleMin (smoothedPerm hopfSwap23Diagram ![true, false]) 0 = 0 := by decide
private theorem swap23_cmin_01 : cycleMin (smoothedPerm hopfSwap23Diagram ![false, true]) 0 = 0 := by decide

private theorem hopf_edge0_eval {R : Type u} [CommRing R] (h t : R) (z : (hopfLinkDiagram.toNatCochainComplex R h t).obj 0) (σ : CycleRep (smoothedPerm hopfLinkDiagram ![true, false]) → Bool) :
    let f := diagramObjZeroEquiv R h t hopfLinkDiagram z
    (((hopfLinkDiagram.toNatCochainComplex R h t).d 0 z : DiagramDegObj R hopfLinkDiagram 1) ⟨![true, false], by decide⟩) σ =
      if σ ⟨0, hopf_cmin_10⟩ = false then f (hopfBaseState false false) + t * f (hopfBaseState true true)
      else f (hopfBaseState false true) + f (hopfBaseState true false) + h * f (hopfBaseState true true) :=
  twoCircleMerge2_edge_eval h t hopfLinkDiagram hopfBaseCircle0 hopfBaseCircle2 rfl rfl hopfBase_rep_cases 0 ⟨![true, false], by decide⟩ rfl (fun i hi => by fin_cases i; exact absurd rfl hi; rfl) (by funext k; fin_cases k <;> rfl) (by decide) (by decide) hopf_cmin_10 (by decide) z σ

private theorem hopf_edge1_eval {R : Type u} [CommRing R] (h t : R) (z : (hopfLinkDiagram.toNatCochainComplex R h t).obj 0) (σ : CycleRep (smoothedPerm hopfLinkDiagram ![false, true]) → Bool) :
    let f := diagramObjZeroEquiv R h t hopfLinkDiagram z
    (((hopfLinkDiagram.toNatCochainComplex R h t).d 0 z : DiagramDegObj R hopfLinkDiagram 1) ⟨![false, true], by decide⟩) σ =
      if σ ⟨0, hopf_cmin_01⟩ = false then f (hopfBaseState false false) + t * f (hopfBaseState true true)
      else f (hopfBaseState false true) + f (hopfBaseState true false) + h * f (hopfBaseState true true) :=
  twoCircleMerge2_edge_eval h t hopfLinkDiagram hopfBaseCircle0 hopfBaseCircle2 rfl rfl hopfBase_rep_cases 1 ⟨![false, true], by decide⟩ rfl (fun i hi => by fin_cases i; rfl; exact absurd rfl hi) (by funext k; fin_cases k <;> rfl) (by decide) (by decide) hopf_cmin_01 (by decide) z σ

private theorem swap23_edge0_eval {R : Type u} [CommRing R] (h t : R) (z : (hopfSwap23Diagram.toNatCochainComplex R h t).obj 0) (σ : CycleRep (smoothedPerm hopfSwap23Diagram ![true, false]) → Bool) :
    let f := diagramObjZeroEquiv R h t hopfSwap23Diagram z
    (((hopfSwap23Diagram.toNatCochainComplex R h t).d 0 z : DiagramDegObj R hopfSwap23Diagram 1) ⟨![true, false], by decide⟩) σ =
      if σ ⟨0, swap23_cmin_10⟩ = false then f (hopfBaseState false false) + t * f (hopfBaseState true true)
      else f (hopfBaseState false true) + f (hopfBaseState true false) + h * f (hopfBaseState true true) :=
  twoCircleMerge2_edge_eval h t hopfSwap23Diagram hopfBaseCircle0 hopfBaseCircle2 rfl rfl hopfBase_rep_cases 0 ⟨![true, false], by decide⟩ rfl (fun i hi => by fin_cases i; exact absurd rfl hi; rfl) (by funext k; fin_cases k <;> rfl) (by change cycleRepOf hopfLinkDiagram.basePerm (0 : Fin 4) = hopfBaseCircle0; decide) (by change cycleRepOf hopfLinkDiagram.basePerm (3 : Fin 4) = hopfBaseCircle2; decide) swap23_cmin_10 (by decide) z σ

private theorem swap23_edge1_eval {R : Type u} [CommRing R] (h t : R) (z : (hopfSwap23Diagram.toNatCochainComplex R h t).obj 0) (σ : CycleRep (smoothedPerm hopfSwap23Diagram ![false, true]) → Bool) :
    let f := diagramObjZeroEquiv R h t hopfSwap23Diagram z
    (((hopfSwap23Diagram.toNatCochainComplex R h t).d 0 z : DiagramDegObj R hopfSwap23Diagram 1) ⟨![false, true], by decide⟩) σ =
      if σ ⟨0, swap23_cmin_01⟩ = false then f (hopfBaseState false false) + t * f (hopfBaseState true true)
      else f (hopfBaseState false true) + f (hopfBaseState true false) + h * f (hopfBaseState true true) :=
  twoCircleMerge2_edge_eval h t hopfSwap23Diagram hopfBaseCircle0 hopfBaseCircle2 rfl rfl hopfBase_rep_cases 1 ⟨![false, true], by decide⟩ rfl (fun i hi => by fin_cases i; rfl; exact absurd rfl hi) (by funext k; fin_cases k <;> rfl) (by change cycleRepOf hopfLinkDiagram.basePerm (1 : Fin 4) = hopfBaseCircle0; decide) (by change cycleRepOf hopfLinkDiagram.basePerm (2 : Fin 4) = hopfBaseCircle2; decide) swap23_cmin_01 (by decide) z σ

private def eSwapZero (R : Type u) [CommRing R] (h t : R) :
    (hopfSwap23Diagram.toNatCochainComplex R h t).obj 0 ≃ₗ[R]
      MultiCircleState R (CycleRep hopfLinkDiagram.basePerm) :=
  diagramObjZeroEquiv R h t hopfSwap23Diagram

private def hopfToSwapZeroEquiv (R : Type u) [CommRing R] (h t : R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).obj 0 ≃ₗ[R] (hopfSwap23Diagram.toNatCochainComplex R h t).obj 0 :=
  (diagramObjZeroEquiv R h t hopfLinkDiagram).trans (eSwapZero R h t).symm

private theorem hopfToSwap_mem_HZero {R : Type u} [CommRing R] (h t : R)
    (z : (hopfLinkDiagram.toNatCochainComplex R h t).HZero) :
    hopfToSwapZeroEquiv R h t z.1 ∈ (hopfSwap23Diagram.toNatCochainComplex R h t).HZero := by
  rw [LinearMap.mem_ker]
  have hz : ((hopfLinkDiagram.toNatCochainComplex R h t).d 0 z.1 : DiagramDegObj R hopfLinkDiagram 1) = 0 := LinearMap.mem_ker.mp z.2
  have hF : diagramObjZeroEquiv R h t hopfLinkDiagram z.1 (hopfBaseState false false) + t * diagramObjZeroEquiv R h t hopfLinkDiagram z.1 (hopfBaseState true true) = 0 := by simpa using (hopf_edge0_eval h t z.1 (fun _ => false)).symm.trans (by rw [hz]; rfl)
  have hT : diagramObjZeroEquiv R h t hopfLinkDiagram z.1 (hopfBaseState false true) + diagramObjZeroEquiv R h t hopfLinkDiagram z.1 (hopfBaseState true false) + h * diagramObjZeroEquiv R h t hopfLinkDiagram z.1 (hopfBaseState true true) = 0 := by simpa using (hopf_edge0_eval h t z.1 (fun _ => true)).symm.trans (by rw [hz]; rfl)
  have hzf : diagramObjZeroEquiv R h t hopfSwap23Diagram (hopfToSwapZeroEquiv R h t z.1) = diagramObjZeroEquiv R h t hopfLinkDiagram z.1 :=
    (eSwapZero R h t).apply_symm_apply (diagramObjZeroEquiv R h t hopfLinkDiagram z.1)
  change ((hopfSwap23Diagram.toNatCochainComplex R h t).d 0 (hopfToSwapZeroEquiv R h t z.1) : DiagramDegObj R hopfSwap23Diagram 1) = 0
  funext (w : { v : CubeVertex 2 // cubeWeight v = 1 }); rcases hopfWeight1_cases w with hw | hw
  · rcases (Subtype.ext hw : w = ⟨![true, false], by decide⟩) with rfl; funext σ; exact (swap23_edge0_eval h t _ σ).trans (by rw [hzf]; split_ifs <;> assumption)
  · rcases (Subtype.ext hw : w = ⟨![false, true], by decide⟩) with rfl; funext σ; exact (swap23_edge1_eval h t _ σ).trans (by rw [hzf]; split_ifs <;> assumption)

private theorem swapToHopf_mem_HZero {R : Type u} [CommRing R] (h t : R)
    (z : (hopfSwap23Diagram.toNatCochainComplex R h t).HZero) :
    (hopfToSwapZeroEquiv R h t).symm z.1 ∈ (hopfLinkDiagram.toNatCochainComplex R h t).HZero := by
  rw [LinearMap.mem_ker]
  have hz : ((hopfSwap23Diagram.toNatCochainComplex R h t).d 0 z.1 : DiagramDegObj R hopfSwap23Diagram 1) = 0 := LinearMap.mem_ker.mp z.2
  have hF : diagramObjZeroEquiv R h t hopfSwap23Diagram z.1 (hopfBaseState false false) + t * diagramObjZeroEquiv R h t hopfSwap23Diagram z.1 (hopfBaseState true true) = 0 := by simpa using (swap23_edge0_eval h t z.1 (fun _ => false)).symm.trans (by rw [hz]; rfl)
  have hT : diagramObjZeroEquiv R h t hopfSwap23Diagram z.1 (hopfBaseState false true) + diagramObjZeroEquiv R h t hopfSwap23Diagram z.1 (hopfBaseState true false) + h * diagramObjZeroEquiv R h t hopfSwap23Diagram z.1 (hopfBaseState true true) = 0 := by simpa using (swap23_edge0_eval h t z.1 (fun _ => true)).symm.trans (by rw [hz]; rfl)
  have hzf : ∀ st, diagramObjZeroEquiv R h t hopfLinkDiagram ((hopfToSwapZeroEquiv R h t).symm z.1) st = diagramObjZeroEquiv R h t hopfSwap23Diagram z.1 st := fun st =>
    congrFun ((diagramObjZeroEquiv R h t hopfLinkDiagram).apply_symm_apply (eSwapZero R h t z.1)) st
  change ((hopfLinkDiagram.toNatCochainComplex R h t).d 0 ((hopfToSwapZeroEquiv R h t).symm z.1) : DiagramDegObj R hopfLinkDiagram 1) = 0
  funext (w : { v : CubeVertex 2 // cubeWeight v = 1 }); rcases hopfWeight1_cases w with hw | hw
  · rcases (Subtype.ext hw : w = ⟨![true, false], by decide⟩) with rfl; funext σ; exact (hopf_edge0_eval h t _ σ).trans (by simp only [hzf]; split_ifs <;> assumption)
  · rcases (Subtype.ext hw : w = ⟨![false, true], by decide⟩) with rfl; funext σ; exact (hopf_edge1_eval h t _ σ).trans (by simp only [hzf]; split_ifs <;> assumption)

/-- Exact `R`-linear identification `H⁰(hopfLinkDiagram) ≃ₗ[R] H⁰(hopfSwap23Diagram)`. -/
def hopfSwap23_HZeroEquiv (R : Type u) [CommRing R] (h t : R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).HZero ≃ₗ[R] (hopfSwap23Diagram.toNatCochainComplex R h t).HZero where
  toFun z := ⟨hopfToSwapZeroEquiv R h t z.1, hopfToSwap_mem_HZero h t z⟩
  map_add' x y := Subtype.ext (map_add (hopfToSwapZeroEquiv R h t) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (hopfToSwapZeroEquiv R h t) r x.1)
  invFun z := ⟨(hopfToSwapZeroEquiv R h t).symm z.1, swapToHopf_mem_HZero h t z⟩
  left_inv z := Subtype.ext ((hopfToSwapZeroEquiv R h t).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((hopfToSwapZeroEquiv R h t).apply_symm_apply z.1)

private theorem hopf_uniq_10 (c : CycleRep (smoothedPerm hopfLinkDiagram ![true, false])) :
    c = ⟨0, hopf_cmin_10⟩ := by
  rcases c with ⟨x, hx⟩; fin_cases x
  · rfl
  · exact absurd ((by decide : cycleMin (smoothedPerm hopfLinkDiagram ![true, false]) 1 = 0).symm.trans hx) (by decide)
  · exact absurd ((by decide : cycleMin (smoothedPerm hopfLinkDiagram ![true, false]) 2 = 0).symm.trans hx) (by decide)
  · exact absurd ((by decide : cycleMin (smoothedPerm hopfLinkDiagram ![true, false]) 3 = 0).symm.trans hx) (by decide)

private theorem hopf_uniq_01 (c : CycleRep (smoothedPerm hopfLinkDiagram ![false, true])) :
    c = ⟨0, hopf_cmin_01⟩ := by
  rcases c with ⟨x, hx⟩; fin_cases x
  · rfl
  · exact absurd ((by decide : cycleMin (smoothedPerm hopfLinkDiagram ![false, true]) 1 = 0).symm.trans hx) (by decide)
  · exact absurd ((by decide : cycleMin (smoothedPerm hopfLinkDiagram ![false, true]) 2 = 0).symm.trans hx) (by decide)
  · exact absurd ((by decide : cycleMin (smoothedPerm hopfLinkDiagram ![false, true]) 3 = 0).symm.trans hx) (by decide)

/-- **Unconditional Degree-`1` Cohomology Vanishing `H¹(hopfLinkDiagram; R, h, t) = 0`**
over *every* commutative ring `R` and arbitrary deformed Bar-Natan parameters `h, t : R`. -/
theorem hopfHOne_subsingleton (R : Type u) [CommRing R] (h t : R) :
    Subsingleton ((hopfLinkDiagram.toNatCochainComplex R h t).HSucc 0) := by
  refine ⟨fun q₁ q₂ => ?_⟩; rw [← sub_eq_zero]
  refine Submodule.Quotient.induction_on _ (q₁ - q₂) (fun y => ?_)
  rw [Submodule.Quotient.mk_eq_zero]
  let w₀ : { v : CubeVertex 2 // cubeWeight v = 1 } := ⟨![true, false], by decide⟩
  let w₁ : { v : CubeVertex 2 // cubeWeight v = 1 } := ⟨![false, true], by decide⟩
  let w₁₁ : { v : CubeVertex 2 // cubeWeight v = 2 } := ⟨![true, true], by decide⟩
  let y' : DiagramDegObj R hopfLinkDiagram 1 := y.1
  have hy : ((hopfLinkDiagram.toNatCochainComplex R h t).d 1 y' :
      DiagramDegObj R hopfLinkDiagram 2) = 0 := LinearMap.mem_ker.mp y.2
  have hd1 : ∀ σ : CycleRep (smoothedPerm hopfLinkDiagram ![true, true]) → Bool,
      (((hopfLinkDiagram.toNatCochainComplex R h t).d 1 y' :
        DiagramDegObj R hopfLinkDiagram 2) w₁₁) σ =
        ((y' w₁ (fun _ => false) * frobeniusComulCoeff h t false (σ ⟨0, by decide⟩) (σ ⟨1, by decide⟩) +
          y' w₁ (fun _ => true) * frobeniusComulCoeff h t true (σ ⟨0, by decide⟩) (σ ⟨1, by decide⟩)) -
         (y' w₀ (fun _ => false) * frobeniusComulCoeff h t false (σ ⟨1, by decide⟩) (σ ⟨0, by decide⟩) +
          y' w₀ (fun _ => true) * frobeniusComulCoeff h t true (σ ⟨1, by decide⟩) (σ ⟨0, by decide⟩))) := by
    intro σ
    have hd_app := congrFun (diagramToNatComplex_d_apply hopfLinkDiagram h t 1 y' w₁₁) σ
    rw [Fin.sum_univ_two, Pi.add_apply] at hd_app; rw [hd_app]
    have hu0 : Function.update (![true, true] : CubeVertex 2) 0 false = ![false, true] := by
      funext k; fin_cases k <;> rfl
    have hu1 : Function.update (![true, true] : CubeVertex 2) 1 false = ![true, false] := by
      funext k; fin_cases k <;> rfl
    have hw_u0 : cubeWeight (Function.update (![true, true] : CubeVertex 2) 0 false) = 1 := by
      rw [hu0]; decide
    have hw_u1 : cubeWeight (Function.update (![true, true] : CubeVertex 2) 1 false) = 1 := by
      rw [hu1]; decide
    have hks0 : koszulEdgeSign R (Function.update (![true, true] : CubeVertex 2) 0 false) 0 = 1 := by
      rw [hu0]; unfold koszulEdgeSign
      have : koszulPrefixSet (![false, true] : CubeVertex 2) 0 = ∅ := by ext j; simp [koszulPrefixSet]
      rw [this, Finset.card_empty, pow_zero]
    have hks1 : koszulEdgeSign R (Function.update (![true, true] : CubeVertex 2) 1 false) 1 = -1 := by
      rw [hu1]; unfold koszulEdgeSign
      have : koszulPrefixSet (![true, false] : CubeVertex 2) 1 = {0} := by ext j; fin_cases j <;> decide
      rw [this, Finset.card_singleton, pow_one]
    simp only [w₁₁, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceDIte, hw_u0, hw_u1,
      hks0, hks1, one_smul, neg_one_smul, Pi.neg_apply]
    have hsub0 : y' ⟨Function.update (![true, true] : CubeVertex 2) 0 false, hw_u0⟩ =
        castPermState (congrArg (smoothedPerm hopfLinkDiagram) hu0).symm (y' w₁) := by
      funext τ; exact diagramDegObj_congr_eval hopfLinkDiagram y' hu0 _ _ (fun _ _ _ => rfl)
    have hsub1 : y' ⟨Function.update (![true, true] : CubeVertex 2) 1 false, hw_u1⟩ =
        castPermState (congrArg (smoothedPerm hopfLinkDiagram) hu1).symm (y' w₀) := by
      funext τ; exact diagramDegObj_congr_eval hopfLinkDiagram y' hu1 _ _ (fun _ _ _ => rfl)
    rw [hsub0, hsub1,
        eval_permSwap_cast_symm h t (congrArg (smoothedPerm hopfLinkDiagram) hu0) _ _
          (hopfLinkDiagram.dart_ne 0) _
          (by have hs := smoothedPerm_step hopfLinkDiagram ![true, true] 0 rfl; rwa [hu0] at hs),
        eval_permSwap_cast_symm h t (congrArg (smoothedPerm hopfLinkDiagram) hu1) _ _
          (hopfLinkDiagram.dart_ne 1) _
          (by have hs := smoothedPerm_step hopfLinkDiagram ![true, true] 1 rfl; rwa [hu1] at hs)]
    rw [(permSwapEdge_sameSaddle_split (smoothedPerm hopfLinkDiagram ![false, true])
          (smoothedPerm hopfLinkDiagram ![true, true])
          (hopfLinkDiagram.dartA 0) (hopfLinkDiagram.dartB 0) (hopfLinkDiagram.dart_ne 0) _
          (by decide) ⟨0, hopf_cmin_01⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
          (by decide) (Or.inl ⟨by decide, by decide⟩)).eval_eq h t,
        (permSwapEdge_sameSaddle_split (smoothedPerm hopfLinkDiagram ![true, false])
          (smoothedPerm hopfLinkDiagram ![true, true])
          (hopfLinkDiagram.dartA 1) (hopfLinkDiagram.dartB 1) (hopfLinkDiagram.dart_ne 1) _
          (by decide) ⟨0, hopf_cmin_10⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
          (by decide) (Or.inl ⟨by decide, by decide⟩)).eval_eq h t]
    dsimp only [PlanarSaddleEdge.eval, multiCircleSplit_apply, boolSum]
    have hl1 : ∀ b : Bool, liftSplitState (cycleFwd (smoothedPerm hopfLinkDiagram ![false, true])
        (smoothedPerm hopfLinkDiagram ![true, true])) ⟨0, hopf_cmin_01⟩ σ b = (fun _ => b) := by
      intro b; funext c; rw [hopf_uniq_01 c]; unfold liftSplitState; simp
    have hl0 : ∀ b : Bool, liftSplitState (cycleFwd (smoothedPerm hopfLinkDiagram ![true, false])
        (smoothedPerm hopfLinkDiagram ![true, true])) ⟨0, hopf_cmin_10⟩ σ b = (fun _ => b) := by
      intro b; funext c; rw [hopf_uniq_10 c]; unfold liftSplitState; simp
    simp_rw [hl1, hl0]; ring
  have hTT := hd1 (fun _ => true); have hFT := hd1 (fun c => if c.1 = 1 then true else false)
  rw [hy] at hTT hFT; change (0 : R) = _ at hTT hFT
  dsimp only [frobeniusComulCoeff] at hTT hFT
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hTT hFT
  have hb_eq : y' w₁ (fun _ => true) = y' w₀ (fun _ => true) := by linear_combination -hTT
  have ha_eq : y' w₁ (fun _ => false) = y' w₀ (fun _ => false) := by linear_combination -hFT
  let x₀ : (hopfLinkDiagram.toNatCochainComplex R h t).obj 0 :=
    (diagramObjZeroEquiv R h t hopfLinkDiagram).symm (fun σ =>
      if σ hopfBaseCircle2 = false then
        if σ hopfBaseCircle0 = false then y' w₀ (fun _ => false) else y' w₀ (fun _ => true)
      else 0)
  refine ⟨x₀, ?_⟩
  change ((hopfLinkDiagram.toNatCochainComplex R h t).d 0 x₀ : DiagramDegObj R hopfLinkDiagram 1) = y'
  funext w; rcases hopfWeight1_cases w with hw | hw
  · rcases (Subtype.ext hw : w = w₀) with rfl; funext σ; rw [hopf_edge0_eval h t x₀ σ]
    have hσ_const : σ = (fun _ => σ ⟨0, hopf_cmin_10⟩) := by funext c; rw [hopf_uniq_10 c]
    conv_rhs => rw [hσ_const]
    dsimp only [x₀]; simp only [LinearEquiv.apply_symm_apply, hopfBaseState, hopfBaseCircle0,
      hopfBaseCircle2]
    cases hσ : σ ⟨0, hopf_cmin_10⟩ <;> simp [Fin.isValue, Fin.reduceEq] <;> rfl
  · rcases (Subtype.ext hw : w = w₁) with rfl; funext σ; rw [hopf_edge1_eval h t x₀ σ]
    have hσ_const : σ = (fun _ => σ ⟨0, hopf_cmin_01⟩) := by funext c; rw [hopf_uniq_01 c]
    conv_rhs => rw [hσ_const]
    dsimp only [x₀]; simp only [LinearEquiv.apply_symm_apply, hopfBaseState, hopfBaseCircle0,
      hopfBaseCircle2]
    cases hσ : σ ⟨0, hopf_cmin_01⟩
    · simp only [Bool.true_eq_false, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, add_zero]
      exact ha_eq.symm
    · simp only [Bool.true_eq_false, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_add,
        add_zero]; exact hb_eq.symm

/-- Higher-degree cohomology `H^{k+3}(hopfLinkDiagram; R, h, t) = 0` for all `k : ℕ`. -/
theorem hopfHSucc_ge_two_subsingleton (R : Type u) [CommRing R] (h t : R) (k : ℕ) :
    Subsingleton ((hopfLinkDiagram.toNatCochainComplex R h t).HSucc (k + 2)) := by
  refine ⟨fun q₁ q₂ => ?_⟩
  refine Submodule.Quotient.induction_on _ q₁ (fun y₁ => ?_)
  refine Submodule.Quotient.induction_on _ q₂ (fun y₂ => ?_)
  congr 1; apply Subtype.ext; funext (w : { v : CubeVertex 2 // cubeWeight v = k + 3 })
  have hle : cubeWeight w.1 ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have hw := w.2; omega

end HopfBandSlideAndHigherCohomology

end TruthMines.SmoothPoincare4D
