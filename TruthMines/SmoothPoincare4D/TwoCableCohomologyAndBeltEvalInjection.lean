/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.ParallelCopyCableAndThreeToTwoSlide
import TruthMines.SmoothPoincare4D.HopfDegreeTwoAndContractibleKirbyBridge
import TruthMines.SmoothPoincare4D.ZGradedDisjointUnionKunneth

/-!
# Pillar XXIV-D — Manolescu–Neithalath `(r = 1, α = 0)` `ZH²` Split-`R²` Survival & Belt-Evaluated Handlebody Injection

Addresses Early Draft Feedback #16 (`#issuecomment-7718903710`) Risks 2 & 5 and Suggestion 4:

1. **Manolescu–Neithalath `(r₁ = 1, α₁ = 0)` `ZH²` Split-`R²` Survival (Risk 2)**:
   - Under Manolescu–Neithalath's Definition 3.4 (`2 r_i + |α_i|` strands), `twoUnlinkBeltSaddleDiagram`
     is the `r = 0` (`α : 0 → 1`) single-strand transition where `H²(Cone) = 0` (`singleBeltCone_HTwo_zero_vs_hopfHTwo`).
   - At the first antiparallel-pair level `(r₁ = 1, α₁ = 0)` (`2(1) + 0 = 2` oppositely oriented strands
     cabling `K₁` in `hopfMN10AntiparallelDiagram`, `3` bijective strand components, `negCount = 2`),
     we construct a **division-free universal `R`-linear split surjection**
     `mn10ZH2SplitProj : ((hopfMN10CabledOrientation.toOrientedDiagram).toZKhovanovComplex R h t).ZH 2 →ₗ[R] (Fin 2 → R)`
     with right inverse `mn10ZH2SplitSec` (`mn10ZH2SplitProj ∘ₗ mn10ZH2SplitSec = LinearMap.id`) over
     **every** commutative ring `R` and arbitrary `(h, t) ∈ R × R`.
   - Consequently, `LinearIndependent R ![mn10ZH2Class0 R h t, mn10ZH2Class1 R h t]` and
     `¬ Subsingleton (...ZH 2)` hold over every nontrivial `CommRing R` (`2 ≤ finrank_k ZH²` over
     every field `k`), recovering the degree-`2` rank-`2` signal killed at `r = 0`.
2. **Explicit Belt-Quotient Evaluation Injection on `span {hopfOppositePairClass, hopfQuadraticPairClass}`
   & `2^m` Künneth Propagation (Risk 5 & Suggestion 4)**:
   - Identifies `(hopfHZeroEquiv R h t).symm ![1, 0]` and `(hopfHZeroEquiv R h t).symm ![0, 1]` with
     `hopfOppositePairClass` (`X ⊗ 1 - 1 ⊗ X`) and `hopfQuadraticPairClass` (`X ⊗ X - h(X ⊗ 1) - t(1 ⊗ 1)`),
     proves that the belt-quotient slide map `hopfToSlidUnlinkBeltConeHZeroEquiv` restricts injectively
     onto `Submodule.span k {beltSurvivingClass0, beltSurvivingClass1}`, and proves **all `2^m` Künneth
     profile classes** are `k`-linearly independent under single-seed (`m = 1`) span-restricted evaluation
     injectivity (`BeltEvaluatedContractibleKirbyBridge`, eliminating ad-hoc per-`m` `survivingClass` fields).
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

open scoped Manifold ContDiff BigOperators TensorProduct

universe u

/-! ## Section 1: Universal Split-`R²` Detection in `ZH²(hopfMN10AntiparallelDiagram)` -/

private theorem cycleMin_self_of_iter {m : ℕ} (π : Equiv.Perm (Fin m)) (c : Fin m)
    (hc : ∀ k ∈ List.range (m + 1), c ≤ iterApply π k c) : cycleMin π c = c :=
  (cycleMin_eq_self_iff_forall_range π c).mpr hc

private theorem cycleRepOf_eq_of_any_iter {m : ℕ} (π : Equiv.Perm (Fin m)) (a b : Fin m)
    (hany : (List.range m).any (fun k => iterApply π k a == b) = true) :
    cycleRepOf π a = cycleRepOf π b := by
  obtain ⟨k, hk, hkb⟩ := List.any_eq_true.mp hany
  have hkm : k < m := List.mem_range.mp hk
  have hab : iterApply π k a = b := eq_of_beq hkb
  have hmem : b ∈ permOrbit π a :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hkm), hab⟩
  exact (cycleRepOf_eq_iff π a b).mpr ((permOrbit_eq_iff_mem π b a).mpr hmem).symm

private theorem cycleRepOf_eq_rep_of_any_iter {m : ℕ} (π : Equiv.Perm (Fin m)) (a : Fin m)
    (r : CycleRep π)
    (hany : (List.range m).any (fun k => iterApply π k r.1 == a) = true) :
    cycleRepOf π a = r :=
  (cycleRepOf_eq_of_any_iter π r.1 a hany).symm.trans (Subtype.ext r.2)

private def mn10TopRep0 : CycleRep (smoothedPerm hopfMN10AntiparallelDiagram ![true, true, true, true]) :=
  ⟨0, cycleMin_self_of_iter _ 0 (by decide)⟩
private def mn10TopRep1 : CycleRep (smoothedPerm hopfMN10AntiparallelDiagram ![true, true, true, true]) :=
  ⟨1, cycleMin_self_of_iter _ 1 (by decide)⟩
private def mn10TopRep3 : CycleRep (smoothedPerm hopfMN10AntiparallelDiagram ![true, true, true, true]) :=
  ⟨3, cycleMin_self_of_iter _ 3 (by decide)⟩

private def mn10TopState (b₀ b₁ b₃ : Bool) :
    CycleRep (smoothedPerm hopfMN10AntiparallelDiagram ![true, true, true, true]) → Bool :=
  fun c => if c.1 = 0 then b₀ else if c.1 = 1 then b₁ else b₃

private theorem mn10TopState_eval (b₀ b₁ b₃ : Bool) :
    mn10TopState b₀ b₁ b₃ mn10TopRep0 = b₀ ∧
    mn10TopState b₀ b₁ b₃ mn10TopRep1 = b₁ ∧
    mn10TopState b₀ b₁ b₃ mn10TopRep3 = b₃ :=
  ⟨rfl, rfl, rfl⟩

private abbrev mn10W1111 : { v : CubeVertex 4 // cubeWeight v = 4 } :=
  ⟨![true, true, true, true], by decide⟩
private abbrev mn10W0111 : { v : CubeVertex 4 // cubeWeight v = 3 } :=
  ⟨![false, true, true, true], by decide⟩
private abbrev mn10W1011 : { v : CubeVertex 4 // cubeWeight v = 3 } :=
  ⟨![true, false, true, true], by decide⟩
private abbrev mn10W1101 : { v : CubeVertex 4 // cubeWeight v = 3 } :=
  ⟨![true, true, false, true], by decide⟩
private abbrev mn10W1110 : { v : CubeVertex 4 // cubeWeight v = 3 } :=
  ⟨![true, true, true, false], by decide⟩

private theorem mn10Weight4_eq_top (w : { v : CubeVertex 4 // cubeWeight v = 4 }) :
    w = mn10W1111 := by
  apply Subtype.ext
  have hw := w.2
  have h4 : w.1 = ![w.1 0, w.1 1, w.1 2, w.1 3] := by funext i; fin_cases i <;> rfl
  cases hb0 : w.1 0 <;> cases hb1 : w.1 1 <;> cases hb2 : w.1 2 <;> cases hb3 : w.1 3 <;>
    rw [h4, hb0, hb1, hb2, hb3] at hw ⊢
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)
  · exact absurd hw (by decide)

private theorem mn10_mem_ker_d4 {R : Type u} [CommRing R] (h t : R)
    (z : (hopfMN10AntiparallelDiagram.toNatCochainComplex R h t).obj 4) :
    z ∈ LinearMap.ker ((hopfMN10AntiparallelDiagram.toNatCochainComplex R h t).d 4) := by
  rw [LinearMap.mem_ker]
  change (_ : DiagramDegObj R hopfMN10AntiparallelDiagram 5) = 0
  funext (w : { v : CubeVertex 4 // cubeWeight v = 5 })
  have hle : cubeWeight w.1 ≤ 4 := (Finset.card_le_univ _).trans (by simp)
  have hw := w.2; omega

private theorem mn10_eval_permSwap_cast {R : Type u} [CommRing R] (h t : R) {m : ℕ}
    {P₀ P₁ P' : Equiv.Perm (Fin m)} (e : P₁ = P₀) (da db : Fin m) (hdab : da ≠ db)
    (hs₁ : P' = P₁ * Equiv.swap da db) (hs₀ : P' = P₀ * Equiv.swap da db)
    (g : MultiCircleState R (CycleRep P₀)) :
    (permSwapValidSaddle P₁ P' da db hdab hs₁).toPlanarSaddleEdge.eval h t (castPermState e.symm g) =
    (permSwapValidSaddle P₀ P' da db hdab hs₀).toPlanarSaddleEdge.eval h t g := by
  subst e; rfl

private theorem mn10_rep01_aux (v : CubeVertex 4)
    (hv : v = ![false, true, true, true] ∨ v = ![true, false, true, true] ∨
          v = ![true, true, false, true] ∨ v = ![true, true, true, false])
    (x : Fin 10)
    (hle : ∀ k ∈ List.range 11, x ≤ iterApply (smoothedPerm hopfMN10AntiparallelDiagram v) k x) :
    x = 0 ∨ x = 1 := by
  rcases hv with rfl | rfl | rfl | rfl <;> (revert hle; fin_cases x <;> decide)

private theorem mn10_rep01 {v : CubeVertex 4}
    (hv : v = ![false, true, true, true] ∨ v = ![true, false, true, true] ∨
          v = ![true, true, false, true] ∨ v = ![true, true, true, false])
    (c : CycleRep (smoothedPerm hopfMN10AntiparallelDiagram v)) :
    c.1 = 0 ∨ c.1 = 1 :=
  mn10_rep01_aux v hv c.1 ((cycleMin_eq_self_iff_forall_range _ c.1).mp c.2)

private def mn10W3State0 (v : CubeVertex 4) (b b₁ : Bool) :
    CycleRep (smoothedPerm hopfMN10AntiparallelDiagram v) → Bool :=
  fun c => if c.1 = 0 then b else b₁

private def mn10W3State1 (v : CubeVertex 4) (b b₀ : Bool) :
    CycleRep (smoothedPerm hopfMN10AntiparallelDiagram v) → Bool :=
  fun c => if c.1 = 1 then b else b₀

private theorem mn10_d3_eval {R : Type u} [CommRing R] (h t : R)
    (y : DiagramDegObj R hopfMN10AntiparallelDiagram 3) (b₀ b₁ b₃ : Bool) :
    (((hopfMN10AntiparallelDiagram.toNatCochainComplex R h t).d 3 y :
      DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111) (mn10TopState b₀ b₁ b₃) =
      ((y mn10W0111 (mn10W3State0 ![false, true, true, true] false b₁) +
        y mn10W1101 (mn10W3State0 ![true, true, false, true] false b₁)) *
          frobeniusComulCoeff h t false b₀ b₃ +
       (y mn10W0111 (mn10W3State0 ![false, true, true, true] true b₁) +
        y mn10W1101 (mn10W3State0 ![true, true, false, true] true b₁)) *
          frobeniusComulCoeff h t true b₀ b₃ -
       (y mn10W1011 (mn10W3State1 ![true, false, true, true] false b₀) +
        y mn10W1110 (mn10W3State1 ![true, true, true, false] false b₀)) *
          frobeniusComulCoeff h t false b₁ b₃ -
       (y mn10W1011 (mn10W3State1 ![true, false, true, true] true b₀) +
        y mn10W1110 (mn10W3State1 ![true, true, true, false] true b₀)) *
          frobeniusComulCoeff h t true b₁ b₃) := by
  let D := hopfMN10AntiparallelDiagram
  let σ := mn10TopState b₀ b₁ b₃
  have hd_app := congrFun (diagramToNatComplex_d_apply D h t 3 y mn10W1111) σ
  rw [Fin.sum_univ_four] at hd_app
  simp only [Pi.add_apply] at hd_app
  rw [hd_app]
  have hu0 : Function.update (![true, true, true, true] : CubeVertex 4) 0 false =
      ![false, true, true, true] := by funext k; fin_cases k <;> rfl
  have hu1 : Function.update (![true, true, true, true] : CubeVertex 4) 1 false =
      ![true, false, true, true] := by funext k; fin_cases k <;> rfl
  have hu2 : Function.update (![true, true, true, true] : CubeVertex 4) 2 false =
      ![true, true, false, true] := by funext k; fin_cases k <;> rfl
  have hu3 : Function.update (![true, true, true, true] : CubeVertex 4) 3 false =
      ![true, true, true, false] := by funext k; fin_cases k <;> rfl
  have hw0 : cubeWeight (Function.update (![true, true, true, true] : CubeVertex 4) 0 false) = 3 := by
    rw [hu0]; decide
  have hw1 : cubeWeight (Function.update (![true, true, true, true] : CubeVertex 4) 1 false) = 3 := by
    rw [hu1]; decide
  have hw2 : cubeWeight (Function.update (![true, true, true, true] : CubeVertex 4) 2 false) = 3 := by
    rw [hu2]; decide
  have hw3 : cubeWeight (Function.update (![true, true, true, true] : CubeVertex 4) 3 false) = 3 := by
    rw [hu3]; decide
  have hks0 : koszulEdgeSign R (Function.update (![true, true, true, true] : CubeVertex 4) 0 false) 0 = 1 := by
    rw [hu0]; unfold koszulEdgeSign
    have : koszulPrefixSet (![false, true, true, true] : CubeVertex 4) 0 = ∅ := by
      ext j; simp [koszulPrefixSet]
    rw [this, Finset.card_empty, pow_zero]
  have hks1 : koszulEdgeSign R (Function.update (![true, true, true, true] : CubeVertex 4) 1 false) 1 = -1 := by
    rw [hu1]; unfold koszulEdgeSign
    have : koszulPrefixSet (![true, false, true, true] : CubeVertex 4) 1 = {0} := by
      ext j; fin_cases j <;> decide
    rw [this, Finset.card_singleton, pow_one]
  have hks2 : koszulEdgeSign R (Function.update (![true, true, true, true] : CubeVertex 4) 2 false) 2 = 1 := by
    rw [hu2]; unfold koszulEdgeSign
    have : koszulPrefixSet (![true, true, false, true] : CubeVertex 4) 2 = {0, 1} := by
      ext j; fin_cases j <;> decide
    rw [this, Finset.card_pair (by decide)]; norm_num
  have hks3 : koszulEdgeSign R (Function.update (![true, true, true, true] : CubeVertex 4) 3 false) 3 = -1 := by
    rw [hu3]; unfold koszulEdgeSign
    have : koszulPrefixSet (![true, true, true, false] : CubeVertex 4) 3 = {0, 1, 2} := by
      ext j; fin_cases j <;> decide
    have hc : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    rw [this, hc]; ring
  have hb0_top : (![true, true, true, true] : CubeVertex 4) 0 = true := rfl
  have hb1_top : (![true, true, true, true] : CubeVertex 4) 1 = true := rfl
  have hb2_top : (![true, true, true, true] : CubeVertex 4) 2 = true := rfl
  have hb3_top : (![true, true, true, true] : CubeVertex 4) 3 = true := rfl
  simp only [hb0_top, hb1_top, hb2_top, hb3_top, ↓reduceDIte, hw0, hw1, hw2, hw3,
    hks0, hks1, hks2, hks3, one_smul, neg_one_smul, Pi.neg_apply]
  have hsub0 : y ⟨Function.update (![true, true, true, true] : CubeVertex 4) 0 false, hw0⟩ =
      castPermState (congrArg (smoothedPerm D) hu0).symm (y mn10W0111) := by
    funext τ; exact diagramDegObj_congr_eval D y hu0 _ _ (fun _ _ _ => rfl)
  have hsub1 : y ⟨Function.update (![true, true, true, true] : CubeVertex 4) 1 false, hw1⟩ =
      castPermState (congrArg (smoothedPerm D) hu1).symm (y mn10W1011) := by
    funext τ; exact diagramDegObj_congr_eval D y hu1 _ _ (fun _ _ _ => rfl)
  have hsub2 : y ⟨Function.update (![true, true, true, true] : CubeVertex 4) 2 false, hw2⟩ =
      castPermState (congrArg (smoothedPerm D) hu2).symm (y mn10W1101) := by
    funext τ; exact diagramDegObj_congr_eval D y hu2 _ _ (fun _ _ _ => rfl)
  have hsub3 : y ⟨Function.update (![true, true, true, true] : CubeVertex 4) 3 false, hw3⟩ =
      castPermState (congrArg (smoothedPerm D) hu3).symm (y mn10W1110) := by
    funext τ; exact diagramDegObj_congr_eval D y hu3 _ _ (fun _ _ _ => rfl)
  rw [hsub0, hsub1, hsub2, hsub3,
    mn10_eval_permSwap_cast h t (congrArg (smoothedPerm D) hu0) _ _ (D.dart_ne 0) _
      (by have hs := smoothedPerm_step D ![true, true, true, true] 0 rfl; rwa [hu0] at hs),
    mn10_eval_permSwap_cast h t (congrArg (smoothedPerm D) hu1) _ _ (D.dart_ne 1) _
      (by have hs := smoothedPerm_step D ![true, true, true, true] 1 rfl; rwa [hu1] at hs),
    mn10_eval_permSwap_cast h t (congrArg (smoothedPerm D) hu2) _ _ (D.dart_ne 2) _
      (by have hs := smoothedPerm_step D ![true, true, true, true] 2 rfl; rwa [hu2] at hs),
    mn10_eval_permSwap_cast h t (congrArg (smoothedPerm D) hu3) _ _ (D.dart_ne 3) _
      (by have hs := smoothedPerm_step D ![true, true, true, true] 3 rfl; rwa [hu3] at hs)]
  let r0_0111 : CycleRep (smoothedPerm D ![false, true, true, true]) :=
    ⟨0, cycleMin_self_of_iter _ 0 (by decide)⟩
  let r1_1011 : CycleRep (smoothedPerm D ![true, false, true, true]) :=
    ⟨1, cycleMin_self_of_iter _ 1 (by decide)⟩
  let r0_1101 : CycleRep (smoothedPerm D ![true, true, false, true]) :=
    ⟨0, cycleMin_self_of_iter _ 0 (by decide)⟩
  let r1_1110 : CycleRep (smoothedPerm D ![true, true, true, false]) :=
    ⟨1, cycleMin_self_of_iter _ 1 (by decide)⟩
  rw [(permSwapEdge_sameSaddle_split (smoothedPerm D ![false, true, true, true])
        (smoothedPerm D ![true, true, true, true]) (D.dartA 0) (D.dartB 0) (D.dart_ne 0) _
        (cycleRepOf_eq_of_any_iter _ _ _ (by decide)) r0_0111 mn10TopRep0 mn10TopRep3
        (cycleRepOf_eq_rep_of_any_iter _ _ r0_0111 (by decide)).symm
        (Or.inl ⟨(cycleRepOf_eq_rep_of_any_iter _ _ mn10TopRep0 (by decide)).symm,
                 (cycleRepOf_eq_rep_of_any_iter _ _ mn10TopRep3 (by decide)).symm⟩)).eval_eq h t,
      (permSwapEdge_sameSaddle_split (smoothedPerm D ![true, false, true, true])
        (smoothedPerm D ![true, true, true, true]) (D.dartA 1) (D.dartB 1) (D.dart_ne 1) _
        (cycleRepOf_eq_of_any_iter _ _ _ (by decide)) r1_1011 mn10TopRep1 mn10TopRep3
        (cycleRepOf_eq_rep_of_any_iter _ _ r1_1011 (by decide)).symm
        (Or.inl ⟨(cycleRepOf_eq_rep_of_any_iter _ _ mn10TopRep1 (by decide)).symm,
                 (cycleRepOf_eq_rep_of_any_iter _ _ mn10TopRep3 (by decide)).symm⟩)).eval_eq h t,
      (permSwapEdge_sameSaddle_split (smoothedPerm D ![true, true, false, true])
        (smoothedPerm D ![true, true, true, true]) (D.dartA 2) (D.dartB 2) (D.dart_ne 2) _
        (cycleRepOf_eq_of_any_iter _ _ _ (by decide)) r0_1101 mn10TopRep0 mn10TopRep3
        (cycleRepOf_eq_rep_of_any_iter _ _ r0_1101 (by decide)).symm
        (Or.inr ⟨(cycleRepOf_eq_rep_of_any_iter _ _ mn10TopRep0 (by decide)).symm,
                 (cycleRepOf_eq_rep_of_any_iter _ _ mn10TopRep3 (by decide)).symm⟩)).eval_eq h t,
      (permSwapEdge_sameSaddle_split (smoothedPerm D ![true, true, true, false])
        (smoothedPerm D ![true, true, true, true]) (D.dartA 3) (D.dartB 3) (D.dart_ne 3) _
        (cycleRepOf_eq_of_any_iter _ _ _ (by decide)) r1_1110 mn10TopRep1 mn10TopRep3
        (cycleRepOf_eq_rep_of_any_iter _ _ r1_1110 (by decide)).symm
        (Or.inl ⟨(cycleRepOf_eq_rep_of_any_iter _ _ mn10TopRep1 (by decide)).symm,
                 (cycleRepOf_eq_rep_of_any_iter _ _ mn10TopRep3 (by decide)).symm⟩)).eval_eq h t]
  dsimp only [PlanarSaddleEdge.eval, multiCircleSplit_apply, boolSum, σ]
  have hl0 : ∀ b : Bool,
      liftSplitState (cycleFwd (smoothedPerm D ![false, true, true, true])
        (smoothedPerm D ![true, true, true, true])) r0_0111
        (mn10TopState b₀ b₁ b₃) b = mn10W3State0 ![false, true, true, true] b b₁ := by
    intro b; funext c
    rcases mn10_rep01 (Or.inl rfl) c with h0 | h1
    · have hc : c = r0_0111 := Subtype.ext h0
      subst hc; rfl
    · have hne : c ≠ r0_0111 := fun he => by
        have := congrArg Subtype.val he; rw [h1] at this; exact absurd this (by decide)
      have hfwd : cycleFwd (smoothedPerm D ![false, true, true, true])
          (smoothedPerm D ![true, true, true, true]) c = mn10TopRep1 := by
        dsimp [cycleFwd]; rw [h1]; exact cycleRepOf_eq_rep_of_any_iter _ 1 mn10TopRep1 (by decide)
      simp [liftSplitState, mn10W3State0, hne, h1, hfwd, mn10TopState, mn10TopRep1]
  have hl2 : ∀ b : Bool,
      liftSplitState (cycleFwd (smoothedPerm D ![true, true, false, true])
        (smoothedPerm D ![true, true, true, true])) r0_1101
        (mn10TopState b₀ b₁ b₃) b = mn10W3State0 ![true, true, false, true] b b₁ := by
    intro b; funext c
    rcases mn10_rep01 (Or.inr (Or.inr (Or.inl rfl))) c with h0 | h1
    · have hc : c = r0_1101 := Subtype.ext h0
      subst hc; rfl
    · have hne : c ≠ r0_1101 := fun he => by
        have := congrArg Subtype.val he; rw [h1] at this; exact absurd this (by decide)
      have hfwd : cycleFwd (smoothedPerm D ![true, true, false, true])
          (smoothedPerm D ![true, true, true, true]) c = mn10TopRep1 := by
        dsimp [cycleFwd]; rw [h1]; exact cycleRepOf_eq_rep_of_any_iter _ 1 mn10TopRep1 (by decide)
      simp [liftSplitState, mn10W3State0, hne, h1, hfwd, mn10TopState, mn10TopRep1]
  have hl1 : ∀ b : Bool,
      liftSplitState (cycleFwd (smoothedPerm D ![true, false, true, true])
        (smoothedPerm D ![true, true, true, true])) r1_1011
        (mn10TopState b₀ b₁ b₃) b = mn10W3State1 ![true, false, true, true] b b₀ := by
    intro b; funext c
    rcases mn10_rep01 (Or.inr (Or.inl rfl)) c with h0 | h1
    · have hne : c ≠ r1_1011 := fun he => by
        have := congrArg Subtype.val he; rw [h0] at this; exact absurd this (by decide)
      have hfwd : cycleFwd (smoothedPerm D ![true, false, true, true])
          (smoothedPerm D ![true, true, true, true]) c = mn10TopRep0 := by
        dsimp [cycleFwd]; rw [h0]; exact cycleRepOf_eq_rep_of_any_iter _ 0 mn10TopRep0 (by decide)
      simp [liftSplitState, mn10W3State1, hne, h0, hfwd, mn10TopState, mn10TopRep0]
    · have hc : c = r1_1011 := Subtype.ext h1
      subst hc; rfl
  have hl3 : ∀ b : Bool,
      liftSplitState (cycleFwd (smoothedPerm D ![true, true, true, false])
        (smoothedPerm D ![true, true, true, true])) r1_1110
        (mn10TopState b₀ b₁ b₃) b = mn10W3State1 ![true, true, true, false] b b₀ := by
    intro b; funext c
    rcases mn10_rep01 (Or.inr (Or.inr (Or.inr rfl))) c with h0 | h1
    · have hne : c ≠ r1_1110 := fun he => by
        have := congrArg Subtype.val he; rw [h0] at this; exact absurd this (by decide)
      have hfwd : cycleFwd (smoothedPerm D ![true, true, true, false])
          (smoothedPerm D ![true, true, true, true]) c = mn10TopRep0 := by
        dsimp [cycleFwd]; rw [h0]; exact cycleRepOf_eq_rep_of_any_iter _ 0 mn10TopRep0 (by decide)
      simp [liftSplitState, mn10W3State1, hne, h0, hfwd, mn10TopState, mn10TopRep0]
    · have hc : c = r1_1110 := Subtype.ext h1
      subst hc; rfl
  simp_rw [hl0, hl1, hl2, hl3]
  simp only [mn10TopState_eval]; ring

private def mn10L0 {R : Type u} [CommRing R] (h t : R)
    (f : (CycleRep (smoothedPerm hopfMN10AntiparallelDiagram ![true, true, true, true]) → Bool) → R) : R :=
  f (mn10TopState false false true) - f (mn10TopState false true false) -
    f (mn10TopState true false false) - h * f (mn10TopState true true false) +
    t * f (mn10TopState true true true)

private def mn10L1 {R : Type u} [CommRing R] (h t : R)
    (f : (CycleRep (smoothedPerm hopfMN10AntiparallelDiagram ![true, true, true, true]) → Bool) → R) : R :=
  f (mn10TopState false false false) + h * f (mn10TopState false false true) +
    t * (f (mn10TopState true true false) - f (mn10TopState false true true) -
      f (mn10TopState true false true))

private def mn10HFourKerProj (R : Type u) [CommRing R] (h t : R) :
    ↥(LinearMap.ker ((hopfMN10AntiparallelDiagram.toNatCochainComplex R h t).d 4)) →ₗ[R]
      (Fin 2 → R) where
  toFun z :=
    let f := (z.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111
    ![mn10L0 h t f, mn10L1 h t f]
  map_add' x y := by
    funext i; fin_cases i
    · change (((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false false true) +
          (y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false false true)) -
        ((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false true false) +
          (y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false true false)) -
        ((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true false false) +
          (y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true false false)) -
        h * ((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true true false) +
          (y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true true false)) +
        t * ((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true true true) +
          (y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true true true))) =
        mn10L0 h t ((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111) +
          mn10L0 h t ((y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111)
      dsimp only [mn10L0]; ring
    · change (((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false false false) +
          (y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false false false)) +
        h * ((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false false true) +
          (y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false false true)) +
        t * (((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true true false) +
          (y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true true false)) -
        ((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false true true) +
          (y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false true true)) -
        ((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true false true) +
          (y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true false true)))) =
        mn10L1 h t ((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111) +
          mn10L1 h t ((y.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111)
      dsimp only [mn10L1]; ring
  map_smul' r x := by
    funext i; fin_cases i
    · change (r * (x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false false true) -
        r * (x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false true false) -
        r * (x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true false false) -
        h * (r * (x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true true false)) +
        t * (r * (x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true true true))) =
        r * mn10L0 h t ((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111)
      dsimp only [mn10L0]; ring
    · change (r * (x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false false false) +
        h * (r * (x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false false true)) +
        t * (r * (x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true true false) -
          r * (x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState false true true) -
          r * (x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111 (mn10TopState true false true))) =
        r * mn10L1 h t ((x.1 : DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111)
      dsimp only [mn10L1]; ring

private def mn10HFourSecObj (R : Type u) [CommRing R] (v : Fin 2 → R) :
    DiagramDegObj R hopfMN10AntiparallelDiagram 4 :=
  fun w =>
    castPermState (congrArg (smoothedPerm hopfMN10AntiparallelDiagram)
      (congrArg Subtype.val (mn10Weight4_eq_top w))).symm
      (fun σ =>
        if σ mn10TopRep0 = false then
          if σ mn10TopRep3 = false then
            if σ mn10TopRep1 = true then -v 0 else v 1
          else 0
        else 0)

private theorem mn10HFourSecObj_eval_top {R : Type u} [CommRing R] (v : Fin 2 → R)
    (σ : CycleRep (smoothedPerm hopfMN10AntiparallelDiagram ![true, true, true, true]) → Bool) :
    mn10HFourSecObj R v mn10W1111 σ =
      if σ mn10TopRep0 = false then
        if σ mn10TopRep3 = false then
          if σ mn10TopRep1 = true then -v 0 else v 1
        else 0
      else 0 := rfl

private def mn10HFourSecLinear (R : Type u) [CommRing R] (h t : R) :
    (Fin 2 → R) →ₗ[R]
      (hopfMN10AntiparallelDiagram.toNatCochainComplex R h t).natH 4 where
  toFun v := Submodule.Quotient.mk ⟨mn10HFourSecObj R v, mn10_mem_ker_d4 h t (mn10HFourSecObj R v)⟩
  map_add' u v := by
    rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
    change mn10HFourSecObj R (u + v) = mn10HFourSecObj R u + mn10HFourSecObj R v
    funext w; rcases mn10Weight4_eq_top w with rfl; funext σ
    change mn10HFourSecObj R (u + v) mn10W1111 σ =
      mn10HFourSecObj R u mn10W1111 σ + mn10HFourSecObj R v mn10W1111 σ
    simp only [mn10HFourSecObj_eval_top, Pi.add_apply]
    cases σ mn10TopRep0 <;> cases σ mn10TopRep3 <;> cases σ mn10TopRep1 <;> (simp; try ring)
  map_smul' r v := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
    change mn10HFourSecObj R (r • v) = r • mn10HFourSecObj R v
    funext w; rcases mn10Weight4_eq_top w with rfl; funext σ
    change mn10HFourSecObj R (r • v) mn10W1111 σ = r * mn10HFourSecObj R v mn10W1111 σ
    simp only [mn10HFourSecObj_eval_top, Pi.smul_apply, smul_eq_mul]
    cases σ mn10TopRep0 <;> cases σ mn10TopRep3 <;> cases σ mn10TopRep1 <;> simp

private def mn10NatHFourSplitProj (R : Type u) [CommRing R] (h t : R) :
    (hopfMN10AntiparallelDiagram.toNatCochainComplex R h t).natH 4 →ₗ[R] (Fin 2 → R) :=
  let C := hopfMN10AntiparallelDiagram.toNatCochainComplex R h t
  Submodule.liftQ (C.coboundarySubmodule 4) (mn10HFourKerProj R h t) (by
    rintro ⟨z, hz⟩ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    have hFFT := mn10_d3_eval h t y false false true
    have hFTF := mn10_d3_eval h t y false true false
    have hTFF := mn10_d3_eval h t y true false false
    have hTTF := mn10_d3_eval h t y true true false
    have hTTT := mn10_d3_eval h t y true true true
    have hFFF := mn10_d3_eval h t y false false false
    have hFTT := mn10_d3_eval h t y false true true
    have hTFT := mn10_d3_eval h t y true false true
    funext i; fin_cases i
    · change mn10L0 h t (((hopfMN10AntiparallelDiagram.toNatCochainComplex R h t).d 3 y :
          DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111) = 0
      dsimp only [mn10L0]
      rw [hFFT, hFTF, hTFF, hTTF, hTTT]
      dsimp only [frobeniusComulCoeff]; ring
    · change mn10L1 h t (((hopfMN10AntiparallelDiagram.toNatCochainComplex R h t).d 3 y :
          DiagramDegObj R hopfMN10AntiparallelDiagram 4) mn10W1111) = 0
      dsimp only [mn10L1]
      rw [hFFF, hFFT, hTTF, hFTT, hTFT]
      dsimp only [frobeniusComulCoeff]; ring)

private theorem mn10NatHFourSplitProj_comp_sec (R : Type u) [CommRing R] (h t : R) :
    (mn10NatHFourSplitProj R h t).comp (mn10HFourSecLinear R h t) = LinearMap.id := by
  apply LinearMap.ext; intro v
  dsimp only [LinearMap.comp_apply, LinearMap.id_apply, mn10NatHFourSplitProj, mn10HFourSecLinear,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Submodule.liftQ_apply]
  funext i; fin_cases i
  · change (0 - (-v 0) - 0 - h * 0 + t * 0) = v 0; ring
  · change (v 1 + h * 0 + t * (0 - 0 - 0)) = v 1; ring

private noncomputable def mn10ZH2EquivNatH4 (R : Type u) [CommRing R] (h t : R) :
    ((hopfMN10CabledOrientation.toOrientedDiagram).toZKhovanovComplex R h t).ZH 2 ≃ₗ[R]
      (hopfMN10AntiparallelDiagram.toNatCochainComplex R h t).natH 4 :=
  orientedZHEquiv_natH R h t hopfMN10CabledOrientation.toOrientedDiagram 2 4
    (by rw [hopfMN10Cabled_linking_and_writhe.2.2.2.2.1]; norm_num)

/-- Writhe-normalized degree-`2` split `R`-linear projection
`ZH²(hopfMN10AntiparallelDiagram; R, h, t) →ₗ[R] (Fin 2 → R)` over *every* `CommRing R`
(`2 + negCount = 2 + 2 = 4`). -/
noncomputable def mn10ZH2SplitProj (R : Type u) [CommRing R] (h t : R) :
    ((hopfMN10CabledOrientation.toOrientedDiagram).toZKhovanovComplex R h t).ZH 2 →ₗ[R]
      (Fin 2 → R) :=
  (mn10NatHFourSplitProj R h t).comp (mn10ZH2EquivNatH4 R h t).toLinearMap

/-- Writhe-normalized degree-`2` `R`-linear section `(Fin 2 → R) →ₗ[R] ZH²(hopfMN10AntiparallelDiagram)`. -/
noncomputable def mn10ZH2SplitSec (R : Type u) [CommRing R] (h t : R) :
    (Fin 2 → R) →ₗ[R]
      ((hopfMN10CabledOrientation.toOrientedDiagram).toZKhovanovComplex R h t).ZH 2 :=
  (mn10ZH2EquivNatH4 R h t).symm.toLinearMap.comp (mn10HFourSecLinear R h t)

noncomputable def mn10ZH2Class0 (R : Type u) [CommRing R] (h t : R) :
    ((hopfMN10CabledOrientation.toOrientedDiagram).toZKhovanovComplex R h t).ZH 2 :=
  mn10ZH2SplitSec R h t ![1, 0]

noncomputable def mn10ZH2Class1 (R : Type u) [CommRing R] (h t : R) :
    ((hopfMN10CabledOrientation.toOrientedDiagram).toZKhovanovComplex R h t).ZH 2 :=
  mn10ZH2SplitSec R h t ![0, 1]

/-- **Manolescu–Neithalath `(r = 1, α = 0)` `ZH²` Split-`R²` Survival vs. `(r = 0, α : 0 → 1)` Vanishing**
(Feedback #16 Risk 2): over *every* commutative ring `R` and arbitrary `(h, t) ∈ R × R`,
`mn10ZH2SplitProj ∘ₗ mn10ZH2SplitSec = id`, `![mn10ZH2Class0, mn10ZH2Class1]` is `R`-linearly
independent, and over any nontrivial `R`, `ZH²(hopfMN10AntiparallelDiagram)` is non-subsingleton
(whereas `H²` of the `r = 0` single-belt cone `twoUnlinkBeltSaddleDiagram` vanishes). -/
theorem mn10ZH2_split_R2_vs_r0BeltCone (R : Type u) [CommRing R] (h t : R) :
    (mn10ZH2SplitProj R h t).comp (mn10ZH2SplitSec R h t) = LinearMap.id ∧
    LinearIndependent R ![mn10ZH2Class0 R h t, mn10ZH2Class1 R h t] ∧
    (Nontrivial R →
      ¬ Subsingleton
          (((hopfMN10CabledOrientation.toOrientedDiagram).toZKhovanovComplex R h t).ZH 2) ∧
        Subsingleton
          ((twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap R h t)).HSucc 1)) := by
  have hsplit : (mn10ZH2SplitProj R h t).comp (mn10ZH2SplitSec R h t) = LinearMap.id := by
    apply LinearMap.ext; intro v
    change mn10NatHFourSplitProj R h t
      ((mn10ZH2EquivNatH4 R h t) ((mn10ZH2EquivNatH4 R h t).symm (mn10HFourSecLinear R h t v))) = v
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun (mn10NatHFourSplitProj_comp_sec R h t) v
  refine ⟨hsplit, ?_, fun hnt => ⟨fun hsub => ?_, ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]; intro g hg i
    have hproj := congrArg (mn10ZH2SplitProj R h t) hg
    rw [map_sum, map_zero, Fin.sum_univ_two, map_smul, map_smul] at hproj
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hproj
    have hc0 : mn10ZH2SplitProj R h t (mn10ZH2Class0 R h t) = ![1, 0] :=
      LinearMap.congr_fun hsplit ![1, 0]
    have hc1 : mn10ZH2SplitProj R h t (mn10ZH2Class1 R h t) = ![0, 1] :=
      LinearMap.congr_fun hsplit ![0, 1]
    rw [hc0, hc1] at hproj
    have hi := congrFun hproj i
    fin_cases i <;> simpa using hi
  · have heq : mn10ZH2Class0 R h t = 0 := Subsingleton.elim _ _
    have hp := congrFun (congrArg (mn10ZH2SplitProj R h t) heq) 0
    have hc0 : mn10ZH2SplitProj R h t (mn10ZH2Class0 R h t) = ![1, 0] :=
      LinearMap.congr_fun hsplit ![1, 0]
    rw [hc0, map_zero] at hp
    change (1 : R) = 0 at hp; rcases hnt with ⟨a, b, hab⟩; exact hab (by linear_combination (a - b) * hp)
  · exact (@singleBeltCone_HTwo_zero_vs_hopfHTwo R _ hnt h t).1

theorem mn10ZH2_two_le_finrank (k : Type u) [Field k] (h t : k)
    [Module.Finite k (((hopfMN10CabledOrientation.toOrientedDiagram).toZKhovanovComplex k h t).ZH 2)] :
    2 ≤ Module.finrank k
      (((hopfMN10CabledOrientation.toOrientedDiagram).toZKhovanovComplex k h t).ZH 2) := by
  have hli : LinearIndependent k ![mn10ZH2Class0 k h t, mn10ZH2Class1 k h t] :=
    (mn10ZH2_split_R2_vs_r0BeltCone k h t).2.1
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

/-! ## Section 2: Span-Restricted Belt Evaluation Injection & `2^m` Künneth Propagation -/

/-- Canonical `H⁰(hopfLinkDiagram)` class of `hopfOppositePairCochain` (`X ⊗ 1 - 1 ⊗ X`). -/
def hopfOppositePairClass (R : Type u) [CommRing R] (h t : R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).HZero :=
  ⟨hopfOppositePairCochain R h t, hopfOppositePairCochain_mem_HZero R h t⟩

/-- Canonical `H⁰(hopfLinkDiagram)` class of `hopfQuadraticPairCochain` (`X ⊗ X - h(X ⊗ 1) - t(1 ⊗ 1)`). -/
def hopfQuadraticPairClass (R : Type u) [CommRing R] (h t : R) :
    (hopfLinkDiagram.toNatCochainComplex R h t).HZero :=
  ⟨hopfQuadraticPairCochain R h t, hopfQuadraticPairCochain_mem_HZero R h t⟩

theorem hopfHZeroEquiv_symm_stdBasis (R : Type u) [CommRing R] (h t : R) :
    (hopfHZeroEquiv R h t).symm ![1, 0] = hopfOppositePairClass R h t ∧
    (hopfHZeroEquiv R h t).symm ![0, 1] = hopfQuadraticPairClass R h t := by
  constructor
  · change (1 : R) • hopfOppositePairClass R h t + (0 : R) • hopfQuadraticPairClass R h t = _
    simp
  · change (0 : R) • hopfOppositePairClass R h t + (1 : R) • hopfQuadraticPairClass R h t = _
    simp

/-- The belt-quotient slide map maps `hopfOppositePairClass` and `hopfQuadraticPairClass` directly to
`beltSurvivingClass0` and `beltSurvivingClass1`, with trivial kernel on their `2`-dimensional span. -/
theorem hopfBeltSlideMap_span_injective (k : Type u) [Field k] (h t : k) :
    hopfToSlidUnlinkBeltConeHZeroEquiv k h t (hopfOppositePairClass k h t) =
      beltSurvivingClass0 k h t ∧
    hopfToSlidUnlinkBeltConeHZeroEquiv k h t (hopfQuadraticPairClass k h t) =
      beltSurvivingClass1 k h t ∧
    LinearIndependent k ![hopfOppositePairClass k h t, hopfQuadraticPairClass k h t] ∧
    Disjoint
      (Submodule.span k {hopfOppositePairClass k h t, hopfQuadraticPairClass k h t})
      (LinearMap.ker (hopfToSlidUnlinkBeltConeHZeroEquiv k h t).toLinearMap) := by
  obtain ⟨h0, h1⟩ := hopfHZeroEquiv_symm_stdBasis k h t
  refine ⟨by rw [← h0]; rfl, by rw [← h1]; rfl, ?_, ?_⟩
  · have hli := beltSurvivingPair_linearIndependent k h t
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hm := congrArg (hopfToSlidUnlinkBeltConeHZeroEquiv k h t) hg
    rw [map_sum, map_zero, Fin.sum_univ_two, map_smul, map_smul] at hm
    rw [← h0, ← h1] at hm
    exact Fintype.linearIndependent_iff.mp hli g
      (by rw [Fin.sum_univ_two]; exact hm) i
  · rw [LinearEquiv.ker]
    exact disjoint_bot_right

/-- If `f : V →ₗ[k] W` has trivial kernel on `Submodule.span k {c₀, c₁}` and `![c₀, c₁]` is
`k`-linearly independent, then `![f c₀, f c₁]` is `k`-linearly independent in `W`. -/
theorem linearIndependent_pair_of_disjoint_span_ker
    {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) {c₀ c₁ : V}
    (hc : LinearIndependent k ![c₀, c₁])
    (hdisj : Disjoint (Submodule.span k ({c₀, c₁} : Set V)) (LinearMap.ker f)) :
    LinearIndependent k ![f c₀, f c₁] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmem_span : g 0 • c₀ + g 1 • c₁ ∈ Submodule.span k ({c₀, c₁} : Set V) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hmem_ker : g 0 • c₀ + g 1 • c₁ ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_add, map_smul, map_smul]
    rw [Fin.sum_univ_two] at hg
    exact hg
  have hzero : g 0 • c₀ + g 1 • c₁ = 0 :=
    (Submodule.mem_bot k).mp (hdisj.le_bot ⟨hmem_span, hmem_ker⟩)
  exact Fintype.linearIndependent_iff.mp hc g (by rw [Fin.sum_univ_two]; exact hzero)

/-- Over any field `k`, tensor products preserve linear independence of arbitrary indexed families. -/
theorem tmul_family_linearIndependent
    {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ι₁ ι₂ : Type*}
    {v : ι₁ → V} {w : ι₂ → W}
    (hv : LinearIndependent k v) (hw : LinearIndependent k w) :
    LinearIndependent k (fun p : ι₁ × ι₂ => v p.1 ⊗ₜ[k] w p.2) := by
  let S₁ := Submodule.span k (Set.range v)
  let S₂ := Submodule.span k (Set.range w)
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl S₁
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl S₂
  let π₁ := S₁.projectionOnto C₁ hC₁
  let π₂ := S₂.projectionOnto C₂ hC₂
  have hπ₁ : π₁.comp S₁.subtype = LinearMap.id :=
    LinearMap.ext fun x => Submodule.projectionOnto_apply_left hC₁ x
  have hπ₂ : π₂.comp S₂.subtype = LinearMap.id :=
    LinearMap.ext fun y => Submodule.projectionOnto_apply_left hC₂ y
  have hleft : Function.LeftInverse
      (TensorProduct.map π₁ π₂) (TensorProduct.map S₁.subtype S₂.subtype) := fun z => by
    have hc := LinearMap.congr_fun
      (TensorProduct.map_comp π₁ π₂ S₁.subtype S₂.subtype).symm z
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hπ₁, hπ₂, TensorProduct.map_id, LinearMap.id_apply]
  let b₁ := Module.Basis.span hv
  let b₂ := Module.Basis.span hw
  have hbasis := (b₁.tensorProduct b₂).linearIndependent.map'
    (TensorProduct.map S₁.subtype S₂.subtype) (LinearMap.ker_eq_bot.mpr hleft.injective)
  convert hbasis using 1
  funext ⟨i, j⟩
  simp [b₁, b₂, Module.Basis.tensorProduct_apply, Module.Basis.span_apply]

/-- Vacuum unit `0`-cocycle in `H⁰(emptyKirbyB4.diagram; R, h, t)`. -/
def emptyDiagramUnitHZero (R : Type u) [CommRing R] (h t : R) :
    (emptyKirbyB4.diagram.toNatCochainComplex R h t).HZero :=
  ⟨(diagramObjZeroEquiv R h t emptyKirbyB4.diagram).symm (fun _ => 1), by
    rw [LinearMap.mem_ker]
    change ((emptyKirbyB4.diagram.toNatCochainComplex R h t).d 0 _ :
      DiagramDegObj R emptyKirbyB4.diagram 1) = 0
    funext w; have hw := w.2; have h0 : cubeWeight w.1 = 0 := by simp [cubeWeight]
    omega⟩

/-- Iterated `2^m`-indexed Künneth profile cocycles in `H⁰((iterKirbyBdySum m K).diagram)`. -/
def iterDiagramProfileHZero (R : Type u) [CommRing R] (h t : R)
    (K : Kirby4DHandlebodyDiagram)
    (c : Bool → (K.diagram.toNatCochainComplex R h t).HZero) :
    ∀ (m : ℕ), (Fin m → Bool) →
      ((iterKirbyBdySum m K).diagram.toNatCochainComplex R h t).HZero
  | 0, _ => emptyDiagramUnitHZero R h t
  | m + 1, ε =>
      disjointUnionHZeroKunneth R h t K.diagram (iterKirbyBdySum m K).diagram
        (c (ε 0) ⊗ₜ[R] iterDiagramProfileHZero R h t K c m (fun i => ε i.succ))

/-- **Belt-Evaluated Contractible `(1, 2)`-Handlebody Bridge (Feedback #16 Risk 5 & Suggestion 4)**:
replaces ad-hoc per-`m` `survivingClass` fields with an explicit handlebody-diagram evaluation map
`evalHandlebody` intertwining `disjointUnionHZeroKunneth` with an injective `lasagnaBdyKunneth` and
having trivial kernel on the single-seed (`m = 1`) `2`-dimensional belt-surviving span
`Submodule.span k {seedCocycle0, seedCocycle1}`. -/
structure BeltEvaluatedContractibleKirbyBridge
    (k : Type) [Field k]
    {Ball4 : Type} (fam : SmoothClosed4ManifoldFamily Ball4)
    (pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam) where
  hParam : k
  tParam : k
  realizeHandlebody : Kirby4DHandlebodyDiagram → Ball4
  realize_emptyB4 : realizeHandlebody emptyKirbyB4 = fam.B4
  realize_bdySum : ∀ (K₁ K₂ : Kirby4DHandlebodyDiagram),
    realizeHandlebody (K₁.bdySum K₂) = fam.bdySum (realizeHandlebody K₁) (realizeHandlebody K₂)
  candidate : Contractible12KirbyCandidate
  seed_iter_homotopy_sphere : ∀ {m : ℕ}, 1 ≤ m →
    Nonempty (ContinuousMap.HomotopyEquiv
      (fam.close4 (realizeHandlebody (iterKirbyBdySum m candidate.kirby))) (StandardSphere 4))
  evalHandlebody : ∀ (K : Kirby4DHandlebodyDiagram),
    (K.diagram.toNatCochainComplex k hParam tParam).HZero →ₗ[k] pkg.H (realizeHandlebody K)
  lasagnaBdyKunneth : ∀ (U V : Ball4),
    TensorProduct k (pkg.H U) (pkg.H V) →ₗ[k] pkg.H (fam.bdySum U V)
  lasagnaBdyKunneth_injective : ∀ (U V : Ball4), Function.Injective (lasagnaBdyKunneth U V)
  eval_emptyUnit_ne_zero :
    evalHandlebody emptyKirbyB4 (emptyDiagramUnitHZero k hParam tParam) ≠ 0
  eval_intertwines_kunneth : ∀ (K₁ K₂ : Kirby4DHandlebodyDiagram)
    (u : (K₁.diagram.toNatCochainComplex k hParam tParam).HZero)
    (v : (K₂.diagram.toNatCochainComplex k hParam tParam).HZero),
    evalHandlebody (K₁.bdySum K₂)
        (disjointUnionHZeroKunneth k hParam tParam K₁.diagram K₂.diagram (u ⊗ₜ[k] v)) =
      (realize_bdySum K₁ K₂).symm ▸
        lasagnaBdyKunneth (realizeHandlebody K₁) (realizeHandlebody K₂)
          (evalHandlebody K₁ u ⊗ₜ[k] evalHandlebody K₂ v)
  seedCocycle0 : (candidate.kirby.diagram.toNatCochainComplex k hParam tParam).HZero
  seedCocycle1 : (candidate.kirby.diagram.toNatCochainComplex k hParam tParam).HZero
  seedPair_linearIndependent : LinearIndependent k ![seedCocycle0, seedCocycle1]
  eval_disjoint_seedSpan :
    Disjoint
      (Submodule.span k ({seedCocycle0, seedCocycle1} :
        Set (candidate.kirby.diagram.toNatCochainComplex k hParam tParam).HZero))
      (LinearMap.ker (evalHandlebody candidate.kirby))

private def finSuccConsEquiv (m : ℕ) : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) where
  toFun p := Fin.cases p.1 p.2
  invFun ε := (ε 0, fun i => ε i.succ)
  left_inv p := by rcases p with ⟨b, f⟩; simp
  right_inv ε := by funext i; refine Fin.cases rfl (fun _ => rfl) i

private def eqCastLinearEquiv (k : Type) [Field k] {Ball4 : Type}
    (H : Ball4 → Type) [∀ U, AddCommGroup (H U)] [∀ U, Module k (H U)]
    {U V : Ball4} (hUV : U = V) : H U ≃ₗ[k] H V :=
  hUV ▸ LinearEquiv.refl k (H U)

private theorem eqCastLinearEquiv_apply_rec (k : Type) [Field k] {Ball4 : Type}
    (H : Ball4 → Type) [∀ U, AddCommGroup (H U)] [∀ U, Module k (H U)]
    {U V : Ball4} (hUV : U = V) (x : H V) :
    (hUV.symm ▸ x : H U) = (eqCastLinearEquiv k H hUV.symm) x := by
  subst hUV; rfl

/-- **All-`m` `2^m` Linear Independence Propagated from Single-Seed Span-Restricted Injectivity**:
`evalHandlebody` sends all `2^m` Künneth profile cocycles to `k`-linearly independent classes in
`pkg.H (realizeHandlebody (iterKirbyBdySum m B.candidate.kirby))` for **every** `m : ℕ`. -/
theorem BeltEvaluatedContractibleKirbyBridge.evaluatedProfiles_linearIndependent
    {k : Type} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam}
    (B : BeltEvaluatedContractibleKirbyBridge k fam pkg) :
    ∀ (m : ℕ),
      LinearIndependent k (fun ε : Fin m → Bool =>
        B.evalHandlebody (iterKirbyBdySum m B.candidate.kirby)
          (iterDiagramProfileHZero k B.hParam B.tParam B.candidate.kirby
            (fun b => if b then B.seedCocycle1 else B.seedCocycle0) m ε))
  | 0 => by
      change LinearIndependent k (fun _ : Fin 0 → Bool =>
        B.evalHandlebody emptyKirbyB4 (emptyDiagramUnitHZero k B.hParam B.tParam))
      have hne := B.eval_emptyUnit_ne_zero
      rw [Fintype.linearIndependent_iff]; intro g hg ε
      have huniq : ∀ τ : Fin 0 → Bool, τ = ε := fun τ => funext fun i => Fin.elim0 i
      have h1 : (∑ τ : Fin 0 → Bool, g τ •
          B.evalHandlebody emptyKirbyB4 (emptyDiagramUnitHZero k B.hParam B.tParam)) =
        g ε • B.evalHandlebody emptyKirbyB4 (emptyDiagramUnitHZero k B.hParam B.tParam) := by
        rw [Finset.sum_eq_single ε (fun τ _ hτ => absurd (huniq τ) hτ)
          (fun h => absurd (Finset.mem_univ ε) h)]
      rw [h1] at hg
      exact (smul_eq_zero.mp hg).resolve_right hne
  | m + 1 => by
      let c : Bool → (B.candidate.kirby.diagram.toNatCochainComplex k B.hParam B.tParam).HZero :=
        fun b => if b then B.seedCocycle1 else B.seedCocycle0
      have hc1 : LinearIndependent k (fun b : Bool => B.evalHandlebody B.candidate.kirby (c b)) := by
        have hpair := linearIndependent_pair_of_disjoint_span_ker
          (B.evalHandlebody B.candidate.kirby) B.seedPair_linearIndependent B.eval_disjoint_seedSpan
        let eBool : Bool ≃ Fin 2 :=
          { toFun := fun b => if b then 1 else 0
            invFun := fun i => if i = 0 then false else true
            left_inv := fun b => by cases b <;> rfl
            right_inv := fun i => by fin_cases i <;> rfl }
        convert hpair.comp eBool eBool.injective using 1
        funext b; cases b <;> rfl
      have hcm := B.evaluatedProfiles_linearIndependent m
      have htmul := tmul_family_linearIndependent hc1 hcm
      let K₁ := B.candidate.kirby
      let K_m := iterKirbyBdySum m K₁
      let Φ : TensorProduct k (pkg.H (B.realizeHandlebody K₁)) (pkg.H (B.realizeHandlebody K_m)) →ₗ[k]
          pkg.H (B.realizeHandlebody (K₁.bdySum K_m)) :=
        (eqCastLinearEquiv k pkg.H (B.realize_bdySum K₁ K_m).symm).toLinearMap.comp
          (B.lasagnaBdyKunneth (B.realizeHandlebody K₁) (B.realizeHandlebody K_m))
      have hΦ_inj : Function.Injective Φ :=
        (eqCastLinearEquiv k pkg.H (B.realize_bdySum K₁ K_m).symm).injective.comp
          (B.lasagnaBdyKunneth_injective (B.realizeHandlebody K₁) (B.realizeHandlebody K_m))
      have hmap : LinearIndependent k
          (fun ε : Fin (m + 1) → Bool =>
            Φ (B.evalHandlebody K₁ (c (ε 0)) ⊗ₜ[k]
              B.evalHandlebody K_m (iterDiagramProfileHZero k B.hParam B.tParam K₁ c m (fun i => ε i.succ)))) :=
        (htmul.map' Φ (LinearMap.ker_eq_bot.mpr hΦ_inj)).comp
          (finSuccConsEquiv m).symm (finSuccConsEquiv m).symm.injective
      change LinearIndependent k
        (fun ε : Fin (m + 1) → Bool =>
          B.evalHandlebody (K₁.bdySum K_m)
            (disjointUnionHZeroKunneth k B.hParam B.tParam K₁.diagram K_m.diagram
              (c (ε 0) ⊗ₜ[k] iterDiagramProfileHZero k B.hParam B.tParam K₁ c m (fun i => ε i.succ))))
      have hfun :
          (fun ε : Fin (m + 1) → Bool =>
            B.evalHandlebody (K₁.bdySum K_m)
              (disjointUnionHZeroKunneth k B.hParam B.tParam K₁.diagram K_m.diagram
                (c (ε 0) ⊗ₜ[k] iterDiagramProfileHZero k B.hParam B.tParam K₁ c m (fun i => ε i.succ)))) =
          (fun ε : Fin (m + 1) → Bool =>
            Φ (B.evalHandlebody K₁ (c (ε 0)) ⊗ₜ[k]
              B.evalHandlebody K_m (iterDiagramProfileHZero k B.hParam B.tParam K₁ c m (fun i => ε i.succ)))) := by
        funext ε
        dsimp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [B.eval_intertwines_kunneth, eqCastLinearEquiv_apply_rec k pkg.H (B.realize_bdySum K₁ K_m)]
      rw [hfun]
      exact hmap

/-- Canonical coercion from `BeltEvaluatedContractibleKirbyBridge` to
`SeedScopedContractibleKirbyBridge`, selecting the all-`false` and all-`true` profile classes
(which are distinct whenever `m ≥ 1`). -/
def BeltEvaluatedContractibleKirbyBridge.toSeedScopedBridge
    {k : Type} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam}
    (B : BeltEvaluatedContractibleKirbyBridge k fam pkg) :
    SeedScopedContractibleKirbyBridge k fam pkg where
  realizeHandlebody := B.realizeHandlebody
  realize_emptyB4 := B.realize_emptyB4
  realize_bdySum := B.realize_bdySum
  candidate := B.candidate
  seed_iter_homotopy_sphere := B.seed_iter_homotopy_sphere
  survivingClass0 m _ :=
    B.evalHandlebody (iterKirbyBdySum m B.candidate.kirby)
      (iterDiagramProfileHZero k B.hParam B.tParam B.candidate.kirby
        (fun b => if b then B.seedCocycle1 else B.seedCocycle0) m (fun _ => false))
  survivingClass1 m _ :=
    B.evalHandlebody (iterKirbyBdySum m B.candidate.kirby)
      (iterDiagramProfileHZero k B.hParam B.tParam B.candidate.kirby
        (fun b => if b then B.seedCocycle1 else B.seedCocycle0) m (fun _ => true))
  surviving_pair_linearIndependent m hm := by
    let sel : Fin 2 → (Fin m → Bool) := fun i => if i = 0 then (fun _ => false) else (fun _ => true)
    have hsel_inj : Function.Injective sel := by
      intro i j hij
      by_contra hne
      have h0 : ¬ (m = 0) := by omega
      let idx0 : Fin m := ⟨0, Nat.pos_of_ne_zero h0⟩
      have hv := congrFun hij idx0
      fin_cases i <;> fin_cases j
      · exact hne rfl
      · exact Bool.false_ne_true hv
      · exact Bool.false_ne_true hv.symm
      · exact hne rfl
    convert (B.evaluatedProfiles_linearIndependent m).comp sel hsel_inj using 1
    funext i; fin_cases i <;> rfl

theorem beltEvaluatedContractibleKirbyBridge_exotic_family
    {k : Type} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    {pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam}
    (B : BeltEvaluatedContractibleKirbyBridge k fam pkg) :
    handlebodyCap4EulerChar B.candidate.numOneHandles B.candidate.kirby.components = 2 ∧
    Function.Bijective B.candidate.incidence12.mulVecLin ∧
    (∀ m : ℕ, IsUnit (iterKirbyBdySum m B.candidate.kirby).presentation.linking.det) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      ExoticFourSphere (fam.close4 (B.realizeHandlebody (iterKirbyBdySum m B.candidate.kirby))) ∧
        ¬ SmoothPoincareConjecture4D) :=
  seedScopedContractibleKirbyBridge_exotic_family B.toSeedScopedBridge

end TruthMines.SmoothPoincare4D
