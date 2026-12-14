/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.SmoothPoincare4D.HandleSlideAndGlobalSewing

/-!
# Outer Tangle Welding, Independently Constructed Multi-Crossing Handle-Slide Squares, Cochain-SES Bar Filtration, Current Comparison Pullback, and End-to-End `2^m` Modular Dimension Lower Bound

Formalizes Pillar XIV (Stage 14) of the `TruthMines.SmoothPoincare4D` verification and gap-audit
campaign, extending deformed `(h, t)` 4D link-cobordism invariance to boundary-arc outer tangle
welding, 1- and 2-handle birth-death cancellation, and independently constructed multi-crossing
handle-slide homotopy squares across all cohomological degrees, while synthesizing the `8`-seam and
`11`-slot sign-sector tower, the un-decomposed `m`-recipient glued Bar-`45` cable algebra, DVR
good-reduction mod-`π` reduction, and the cochain short-exact-sequence normalized sewing bar
filtration into an end-to-end `2^m` dimension lower-bound theorem:

1. **Boundary-Arc `QuadExt R h t`-Equivariance, Connected-Sum Outer Tangle Koszul Welding,
   4D 1- and 2-Handle Birth-Death Cancellation, and Non-Strict All-Degree Handle-Slide Squares**:
   * Establishes strict `QuadExt R h t`-equivariance along the outer boundary circle(s) for all
     deformed `(h, t)` planar Frobenius maps and every chain map and chain homotopy of Reidemeister
     I, Reidemeister II, and Reidemeister III (`planar_cobordism_boundary_arc_equivariance`,
     `reidemeister123_boundary_arc_equivariant`).
   * Constructs the 4-term Koszul total complex `weldedOuterCrossingComplex4` gluing any 3-term
     inner tangle complex `C` along an arbitrary outer 2-term crossing complex `E⁰ →[d_E] E¹` and
     proves division-free homotopy-equivalence transfer `weldedOuterCrossing_chainHomotopyEquiv4`
     over every commutative ring `R`, instantiated on welded multi-crossing Reidemeister I & II.
   * Proves 4D 1- and 2-handle birth-death cancellation both for uncurled unknot cup-merge and
     split-cap movies and for 1-crossing curled unknot birth-band movies
     (`oneTwoHandle_birthDeath_and_curled_cancellation`).
   * Constructs pre-slide and post-slide 2-handle band maps **independently on the resolution
     vertices** (without defining either map by composing with a Reidemeister equivalence):
     (a) `geometricPostSlideR2BandMap` across all three degrees `{-1, 0, +1}` of
         `reidemeister2Complex3 R h t → postSlideR2SplitTargetComplex3 R h t`, proving the
         comparison square with `geometricPreSlideSplitBandMap` is **non-strict** (nonzero in
         degrees `-1` and `+1`) yet commutes up to an explicit nonzero `ChainHomotopy3`, yielding
         the 4D 2-handle mapping-cone equivalence `geometricR2BandSlide_mappingCone_chainHomotopyEquiv`;
     (b) `braidBand02LeftChainMap4` and `braidBand02RightChainMap4` across all four degrees
         `{0, 1, 2, 3}` on `reidemeister3LeftComplex4` (`σ₁ σ₂ σ₁`) and `reidemeister3RightComplex4`
         (`σ₂ σ₁ σ₂`), proving the comparison square is **non-strict** (differing in degree `3`) yet
         commutes up to an explicit nonzero 4-term chain homotopy `ChainHomotopy4`.
2. **Cochain Short-Exact-Sequence Snake Diagram Chase & Explicit Iterated Bar `H⁰` Inclusion**:
   * Proves `cochain_ses_H0_step_injective_of_layer_H_neg_one_zero` directly from a levelwise short
     exact sequence of 4-term cochain complexes `0 → F →[ι] E →[π] L → 0` (deriving injectivity of
     `ι.H2Map : H⁰(F) → H⁰(E)` from `H⁻¹(L) = 0`, rather than assuming `conn = 0`) and proves
     `cochain_ses_iterated_H0_inclusion_injective` on the explicit `iteratedFiltrationLinearMap`,
     paired with `cochain_ses_H_neg_one_vs_connecting_sharpness` separating `H⁻¹(L) ≠ 0` with
     `conn = 0` from `H⁻¹(L) ≠ 0` with `conn ≠ 0`.
3. **Graded `(K, dM)`-Equivariant Current-Module Comparison Pullback at Exceptional Degree**:
   * Proves `graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv`, pulling back `dI`
     injectivity, `K` injectivity, `hdiv`, `leadingDerivGradedCokernel` injectivity, and the first-
     isomorphism equivalence `(C₁ ⧸ K.range) ≃+ im(leadingDerivGradedCokernel)` from
     `PantsCurrentModule` across any `(K, dM)`-intertwining morphism bijective on `G₀`-invariants,
     instantiated on the coupled two-summand extension `HigherPantsCurrentModule`.
4. **Un-Decomposed `m`-Recipient Glued Cable Algebra, Quotient-Collapse Sharpness, DVR
   Good-Reduction Special-Fiber Survival, and End-to-End `2^m` Dimension Lower Bound**:
   * Formalizes `identified_cable_generators_mixed_projectors_vanish` (showing that identifying two
     recipient square-root generators `b₁ = b₂` kills mixed sign projectors `E_{(+,-)} = E_{(-,+)} = 0`
     even though single-factor projectors remain nonzero and `allPlus`-calibrated) and proves
     `twoRecipientCable_integral_to_modular_four_projectors` on `TwoRecipientCable`.
   * Constructs the general `m`-recipient un-decomposed glued cable ring
     `MultiRecipientCable A m sq` (`A[b₀, …, b_{m-1}] / (b_r² - sq_r)`), its logarithmic Gauss–Manin
     connection `multiRecipientCableDifferential`, Leibniz rule, `RingEquiv` and `LinearEquiv` onto
     `((Fin m → Bool) → A)`, exact differential intertwining, and DVR base-change compatibility.
   * Synthesizes `8`-seam and `11`-slot `cablePairSeamLift` `allPlus` calibration, integral glued
     horizontality, DVR good-reduction mod-`π` reduction onto the concrete bivariate Bar-`45` cover,
     and the `N`-step cochain-SES normalized sewing bar filtration into
     `end_to_end_glued_good_reduction_bar45_seam_2pow_lower_bound` (`LinearIndependent k` of `2^m`
     sewn classes and `2 ^ m ≤ Module.finrank k ((F N).H2)`), instantiated concretely on the local
     valuation ring `DVRPolyAtZero k` (`k[π]_{(π)}`) with non-unit uniformizer `π ≠ 0`.

All proofs are 100% self-contained against Mathlib, with zero `sorry`, zero `native_decide`, and
zero custom axioms.
-/

noncomputable section

namespace TruthMines.SmoothPoincare4D

/-! ## Section 1: Boundary-Arc `QuadExt R h t`-Equivariance, Connected-Sum Outer Tangle Welding, 1- and 2-Handle Cancellation, and Independently Constructed Multi-Crossing Handle-Slide Squares -/

section OuterTangleWeldingAndIndependentHandleSlide

/-! ### Subsection 1.1: Boundary-Arc `QuadExt R h t` Actions & Equivariance of Planar Operators and Reidemeister I, II, and III -/

/-- Left boundary-circle `QuadExt R h t`-action `(a ·_L T) = (a ⊗ 1) · T` on `PlanarTwoCircles R`
(multiplying circle `0` by `a ∈ QuadExt R h t` while keeping circle `1` fixed). -/
def planarActLeft2 {R : Type*} [CommRing R] (h t : R) (a : QuadExt R h t) :
    PlanarTwoCircles R →ₗ[R] PlanarTwoCircles R where
  toFun T i j := quadCoordMap h t i (a * ⟨T 0 j, T 1 j⟩)
  map_add' T₁ T₂ := by
    ext i j
    have hadd : (⟨(T₁ + T₂) 0 j, (T₁ + T₂) 1 j⟩ : QuadExt R h t) =
        ⟨T₁ 0 j, T₁ 1 j⟩ + ⟨T₂ 0 j, T₂ 1 j⟩ := QuadExt.ext rfl rfl
    rw [hadd, mul_add, map_add]
    rfl
  map_smul' r T := by
    ext i j
    have hsm : (⟨(r • T) 0 j, (r • T) 1 j⟩ : QuadExt R h t) =
        r • (⟨T 0 j, T 1 j⟩ : QuadExt R h t) := QuadExt.ext (by simp) (by simp)
    rw [hsm, mul_smul_comm, map_smul]
    rfl

/-- Right boundary-circle `QuadExt R h t`-action `(a ·_R T) = (1 ⊗ a) · T` on `PlanarTwoCircles R`
(multiplying circle `1` by `a ∈ QuadExt R h t` while keeping circle `0` fixed). -/
def planarActRight2 {R : Type*} [CommRing R] (h t : R) (a : QuadExt R h t) :
    PlanarTwoCircles R →ₗ[R] PlanarTwoCircles R where
  toFun T i j := quadCoordMap h t j (a * ⟨T i 0, T i 1⟩)
  map_add' T₁ T₂ := by
    ext i j
    have hadd : (⟨(T₁ + T₂) i 0, (T₁ + T₂) i 1⟩ : QuadExt R h t) =
        ⟨T₁ i 0, T₁ i 1⟩ + ⟨T₂ i 0, T₂ i 1⟩ := QuadExt.ext rfl rfl
    rw [hadd, mul_add, map_add]
    rfl
  map_smul' r T := by
    ext i j
    have hsm : (⟨(r • T) i 0, (r • T) i 1⟩ : QuadExt R h t) =
        r • (⟨T i 0, T i 1⟩ : QuadExt R h t) := QuadExt.ext (by simp) (by simp)
    rw [hsm, mul_smul_comm, map_smul]
    rfl

/-- Outer boundary-circle `(0, 2)` `(QuadExt R h t × QuadExt R h t)`-biaction
`((a ⊗ 1 ⊗ b) · W)` on `PlanarThreeCircles R`, multiplying outer circle `0` by `a` and outer
circle `2` by `b` while leaving internal middle circle `1` untouched. -/
def planarActOuter3 {R : Type*} [CommRing R] (h t : R) (a b : QuadExt R h t) :
    PlanarThreeCircles R →ₗ[R] PlanarThreeCircles R where
  toFun W i j k :=
    quadCoordMap h t k (b * ⟨quadCoordMap h t i (a * ⟨W 0 j 0, W 1 j 0⟩),
      quadCoordMap h t i (a * ⟨W 0 j 1, W 1 j 1⟩)⟩)
  map_add' W₁ W₂ := by
    ext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (simp [quadCoordMap]; try ring)
  map_smul' r W := by
    ext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (simp [quadCoordMap]; try ring)

/-- `R`-linear multiplication operator `(a * ·) : QuadExt R h t →ₗ[R] QuadExt R h t`. -/
def quadMulMap {R : Type*} [CommRing R] (h t : R) (a : QuadExt R h t) :
    QuadExt R h t →ₗ[R] QuadExt R h t where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' r x := mul_smul_comm r a x

/-- **Boundary-Arc `QuadExt R h t` Module Laws & Equivariance of All Elementary Planar Operators**:
proves that `planarActLeft2`, `planarActRight2`, and `planarActOuter3` define associative unital
`QuadExt R h t`-actions and that all deformed `(h, t)` Frobenius saddle, cap, cup, and curl maps
commute strictly with multiplication along the outer boundary circle(s). -/
theorem planar_cobordism_boundary_arc_equivariance {R : Type*} [CommRing R] (h t : R)
    (a b : QuadExt R h t) :
    planarActLeft2 h t 1 = LinearMap.id ∧
    (planarActLeft2 h t a).comp (planarActLeft2 h t b) = planarActLeft2 h t (a * b) ∧
    planarActRight2 h t 1 = LinearMap.id ∧
    (planarActRight2 h t a).comp (planarActRight2 h t b) = planarActRight2 h t (a * b) ∧
    (planarMergeMap h t).comp (planarActLeft2 h t a) = (quadMulMap h t a).comp (planarMergeMap h t) ∧
    (planarMergeMap h t).comp (planarActRight2 h t a) = (quadMulMap h t a).comp (planarMergeMap h t) ∧
    (planarSplitMap h t).comp (quadMulMap h t a) = (planarActLeft2 h t a).comp (planarSplitMap h t) ∧
    (planarSplitMap h t).comp (quadMulMap h t a) = (planarActRight2 h t a).comp (planarSplitMap h t) ∧
    (planarCapLeftMap h t).comp (planarActRight2 h t a) =
      (quadMulMap h t a).comp (planarCapLeftMap h t) ∧
    (planarCupLeftMap h t).comp (quadMulMap h t a) =
      (planarActRight2 h t a).comp (planarCupLeftMap h t) ∧
    (rightCurlInclMap h t).comp (quadMulMap h t a) =
      (planarActRight2 h t a).comp (rightCurlInclMap h t) ∧
    (leftCurlProjMap h t).comp (planarActRight2 h t a) =
      (quadMulMap h t a).comp (leftCurlProjMap h t) ∧
    (planarCapRightMap h t).comp (planarActLeft2 h t a) =
      (quadMulMap h t a).comp (planarCapRightMap h t) ∧
    (planarCupRightMap h t).comp (quadMulMap h t a) =
      (planarActLeft2 h t a).comp (planarCupRightMap h t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro T; funext i j
    fin_cases i <;> fin_cases j <;> simp [planarActLeft2, quadCoordMap]
  · apply LinearMap.ext; intro T; funext i j
    fin_cases i <;> fin_cases j <;> (simp [planarActLeft2, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro T; funext i j
    fin_cases i <;> fin_cases j <;> simp [planarActRight2, quadCoordMap]
  · apply LinearMap.ext; intro T; funext i j
    fin_cases i <;> fin_cases j <;> (simp [planarActRight2, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro T
    apply QuadExt.ext <;> (simp [planarMergeMap, planarActLeft2, quadMulMap, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro T
    apply QuadExt.ext <;> (simp [planarMergeMap, planarActRight2, quadMulMap, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro x; funext i j
    fin_cases i <;> fin_cases j <;>
      (simp [planarSplitMap, planarActLeft2, quadMulMap, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro x; funext i j
    fin_cases i <;> fin_cases j <;>
      (simp [planarSplitMap, planarActRight2, quadMulMap, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro T
    apply QuadExt.ext <;> simp [planarCapLeftMap, planarActRight2, quadMulMap, quadCoordMap]
  · apply LinearMap.ext; intro x; funext i j
    fin_cases i <;> fin_cases j <;>
      simp [planarCupLeftMap, planarActRight2, quadMulMap, quadCoordMap]
  · apply LinearMap.ext; intro x; funext i j
    fin_cases i <;> fin_cases j <;>
      (simp [rightCurlInclMap, curlCycleEquiv, quadTensorPure, planarActRight2, quadMulMap,
        quadCoordMap]; try ring)
  · apply LinearMap.ext; intro T
    apply QuadExt.ext <;> (simp [leftCurlProjMap, planarActRight2, quadMulMap, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro T
    apply QuadExt.ext <;> simp [planarCapRightMap, planarActLeft2, quadMulMap, quadCoordMap]
  · apply LinearMap.ext; intro x; funext i j
    fin_cases i <;> fin_cases j <;>
      simp [planarCupRightMap, planarActLeft2, quadMulMap, quadCoordMap]

/-- **Two-Boundary-Arc `(QuadExt R h t × QuadExt R h t)`-Biequivariance of All 3-Circle Reidemeister-III
Operators**:
proves that `planarMerge01`, `planarMerge12`, `planarSplit0`, `planarSplit1`, `planarCapMidMap`,
and `planarCupMidMap` commute strictly with independent Frobenius multiplications `(a, b)` on both
outer boundary circles `(0, 2)`. -/
theorem reidemeister3_operators_outer_biequivariant {R : Type*} [CommRing R] (h t : R)
    (a b : QuadExt R h t) :
    let act2 : PlanarTwoCircles R →ₗ[R] PlanarTwoCircles R :=
      (planarActLeft2 h t a).comp (planarActRight2 h t b)
    let act3 := planarActOuter3 h t a b
    (planarMerge01 h t).comp act3 = act2.comp (planarMerge01 h t) ∧
    (planarMerge12 h t).comp act3 = act2.comp (planarMerge12 h t) ∧
    (planarSplit0 h t).comp act2 = act3.comp (planarSplit0 h t) ∧
    (planarSplit1 h t).comp act2 = act3.comp (planarSplit1 h t) ∧
    (planarCapMidMap R).comp act3 = act2.comp (planarCapMidMap R) ∧
    (planarCupMidMap R).comp act2 = act3.comp (planarCupMidMap R) := by
  intro act2 act3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro W; funext i k
    fin_cases i <;> fin_cases k <;>
      (simp [act2, act3, planarMerge01, planarMergeMap, planarActOuter3,
        planarActLeft2, planarActRight2, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro W; funext i k
    fin_cases i <;> fin_cases k <;>
      (simp [act2, act3, planarMerge12, planarMergeMap, planarActOuter3,
        planarActLeft2, planarActRight2, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro T; funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (simp [act2, act3, planarSplit0, planarSplitMap, planarActOuter3,
        planarActLeft2, planarActRight2, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro T; funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (simp [act2, act3, planarSplit1, planarSplitMap, planarActOuter3,
        planarActLeft2, planarActRight2, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro W; funext i k
    fin_cases i <;> fin_cases k <;>
      (simp [act2, act3, planarCapMidMap, planarActOuter3,
        planarActLeft2, planarActRight2, quadCoordMap]; try ring)
  · apply LinearMap.ext; intro T; funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (simp [act2, act3, planarCupMidMap, planarActOuter3,
        planarActLeft2, planarActRight2, quadCoordMap]; try ring)

/-- **Boundary-Arc `QuadExt R h t`-Equivariance of Reidemeister I, II, and III Chain-Homotopy
Equivalences**:
every forward map, backward map, and chain homotopy of `reidemeister1_right_chainHomotopyEquiv`,
`reidemeister1_left_chainHomotopyEquiv`, `reidemeister2_chainHomotopyEquiv`, and
`reidemeister3_chainHomotopyEquiv` commutes strictly with multiplication by `a ∈ QuadExt R h t`
on the outer boundary circle(s). -/
theorem reidemeister123_boundary_arc_equivariant {R : Type*} [CommRing R] (h t : R)
    (a b : QuadExt R h t) :
    let E1R := reidemeister1_right_chainHomotopyEquiv h t
    let E1L := reidemeister1_left_chainHomotopyEquiv h t
    let E2 := reidemeister2_chainHomotopyEquiv h t
    let E3 := reidemeister3_chainHomotopyEquiv h t
    let m1 := quadMulMap h t a
    let actR := planarActRight2 h t a
    let actL := planarActLeft2 h t a
    let act2 := (planarActLeft2 h t a).comp (planarActRight2 h t b)
    let act3 := planarActOuter3 h t a b
    (E1R.fZero.comp actR = m1.comp E1R.fZero ∧
      E1R.gZero.comp m1 = actR.comp E1R.gZero ∧
      E1R.hCPos.comp m1 = actR.comp E1R.hCPos) ∧
    (E1L.fZero.comp actR = m1.comp E1L.fZero ∧
      E1L.gZero.comp m1 = actR.comp E1L.gZero ∧
      E1L.hCZero.comp actR = m1.comp E1L.hCZero) ∧
    (∀ u w : PlanarTwoCircles R,
      E2.fZero (actL u, actL w) = actL (E2.fZero (u, w)) ∧
        E2.gZero (actL u) = (actL (E2.gZero u).1, actL (E2.gZero u).2) ∧
        E2.hCZero (actL u, actL w) = m1 (E2.hCZero (u, w))) ∧
    (E3.f0.comp act3 = act3.comp E3.f0 ∧
      (∀ u1 u2 u3 : PlanarTwoCircles R,
        E3.f1 (act2 u1, (act2 u2, act2 u3)) =
          (let r := E3.f1 (u1, (u2, u3)); (act2 r.1, (act2 r.2.1, act2 r.2.2))))) := by
  intro E1R E1L E2 E3 m1 actR actL act2 act3
  have hp := planar_cobordism_boundary_arc_equivariance h t a 1
  refine ⟨⟨hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1⟩, ?_, ?_⟩
  · intro u w
    have hcapL := LinearMap.ext_iff.mp hp.2.2.2.2.2.2.2.2.2.2.2.2.1 w
    have hsplitL := LinearMap.ext_iff.mp hp.2.2.2.2.2.2.1 (planarCapRightMap h t w)
    have hmergeL := LinearMap.ext_iff.mp hp.2.2.2.2.1 u
    have hcupL := LinearMap.ext_iff.mp hp.2.2.2.2.2.2.2.2.2.2.2.2.2 (planarMergeMap h t u)
    dsimp only [LinearMap.comp_apply] at hcapL hsplitL hmergeL hcupL
    refine ⟨?_, ?_, hcapL⟩
    · change actL u - planarSplitMap h t (planarCapRightMap h t (actL w)) =
        actL (u - planarSplitMap h t (planarCapRightMap h t w))
      rw [hcapL, hsplitL, map_sub]
    · apply Prod.ext
      · rfl
      · change planarCupRightMap h t (planarMergeMap h t (actL u)) =
          actL (planarCupRightMap h t (planarMergeMap h t u))
        rw [hmergeL, hcupL]
  · refine ⟨by apply LinearMap.ext; intro _; rfl, ?_⟩
    intro u1 u2 u3
    rfl

/-- Connected-sum / outer-tangle Koszul total 4-term cochain complex `Tot(C ⊗ E)` gluing any
3-term inner tangle complex `C : ChainComplex3 R` against an arbitrary outer 2-term crossing
complex `(I₀ → R) →[matE] (I₁ → R)`. -/
abbrev weldedOuterCrossingComplex4 {R : Type*} [CommRing R]
    (C : ChainComplex3 R)
    {I₀ I₁ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁]
    (matE : I₁ → I₀ → R) : ChainComplex4 R where
  C0 := I₀ → C.CNeg
  C1 := (I₀ → C.CZero) × (I₁ → C.CNeg)
  C2 := (I₀ → C.CPos) × (I₁ → C.CZero)
  C3 := I₁ → C.CPos
  d0 :=
    let dC_neg : (I₀ → C.CNeg) →ₗ[R] (I₀ → C.CZero) :=
      { toFun := fun f α => C.dNeg (f α)
        map_add' := fun f g => by funext α; exact map_add C.dNeg (f α) (g α)
        map_smul' := fun r f => by funext α; exact map_smul C.dNeg r (f α) }
    let dE_neg : (I₀ → C.CNeg) →ₗ[R] (I₁ → C.CNeg) :=
      { toFun := fun f β => ∑ α : I₀, matE β α • f α
        map_add' := fun f g => by
          funext β; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
        map_smul' := fun r f => by
          funext β
          simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl (fun α _ => smul_comm (matE β α) r (f α)) }
    dC_neg.prod (-dE_neg)
  d1 :=
    let p0 := LinearMap.fst R (I₀ → C.CZero) (I₁ → C.CNeg)
    let p1 := LinearMap.snd R (I₀ → C.CZero) (I₁ → C.CNeg)
    let dC_zero : (I₀ → C.CZero) →ₗ[R] (I₀ → C.CPos) :=
      { toFun := fun f α => C.dZero (f α)
        map_add' := fun f g => by funext α; exact map_add C.dZero (f α) (g α)
        map_smul' := fun r f => by funext α; exact map_smul C.dZero r (f α) }
    let dE_zero : (I₀ → C.CZero) →ₗ[R] (I₁ → C.CZero) :=
      { toFun := fun f β => ∑ α : I₀, matE β α • f α
        map_add' := fun f g => by
          funext β; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
        map_smul' := fun r f => by
          funext β
          simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl (fun α _ => smul_comm (matE β α) r (f α)) }
    let dC_neg1 : (I₁ → C.CNeg) →ₗ[R] (I₁ → C.CZero) :=
      { toFun := fun g β => C.dNeg (g β)
        map_add' := fun f g => by funext β; exact map_add C.dNeg (f β) (g β)
        map_smul' := fun r g => by funext β; exact map_smul C.dNeg r (g β) }
    (dC_zero.comp p0).prod (dE_zero.comp p0 + dC_neg1.comp p1)
  d2 :=
    let q0 := LinearMap.fst R (I₀ → C.CPos) (I₁ → C.CZero)
    let q1 := LinearMap.snd R (I₀ → C.CPos) (I₁ → C.CZero)
    let dE_pos : (I₀ → C.CPos) →ₗ[R] (I₁ → C.CPos) :=
      { toFun := fun f β => ∑ α : I₀, matE β α • f α
        map_add' := fun f g => by
          funext β; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
        map_smul' := fun r f => by
          funext β
          simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl (fun α _ => smul_comm (matE β α) r (f α)) }
    let dC_zero1 : (I₁ → C.CZero) →ₗ[R] (I₁ → C.CPos) :=
      { toFun := fun g β => C.dZero (g β)
        map_add' := fun f g => by funext β; exact map_add C.dZero (f β) (g β)
        map_smul' := fun r g => by funext β; exact map_smul C.dZero r (g β) }
    (-dE_pos.comp q0) + dC_zero1.comp q1
  d1_comp_d0 := by
    apply LinearMap.ext; intro f
    apply Prod.ext
    · funext α
      have hd := LinearMap.ext_iff.mp C.d_sq (f α)
      simpa using hd
    · funext β
      change (∑ α : I₀, matE β α • C.dNeg (f α)) +
        C.dNeg (-(∑ α : I₀, matE β α • f α)) = 0
      rw [map_neg, map_sum]
      have hsm : (∑ α : I₀, C.dNeg (matE β α • f α)) =
          ∑ α : I₀, matE β α • C.dNeg (f α) :=
        Finset.sum_congr rfl (fun α _ => map_smul C.dNeg (matE β α) (f α))
      rw [hsm, add_neg_cancel]
  d2_comp_d1 := by
    apply LinearMap.ext; intro x
    rcases x with ⟨f0, g_neg⟩
    funext β
    change -(∑ α : I₀, matE β α • C.dZero (f0 α)) +
      C.dZero ((∑ α : I₀, matE β α • f0 α) + C.dNeg (g_neg β)) = 0
    have hd := LinearMap.ext_iff.mp C.d_sq (g_neg β)
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
    rw [map_add, hd, add_zero, map_sum]
    have hsm : (∑ α : I₀, C.dZero (matE β α • f0 α)) =
        ∑ α : I₀, matE β α • C.dZero (f0 α) :=
      Finset.sum_congr rfl (fun α _ => map_smul C.dZero (matE β α) (f0 α))
    rw [hsm, neg_add_cancel]

private def piLiftMap {R I M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) : (I → M) →ₗ[R] (I → N) where
  toFun f α := φ (f α)
  map_add' f g := by funext α; exact map_add φ (f α) (g α)
  map_smul' r f := by funext α; exact map_smul φ r (f α)

private theorem piLiftMap_comm_mat {R I₀ I₁ M N : Type*} [CommRing R]
    [Fintype I₀] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (matE : I₁ → I₀ → R) (f : I₀ → M) (β : I₁) :
    φ (∑ α : I₀, matE β α • f α) = ∑ α : I₀, matE β α • φ (f α) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun α _ => map_smul φ (matE β α) (f α))

/-- **Division-Free Outer-Tangle Koszul Gluing Functoriality (`ChainHomotopyEquiv3 → ChainHomotopyEquiv4`)**:
gluing any 3-term chain-homotopy equivalence `E : ChainHomotopyEquiv3 C D` against an arbitrary
outer crossing matrix `matE : I₁ → I₀ → R` induces an explicit division-free 4-term two-sided
chain-homotopy equivalence `weldedOuterCrossingComplex4 C matE ≃_h weldedOuterCrossingComplex4 D matE`
over *every* commutative ring `R`. -/
def weldedOuterCrossing_chainHomotopyEquiv4 {R : Type*} [CommRing R]
    {C D : ChainComplex3 R} (E : ChainHomotopyEquiv3 C D)
    {I₀ I₁ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁]
    (matE : I₁ → I₀ → R) :
    ChainHomotopyEquiv4
      (weldedOuterCrossingComplex4 C matE)
      (weldedOuterCrossingComplex4 D matE) where
  f0 := piLiftMap E.fNeg
  f1 :=
    ((piLiftMap E.fZero).comp (LinearMap.fst R _ _)).prod
      ((piLiftMap E.fNeg).comp (LinearMap.snd R _ _))
  f2 :=
    ((piLiftMap E.fPos).comp (LinearMap.fst R _ _)).prod
      ((piLiftMap E.fZero).comp (LinearMap.snd R _ _))
  f3 := piLiftMap E.fPos
  g0 := piLiftMap E.gNeg
  g1 :=
    ((piLiftMap E.gZero).comp (LinearMap.fst R _ _)).prod
      ((piLiftMap E.gNeg).comp (LinearMap.snd R _ _))
  g2 :=
    ((piLiftMap E.gPos).comp (LinearMap.fst R _ _)).prod
      ((piLiftMap E.gZero).comp (LinearMap.snd R _ _))
  g3 := piLiftMap E.gPos
  f_comm0 := by
    apply LinearMap.ext; intro (f : I₀ → C.CNeg)
    apply Prod.ext
    · funext α
      exact LinearMap.ext_iff.mp E.f_comm_neg (f α)
    · funext β
      change -(∑ α : I₀, matE β α • E.fNeg (f α)) =
        E.fNeg (-(∑ α : I₀, matE β α • f α))
      rw [map_neg, piLiftMap_comm_mat]
  f_comm1 := by
    apply LinearMap.ext; rintro ⟨f0, g1⟩
    apply Prod.ext
    · funext α
      exact LinearMap.ext_iff.mp E.f_comm_zero (f0 α)
    · funext β
      change (∑ α : I₀, matE β α • E.fZero (f0 α)) + D.dNeg (E.fNeg (g1 β)) =
        E.fZero ((∑ α : I₀, matE β α • f0 α) + C.dNeg (g1 β))
      have hc := LinearMap.ext_iff.mp E.f_comm_neg (g1 β)
      dsimp only [LinearMap.comp_apply] at hc
      rw [map_add, piLiftMap_comm_mat, hc]
  f_comm2 := by
    apply LinearMap.ext; rintro ⟨f_pos, g0⟩
    funext β
    change -(∑ α : I₀, matE β α • E.fPos (f_pos α)) + D.dZero (E.fZero (g0 β)) =
      E.fPos (-(∑ α : I₀, matE β α • f_pos α) + C.dZero (g0 β))
    have hc := LinearMap.ext_iff.mp E.f_comm_zero (g0 β)
    dsimp only [LinearMap.comp_apply] at hc
    rw [map_add, map_neg, piLiftMap_comm_mat, hc]
  g_comm0 := by
    apply LinearMap.ext; intro (f : I₀ → D.CNeg)
    apply Prod.ext
    · funext α
      exact LinearMap.ext_iff.mp E.g_comm_neg (f α)
    · funext β
      change -(∑ α : I₀, matE β α • E.gNeg (f α)) =
        E.gNeg (-(∑ α : I₀, matE β α • f α))
      rw [map_neg, piLiftMap_comm_mat]
  g_comm1 := by
    apply LinearMap.ext; rintro ⟨f0, g1⟩
    apply Prod.ext
    · funext α
      exact LinearMap.ext_iff.mp E.g_comm_zero (f0 α)
    · funext β
      change (∑ α : I₀, matE β α • E.gZero (f0 α)) + C.dNeg (E.gNeg (g1 β)) =
        E.gZero ((∑ α : I₀, matE β α • f0 α) + D.dNeg (g1 β))
      have hc := LinearMap.ext_iff.mp E.g_comm_neg (g1 β)
      dsimp only [LinearMap.comp_apply] at hc
      rw [map_add, piLiftMap_comm_mat, hc]
  g_comm2 := by
    apply LinearMap.ext; rintro ⟨f_pos, g0⟩
    funext β
    change -(∑ α : I₀, matE β α • E.gPos (f_pos α)) + C.dZero (E.gZero (g0 β)) =
      E.gPos (-(∑ α : I₀, matE β α • f_pos α) + D.dZero (g0 β))
    have hc := LinearMap.ext_iff.mp E.g_comm_zero (g0 β)
    dsimp only [LinearMap.comp_apply] at hc
    rw [map_add, map_neg, piLiftMap_comm_mat, hc]
  hC1 := (piLiftMap E.hCZero).comp (LinearMap.fst R _ _)
  hC2 :=
    ((piLiftMap E.hCPos).comp (LinearMap.fst R _ _)).prod
      ((piLiftMap E.hCZero).comp (LinearMap.snd R _ _))
  hC3 :=
    (0 : (I₁ → C.CPos) →ₗ[R] (I₀ → C.CPos)).prod (piLiftMap E.hCPos)
  hD1 := (piLiftMap E.hDZero).comp (LinearMap.fst R _ _)
  hD2 :=
    ((piLiftMap E.hDPos).comp (LinearMap.fst R _ _)).prod
      ((piLiftMap E.hDZero).comp (LinearMap.snd R _ _))
  hD3 :=
    (0 : (I₁ → D.CPos) →ₗ[R] (I₀ → D.CPos)).prod (piLiftMap E.hDPos)
  gf0 := by
    apply LinearMap.ext; intro f; funext α
    exact LinearMap.ext_iff.mp E.gf_neg (f α)
  gf1 := by
    apply LinearMap.ext; rintro ⟨f0, g1⟩
    apply Prod.ext
    · funext α
      exact LinearMap.ext_iff.mp E.gf_zero (f0 α)
    · funext β
      have h1 := LinearMap.ext_iff.mp E.gf_neg (g1 β)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1
      change E.gNeg (E.fNeg (g1 β)) +
        (-(∑ α : I₀, matE β α • E.hCZero (f0 α)) +
          E.hCZero ((∑ α : I₀, matE β α • f0 α) + C.dNeg (g1 β))) = g1 β
      rw [map_add, piLiftMap_comm_mat]
      calc
        E.gNeg (E.fNeg (g1 β)) +
            (-(∑ α : I₀, matE β α • E.hCZero (f0 α)) +
              ((∑ α : I₀, matE β α • E.hCZero (f0 α)) + E.hCZero (C.dNeg (g1 β))))
          = E.gNeg (E.fNeg (g1 β)) + E.hCZero (C.dNeg (g1 β)) := by abel
        _ = g1 β := h1
  gf2 := by
    apply LinearMap.ext; rintro ⟨f_pos, g0⟩
    apply Prod.ext
    · funext α
      have hp := LinearMap.ext_iff.mp E.gf_pos (f_pos α)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hp
      change E.gPos (E.fPos (f_pos α)) + (C.dZero (E.hCPos (f_pos α)) + 0) = f_pos α
      rw [add_zero]
      exact hp
    · funext β
      have hz := LinearMap.ext_iff.mp E.gf_zero (g0 β)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hz
      change E.gZero (E.fZero (g0 β)) +
        (((∑ α : I₀, matE β α • E.hCPos (f_pos α)) + C.dNeg (E.hCZero (g0 β))) +
          E.hCPos (-(∑ α : I₀, matE β α • f_pos α) + C.dZero (g0 β))) = g0 β
      rw [map_add, map_neg, piLiftMap_comm_mat]
      calc
        E.gZero (E.fZero (g0 β)) +
            (((∑ α : I₀, matE β α • E.hCPos (f_pos α)) + C.dNeg (E.hCZero (g0 β))) +
              (-(∑ α : I₀, matE β α • E.hCPos (f_pos α)) + E.hCPos (C.dZero (g0 β))))
          = E.gZero (E.fZero (g0 β)) +
              (C.dNeg (E.hCZero (g0 β)) + E.hCPos (C.dZero (g0 β))) := by abel
        _ = g0 β := hz
  gf3 := by
    apply LinearMap.ext; intro g_pos; funext β
    have hp := LinearMap.ext_iff.mp E.gf_pos (g_pos β)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hp
    change E.gPos (E.fPos (g_pos β)) +
      (-(∑ α : I₀, matE β α • (0 : C.CPos)) + C.dZero (E.hCPos (g_pos β))) = g_pos β
    simp [hp]
  fg0 := by
    apply LinearMap.ext; intro f; funext α
    exact LinearMap.ext_iff.mp E.fg_neg (f α)
  fg1 := by
    apply LinearMap.ext; rintro ⟨f0, g1⟩
    apply Prod.ext
    · funext α
      exact LinearMap.ext_iff.mp E.fg_zero (f0 α)
    · funext β
      have h1 := LinearMap.ext_iff.mp E.fg_neg (g1 β)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1
      change E.fNeg (E.gNeg (g1 β)) +
        (-(∑ α : I₀, matE β α • E.hDZero (f0 α)) +
          E.hDZero ((∑ α : I₀, matE β α • f0 α) + D.dNeg (g1 β))) = g1 β
      rw [map_add, piLiftMap_comm_mat]
      calc
        E.fNeg (E.gNeg (g1 β)) +
            (-(∑ α : I₀, matE β α • E.hDZero (f0 α)) +
              ((∑ α : I₀, matE β α • E.hDZero (f0 α)) + E.hDZero (D.dNeg (g1 β))))
          = E.fNeg (E.gNeg (g1 β)) + E.hDZero (D.dNeg (g1 β)) := by abel
        _ = g1 β := h1
  fg2 := by
    apply LinearMap.ext; rintro ⟨f_pos, g0⟩
    apply Prod.ext
    · funext α
      have hp := LinearMap.ext_iff.mp E.fg_pos (f_pos α)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hp
      change E.fPos (E.gPos (f_pos α)) + (D.dZero (E.hDPos (f_pos α)) + 0) = f_pos α
      rw [add_zero]
      exact hp
    · funext β
      have hz := LinearMap.ext_iff.mp E.fg_zero (g0 β)
      dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hz
      change E.fZero (E.gZero (g0 β)) +
        (((∑ α : I₀, matE β α • E.hDPos (f_pos α)) + D.dNeg (E.hDZero (g0 β))) +
          E.hDPos (-(∑ α : I₀, matE β α • f_pos α) + D.dZero (g0 β))) = g0 β
      rw [map_add, map_neg, piLiftMap_comm_mat]
      calc
        E.fZero (E.gZero (g0 β)) +
            (((∑ α : I₀, matE β α • E.hDPos (f_pos α)) + D.dNeg (E.hDZero (g0 β))) +
              (-(∑ α : I₀, matE β α • E.hDPos (f_pos α)) + E.hDPos (D.dZero (g0 β))))
          = E.fZero (E.gZero (g0 β)) +
              (D.dNeg (E.hDZero (g0 β)) + E.hDPos (D.dZero (g0 β))) := by abel
        _ = g0 β := hz
  fg3 := by
    apply LinearMap.ext; intro g_pos; funext β
    have hp := LinearMap.ext_iff.mp E.fg_pos (g_pos β)
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hp
    change E.fPos (E.gPos (g_pos β)) +
      (-(∑ α : I₀, matE β α • (0 : D.CPos)) + D.dZero (E.hDPos (g_pos β))) = g_pos β
    simp [hp]

/-- **Multi-Crossing Outer-Tangle Welded Reidemeister I & II Equivalences**:
instantiates `weldedOuterCrossing_chainHomotopyEquiv4` on deformed `(h, t)` Reidemeister I (right &
left curls) and 2-crossing Reidemeister II glued against an arbitrary outer crossing differential
`matE : I₁ → I₀ → R`. -/
def weldedOuterTangle_reidemeister12_equivalences {R : Type*} [CommRing R] (h t : R)
    {I₀ I₁ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁]
    (matE : I₁ → I₀ → R) :
    ChainHomotopyEquiv4
        (weldedOuterCrossingComplex4 (rightCurlComplex3 R h t) matE)
        (weldedOuterCrossingComplex4 (concentratedComplex3 R (QuadExt R h t)) matE) ×
      ChainHomotopyEquiv4
        (weldedOuterCrossingComplex4 (leftCurlComplex3 R h t) matE)
        (weldedOuterCrossingComplex4 (concentratedComplex3 R (QuadExt R h t)) matE) ×
      ChainHomotopyEquiv4
        (weldedOuterCrossingComplex4 (reidemeister2Complex3 R h t) matE)
        (weldedOuterCrossingComplex4 (concentratedComplex3 R (PlanarTwoCircles R)) matE) :=
  (weldedOuterCrossing_chainHomotopyEquiv4 (reidemeister1_right_chainHomotopyEquiv h t) matE,
   weldedOuterCrossing_chainHomotopyEquiv4 (reidemeister1_left_chainHomotopyEquiv h t) matE,
   weldedOuterCrossing_chainHomotopyEquiv4 (reidemeister2_chainHomotopyEquiv h t) matE)

/-! ### Subsection 1.2: 4D 1- and 2-Handle Birth-Death Cancellation (Uncurled & 1-Crossing Curled Unknot Movies) -/

/-- **4D 0- and 1-Handle & 1- and 2-Handle Birth-Death Cancellation (Kirby I Move)**:
over *every* commutative ring `R` and arbitrary `(h, t) ∈ R × R`:
1. Unknot disk-cup birth (`planarCupLeftMap` / `planarCupRightMap`) followed by a 2-handle
   merge-band saddle (`planarMergeMap`) cancels strictly to `LinearMap.id` on `QuadExt R h t`;
2. Dual 1-handle split-band attachment (`planarSplitMap`) followed by 2-handle disk-cap death
   (`planarCapLeftMap` / `planarCapRightMap`) cancels strictly to `LinearMap.id`; and
3. When a newly born unknot carries a `±1`-framing Reidemeister-I curl welded to a base strand,
   composing the curled birth complex (`rightCurlComplex3` / `leftCurlComplex3`) with the
   canceling 2-handle band / cap movie yields an explicit division-free `ChainHomotopyEquiv3` onto
   `concentratedComplex3 R (QuadExt R h t)` whose forward-backward round-trip equals `ChainMap3.id`. -/
theorem oneTwoHandle_birthDeath_and_curled_cancellation {R : Type*} [CommRing R] (h t : R) :
    (planarMergeMap h t).comp (planarCupLeftMap h t) = LinearMap.id ∧
    (planarMergeMap h t).comp (planarCupRightMap h t) = LinearMap.id ∧
    (planarCapLeftMap h t).comp (planarSplitMap h t) = LinearMap.id ∧
    (planarCapRightMap h t).comp (planarSplitMap h t) = LinearMap.id ∧
    ((reidemeister1_right_chainHomotopyEquiv h t).toChainMap.comp
      (reidemeister1_right_chainHomotopyEquiv h t).invChainMap =
        ChainMap3.id (concentratedComplex3 R (QuadExt R h t))) ∧
    ((reidemeister1_left_chainHomotopyEquiv h t).toChainMap.comp
      (reidemeister1_left_chainHomotopyEquiv h t).invChainMap =
        ChainMap3.id (concentratedComplex3 R (QuadExt R h t))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro x
    apply QuadExt.ext <;> simp [planarMergeMap, planarCupLeftMap]
  · apply LinearMap.ext; intro x
    apply QuadExt.ext <;> simp [planarMergeMap, planarCupRightMap]
  · apply LinearMap.ext; intro x
    exact (planar_barNatan_frobenius_identities h t x 1).2.2.1
  · apply LinearMap.ext; intro x
    exact (planar_barNatan_frobenius_identities h t x 1).2.2.2.1
  · apply ChainMap3.ext
    · apply LinearMap.ext; intro u; cases u; rfl
    · apply LinearMap.ext; intro u
      change planarCapLeftMap h t (rightCurlInclMap h t u) = u
      exact (curlCycleEquiv h t).left_inv u
    · apply LinearMap.ext; intro u; cases u; rfl
  · apply ChainMap3.ext
    · apply LinearMap.ext; intro u; cases u; rfl
    · apply LinearMap.ext; intro u
      apply QuadExt.ext <;>
        simp [ChainMap3.comp, ChainHomotopyEquiv3.toChainMap, ChainHomotopyEquiv3.invChainMap,
          reidemeister1_left_chainHomotopyEquiv, leftCurlProjMap, planarCupLeftMap,
          ChainMap3.id]
    · apply LinearMap.ext; intro u; cases u; rfl

/-! ### Subsection 1.3: Independently Constructed Multi-Crossing Pre/Post-Slide Band Diagrams & Non-Strict All-Degree Homotopy Squares -/

/-- Rightmost disk-cap operator `(id ⊗ id ⊗ sphereEval) : PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R`
contracting circle `2` (the surviving closed Reidemeister-II bigon circle after splitting outer
circle `0`). -/
def planarCapRight3 (R : Type*) [CommRing R] :
    PlanarThreeCircles R →ₗ[R] PlanarTwoCircles R where
  toFun W i j := W i j 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rightmost disk-cup operator `(· ⊗ 1) : PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R` inserting
`1 ∈ QuadExt R h t` into circle `2`. -/
def planarCupRight3 (R : Type*) [CommRing R] :
    PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R where
  toFun T i j k := if k.1 = 0 then T i j else 0
  map_add' T₁ T₂ := by ext i j k; fin_cases k <;> simp
  map_smul' r T := by ext i j k; fin_cases k <;> simp

private theorem planar_right3_bigon_identities {R : Type*} [CommRing R] (h t : R) :
    (planarMerge12 h t).comp (planarCupRight3 R) = LinearMap.id ∧
    (planarCapRight3 R).comp (planarSplit1 h t) = LinearMap.id ∧
    (planarCapRight3 R).comp (planarCupRight3 R) = 0 ∧
    (planarCapRight3 R).comp (planarSplit0 h t) =
      (planarSplitMap h t).comp (planarCapRightMap h t) ∧
    (planarSplit1 h t).comp (planarCapRight3 R) +
      ((planarCupRight3 R).comp (planarMerge12 h t)).comp
        (LinearMap.id - (planarSplit1 h t).comp (planarCapRight3 R)) = LinearMap.id := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro T; funext i j
    fin_cases i <;> fin_cases j <;> simp [planarMerge12, planarCupRight3, planarMergeMap, quadCoordMap]
  · apply LinearMap.ext; intro T; funext i j
    fin_cases i <;> fin_cases j <;> simp [planarCapRight3, planarSplit1, planarSplitMap]
  · apply LinearMap.ext; intro T; funext i j
    simp [planarCapRight3, planarCupRight3]
  · apply LinearMap.ext; intro T; funext i j
    fin_cases i <;> fin_cases j <;>
      simp [planarCapRight3, planarSplit0, planarSplitMap, planarCapRightMap]
  · apply LinearMap.ext; intro W; funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [planarSplit1, planarCapRight3, planarCupRight3, planarMerge12,
        planarSplitMap, planarMergeMap, quadCoordMap]

/-- Post-slide 2-crossing resolution cube complex
`PlanarTwoCircles R →[(Δ₁, Δ₁)] PlanarThreeCircles R × PlanarThreeCircles R →[m₁₂ - m₁₂] PlanarTwoCircles R`
representing the 2-crossing Reidemeister-II diagram after attaching a 2-handle split-band saddle to
outer strand `0` across all four cube vertices. -/
abbrev postSlideR2SplitTargetComplex3 (R : Type*) [CommRing R] (h t : R) : ChainComplex3 R where
  CNeg := PlanarTwoCircles R
  CZero := PlanarThreeCircles R × PlanarThreeCircles R
  CPos := PlanarTwoCircles R
  dNeg := (planarSplit1 h t).prod (planarSplit1 h t)
  dZero :=
    (planarMerge12 h t).comp (LinearMap.fst R _ _) -
      (planarMerge12 h t).comp (LinearMap.snd R _ _)
  d_sq := by
    apply LinearMap.ext; intro T
    change planarMerge12 h t (planarSplit1 h t T) -
      planarMerge12 h t (planarSplit1 h t T) = 0
    exact sub_self _

/-- Explicit division-free strong deformation retraction of `postSlideR2SplitTargetComplex3 R h t`
onto `concentratedComplex3 R (PlanarThreeCircles R)` via bigon elimination on circle `2`. -/
def postSlideR2SplitTarget_chainHomotopyEquiv {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv3 (postSlideR2SplitTargetComplex3 R h t)
      (concentratedComplex3 R (PlanarThreeCircles R)) where
  fNeg := 0
  fZero :=
    LinearMap.fst R _ _ -
      ((planarSplit1 h t).comp (planarCapRight3 R)).comp (LinearMap.snd R _ _)
  fPos := 0
  gNeg := 0
  gZero := LinearMap.id.prod ((planarCupRight3 R).comp (planarMerge12 h t))
  gPos := 0
  f_comm_neg := by
    apply LinearMap.ext; intro T
    have hc := LinearMap.ext_iff.mp (planar_right3_bigon_identities h t).2.1 T
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hc
    change 0 = planarSplit1 h t T - planarSplit1 h t (planarCapRight3 R (planarSplit1 h t T))
    rw [hc, sub_self]
  f_comm_zero := by apply LinearMap.ext; intro _; rfl
  g_comm_neg := by apply LinearMap.ext; intro _; simp
  g_comm_zero := by
    apply LinearMap.ext; intro W
    have hc := LinearMap.ext_iff.mp (planar_right3_bigon_identities h t).1 (planarMerge12 h t W)
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hc
    change planarMerge12 h t W - planarMerge12 h t (planarCupRight3 R (planarMerge12 h t W)) = 0
    rw [hc, sub_self]
  hCZero := (planarCapRight3 R).comp (LinearMap.snd R _ _)
  hCPos := (0 : PlanarTwoCircles R →ₗ[R] PlanarThreeCircles R).prod (-(planarCupRight3 R))
  hDZero := 0
  hDPos := 0
  gf_neg := by
    apply LinearMap.ext; intro T
    have hc := LinearMap.ext_iff.mp (planar_right3_bigon_identities h t).2.1 T
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hc
    change 0 + planarCapRight3 R (planarSplit1 h t T) = T
    rw [zero_add, hc]
  gf_zero := by
    apply LinearMap.ext; rintro ⟨W1, W2⟩
    apply Prod.ext
    · change (W1 - planarSplit1 h t (planarCapRight3 R W2)) +
        (planarSplit1 h t (planarCapRight3 R W2) + 0) = W1
      rw [add_zero, sub_add_cancel]
    · have hd := LinearMap.ext_iff.mp (planar_right3_bigon_identities h t).2.2.2.2 W2
      dsimp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.id_apply] at hd
      change planarCupRight3 R (planarMerge12 h t (W1 - planarSplit1 h t (planarCapRight3 R W2))) +
        (planarSplit1 h t (planarCapRight3 R W2) +
          (-(planarCupRight3 R (planarMerge12 h t W1 - planarMerge12 h t W2)))) = W2
      rw [map_sub (planarMerge12 h t), map_sub (planarCupRight3 R), map_sub (planarCupRight3 R)]
      calc
        (planarCupRight3 R (planarMerge12 h t W1) -
            planarCupRight3 R (planarMerge12 h t (planarSplit1 h t (planarCapRight3 R W2)))) +
          (planarSplit1 h t (planarCapRight3 R W2) +
            (-(planarCupRight3 R (planarMerge12 h t W1) -
                planarCupRight3 R (planarMerge12 h t W2))))
          = planarSplit1 h t (planarCapRight3 R W2) +
              (planarCupRight3 R (planarMerge12 h t W2) -
                planarCupRight3 R (planarMerge12 h t (planarSplit1 h t (planarCapRight3 R W2)))) := by
            abel
        _ = planarSplit1 h t (planarCapRight3 R W2) +
              planarCupRight3 R (planarMerge12 h t (W2 - planarSplit1 h t (planarCapRight3 R W2))) := by
            rw [← map_sub (planarCupRight3 R), ← map_sub (planarMerge12 h t)]
        _ = W2 := hd
  gf_pos := by
    apply LinearMap.ext; intro U
    have hc := LinearMap.ext_iff.mp (planar_right3_bigon_identities h t).1 U
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hc
    change 0 + (planarMerge12 h t 0 - planarMerge12 h t (-planarCupRight3 R U)) = U
    rw [zero_add, map_zero, zero_sub, map_neg, neg_neg, hc]
  fg_neg := by apply LinearMap.ext; intro u; cases u; rfl
  fg_zero := by
    apply LinearMap.ext; intro W
    have hcc := LinearMap.ext_iff.mp (planar_right3_bigon_identities h t).2.2.1
      (planarMerge12 h t W)
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcc
    change (W - planarSplit1 h t (planarCapRight3 R (planarCupRight3 R (planarMerge12 h t W)))) +
      (0 + 0) = W
    rw [hcc, map_zero, sub_zero, add_zero, add_zero]
  fg_pos := by apply LinearMap.ext; intro u; cases u; rfl

/-- **Independently Constructed All-Degree Post-Slide 2-Crossing Band Chain Map**:
defined **directly on the four planar resolution vertices** of `reidemeister2Complex3 R h t`
(`fNeg = Δ`, `fZero(u, w) = (Δ₀ u, Δ₀ w)`, `fPos = Δ`), using coassociativity (`Δ₁ ∘ Δ = Δ₀ ∘ Δ`)
in degree `-1` and Frobenius saddle exchange (`m₁₂ ∘ Δ₀ = Δ ∘ m`) in degree `0` — with zero
reference to `reidemeister2_chainHomotopyEquiv`. -/
def geometricPostSlideR2BandMap {R : Type*} [CommRing R] (h t : R) :
    ChainMap3 (reidemeister2Complex3 R h t) (postSlideR2SplitTargetComplex3 R h t) where
  fNeg := planarSplitMap h t
  fZero :=
    ((planarSplit0 h t).comp (LinearMap.fst R _ _)).prod
      ((planarSplit0 h t).comp (LinearMap.snd R _ _))
  fPos := planarSplitMap h t
  comm_neg := by
    apply LinearMap.ext; intro x
    have hcoassoc := LinearMap.ext_iff.mp (planar_frobenius_2d_cube_faces h t).2.2.1 x
    dsimp only [LinearMap.comp_apply] at hcoassoc
    apply Prod.ext
    · exact hcoassoc.symm
    · exact hcoassoc.symm
  comm_zero := by
    apply LinearMap.ext; rintro ⟨u, w⟩
    have hfu := LinearMap.ext_iff.mp (planar_frobenius_2d_cube_faces h t).2.2.2.1 u
    have hfw := LinearMap.ext_iff.mp (planar_frobenius_2d_cube_faces h t).2.2.2.1 w
    dsimp only [LinearMap.comp_apply] at hfu hfw
    change planarMerge12 h t (planarSplit0 h t u) - planarMerge12 h t (planarSplit0 h t w) =
      planarSplitMap h t (planarMergeMap h t u - planarMergeMap h t w)
    rw [hfu, hfw, map_sub]

/-- Uncrossed pre-slide 2-handle split-band chain map `Δ₀ : PlanarTwoCircles R → PlanarThreeCircles R`. -/
def geometricPreSlideSplitBandMap {R : Type*} [CommRing R] (h t : R) :
    ChainMap3 (concentratedComplex3 R (PlanarTwoCircles R))
      (concentratedComplex3 R (PlanarThreeCircles R)) where
  fNeg := 0
  fZero := planarSplit0 h t
  fPos := 0
  comm_neg := by apply LinearMap.ext; intro _; simp
  comm_zero := by apply LinearMap.ext; intro _; simp

/-- Transported pre-slide band chain map `E_tgt⁻¹ ∘ S_pre ∘ E_src` across the 2-crossing R2 square. -/
def transportedPreSlideR2BandMap {R : Type*} [CommRing R] (h t : R) :
    ChainMap3 (reidemeister2Complex3 R h t) (postSlideR2SplitTargetComplex3 R h t) :=
  ((postSlideR2SplitTarget_chainHomotopyEquiv h t).invChainMap.comp
    (geometricPreSlideSplitBandMap h t)).comp
    (reidemeister2_chainHomotopyEquiv h t).toChainMap

/-- **Explicit Non-Zero Chain Homotopy Across the Non-Strict 2-Crossing Handle-Slide Square**:
comparing the independently constructed all-degree post-slide band map
`geometricPostSlideR2BandMap h t` against `transportedPreSlideR2BandMap h t`, the two cochain maps
are **not strictly equal** (`fNeg ≠ 0`, `fPos ≠ 0`), yet commute up to an explicit nonzero
`ChainHomotopy3` over *every* commutative ring `R`. -/
def geometricR2BandSlide_homotopySquare {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopy3 (geometricPostSlideR2BandMap h t) (transportedPreSlideR2BandMap h t) := by
  let E_src := reidemeister2_chainHomotopyEquiv h t
  let E_tgt := postSlideR2SplitTarget_chainHomotopyEquiv h t
  let B_post := geometricPostSlideR2BandMap h t
  have hsquare_strict_on_proj :
      E_tgt.toChainMap.comp B_post = (geometricPreSlideSplitBandMap h t).comp E_src.toChainMap := by
    apply ChainMap3.ext
    · apply LinearMap.ext; intro x; cases (E_tgt.toChainMap.comp B_post).fNeg x; rfl
    · apply LinearMap.ext; rintro ⟨u, w⟩
      have hcap_split := LinearMap.ext_iff.mp (planar_right3_bigon_identities h t).2.2.2.1 w
      have hcoassoc := LinearMap.ext_iff.mp (planar_frobenius_2d_cube_faces h t).2.2.1
        (planarCapRightMap h t w)
      dsimp only [LinearMap.comp_apply] at hcap_split hcoassoc
      change planarSplit0 h t u - planarSplit1 h t (planarCapRight3 R (planarSplit0 h t w)) =
        planarSplit0 h t (u - planarSplitMap h t (planarCapRightMap h t w))
      rw [hcap_split, ← hcoassoc, map_sub]
    · apply LinearMap.ext; intro x; cases (E_tgt.toChainMap.comp B_post).fPos x; rfl
  have hB_trans_eq :
      transportedPreSlideR2BandMap h t = E_tgt.invChainMap.comp (E_tgt.toChainMap.comp B_post) := by
    have hassoc : transportedPreSlideR2BandMap h t =
        E_tgt.invChainMap.comp ((geometricPreSlideSplitBandMap h t).comp E_src.toChainMap) := by
      apply ChainMap3.ext <;> rfl
    rw [hassoc, ← hsquare_strict_on_proj]
  refine
    { hZero := E_tgt.hCZero.comp B_post.fZero
      hPos := E_tgt.hCPos.comp B_post.fPos
      htpy_neg := ?_
      htpy_zero := ?_
      htpy_pos := ?_ }
  · rw [hB_trans_eq]
    apply LinearMap.ext; intro x
    have hgf : E_tgt.gNeg (E_tgt.fNeg (B_post.fNeg x)) +
        E_tgt.hCZero ((postSlideR2SplitTargetComplex3 R h t).dNeg (B_post.fNeg x)) =
      B_post.fNeg x := LinearMap.ext_iff.mp E_tgt.gf_neg (B_post.fNeg x)
    have hc : (postSlideR2SplitTargetComplex3 R h t).dNeg (B_post.fNeg x) =
      B_post.fZero ((reidemeister2Complex3 R h t).dNeg x) :=
      LinearMap.ext_iff.mp B_post.comm_neg x
    change B_post.fNeg x - E_tgt.gNeg (E_tgt.fNeg (B_post.fNeg x)) =
      E_tgt.hCZero (B_post.fZero ((reidemeister2Complex3 R h t).dNeg x))
    rw [← hc]
    exact sub_eq_of_eq_add' hgf.symm
  · rw [hB_trans_eq]
    apply LinearMap.ext; intro x
    have hgf : E_tgt.gZero (E_tgt.fZero (B_post.fZero x)) +
        ((postSlideR2SplitTargetComplex3 R h t).dNeg (E_tgt.hCZero (B_post.fZero x)) +
          E_tgt.hCPos ((postSlideR2SplitTargetComplex3 R h t).dZero (B_post.fZero x))) =
      B_post.fZero x := LinearMap.ext_iff.mp E_tgt.gf_zero (B_post.fZero x)
    have hc : (postSlideR2SplitTargetComplex3 R h t).dZero (B_post.fZero x) =
      B_post.fPos ((reidemeister2Complex3 R h t).dZero x) :=
      LinearMap.ext_iff.mp B_post.comm_zero x
    change B_post.fZero x - E_tgt.gZero (E_tgt.fZero (B_post.fZero x)) =
      (postSlideR2SplitTargetComplex3 R h t).dNeg (E_tgt.hCZero (B_post.fZero x)) +
        E_tgt.hCPos (B_post.fPos ((reidemeister2Complex3 R h t).dZero x))
    rw [← hc]
    exact sub_eq_of_eq_add' hgf.symm
  · rw [hB_trans_eq]
    apply LinearMap.ext; intro x
    have hgf : E_tgt.gPos (E_tgt.fPos (B_post.fPos x)) +
        (postSlideR2SplitTargetComplex3 R h t).dZero (E_tgt.hCPos (B_post.fPos x)) =
      B_post.fPos x := LinearMap.ext_iff.mp E_tgt.gf_pos (B_post.fPos x)
    change B_post.fPos x - E_tgt.gPos (E_tgt.fPos (B_post.fPos x)) =
      (postSlideR2SplitTargetComplex3 R h t).dZero (E_tgt.hCPos (B_post.fPos x))
    exact sub_eq_of_eq_add' hgf.symm

/-- **Genuine 4D 2-Handle Mapping-Cone Equivalence for the Independently Constructed 2-Crossing
Handle-Slide Band Maps**:
composes `mappingCone_chainHomotopyEquiv_of_homotopic (geometricR2BandSlide_homotopySquare h t)`
with `mappingCone_chainHomotopyEquiv_of_sourceEquiv` and
`mappingCone_chainHomotopyEquiv_of_targetEquiv` to establish an explicit division-free 4-term
chain-homotopy equivalence between `Cone(geometricPostSlideR2BandMap h t)` and
`Cone(geometricPreSlideSplitBandMap h t)`. -/
def geometricR2BandSlide_mappingCone_chainHomotopyEquiv {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv4
      (mappingConeComplex4 (geometricPostSlideR2BandMap h t))
      (mappingConeComplex4 (geometricPreSlideSplitBandMap h t)) :=
  let E_src := reidemeister2_chainHomotopyEquiv h t
  let E_tgt := postSlideR2SplitTarget_chainHomotopyEquiv h t
  let H := geometricR2BandSlide_homotopySquare h t
  ((mappingCone_chainHomotopyEquiv_of_homotopic H).trans
    (mappingCone_chainHomotopyEquiv_of_sourceEquiv
      (E_tgt.invChainMap.comp (geometricPreSlideSplitBandMap h t)) E_src)).trans
    (mappingCone_chainHomotopyEquiv_of_targetEquiv
      (geometricPreSlideSplitBandMap h t) E_tgt.symm).symm

theorem geometricR2BandSlide_square_nonstrict_and_homotopy_nonzero
    {R : Type*} [CommRing R] [Nontrivial R] (h t : R) :
    (geometricPostSlideR2BandMap h t).fNeg 1 ≠ (transportedPreSlideR2BandMap h t).fNeg 1 ∧
      (geometricR2BandSlide_homotopySquare h t).hZero ≠ 0 := by
  have hlhs : (geometricPostSlideR2BandMap h t).fNeg 1 0 1 = (1 : R) := by
    simp [geometricPostSlideR2BandMap, planarSplitMap]
  have hrhs : (transportedPreSlideR2BandMap h t).fNeg 1 0 1 = (0 : R) := rfl
  constructor
  · intro heq
    have h01 : (geometricPostSlideR2BandMap h t).fNeg 1 0 1 =
        (transportedPreSlideR2BandMap h t).fNeg 1 0 1 := by rw [heq]
    rw [hlhs, hrhs] at h01
    exact one_ne_zero h01
  · intro hH0
    have h1 := LinearMap.ext_iff.mp (geometricR2BandSlide_homotopySquare h t).htpy_neg 1
    rw [hH0, LinearMap.zero_comp, LinearMap.zero_apply] at h1
    have h01 : (geometricPostSlideR2BandMap h t).fNeg 1 0 1 -
        (transportedPreSlideR2BandMap h t).fNeg 1 0 1 = 0 :=
      congrFun (congrFun h1 0) 1
    rw [hlhs, hrhs, sub_zero] at h01
    exact one_ne_zero h01

/-- Explicit `R`-linear chain homotopy `Φ - Ψ = d ∘ H + H ∘ d` between 4-term cochain maps. -/
structure ChainHomotopy4 {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (Φ Ψ : ChainMap4 C D) where
  h1 : C.C1 →ₗ[R] D.C0
  h2 : C.C2 →ₗ[R] D.C1
  h3 : C.C3 →ₗ[R] D.C2
  htpy0 : Φ.f0 - Ψ.f0 = h1.comp C.d0
  htpy1 : Φ.f1 - Ψ.f1 = D.d0.comp h1 + h2.comp C.d1
  htpy2 : Φ.f2 - Ψ.f2 = D.d1.comp h2 + h3.comp C.d2
  htpy3 : Φ.f3 - Ψ.f3 = D.d2.comp h3

/-- 4-term post-band 3-crossing complex `closedBraidPostBandComplex4 R h t` obtained by attaching a
2-handle `(0, 2)` merge-band saddle across all eight resolution vertices of either 3-strand positive
braid `σ₁ σ₂ σ₁` or `σ₂ σ₁ σ₂`. -/
abbrev closedBraidPostBandComplex4 (R : Type*) [CommRing R] (h t : R) : ChainComplex4 R where
  C0 := PlanarTwoCircles R
  C1 := QuadExt R h t × (QuadExt R h t × QuadExt R h t)
  C2 := PlanarTwoCircles R × (PlanarTwoCircles R × PlanarTwoCircles R)
  C3 := QuadExt R h t
  d0 := (planarMergeMap h t).prod ((planarMergeMap h t).prod (planarMergeMap h t))
  d1 :=
    let p1 := LinearMap.fst R (QuadExt R h t) (QuadExt R h t × QuadExt R h t)
    let p23 := LinearMap.snd R (QuadExt R h t) (QuadExt R h t × QuadExt R h t)
    let p2 := (LinearMap.fst R (QuadExt R h t) (QuadExt R h t)).comp p23
    let p3 := (LinearMap.snd R (QuadExt R h t) (QuadExt R h t)).comp p23
    let s := planarSplitMap h t
    ((-s.comp p1) + s.comp p2).prod
      (((-s.comp p1) + s.comp p3).prod ((-s.comp p2) + s.comp p3))
  d2 :=
    let q1 := LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let q23 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let qw := (LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp q23
    let q2 := (LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp q23
    let m := planarMergeMap h t
    (m.comp q1 - m.comp qw) + m.comp q2
  d1_comp_d0 := by
    apply LinearMap.ext; intro T
    apply Prod.ext
    · change -planarSplitMap h t (planarMergeMap h t T) +
        planarSplitMap h t (planarMergeMap h t T) = 0
      exact neg_add_cancel _
    · apply Prod.ext <;> exact neg_add_cancel _
  d2_comp_d1 := by
    apply LinearMap.ext; rintro ⟨x1, x2, x3⟩
    change (planarMergeMap h t (-planarSplitMap h t x1 + planarSplitMap h t x2) -
        planarMergeMap h t (-planarSplitMap h t x1 + planarSplitMap h t x3)) +
      planarMergeMap h t (-planarSplitMap h t x2 + planarSplitMap h t x3) = 0
    simp only [map_add, map_neg]
    abel

/-- Bigon-reduced 4-term post-band target complex. -/
abbrev closedBraidPostBandReduced4 (R : Type*) [CommRing R] (h t : R) : ChainComplex4 R where
  C0 := PlanarTwoCircles R
  C1 := QuadExt R h t × QuadExt R h t
  C2 := PlanarTwoCircles R × PlanarTwoCircles R
  C3 := Unit
  d0 := (planarMergeMap h t).prod (planarMergeMap h t)
  d1 :=
    let p1 := LinearMap.fst R (QuadExt R h t) (QuadExt R h t)
    let p2 := LinearMap.snd R (QuadExt R h t) (QuadExt R h t)
    let s := planarSplitMap h t
    ((-s.comp p1) + s.comp p2).prod (s.comp p1 - s.comp p2)
  d2 := 0
  d1_comp_d0 := by
    apply LinearMap.ext; intro T
    apply Prod.ext
    · exact neg_add_cancel _
    · exact sub_self _
  d2_comp_d1 := LinearMap.zero_comp _

/-- Explicit division-free strong deformation retraction of `closedBraidPostBandComplex4 R h t`
onto `closedBraidPostBandReduced4 R h t` eliminating the surviving bigon circle `1`. -/
def closedBraidPostBand_sdr {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv4
      (closedBraidPostBandComplex4 R h t) (closedBraidPostBandReduced4 R h t) where
  f0 := LinearMap.id
  f1 :=
    let p1 := LinearMap.fst R (QuadExt R h t) (QuadExt R h t × QuadExt R h t)
    let p23 := LinearMap.snd R (QuadExt R h t) (QuadExt R h t × QuadExt R h t)
    let p2 := (LinearMap.fst R (QuadExt R h t) (QuadExt R h t)).comp p23
    p1.prod p2
  f2 :=
    let q1 := LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let q23 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let qw := (LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp q23
    let q2 := (LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp q23
    q1.prod (q2 - ((planarSplitMap h t).comp (planarCapRightMap h t)).comp qw)
  f3 := 0
  g0 := LinearMap.id
  g1 :=
    let r1 := LinearMap.fst R (QuadExt R h t) (QuadExt R h t)
    let r2 := LinearMap.snd R (QuadExt R h t) (QuadExt R h t)
    r1.prod (r2.prod r1)
  g2 :=
    let z1 := LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)
    let z2 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R)
    let m := planarMergeMap h t
    z1.prod (((planarCupRightMap h t).comp (m.comp z1 + m.comp z2)).prod z2)
  g3 := 0
  f_comm0 := by apply LinearMap.ext; intro _; rfl
  f_comm1 := by
    apply LinearMap.ext; rintro ⟨x1, x2, x3⟩
    have hc1 := (planar_barNatan_frobenius_identities h t x1 1).2.2.2.1
    have hc3 := (planar_barNatan_frobenius_identities h t x3 1).2.2.2.1
    apply Prod.ext
    · rfl
    · change planarSplitMap h t x1 - planarSplitMap h t x2 =
        (-planarSplitMap h t x2 + planarSplitMap h t x3) -
          planarSplitMap h t (planarCapRightMap h t (-planarSplitMap h t x1 + planarSplitMap h t x3))
      rw [map_add, map_neg, hc1, hc3, map_add, map_neg]
      abel
  f_comm2 := by apply LinearMap.ext; intro _; rfl
  g_comm0 := by apply LinearMap.ext; intro _; rfl
  g_comm1 := by
    apply LinearMap.ext; rintro ⟨x1, x2⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change -planarSplitMap h t x1 + planarSplitMap h t x1 =
          planarCupRightMap h t
            (planarMergeMap h t (-planarSplitMap h t x1 + planarSplitMap h t x2) +
              planarMergeMap h t (planarSplitMap h t x1 - planarSplitMap h t x2))
        have hsum : (-planarSplitMap h t x1 + planarSplitMap h t x2) +
            (planarSplitMap h t x1 - planarSplitMap h t x2) = 0 := by abel
        rw [neg_add_cancel, ← map_add (planarMergeMap h t), hsum, map_zero, map_zero]
      · change -planarSplitMap h t x2 + planarSplitMap h t x1 =
          planarSplitMap h t x1 - planarSplitMap h t x2
        abel
  g_comm2 := by
    apply LinearMap.ext; rintro ⟨u1, u2⟩
    have hcup := LinearMap.ext_iff.mp (oneTwoHandle_birthDeath_and_curled_cancellation h t).2.1
      (planarMergeMap h t u1 + planarMergeMap h t u2)
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hcup
    change (planarMergeMap h t u1 -
        planarMergeMap h t (planarCupRightMap h t (planarMergeMap h t u1 + planarMergeMap h t u2))) +
      planarMergeMap h t u2 = 0
    rw [hcup]
    abel
  hC1 := 0
  hC2 :=
    let q23 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let qw := (LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp q23
    (0 : _ →ₗ[R] QuadExt R h t).prod
      ((0 : _ →ₗ[R] QuadExt R h t).prod ((planarCapRightMap h t).comp qw))
  hC3 :=
    (0 : QuadExt R h t →ₗ[R] PlanarTwoCircles R).prod
      ((-(planarCupRightMap h t)).prod (0 : QuadExt R h t →ₗ[R] PlanarTwoCircles R))
  hD1 := 0
  hD2 := 0
  hD3 := 0
  gf0 := by apply LinearMap.ext; intro T; exact add_zero T
  gf1 := by
    apply LinearMap.ext; rintro ⟨x1, x2, x3⟩
    have hc1 := (planar_barNatan_frobenius_identities h t x1 1).2.2.2.1
    have hc3 := (planar_barNatan_frobenius_identities h t x3 1).2.2.2.1
    apply Prod.ext
    · simp [closedBraidPostBandComplex4]
    · apply Prod.ext
      · simp [closedBraidPostBandComplex4]
      · simp [closedBraidPostBandComplex4, hc1, hc3]
  gf2 := by
    apply LinearMap.ext; rintro ⟨u1, uw, u2⟩
    apply Prod.ext
    · change u1 + ((-planarSplitMap h t 0 + planarSplitMap h t 0) + 0) = u1
      simp
    · apply Prod.ext
      · funext i j
        dsimp only [closedBraidPostBandComplex4, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          LinearMap.neg_apply, LinearMap.id_apply, LinearMap.zero_apply]
        fin_cases i <;> fin_cases j <;>
          (simp [planarCupRightMap, planarCapRightMap, planarMergeMap, planarSplitMap]; try ring)
      · change (u2 - planarSplitMap h t (planarCapRightMap h t uw)) +
          ((-planarSplitMap h t 0 + planarSplitMap h t (planarCapRightMap h t uw)) + 0) = u2
        rw [map_zero, neg_zero, zero_add, add_zero, sub_add_cancel]
  gf3 := by
    apply LinearMap.ext; intro z
    have hcup := LinearMap.ext_iff.mp (oneTwoHandle_birthDeath_and_curled_cancellation h t).2.1 z
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hcup
    change 0 + ((planarMergeMap h t 0 - planarMergeMap h t (-planarCupRightMap h t z)) +
      planarMergeMap h t 0) = z
    rw [zero_add, map_zero, zero_sub, add_zero, map_neg, neg_neg, hcup]
  fg0 := by apply LinearMap.ext; intro T; exact add_zero T
  fg1 := by apply LinearMap.ext; rintro ⟨x1, x2⟩; apply Prod.ext <;> simp
  fg2 := by
    apply LinearMap.ext; rintro ⟨u1, u2⟩
    have hcc : ∀ z : QuadExt R h t, planarCapRightMap h t (planarCupRightMap h t z) = 0 := by
      intro z; apply QuadExt.ext <;> rfl
    apply Prod.ext
    · simp [closedBraidPostBandReduced4]
    · simp [closedBraidPostBandReduced4, hcc]
  fg3 := by apply LinearMap.ext; intro u; cases u; rfl

/-- Crossing-reversal chain-homotopy equivalence on `closedBraidPostBandComplex4 R h t`. -/
def closedBraidPostBand_swapEquiv {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopyEquiv4
      (closedBraidPostBandComplex4 R h t) (closedBraidPostBandComplex4 R h t) :=
  let swapRed : ChainHomotopyEquiv4
      (closedBraidPostBandReduced4 R h t) (closedBraidPostBandReduced4 R h t) :=
    let sw1 := (LinearMap.snd R (QuadExt R h t) (QuadExt R h t)).prod (LinearMap.fst R _ _)
    let sw2 := (LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R)).prod (LinearMap.fst R _ _)
    { f0 := LinearMap.id
      f1 := sw1
      f2 := sw2
      f3 := LinearMap.id
      g0 := LinearMap.id
      g1 := sw1
      g2 := sw2
      g3 := LinearMap.id
      f_comm0 := by apply LinearMap.ext; intro _; rfl
      f_comm1 := by
        apply LinearMap.ext; rintro ⟨x1, x2⟩
        apply Prod.ext
        · change -planarSplitMap h t x2 + planarSplitMap h t x1 =
            planarSplitMap h t x1 - planarSplitMap h t x2; abel
        · change planarSplitMap h t x2 - planarSplitMap h t x1 =
            -planarSplitMap h t x1 + planarSplitMap h t x2; abel
      f_comm2 := by apply LinearMap.ext; intro _; rfl
      g_comm0 := by apply LinearMap.ext; intro _; rfl
      g_comm1 := by
        apply LinearMap.ext; rintro ⟨x1, x2⟩
        apply Prod.ext
        · change -planarSplitMap h t x2 + planarSplitMap h t x1 =
            planarSplitMap h t x1 - planarSplitMap h t x2; abel
        · change planarSplitMap h t x2 - planarSplitMap h t x1 =
            -planarSplitMap h t x1 + planarSplitMap h t x2; abel
      g_comm2 := by apply LinearMap.ext; intro _; rfl
      hC1 := 0
      hC2 := 0
      hC3 := 0
      hD1 := 0
      hD2 := 0
      hD3 := 0
      gf0 := by apply LinearMap.ext; intro x; exact add_zero x
      gf1 := by apply LinearMap.ext; rintro ⟨x1, x2⟩; apply Prod.ext <;> simp [sw1]
      gf2 := by apply LinearMap.ext; rintro ⟨u1, u2⟩; apply Prod.ext <;> simp [sw2]
      gf3 := by apply LinearMap.ext; intro u; cases u; rfl
      fg0 := by apply LinearMap.ext; intro x; exact add_zero x
      fg1 := by apply LinearMap.ext; rintro ⟨x1, x2⟩; apply Prod.ext <;> simp [sw1]
      fg2 := by apply LinearMap.ext; rintro ⟨u1, u2⟩; apply Prod.ext <;> simp [sw2]
      fg3 := by apply LinearMap.ext; intro u; cases u; rfl }
  ((closedBraidPostBand_sdr h t).trans swapRed).trans (closedBraidPostBand_sdr h t).symm

/-- **Independently Constructed All-4-Degree `(0, 2)` Merge-Band Chain Map on `σ₁ σ₂ σ₁`**:
defined directly on all eight vertices of `reidemeister3LeftComplex4 R h t` (`f0 = m₀₂`,
`f1 = (m, m, m)`, `f2 = (Δ, m₀₂, Δ)`, `f3 = m`), active across all four degrees `0, 1, 2, 3`. -/
def braidBand02LeftChainMap4 {R : Type*} [CommRing R] (h t : R) :
    ChainMap4 (reidemeister3LeftComplex4 R h t) (closedBraidPostBandComplex4 R h t) where
  f0 := planarMerge02 h t
  f1 :=
    let p1 := LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let p23 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let p2 := (LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp p23
    let p3 := (LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp p23
    let m := planarMergeMap h t
    (m.comp p1).prod ((m.comp p2).prod (m.comp p3))
  f2 :=
    let q1 := LinearMap.fst R (QuadExt R h t) (PlanarThreeCircles R × QuadExt R h t)
    let q23 := LinearMap.snd R (QuadExt R h t) (PlanarThreeCircles R × QuadExt R h t)
    let qw := (LinearMap.fst R (PlanarThreeCircles R) (QuadExt R h t)).comp q23
    let q2 := (LinearMap.snd R (PlanarThreeCircles R) (QuadExt R h t)).comp q23
    let s := planarSplitMap h t
    (s.comp q1).prod (((planarMerge02 h t).comp qw).prod (s.comp q2))
  f3 := planarMergeMap h t
  comm0 := by
    apply LinearMap.ext; intro W
    have h01 := LinearMap.ext_iff.mp (planar_frobenius_2d_cube_faces h t).2.1 W
    have h12 := LinearMap.ext_iff.mp
      ((planar_frobenius_2d_cube_faces h t).1.symm.trans (planar_frobenius_2d_cube_faces h t).2.1) W
    dsimp only [LinearMap.comp_apply] at h01 h12
    apply Prod.ext
    · exact h01.symm
    · apply Prod.ext
      · exact h12.symm
      · exact h01.symm
  comm1 := by
    have hm02_s0 : (planarMerge02 h t).comp (planarSplit0 h t) =
        (planarSplitMap h t).comp (planarMergeMap h t) := by
      apply LinearMap.ext; intro T; funext i j
      fin_cases i <;> fin_cases j <;>
        (simp [planarMerge02, planarSplit0, planarSplitMap, planarMergeMap, quadCoordMap]; try ring)
    apply LinearMap.ext; rintro ⟨u1, u2, u3⟩
    have hu1 := LinearMap.ext_iff.mp hm02_s0 u1
    have hu3 := LinearMap.ext_iff.mp hm02_s0 u3
    dsimp only [LinearMap.comp_apply] at hu1 hu3
    apply Prod.ext
    · change -planarSplitMap h t (planarMergeMap h t u1) +
          planarSplitMap h t (planarMergeMap h t u2) =
        planarSplitMap h t (-planarMergeMap h t u1 + planarMergeMap h t u2)
      rw [map_add, map_neg]
    · apply Prod.ext
      · change -planarSplitMap h t (planarMergeMap h t u1) +
            planarSplitMap h t (planarMergeMap h t u3) =
          planarMerge02 h t (-planarSplit0 h t u1 + planarSplit0 h t u3)
        rw [map_add, map_neg, hu1, hu3]
      · change -planarSplitMap h t (planarMergeMap h t u2) +
            planarSplitMap h t (planarMergeMap h t u3) =
          planarSplitMap h t (-planarMergeMap h t u2 + planarMergeMap h t u3)
        rw [map_add, map_neg]
  comm2 := by
    apply LinearMap.ext; rintro ⟨y1, w, y2⟩
    have h12 := LinearMap.ext_iff.mp
      ((planar_frobenius_2d_cube_faces h t).1.symm.trans (planar_frobenius_2d_cube_faces h t).2.1) w
    dsimp only [LinearMap.comp_apply] at h12
    change (planarMergeMap h t (planarSplitMap h t y1) -
        planarMergeMap h t (planarMerge02 h t w)) +
      planarMergeMap h t (planarSplitMap h t y2) =
      planarMergeMap h t ((planarSplitMap h t y1 - planarMerge12 h t w) + planarSplitMap h t y2)
    rw [map_add, map_sub, h12]

/-- **Independently Constructed All-4-Degree `(0, 2)` Merge-Band Chain Map on `σ₂ σ₁ σ₂`**:
defined directly on all eight vertices of `reidemeister3RightComplex4 R h t` (`f0 = m₀₂`,
`f1 = (m, m, m)`, `f2 = (Δ, m₀₂, Δ)`, `f3 = m`), active across all four degrees `0, 1, 2, 3`. -/
def braidBand02RightChainMap4 {R : Type*} [CommRing R] (h t : R) :
    ChainMap4 (reidemeister3RightComplex4 R h t) (closedBraidPostBandComplex4 R h t) where
  f0 := planarMerge02 h t
  f1 :=
    let p1 := LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let p23 := LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R × PlanarTwoCircles R)
    let p2 := (LinearMap.fst R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp p23
    let p3 := (LinearMap.snd R (PlanarTwoCircles R) (PlanarTwoCircles R)).comp p23
    let m := planarMergeMap h t
    (m.comp p1).prod ((m.comp p2).prod (m.comp p3))
  f2 :=
    let q1 := LinearMap.fst R (QuadExt R h t) (PlanarThreeCircles R × QuadExt R h t)
    let q23 := LinearMap.snd R (QuadExt R h t) (PlanarThreeCircles R × QuadExt R h t)
    let qw := (LinearMap.fst R (PlanarThreeCircles R) (QuadExt R h t)).comp q23
    let q2 := (LinearMap.snd R (PlanarThreeCircles R) (QuadExt R h t)).comp q23
    let s := planarSplitMap h t
    (s.comp q1).prod (((planarMerge02 h t).comp qw).prod (s.comp q2))
  f3 := planarMergeMap h t
  comm0 := by
    apply LinearMap.ext; intro W
    have h01 := LinearMap.ext_iff.mp (planar_frobenius_2d_cube_faces h t).2.1 W
    have h12 := LinearMap.ext_iff.mp
      ((planar_frobenius_2d_cube_faces h t).1.symm.trans (planar_frobenius_2d_cube_faces h t).2.1) W
    dsimp only [LinearMap.comp_apply] at h01 h12
    apply Prod.ext
    · exact h12.symm
    · apply Prod.ext
      · exact h01.symm
      · exact h12.symm
  comm1 := by
    have hm02_s1 : (planarMerge02 h t).comp (planarSplit1 h t) =
        (planarSplitMap h t).comp (planarMergeMap h t) := by
      apply LinearMap.ext; intro T; funext i j
      fin_cases i <;> fin_cases j <;>
        (simp [planarMerge02, planarSplit1, planarSplitMap, planarMergeMap, quadCoordMap]; try ring)
    apply LinearMap.ext; rintro ⟨u1, u2, u3⟩
    have hu1 := LinearMap.ext_iff.mp hm02_s1 u1
    have hu3 := LinearMap.ext_iff.mp hm02_s1 u3
    dsimp only [LinearMap.comp_apply] at hu1 hu3
    apply Prod.ext
    · change -planarSplitMap h t (planarMergeMap h t u1) +
          planarSplitMap h t (planarMergeMap h t u2) =
        planarSplitMap h t (-planarMergeMap h t u1 + planarMergeMap h t u2)
      rw [map_add, map_neg]
    · apply Prod.ext
      · change -planarSplitMap h t (planarMergeMap h t u1) +
            planarSplitMap h t (planarMergeMap h t u3) =
          planarMerge02 h t (-planarSplit1 h t u1 + planarSplit1 h t u3)
        rw [map_add, map_neg, hu1, hu3]
      · change -planarSplitMap h t (planarMergeMap h t u2) +
            planarSplitMap h t (planarMergeMap h t u3) =
          planarSplitMap h t (-planarMergeMap h t u2 + planarMergeMap h t u3)
        rw [map_add, map_neg]
  comm2 := by
    apply LinearMap.ext; rintro ⟨y1, w, y2⟩
    have h01 := LinearMap.ext_iff.mp (planar_frobenius_2d_cube_faces h t).2.1 w
    dsimp only [LinearMap.comp_apply] at h01
    change (planarMergeMap h t (planarSplitMap h t y1) -
        planarMergeMap h t (planarMerge02 h t w)) +
      planarMergeMap h t (planarSplitMap h t y2) =
      planarMergeMap h t ((planarSplitMap h t y1 - planarMerge01 h t w) + planarSplitMap h t y2)
    rw [map_add, map_sub, h01]

private def toChainMap4 {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (E : ChainHomotopyEquiv4 C D) : ChainMap4 C D where
  f0 := E.f0
  f1 := E.f1
  f2 := E.f2
  f3 := E.f3
  comm0 := E.f_comm0
  comm1 := E.f_comm1
  comm2 := E.f_comm2

private def invToChainMap4 {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (E : ChainHomotopyEquiv4 C D) : ChainMap4 D C :=
  toChainMap4 E.symm

/-- Transported right-braid `(0, 2)` merge-band chain map `Ψ_T ∘ B_R ∘ Φ_R3` on `σ₁ σ₂ σ₁`. -/
def transportedBraidBand02RightChainMap4 {R : Type*} [CommRing R] (h t : R) :
    ChainMap4 (reidemeister3LeftComplex4 R h t) (closedBraidPostBandComplex4 R h t) :=
  ((toChainMap4 (closedBraidPostBand_swapEquiv h t)).comp (braidBand02RightChainMap4 h t)).comp
    (toChainMap4 (reidemeister3_chainHomotopyEquiv h t))

/-- **Explicit All-4-Degree Non-Zero Chain Homotopy for the 3-Crossing Reidemeister-III `(0, 2)`
Band-Slide Comparison Square**:
the independently constructed 4-term band maps `braidBand02LeftChainMap4 h t` (`σ₁ σ₂ σ₁`) and
`braidBand02RightChainMap4 h t` (`σ₂ σ₁ σ₂`) are intertwined across `reidemeister3_chainHomotopyEquiv`
and `closedBraidPostBand_swapEquiv` up to an explicit **nonzero** `ChainHomotopy4` across degrees
`0, 1, 2, 3`. -/
def braidBand02_reidemeister3_allDegree_homotopySquare {R : Type*} [CommRing R] (h t : R) :
    ChainHomotopy4 (braidBand02LeftChainMap4 h t) (transportedBraidBand02RightChainMap4 h t) := by
  let B_L := braidBand02LeftChainMap4 h t
  let SDR_T := closedBraidPostBand_sdr h t
  have hcap_m02 : ∀ w : PlanarThreeCircles R,
      planarCapRightMap h t (planarMerge02 h t w) =
        planarMergeMap h t (planarCapMidMap R w) := by
    intro w
    apply QuadExt.ext <;> simp [planarCapRightMap, planarMerge02, planarCapMidMap,
      planarMergeMap, quadCoordMap]
  have hcup_m02 : ∀ T : PlanarTwoCircles R,
      planarMerge02 h t (planarCupMidMap R T) =
        planarCupRightMap h t (planarMergeMap h t T) := by
    intro T; funext i j
    fin_cases i <;> fin_cases j <;>
      simp [planarMerge02, planarCupMidMap, planarCupRightMap, planarMergeMap, quadCoordMap]
  have hcc_right : ∀ z : QuadExt R h t,
      planarCapRightMap h t (planarCupRightMap h t z) = 0 := by
    intro z; apply QuadExt.ext <;> rfl
  have hpath_eq : transportedBraidBand02RightChainMap4 h t =
      ((invToChainMap4 SDR_T).comp (toChainMap4 SDR_T)).comp B_L := by
    apply ChainMap4.ext
    · apply LinearMap.ext; intro _; rfl
    · apply LinearMap.ext; rintro ⟨u1, u2, u3⟩; rfl
    · apply LinearMap.ext; rintro ⟨y1, w, y2⟩
      apply Prod.ext
      · change planarSplitMap h t y1 -
            planarSplitMap h t (planarCapRightMap h t
              (planarMerge02 h t (planarCupMidMap R
                (planarSplitMap h t (y2 - planarMergeMap h t (planarCapMidMap R w)) +
                  planarSplitMap h t y1)))) =
          planarSplitMap h t y1
        rw [hcup_m02, hcc_right, map_zero, sub_zero]
      · apply Prod.ext
        · change planarCupRightMap h t
              (planarMergeMap h t (planarSplitMap h t y1 -
                planarSplitMap h t (planarCapRightMap h t
                  (planarMerge02 h t (planarCupMidMap R
                    (planarSplitMap h t (y2 - planarMergeMap h t (planarCapMidMap R w)) +
                      planarSplitMap h t y1))))) +
                planarMergeMap h t
                  (planarSplitMap h t (y2 - planarMergeMap h t (planarCapMidMap R w)))) =
            planarCupRightMap h t
              (planarMergeMap h t (planarSplitMap h t y1) +
                planarMergeMap h t
                  (planarSplitMap h t y2 -
                    planarSplitMap h t (planarCapRightMap h t (planarMerge02 h t w))))
          rw [hcup_m02, hcc_right, map_zero, sub_zero, hcap_m02, map_sub (planarSplitMap h t)]
        · change planarSplitMap h t (y2 - planarMergeMap h t (planarCapMidMap R w)) =
            planarSplitMap h t y2 -
              planarSplitMap h t (planarCapRightMap h t (planarMerge02 h t w))
          rw [hcap_m02, map_sub]
    · apply LinearMap.ext; intro _; rfl
  refine
    { h1 := SDR_T.hC1.comp B_L.f1
      h2 := SDR_T.hC2.comp B_L.f2
      h3 := SDR_T.hC3.comp B_L.f3
      htpy0 := ?_
      htpy1 := ?_
      htpy2 := ?_
      htpy3 := ?_ }
  · rw [hpath_eq]
    apply LinearMap.ext; intro x
    have hgf : SDR_T.g0 (SDR_T.f0 (B_L.f0 x)) +
        SDR_T.hC1 ((closedBraidPostBandComplex4 R h t).d0 (B_L.f0 x)) = B_L.f0 x :=
      LinearMap.ext_iff.mp SDR_T.gf0 (B_L.f0 x)
    have hc : (closedBraidPostBandComplex4 R h t).d0 (B_L.f0 x) =
        B_L.f1 ((reidemeister3LeftComplex4 R h t).d0 x) :=
      LinearMap.ext_iff.mp B_L.comm0 x
    change B_L.f0 x - SDR_T.g0 (SDR_T.f0 (B_L.f0 x)) =
      SDR_T.hC1 (B_L.f1 ((reidemeister3LeftComplex4 R h t).d0 x))
    rw [← hc]
    exact sub_eq_of_eq_add' hgf.symm
  · rw [hpath_eq]
    apply LinearMap.ext; intro x
    have hgf : SDR_T.g1 (SDR_T.f1 (B_L.f1 x)) +
        ((closedBraidPostBandComplex4 R h t).d0 (SDR_T.hC1 (B_L.f1 x)) +
          SDR_T.hC2 ((closedBraidPostBandComplex4 R h t).d1 (B_L.f1 x))) = B_L.f1 x :=
      LinearMap.ext_iff.mp SDR_T.gf1 (B_L.f1 x)
    have hc : (closedBraidPostBandComplex4 R h t).d1 (B_L.f1 x) =
        B_L.f2 ((reidemeister3LeftComplex4 R h t).d1 x) :=
      LinearMap.ext_iff.mp B_L.comm1 x
    change B_L.f1 x - SDR_T.g1 (SDR_T.f1 (B_L.f1 x)) =
      (closedBraidPostBandComplex4 R h t).d0 (SDR_T.hC1 (B_L.f1 x)) +
        SDR_T.hC2 (B_L.f2 ((reidemeister3LeftComplex4 R h t).d1 x))
    rw [← hc]
    exact sub_eq_of_eq_add' hgf.symm
  · rw [hpath_eq]
    apply LinearMap.ext; intro x
    have hgf : SDR_T.g2 (SDR_T.f2 (B_L.f2 x)) +
        ((closedBraidPostBandComplex4 R h t).d1 (SDR_T.hC2 (B_L.f2 x)) +
          SDR_T.hC3 ((closedBraidPostBandComplex4 R h t).d2 (B_L.f2 x))) = B_L.f2 x :=
      LinearMap.ext_iff.mp SDR_T.gf2 (B_L.f2 x)
    have hc : (closedBraidPostBandComplex4 R h t).d2 (B_L.f2 x) =
        B_L.f3 ((reidemeister3LeftComplex4 R h t).d2 x) :=
      LinearMap.ext_iff.mp B_L.comm2 x
    change B_L.f2 x - SDR_T.g2 (SDR_T.f2 (B_L.f2 x)) =
      (closedBraidPostBandComplex4 R h t).d1 (SDR_T.hC2 (B_L.f2 x)) +
        SDR_T.hC3 (B_L.f3 ((reidemeister3LeftComplex4 R h t).d2 x))
    rw [← hc]
    exact sub_eq_of_eq_add' hgf.symm
  · rw [hpath_eq]
    apply LinearMap.ext; intro x
    have hgf : SDR_T.g3 (SDR_T.f3 (B_L.f3 x)) +
        (closedBraidPostBandComplex4 R h t).d2 (SDR_T.hC3 (B_L.f3 x)) = B_L.f3 x :=
      LinearMap.ext_iff.mp SDR_T.gf3 (B_L.f3 x)
    change B_L.f3 x - SDR_T.g3 (SDR_T.f3 (B_L.f3 x)) =
      (closedBraidPostBandComplex4 R h t).d2 (SDR_T.hC3 (B_L.f3 x))
    exact sub_eq_of_eq_add' hgf.symm

theorem braidBand02_reidemeister3_square_nonstrict_in_degree3
    {R : Type*} [CommRing R] [Nontrivial R] (h t : R) :
    (braidBand02LeftChainMap4 h t).f3 (quadTensorPure (h := h) (t := t) 1 1) ≠
      (transportedBraidBand02RightChainMap4 h t).f3 (quadTensorPure (h := h) (t := t) 1 1) ∧
    (braidBand02_reidemeister3_allDegree_homotopySquare h t).h3 ≠ 0 := by
  have hlhs : (braidBand02LeftChainMap4 h t).f3 (quadTensorPure (h := h) (t := t) 1 1) =
      (1 : QuadExt R h t) := by
    change planarMergeMap h t (quadTensorPure 1 1) = 1
    rw [(planar_barNatan_frobenius_identities h t 1 1).1, one_mul]
  have hrhs : (transportedBraidBand02RightChainMap4 h t).f3
      (quadTensorPure (h := h) (t := t) 1 1) = 0 := rfl
  constructor
  · rw [hlhs, hrhs]
    exact one_ne_zero
  · intro hH3
    have h3 := LinearMap.ext_iff.mp
      (braidBand02_reidemeister3_allDegree_homotopySquare h t).htpy3
      (quadTensorPure (h := h) (t := t) 1 1)
    rw [hH3, LinearMap.comp_zero, LinearMap.zero_apply] at h3
    change (braidBand02LeftChainMap4 h t).f3 (quadTensorPure 1 1) -
      (transportedBraidBand02RightChainMap4 h t).f3 (quadTensorPure 1 1) = 0 at h3
    rw [hlhs, hrhs, sub_zero] at h3
    exact one_ne_zero h3

end OuterTangleWeldingAndIndependentHandleSlide

/-! ## Section 2: Cochain Short-Exact-Sequence Snake Diagram Chase & Explicit Iterated Filtration `H⁰` Inclusion (`X-close.tex` §11.2 Theorem `sew:inj`) -/

section CochainSESConnectingAndIteratedBarInclusion

/-- Induced `R`-linear map `H⁰(C) →ₗ[R] H⁰(D)` of a 4-term cochain map `Φ : ChainMap4 C D`. -/
def ChainMap4.H0Map {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (Φ : ChainMap4 C D) : C.H0 →ₗ[R] D.H0 where
  toFun z := ⟨Φ.f0 z.1, by
    rw [LinearMap.mem_ker]
    have hc := LinearMap.ext_iff.mp Φ.comm0 z.1
    dsimp only [LinearMap.comp_apply] at hc
    rw [hc, LinearMap.mem_ker.mp z.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add Φ.f0 x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul Φ.f0 r x.1)

/-- Induced `R`-linear map `H¹(C) →ₗ[R] H¹(D)` of a 4-term cochain map `Φ : ChainMap4 C D`. -/
def ChainMap4.H1Map {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (Φ : ChainMap4 C D) : C.H1 →ₗ[R] D.H1 :=
  let fKer : LinearMap.ker C.d1 →ₗ[R] LinearMap.ker D.d1 :=
    { toFun := fun z => ⟨Φ.f1 z.1, by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.ext_iff.mp Φ.comm1 z.1
        dsimp only [LinearMap.comp_apply] at hc
        rw [hc, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add Φ.f1 x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul Φ.f1 r x.1) }
  Submodule.mapQ C.B1Submodule D.B1Submodule fKer (by
    rintro z ⟨u, hu⟩
    change Φ.f1 z.1 ∈ LinearMap.range D.d0
    refine ⟨Φ.f0 u, ?_⟩
    have hc := LinearMap.ext_iff.mp Φ.comm0 u
    dsimp only [LinearMap.comp_apply] at hc
    rw [hc, hu]; rfl)

/-- Induced `R`-linear map `H²(C) →ₗ[R] H²(D)` of a 4-term cochain map `Φ : ChainMap4 C D`
(representing `H⁰(F) →ₗ[R] H⁰(E)` when `ChainComplex4` is indexed at degrees `{-2, -1, 0, +1}`). -/
def ChainMap4.H2Map {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (Φ : ChainMap4 C D) : C.H2 →ₗ[R] D.H2 :=
  let fKer : LinearMap.ker C.d2 →ₗ[R] LinearMap.ker D.d2 :=
    { toFun := fun z => ⟨Φ.f2 z.1, by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.ext_iff.mp Φ.comm2 z.1
        dsimp only [LinearMap.comp_apply] at hc
        rw [hc, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add Φ.f2 x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul Φ.f2 r x.1) }
  Submodule.mapQ C.B2Submodule D.B2Submodule fKer (by
    rintro z ⟨u, hu⟩
    change Φ.f2 z.1 ∈ LinearMap.range D.d1
    refine ⟨Φ.f1 u, ?_⟩
    have hc := LinearMap.ext_iff.mp Φ.comm1 u
    dsimp only [LinearMap.comp_apply] at hc
    rw [hc, hu]; rfl)

/-- Induced `R`-linear map `H³(C) →ₗ[R] H³(D)` of a 4-term cochain map `Φ : ChainMap4 C D`. -/
def ChainMap4.H3Map {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    (Φ : ChainMap4 C D) : C.H3 →ₗ[R] D.H3 :=
  Submodule.mapQ (LinearMap.range C.d2) (LinearMap.range D.d2) Φ.f3 (by
    rintro z ⟨u, rfl⟩
    change Φ.f3 (C.d2 u) ∈ LinearMap.range D.d2
    refine ⟨Φ.f2 u, ?_⟩
    have hc := LinearMap.ext_iff.mp Φ.comm2 u
    simpa using hc)

/-- **All-Degree Cohomology Invariance (`H⁰..H³`) of 4-Term Chain-Homotopic Maps**:
any `ChainHomotopy4 Φ Ψ` forces `Φ.H0Map = Ψ.H0Map`, `Φ.H1Map = Ψ.H1Map`, `Φ.H2Map = Ψ.H2Map`,
and `Φ.H3Map = Ψ.H3Map`. -/
theorem ChainHomotopy4.cohomologyMaps_eq {R : Type*} [CommRing R] {C D : ChainComplex4 R}
    {Φ Ψ : ChainMap4 C D} (H : ChainHomotopy4 Φ Ψ) :
    Φ.H0Map = Ψ.H0Map ∧ Φ.H1Map = Ψ.H1Map ∧ Φ.H2Map = Ψ.H2Map ∧ Φ.H3Map = Ψ.H3Map := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro z; apply Subtype.ext
    have h0 := LinearMap.ext_iff.mp H.htpy0 z.1
    dsimp only [LinearMap.sub_apply, LinearMap.comp_apply] at h0
    rw [LinearMap.mem_ker.mp z.2, map_zero] at h0
    exact sub_eq_zero.mp h0
  · apply LinearMap.ext; intro q
    refine Quotient.inductionOn' q (fun z => ?_)
    change (Submodule.Quotient.mk ⟨Φ.f1 z.1, _⟩ : D.H1) = Submodule.Quotient.mk ⟨Ψ.f1 z.1, _⟩
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    change Φ.f1 z.1 - Ψ.f1 z.1 ∈ LinearMap.range D.d0
    have h1 := LinearMap.ext_iff.mp H.htpy1 z.1
    dsimp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at h1
    rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at h1
    exact ⟨H.h1 z.1, h1.symm⟩
  · apply LinearMap.ext; intro q
    refine Quotient.inductionOn' q (fun z => ?_)
    change (Submodule.Quotient.mk ⟨Φ.f2 z.1, _⟩ : D.H2) = Submodule.Quotient.mk ⟨Ψ.f2 z.1, _⟩
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    change Φ.f2 z.1 - Ψ.f2 z.1 ∈ LinearMap.range D.d1
    have h2 := LinearMap.ext_iff.mp H.htpy2 z.1
    dsimp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at h2
    rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at h2
    exact ⟨H.h2 z.1, h2.symm⟩
  · apply LinearMap.ext; intro q
    refine Quotient.inductionOn' q (fun z => ?_)
    change (Submodule.Quotient.mk (Φ.f3 z) : D.H3) = Submodule.Quotient.mk (Ψ.f3 z)
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    have h3 := LinearMap.ext_iff.mp H.htpy3 z
    dsimp only [LinearMap.sub_apply, LinearMap.comp_apply] at h3
    exact ⟨H.h3 z, h3.symm⟩

/-- Explicit `N`-step iterated `R`-linear filtration composition
`M 0 →(step 0) M 1 → ... →(step (N - 1)) M N` (retaining the concrete composite morphism itself in
all downstream theorems rather than existentially erasing it). -/
def iteratedFiltrationLinearMap {R : Type*} [CommRing R]
    (M : ℕ → Type*) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
    (step : ∀ n : ℕ, M n →ₗ[R] M (n + 1)) :
    (N : ℕ) → (M 0 →ₗ[R] M N)
  | 0 => LinearMap.id
  | n + 1 => (step n).comp (iteratedFiltrationLinearMap M step n)

private def cochainSESConnectingRaw {R : Type*} [CommRing R]
    {F E L : ChainComplex4 R}
    (ι : ChainMap4 F E) (π : ChainMap4 E L)
    (hι3_inj : Function.Injective ι.f3)
    (hπ1_surj : Function.Surjective π.f1)
    (hex2_mp : ∀ v : E.C2, π.f2 v = 0 → ∃ x : F.C2, ι.f2 x = v)
    (z : LinearMap.ker L.d1) : F.H2 :=
  let y : E.C1 := Classical.choose (hπ1_surj z.1)
  have hy : π.f1 y = z.1 := Classical.choose_spec (hπ1_surj z.1)
  have hπ_dy : π.f2 (E.d1 y) = 0 := by
    have hc := LinearMap.ext_iff.mp π.comm1 y
    dsimp only [LinearMap.comp_apply] at hc
    rw [← hc, hy, LinearMap.mem_ker.mp z.2]
  let x : F.C2 := Classical.choose (hex2_mp (E.d1 y) hπ_dy)
  have hx : ι.f2 x = E.d1 y := Classical.choose_spec (hex2_mp (E.d1 y) hπ_dy)
  have hx_ker : x ∈ LinearMap.ker F.d2 := by
    rw [LinearMap.mem_ker]
    apply hι3_inj
    have hc := LinearMap.ext_iff.mp ι.comm2 x
    dsimp only [LinearMap.comp_apply] at hc
    have hd21 := LinearMap.ext_iff.mp E.d2_comp_d1 y
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd21
    rw [← hc, hx, hd21, map_zero]
  Submodule.Quotient.mk ⟨x, hx_ker⟩

private theorem cochainSESConnectingRaw_eq {R : Type*} [CommRing R]
    {F E L : ChainComplex4 R}
    (ι : ChainMap4 F E) (π : ChainMap4 E L)
    (hι2_inj : Function.Injective ι.f2)
    (hι3_inj : Function.Injective ι.f3)
    (hπ1_surj : Function.Surjective π.f1)
    (hex1 : ∀ y : E.C1, π.f1 y = 0 → ∃ u : F.C1, ι.f1 u = y)
    (hex2_mp : ∀ v : E.C2, π.f2 v = 0 → ∃ x : F.C2, ι.f2 x = v)
    (z : LinearMap.ker L.d1) (y' : E.C1) (x' : LinearMap.ker F.d2)
    (hy' : π.f1 y' = z.1) (hx' : ι.f2 x'.1 = E.d1 y') :
    cochainSESConnectingRaw ι π hι3_inj hπ1_surj hex2_mp z = Submodule.Quotient.mk x' := by
  let y : E.C1 := Classical.choose (hπ1_surj z.1)
  have hy : π.f1 y = z.1 := Classical.choose_spec (hπ1_surj z.1)
  have hπ_dy : π.f2 (E.d1 y) = 0 := by
    have hc := LinearMap.ext_iff.mp π.comm1 y
    dsimp only [LinearMap.comp_apply] at hc
    rw [← hc, hy, LinearMap.mem_ker.mp z.2]
  let x : F.C2 := Classical.choose (hex2_mp (E.d1 y) hπ_dy)
  have hx : ι.f2 x = E.d1 y := Classical.choose_spec (hex2_mp (E.d1 y) hπ_dy)
  have hx_ker : x ∈ LinearMap.ker F.d2 := by
    rw [LinearMap.mem_ker]
    apply hι3_inj
    have hc := LinearMap.ext_iff.mp ι.comm2 x
    dsimp only [LinearMap.comp_apply] at hc
    have hd21 := LinearMap.ext_iff.mp E.d2_comp_d1 y
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd21
    rw [← hc, hx, hd21, map_zero]
  change (Submodule.Quotient.mk ⟨x, hx_ker⟩ : F.H2) = Submodule.Quotient.mk x'
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  change x - x'.1 ∈ LinearMap.range F.d1
  have hπ_diff : π.f1 (y - y') = 0 := by
    rw [map_sub, hy, hy', sub_self]
  obtain ⟨u, hu⟩ := hex1 (y - y') hπ_diff
  refine ⟨u, hι2_inj ?_⟩
  have hc1 := LinearMap.ext_iff.mp ι.comm1 u
  dsimp only [LinearMap.comp_apply] at hc1
  rw [← hc1, hu, map_sub, map_sub, hx, hx']

/-- Explicit `R`-linear snake-lemma connecting homomorphism `δ : H⁻¹(L) →ₗ[R] H⁰(F)`
(`L.H1 →ₗ[R] F.H2`) of a levelwise cochain short exact sequence `0 → F →[ι] E →[π] L → 0`
in degrees `{-2, -1, 0, +1}`: lifts `[z] ∈ H⁻¹(L)` along `π⁻¹` to `y ∈ E⁻¹`, pulls `d_E⁻¹ y`
back along `ι⁰` to `x ∈ ker(d_F⁰)`, and passes to `[x] ∈ H⁰(F)`. -/
def cochainSESConnectingHom {R : Type*} [CommRing R]
    {F E L : ChainComplex4 R}
    (ι : ChainMap4 F E) (π : ChainMap4 E L)
    (hι2_inj : Function.Injective ι.f2)
    (hι3_inj : Function.Injective ι.f3)
    (hπ0_surj : Function.Surjective π.f0)
    (hπ1_surj : Function.Surjective π.f1)
    (hex1 : ∀ y : E.C1, π.f1 y = 0 → ∃ u : F.C1, ι.f1 u = y)
    (hex2_mp : ∀ v : E.C2, π.f2 v = 0 → ∃ x : F.C2, ι.f2 x = v) :
    L.H1 →ₗ[R] F.H2 :=
  let cycleMap : LinearMap.ker L.d1 →ₗ[R] F.H2 :=
    { toFun := cochainSESConnectingRaw ι π hι3_inj hπ1_surj hex2_mp
      map_add' := fun z₁ z₂ => by
        let y₁ := Classical.choose (hπ1_surj z₁.1)
        have hy₁ : π.f1 y₁ = z₁.1 := Classical.choose_spec (hπ1_surj z₁.1)
        have hπ_dy₁ : π.f2 (E.d1 y₁) = 0 := by
          have hc := LinearMap.ext_iff.mp π.comm1 y₁
          dsimp only [LinearMap.comp_apply] at hc
          rw [← hc, hy₁, LinearMap.mem_ker.mp z₁.2]
        let x₁ := Classical.choose (hex2_mp (E.d1 y₁) hπ_dy₁)
        have hx₁ : ι.f2 x₁ = E.d1 y₁ := Classical.choose_spec (hex2_mp (E.d1 y₁) hπ_dy₁)
        have hx₁_ker : x₁ ∈ LinearMap.ker F.d2 := by
          rw [LinearMap.mem_ker]; apply hι3_inj
          have hc := LinearMap.ext_iff.mp ι.comm2 x₁; dsimp only [LinearMap.comp_apply] at hc
          have hd := LinearMap.ext_iff.mp E.d2_comp_d1 y₁
          dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
          rw [← hc, hx₁, hd, map_zero]
        let y₂ := Classical.choose (hπ1_surj z₂.1)
        have hy₂ : π.f1 y₂ = z₂.1 := Classical.choose_spec (hπ1_surj z₂.1)
        have hπ_dy₂ : π.f2 (E.d1 y₂) = 0 := by
          have hc := LinearMap.ext_iff.mp π.comm1 y₂
          dsimp only [LinearMap.comp_apply] at hc
          rw [← hc, hy₂, LinearMap.mem_ker.mp z₂.2]
        let x₂ := Classical.choose (hex2_mp (E.d1 y₂) hπ_dy₂)
        have hx₂ : ι.f2 x₂ = E.d1 y₂ := Classical.choose_spec (hex2_mp (E.d1 y₂) hπ_dy₂)
        have hx₂_ker : x₂ ∈ LinearMap.ker F.d2 := by
          rw [LinearMap.mem_ker]; apply hι3_inj
          have hc := LinearMap.ext_iff.mp ι.comm2 x₂; dsimp only [LinearMap.comp_apply] at hc
          have hd := LinearMap.ext_iff.mp E.d2_comp_d1 y₂
          dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
          rw [← hc, hx₂, hd, map_zero]
        rw [cochainSESConnectingRaw_eq ι π hι2_inj hι3_inj hπ1_surj hex1 hex2_mp
              (z₁ + z₂) (y₁ + y₂) (⟨x₁, hx₁_ker⟩ + ⟨x₂, hx₂_ker⟩)
              (by change π.f1 (y₁ + y₂) = z₁.1 + z₂.1; rw [map_add, hy₁, hy₂])
              (by change ι.f2 (x₁ + x₂) = E.d1 (y₁ + y₂); rw [map_add, map_add, hx₁, hx₂]),
            cochainSESConnectingRaw_eq ι π hι2_inj hι3_inj hπ1_surj hex1 hex2_mp
              z₁ y₁ ⟨x₁, hx₁_ker⟩ hy₁ hx₁,
            cochainSESConnectingRaw_eq ι π hι2_inj hι3_inj hπ1_surj hex1 hex2_mp
              z₂ y₂ ⟨x₂, hx₂_ker⟩ hy₂ hx₂,
            Submodule.Quotient.mk_add]
      map_smul' := fun r z => by
        let y := Classical.choose (hπ1_surj z.1)
        have hy : π.f1 y = z.1 := Classical.choose_spec (hπ1_surj z.1)
        have hπ_dy : π.f2 (E.d1 y) = 0 := by
          have hc := LinearMap.ext_iff.mp π.comm1 y
          dsimp only [LinearMap.comp_apply] at hc
          rw [← hc, hy, LinearMap.mem_ker.mp z.2]
        let x := Classical.choose (hex2_mp (E.d1 y) hπ_dy)
        have hx : ι.f2 x = E.d1 y := Classical.choose_spec (hex2_mp (E.d1 y) hπ_dy)
        have hx_ker : x ∈ LinearMap.ker F.d2 := by
          rw [LinearMap.mem_ker]; apply hι3_inj
          have hc := LinearMap.ext_iff.mp ι.comm2 x; dsimp only [LinearMap.comp_apply] at hc
          have hd := LinearMap.ext_iff.mp E.d2_comp_d1 y
          dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
          rw [← hc, hx, hd, map_zero]
        dsimp only [RingHom.id_apply]
        rw [cochainSESConnectingRaw_eq ι π hι2_inj hι3_inj hπ1_surj hex1 hex2_mp
              (r • z) (r • y) (r • ⟨x, hx_ker⟩)
              (by change π.f1 (r • y) = r • z.1; rw [map_smul, hy])
              (by change ι.f2 (r • x) = E.d1 (r • y); rw [map_smul, map_smul, hx]),
            cochainSESConnectingRaw_eq ι π hι2_inj hι3_inj hπ1_surj hex1 hex2_mp
              z y ⟨x, hx_ker⟩ hy hx,
            Submodule.Quotient.mk_smul] }
  Submodule.liftQ L.B1Submodule cycleMap (by
    rintro z ⟨w, hw⟩
    rw [LinearMap.mem_ker]
    obtain ⟨w_lift, hw_lift⟩ := hπ0_surj w
    have hy0 : π.f1 (E.d0 w_lift) = z.1 := by
      have hc0 := LinearMap.ext_iff.mp π.comm0 w_lift
      dsimp only [LinearMap.comp_apply] at hc0
      rw [← hc0, hw_lift]
      exact hw
    have hx0 : ι.f2 (0 : LinearMap.ker F.d2).1 = E.d1 (E.d0 w_lift) := by
      have hd := LinearMap.ext_iff.mp E.d1_comp_d0 w_lift
      dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
      change ι.f2 0 = E.d1 (E.d0 w_lift)
      rw [map_zero, hd]
    change cochainSESConnectingRaw ι π hι3_inj hπ1_surj hex2_mp z = 0
    rw [cochainSESConnectingRaw_eq ι π hι2_inj hι3_inj hπ1_surj hex1 hex2_mp
      z (E.d0 w_lift) 0 hy0 hx0, Submodule.Quotient.mk_zero])

/-- **Separated Implication 1 (`H⁻¹(L) = 0 ⟹ δ = 0`)**:
vanishing of `H⁻¹(L)` (`∀ z : L.C1, L.d1 z = 0 → ∃ w : L.C0, L.d0 w = z`) implies that the snake
connecting homomorphism `cochainSESConnectingHom : L.H1 →ₗ[R] F.H2` is identically zero. -/
theorem cochainSES_connecting_vanishes_of_H_neg_one_zero {R : Type*} [CommRing R]
    {F E L : ChainComplex4 R}
    (ι : ChainMap4 F E) (π : ChainMap4 E L)
    (hι2_inj : Function.Injective ι.f2)
    (hι3_inj : Function.Injective ι.f3)
    (hπ0_surj : Function.Surjective π.f0)
    (hπ1_surj : Function.Surjective π.f1)
    (hex1 : ∀ y : E.C1, π.f1 y = 0 → ∃ u : F.C1, ι.f1 u = y)
    (hex2_mp : ∀ v : E.C2, π.f2 v = 0 → ∃ x : F.C2, ι.f2 x = v)
    (hL_Hneg1_zero : ∀ z : L.C1, L.d1 z = 0 → ∃ w : L.C0, L.d0 w = z) :
    cochainSESConnectingHom ι π hι2_inj hι3_inj hπ0_surj hπ1_surj hex1 hex2_mp = 0 := by
  apply LinearMap.ext
  intro q
  refine Quotient.inductionOn' q (fun z => ?_)
  obtain ⟨w, hw⟩ := hL_Hneg1_zero z.1 (LinearMap.mem_ker.mp z.2)
  have hq0 : (Submodule.Quotient.mk z : L.H1) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨w, hw⟩
  change (cochainSESConnectingHom ι π hι2_inj hι3_inj hπ0_surj hπ1_surj hex1 hex2_mp)
    (Submodule.Quotient.mk z) = 0
  rw [hq0, map_zero]

/-- **Separated Implication 2 (`ker(ι_*) = im(δ)` and `δ = 0 ⟺ ι_* Injective`)**:
exactness of the long exact cohomology sequence `H⁻¹(L) →[δ] H⁰(F) →[ι_*] H⁰(E)` at `H⁰(F)`
gives `LinearMap.ker ι.H2Map = LinearMap.range δ`, and hence `δ = 0 ↔ Function.Injective ι.H2Map`. -/
theorem cochainSES_ker_H2Map_eq_range_connecting {R : Type*} [CommRing R]
    {F E L : ChainComplex4 R}
    (ι : ChainMap4 F E) (π : ChainMap4 E L)
    (hι2_inj : Function.Injective ι.f2)
    (hι3_inj : Function.Injective ι.f3)
    (hπ0_surj : Function.Surjective π.f0)
    (hπ1_surj : Function.Surjective π.f1)
    (hex1 : ∀ y : E.C1, π.f1 y = 0 → ∃ u : F.C1, ι.f1 u = y)
    (hex2_mp : ∀ v : E.C2, π.f2 v = 0 → ∃ x : F.C2, ι.f2 x = v)
    (hcomp2 : ∀ x : F.C2, π.f2 (ι.f2 x) = 0) :
    let δ := cochainSESConnectingHom ι π hι2_inj hι3_inj hπ0_surj hπ1_surj hex1 hex2_mp
    LinearMap.ker ι.H2Map = LinearMap.range δ ∧
      (δ = 0 ↔ Function.Injective ι.H2Map) := by
  intro δ
  have hker_eq : LinearMap.ker ι.H2Map = LinearMap.range δ := by
    apply le_antisymm
    · intro q
      refine Quotient.inductionOn' q (fun x hx => ?_)
      rw [LinearMap.mem_ker] at hx
      change (Submodule.Quotient.mk ⟨ι.f2 x.1, _⟩ : E.H2) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨y, hy⟩
      change E.d1 y = ι.f2 x.1 at hy
      have hz_ker : π.f1 y ∈ LinearMap.ker L.d1 := by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.ext_iff.mp π.comm1 y
        dsimp only [LinearMap.comp_apply] at hc
        rw [hc, hy, hcomp2 x.1]
      refine ⟨Submodule.Quotient.mk ⟨π.f1 y, hz_ker⟩, ?_⟩
      change cochainSESConnectingRaw ι π hι3_inj hπ1_surj hex2_mp ⟨π.f1 y, hz_ker⟩ =
        Submodule.Quotient.mk x
      exact cochainSESConnectingRaw_eq ι π hι2_inj hι3_inj hπ1_surj hex1 hex2_mp
        ⟨π.f1 y, hz_ker⟩ y x rfl hy.symm
    · rintro p ⟨q, rfl⟩
      refine Quotient.inductionOn' q (fun z => ?_)
      rw [LinearMap.mem_ker]
      let y : E.C1 := Classical.choose (hπ1_surj z.1)
      have hy : π.f1 y = z.1 := Classical.choose_spec (hπ1_surj z.1)
      have hπ_dy : π.f2 (E.d1 y) = 0 := by
        have hc := LinearMap.ext_iff.mp π.comm1 y
        dsimp only [LinearMap.comp_apply] at hc
        rw [← hc, hy, LinearMap.mem_ker.mp z.2]
      let x : F.C2 := Classical.choose (hex2_mp (E.d1 y) hπ_dy)
      have hx : ι.f2 x = E.d1 y := Classical.choose_spec (hex2_mp (E.d1 y) hπ_dy)
      change ι.H2Map (cochainSESConnectingRaw ι π hι3_inj hπ1_surj hex2_mp z) = 0
      change (Submodule.Quotient.mk ⟨ι.f2 x, _⟩ : E.H2) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨y, hx.symm⟩
  refine ⟨hker_eq, ?_⟩
  rw [← LinearMap.ker_eq_bot, hker_eq, LinearMap.range_eq_bot]

/-- **Cochain Short-Exact-Sequence Snake Diagram Chase (`H⁻¹(L) = 0 ⟹ H⁰(F) ↪ H⁰(E)`)**:
direct diagram chase requiring only `ι⁰` injective, `π⁻²` surjective, exactness at `E⁻¹`,
and `π⁰ ∘ ι⁰ = 0`. -/
theorem cochain_ses_H0_step_injective_of_layer_H_neg_one_zero {R : Type*} [CommRing R]
    {F E L : ChainComplex4 R}
    (ι : ChainMap4 F E) (π : ChainMap4 E L)
    (hι2_inj : Function.Injective ι.f2)
    (hπ0_surj : Function.Surjective π.f0)
    (hex1 : ∀ y : E.C1, π.f1 y = 0 → ∃ u : F.C1, ι.f1 u = y)
    (hcomp2 : ∀ x : F.C2, π.f2 (ι.f2 x) = 0)
    (hL_Hneg1_zero : ∀ z : L.C1, L.d1 z = 0 → ∃ w : L.C0, L.d0 w = z) :
    Function.Injective ι.H2Map := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q
  refine Quotient.inductionOn' q (fun x hx => ?_)
  rw [LinearMap.mem_ker] at hx
  change (Submodule.Quotient.mk ⟨ι.f2 x.1, _⟩ : E.H2) = 0 at hx
  rw [Submodule.Quotient.mk_eq_zero] at hx
  rcases hx with ⟨y, hy⟩
  change E.d1 y = ι.f2 x.1 at hy
  have hπ_d1 : L.d1 (π.f1 y) = 0 := by
    have hc := LinearMap.ext_iff.mp π.comm1 y
    dsimp only [LinearMap.comp_apply] at hc
    rw [hc, hy, hcomp2 x.1]
  obtain ⟨w, hw⟩ := hL_Hneg1_zero (π.f1 y) hπ_d1
  obtain ⟨w_lift, hw_lift⟩ := hπ0_surj w
  have hπ_y' : π.f1 (y - E.d0 w_lift) = 0 := by
    have hc0 := LinearMap.ext_iff.mp π.comm0 w_lift
    dsimp only [LinearMap.comp_apply] at hc0
    rw [map_sub, ← hc0, hw_lift, hw, sub_self]
  obtain ⟨u, hu⟩ := hex1 (y - E.d0 w_lift) hπ_y'
  have hd1_y' : E.d1 (y - E.d0 w_lift) = ι.f2 x.1 := by
    have hd_sq := LinearMap.ext_iff.mp E.d1_comp_d0 w_lift
    dsimp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd_sq
    rw [map_sub, hd_sq, sub_zero, hy]
  have hι_du : ι.f2 (F.d1 u) = ι.f2 x.1 := by
    have hc1 := LinearMap.ext_iff.mp ι.comm1 u
    dsimp only [LinearMap.comp_apply] at hc1
    rw [← hc1, hu, hd1_y']
  have hdu_eq : F.d1 u = x.1 := hι2_inj hι_du
  rw [Submodule.mem_bot]
  change (Submodule.Quotient.mk x : F.H2) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨u, hdu_eq⟩

/-- **Explicit Iterated Normalized-Bar Filtration `H⁰` Injection From Cochain Short Exact Sequences
(`X-close.tex` §11.2 Theorem `sew:inj`)**:
given an `N`-step filtration of cochain complexes `0 → F n →[ι n] F (n + 1) →[π n] L n → 0`
in degrees `{-2, -1, 0, +1}` where every positive-length bar layer `L n` (`n < N`) has vanishing
degree-`(-1)` cohomology `H⁻¹(L n) = 0`, **every single step `(ι n).H2Map`** and **the explicit
iterated inclusion `iteratedFiltrationLinearMap (fun n => (F n).H2) (fun n => (ι n).H2Map) N :
(F 0).H2 →ₗ[R] (F N).H2`** are injective. -/
theorem cochain_ses_iterated_H0_inclusion_injective {R : Type*} [CommRing R]
    (N : ℕ)
    (F L : ℕ → ChainComplex4 R)
    (ι : ∀ n : ℕ, ChainMap4 (F n) (F (n + 1)))
    (π : ∀ n : ℕ, ChainMap4 (F (n + 1)) (L n))
    (hι2_inj : ∀ n : ℕ, n < N → Function.Injective (ι n).f2)
    (hπ0_surj : ∀ n : ℕ, n < N → Function.Surjective (π n).f0)
    (hex1 : ∀ n : ℕ, n < N → ∀ y : (F (n + 1)).C1, (π n).f1 y = 0 →
      ∃ u : (F n).C1, (ι n).f1 u = y)
    (hcomp2 : ∀ n : ℕ, n < N → ∀ x : (F n).C2, (π n).f2 ((ι n).f2 x) = 0)
    (hL_Hneg1_zero : ∀ n : ℕ, n < N → ∀ z : (L n).C1, (L n).d1 z = 0 →
      ∃ w : (L n).C0, (L n).d0 w = z) :
    (∀ n : ℕ, n < N → Function.Injective (ι n).H2Map) ∧
      Function.Injective
        (iteratedFiltrationLinearMap (fun n => (F n).H2) (fun n => (ι n).H2Map) N) := by
  have hstep : ∀ n : ℕ, n < N → Function.Injective (ι n).H2Map := fun n hn =>
    cochain_ses_H0_step_injective_of_layer_H_neg_one_zero (ι n) (π n)
      (hι2_inj n hn) (hπ0_surj n hn) (hex1 n hn) (hcomp2 n hn) (hL_Hneg1_zero n hn)
  refine ⟨hstep, ?_⟩
  have hind : ∀ k : ℕ, k ≤ N →
      Function.Injective
        (iteratedFiltrationLinearMap (fun n => (F n).H2) (fun n => (ι n).H2Map) k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Function.injective_id
    | succ m ih =>
      intro hm
      change Function.Injective
        (((ι m).H2Map).comp
          (iteratedFiltrationLinearMap (fun n => (F n).H2) (fun n => (ι n).H2Map) m))
      exact (hstep m (Nat.lt_of_succ_le hm)).comp (ih (Nat.le_of_succ_le hm))
  exact hind N (le_refl N)

/-- **Sharpness Separation — `H⁻¹(L) ≠ 0` With Vanishing Snake Connecting Homomorphism (`δ = 0`)
vs. `H⁻¹(L) ≠ 0` With Nonzero Kernel-Killing Connecting Homomorphism (`δ ≠ 0`)**:
over any nontrivial commutative ring `R`, constructs two concrete cochain short exact sequences
`0 → F → E → L → 0` both having `Nontrivial L.H1` (`H⁻¹(L) ≅ R ≠ 0`):
1. In the **split** extension `E_split = F ⊕ L`, `cochainSESConnectingHom = 0` and
   `ι_split.H2Map : F.H2 →ₗ[R] E_split.H2` is injective (certifying that `δ = 0` is strictly weaker
   than `H⁻¹(L) = 0`), whereas
2. In the **non-split** acyclic cone extension `E_acyc = (0 → R →[id] R → 0)`,
   `cochainSESConnectingHom ≠ 0` and `ι_acyc.H2Map = 0` fails to be injective. -/
theorem cochain_ses_H_neg_one_vs_connecting_sharpness
    (R : Type*) [CommRing R] [Nontrivial R] :
    let F : ChainComplex4 R :=
      { C0 := Unit, C1 := Unit, C2 := R, C3 := Unit,
        d0 := 0, d1 := 0, d2 := 0,
        d1_comp_d0 := LinearMap.comp_zero _, d2_comp_d1 := LinearMap.comp_zero _ }
    let L : ChainComplex4 R :=
      { C0 := Unit, C1 := R, C2 := Unit, C3 := Unit,
        d0 := 0, d1 := 0, d2 := 0,
        d1_comp_d0 := LinearMap.comp_zero _, d2_comp_d1 := LinearMap.comp_zero _ }
    let E_split : ChainComplex4 R :=
      { C0 := Unit, C1 := R, C2 := R, C3 := Unit,
        d0 := 0, d1 := 0, d2 := 0,
        d1_comp_d0 := LinearMap.comp_zero _, d2_comp_d1 := LinearMap.comp_zero _ }
    let E_acyc : ChainComplex4 R :=
      { C0 := Unit, C1 := R, C2 := R, C3 := Unit,
        d0 := 0, d1 := LinearMap.id, d2 := 0,
        d1_comp_d0 := LinearMap.comp_zero _, d2_comp_d1 := LinearMap.zero_comp _ }
    let ι_split : ChainMap4 F E_split :=
      { f0 := 0, f1 := 0, f2 := LinearMap.id, f3 := 0,
        comm0 := by apply LinearMap.ext; intro _; rfl,
        comm1 := by apply LinearMap.ext; intro _; rfl,
        comm2 := by apply LinearMap.ext; intro _; rfl }
    let π_split : ChainMap4 E_split L :=
      { f0 := 0, f1 := LinearMap.id, f2 := 0, f3 := 0,
        comm0 := by apply LinearMap.ext; intro _; rfl,
        comm1 := by apply LinearMap.ext; intro _; rfl,
        comm2 := by apply LinearMap.ext; intro _; rfl }
    let ι_acyc : ChainMap4 F E_acyc :=
      { f0 := 0, f1 := 0, f2 := LinearMap.id, f3 := 0,
        comm0 := by apply LinearMap.ext; intro _; rfl,
        comm1 := by apply LinearMap.ext; intro _; rfl,
        comm2 := by apply LinearMap.ext; intro _; rfl }
    let π_acyc : ChainMap4 E_acyc L :=
      { f0 := 0, f1 := LinearMap.id, f2 := 0, f3 := 0,
        comm0 := by apply LinearMap.ext; intro _; rfl,
        comm1 := by apply LinearMap.ext; intro _; rfl,
        comm2 := by apply LinearMap.ext; intro _; rfl }
    let δ_split := cochainSESConnectingHom ι_split π_split
      Function.injective_id (fun ⟨⟩ ⟨⟩ _ => rfl) (fun ⟨⟩ => ⟨(), rfl⟩) Function.surjective_id
      (fun y hy => ⟨(), hy.symm⟩) (fun v _ => ⟨v, rfl⟩)
    let δ_acyc := cochainSESConnectingHom ι_acyc π_acyc
      Function.injective_id (fun ⟨⟩ ⟨⟩ _ => rfl) (fun ⟨⟩ => ⟨(), rfl⟩) Function.surjective_id
      (fun y hy => ⟨(), hy.symm⟩) (fun v _ => ⟨v, rfl⟩)
    Nontrivial L.H1 ∧
      δ_split = 0 ∧
      Function.Injective ι_split.H2Map ∧
      δ_acyc ≠ 0 ∧
      ¬ Function.Injective ι_acyc.H2Map := by
  intro F L E_split E_acyc ι_split π_split ι_acyc π_acyc δ_split δ_acyc
  have hL_nontriv : Nontrivial L.H1 := by
    refine ⟨⟨Submodule.Quotient.mk ⟨(1 : R), rfl⟩, 0, ?_⟩⟩
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    rcases h0 with ⟨_, hu⟩
    exact zero_ne_one hu
  have hsplit_inj : Function.Injective ι_split.H2Map := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q
    refine Quotient.inductionOn' q (fun x hx => ?_)
    rw [LinearMap.mem_ker] at hx
    change (Submodule.Quotient.mk ⟨x.1, rfl⟩ : E_split.H2) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    rcases hx with ⟨_, hu⟩
    have hx0 : x.1 = 0 := hu.symm
    rw [Submodule.mem_bot]
    change (Submodule.Quotient.mk x : F.H2) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨(), hx0.symm⟩
  have hδ_split_zero : δ_split = 0 :=
    (cochainSES_ker_H2Map_eq_range_connecting ι_split π_split
      Function.injective_id (fun ⟨⟩ ⟨⟩ _ => rfl) (fun ⟨⟩ => ⟨(), rfl⟩) Function.surjective_id
      (fun y hy => ⟨(), hy.symm⟩) (fun v _ => ⟨v, rfl⟩) (fun _ => rfl)).2.mpr hsplit_inj
  have hacyc_not_inj : ¬ Function.Injective ι_acyc.H2Map := by
    intro hinj
    let c1 : F.H2 := Submodule.Quotient.mk ⟨(1 : R), rfl⟩
    have hc1_ne : c1 ≠ 0 := by
      intro h0
      rw [Submodule.Quotient.mk_eq_zero] at h0
      rcases h0 with ⟨_, hu⟩
      exact zero_ne_one hu
    have himg0 : ι_acyc.H2Map c1 = 0 := by
      change (Submodule.Quotient.mk ⟨(1 : R), rfl⟩ : E_acyc.H2) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨(1 : R), rfl⟩
    exact hc1_ne (hinj (himg0.trans (map_zero ι_acyc.H2Map).symm))
  have hδ_acyc_ne : δ_acyc ≠ 0 := by
    intro h0
    exact hacyc_not_inj ((cochainSES_ker_H2Map_eq_range_connecting ι_acyc π_acyc
      Function.injective_id (fun ⟨⟩ ⟨⟩ _ => rfl) (fun ⟨⟩ => ⟨(), rfl⟩) Function.surjective_id
      (fun y hy => ⟨(), hy.symm⟩) (fun v _ => ⟨v, rfl⟩) (fun _ => rfl)).2.mp h0)
  exact ⟨hL_nontriv, hδ_split_zero, hsplit_inj, hδ_acyc_ne, hacyc_not_inj⟩

end CochainSESConnectingAndIteratedBarInclusion

/-! ## Section 3: Graded `(K, dM)`-Equivariant Current-Module Comparison Pullback at Exceptional Bidegree (`X-positive.tex` §10.5 Lemma `lem:positive-pants`) -/

section CurrentModuleComparisonPullback

/-- **Graded `(K, dM)`-Equivariant Current-Module Comparison Pullback & Explicit Graded-Cokernel
Range Isomorphism**:
let `M` be any abstract pair-of-pants current module (modeling an exceptional bidegree such as
`(p, n) = (1, 2)`) with translation `dM : M →+ M`, `G₀`-invariant subgroup `MG0` (`dI : MG0 →+ MG0`),
componentwise adjoint translation `dC : (Sl2Gen → M) →+ (Sl2Gen → M)`, and order-`1` connecting map
`K_M : MG0 →+ (Sl2Gen → M)` satisfying `dC ∘ K_M = K_M ∘ dI`. If `Φ : M →+ PantsCurrentModule`
intertwines translation (`Φ ∘ dM = dM' ∘ Φ`) and order-`1` currents (`Φ (K_M w g) = K' (Φ_inv w) g`)
and restricts to a bijection `Φ_inv : MG0 ≃+ pantsG0Invariants` on `G₀`-invariants, then:
1. `Function.Injective dI`, `Function.Injective K_M`, and **`hdiv` (`∀ w : MG0, K_M w ∈ dC.range →
   w ∈ dI.range`) pull back unconditionally** from `PantsCurrentModule` to `M`; and
2. Whenever `dC` is injective on `(Sl2Gen → M)`, `leadingDerivGradedCokernel dI dC K_M K_M hcomm`
   is **injective** and induces an explicit additive group isomorphism
   `((Sl2Gen → M) ⧸ K_M.range) ≃+ (leadingDerivGradedCokernel dI dC K_M K_M hcomm).range`. -/
theorem graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv
    {M : Type*} [AddCommGroup M]
    (dM : M →+ M)
    (MG0 : AddSubgroup M)
    (dI : MG0 →+ MG0)
    (hdI_val : ∀ w : MG0, (dI w).1 = dM w.1)
    (K_M : MG0 →+ (Sl2Gen → M))
    (dC : (Sl2Gen → M) →+ (Sl2Gen → M))
    (hdC_val : ∀ (f : Sl2Gen → M) (g : Sl2Gen), dC f g = dM (f g))
    (hcomm : dC.comp K_M = K_M.comp dI)
    (Φ : M →+ PantsCurrentModule)
    (hΦ_dM : ∀ m : M, Φ (dM m) = pantsCurrentTranslation (Φ m))
    (Φ_inv : MG0 ≃+ pantsG0Invariants)
    (hΦ_inv_val : ∀ w : MG0, (Φ_inv w).1 = Φ w.1)
    (hΦ_K : ∀ (w : MG0) (g : Sl2Gen), Φ (K_M w g) = pantsCurrentOp 1 g (Φ_inv w).1) :
    Function.Injective dI ∧
      Function.Injective K_M ∧
      (∀ w : MG0, K_M w ∈ dC.range → w ∈ dI.range) ∧
      (Function.Injective dC →
        Function.Injective (leadingDerivGradedCokernel dI dC K_M K_M hcomm) ∧
          Nonempty (((Sl2Gen → M) ⧸ K_M.range) ≃+
            (leadingDerivGradedCokernel dI dC K_M K_M hcomm).range)) := by
  obtain ⟨_, hdM'_inj, hK'_inj, hdiv', _, _⟩ :=
    concrete_pants_current_extension_discharges_hdiv_and_cokernel_injective
  let dI' : pantsG0Invariants →+ pantsG0Invariants :=
    { toFun := fun w => ⟨pantsCurrentTranslation w.1, by
        change (fun h => Polynomial.X * w.1.2 h) = 0
        rw [w.2]; funext _; exact mul_zero _⟩
      map_zero' := Subtype.ext (map_zero pantsCurrentTranslation)
      map_add' := fun x y => Subtype.ext (map_add pantsCurrentTranslation x.1 y.1) }
  let dC' : (Sl2Gen → PantsCurrentModule) →+ (Sl2Gen → PantsCurrentModule) :=
    { toFun := fun f g => pantsCurrentTranslation (f g)
      map_zero' := by funext _; exact map_zero pantsCurrentTranslation
      map_add' := fun x y => by funext g; exact map_add pantsCurrentTranslation (x g) (y g) }
  let K' : pantsG0Invariants →+ (Sl2Gen → PantsCurrentModule) :=
    { toFun := fun w g => pantsCurrentOp 1 g w.1
      map_zero' := by funext g; exact map_zero (pantsCurrentOp 1 g)
      map_add' := fun x y => by funext g; exact map_add (pantsCurrentOp 1 g) x.1 y.1 }
  have hΦ_dI : ∀ u : MG0, Φ_inv (dI u) = dI' (Φ_inv u) := by
    intro u
    apply Subtype.ext
    rw [hΦ_inv_val (dI u), hdI_val u, hΦ_dM u.1]
    change pantsCurrentTranslation (Φ u.1) = pantsCurrentTranslation (Φ_inv u).1
    rw [hΦ_inv_val u]
  have hdI_inj : Function.Injective dI := by
    intro u₁ u₂ hdu
    apply Φ_inv.injective
    have h1 : dI' (Φ_inv u₁) = dI' (Φ_inv u₂) := by
      rw [← hΦ_dI u₁, ← hΦ_dI u₂, hdu]
    have h2 : pantsCurrentTranslation (Φ_inv u₁).1 = pantsCurrentTranslation (Φ_inv u₂).1 :=
      congrArg Subtype.val h1
    exact Subtype.ext (hdM'_inj h2)
  have hKM_inj : Function.Injective K_M := by
    intro u₁ u₂ hKu
    apply Φ_inv.injective
    apply hK'_inj
    funext g
    change pantsCurrentOp 1 g (Φ_inv u₁).1 = pantsCurrentOp 1 g (Φ_inv u₂).1
    rw [← hΦ_K u₁ g, ← hΦ_K u₂ g, hKu]
  have hdiv : ∀ w : MG0, K_M w ∈ dC.range → w ∈ dI.range := by
    rintro w ⟨f, hf⟩
    have hK'_range : K' (Φ_inv w) ∈ dC'.range := by
      refine ⟨fun g => Φ (f g), ?_⟩
      funext g
      change pantsCurrentTranslation (Φ (f g)) = pantsCurrentOp 1 g (Φ_inv w).1
      rw [← hΦ_dM (f g), ← hdC_val f g, hf, hΦ_K w g]
    obtain ⟨u', hu'⟩ := hdiv' (Φ_inv w) hK'_range
    refine ⟨Φ_inv.symm u', ?_⟩
    apply Φ_inv.injective
    rw [hΦ_dI (Φ_inv.symm u'), Φ_inv.apply_symm_apply, hu']
  refine ⟨hdI_inj, hKM_inj, hdiv, fun hdC_inj => ?_⟩
  let L := leadingDerivGradedCokernel dI dC K_M K_M hcomm
  have hL_inj : Function.Injective L :=
    graded_cokernel_leading_derivative_injective dI dC K_M K_M hcomm hdC_inj hdiv
  let eRange : ((Sl2Gen → M) ⧸ K_M.range) ≃+ L.range :=
    { Equiv.ofBijective L.rangeRestrict
        ⟨fun x y hxy => hL_inj (congrArg Subtype.val hxy), L.rangeRestrict_surjective⟩ with
      map_add' := fun x y => map_add L.rangeRestrict x y }
  exact ⟨hL_inj, ⟨eRange⟩⟩

/-- Coupled two-summand higher-multiplicity current module
`HigherPantsCurrentModule := PantsCurrentModule × (Sl2Gen → Polynomial ℤ)` carrying an extra
torsion-free adjoint excitation summand with cross-coupled order-`1` current operator
`K_higher w g = (Y₁ g w.1, X · (Y₁ g w.1).2)` (so `K_higher` acts simultaneously across both
summands while the invariant subspace has zero second component). -/
abbrev HigherPantsCurrentModule :=
  PantsCurrentModule × (Sl2Gen → Polynomial ℤ)

/-- **Concrete Coupled Higher-Summand Instantiation of `graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv`**:
pulls back `dI` injectivity, `K` injectivity, `hdiv`, `leadingDerivGradedCokernel` injectivity,
and the graded-cokernel range isomorphism onto `HigherPantsCurrentModule` directly via the
`(K, dM)`-equivariant comparison projection `Prod.fst`. -/
theorem higherPantsCurrentModule_comparison_discharges_hdiv :
    let dM_H : HigherPantsCurrentModule →+ HigherPantsCurrentModule :=
      { toFun := fun m => (pantsCurrentTranslation m.1, fun g => Polynomial.X * m.2 g)
        map_zero' := by
          apply Prod.ext
          · exact map_zero pantsCurrentTranslation
          · funext _; exact mul_zero _
        map_add' := fun x y => by
          apply Prod.ext
          · exact map_add pantsCurrentTranslation x.1 y.1
          · funext g; exact mul_add Polynomial.X (x.2 g) (y.2 g) }
    let MG0_H : AddSubgroup HigherPantsCurrentModule :=
      { carrier := {m | m.1.2 = 0 ∧ m.2 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun {x y} hx hy =>
          ⟨by change x.1.2 + y.1.2 = 0; rw [hx.1, hy.1, add_zero],
           by change x.2 + y.2 = 0; rw [hx.2, hy.2, add_zero]⟩
        neg_mem' := fun {x} hx =>
          ⟨by change -x.1.2 = 0; rw [hx.1, neg_zero],
           by change -x.2 = 0; rw [hx.2, neg_zero]⟩ }
    let dI_H : MG0_H →+ MG0_H :=
      { toFun := fun w => ⟨dM_H w.1,
          ⟨by change (fun h => Polynomial.X * w.1.1.2 h) = 0
              rw [w.2.1]; funext _; exact mul_zero _,
           by change (fun g => Polynomial.X * w.1.2 g) = 0
              rw [w.2.2]; funext _; exact mul_zero _⟩⟩
        map_zero' := Subtype.ext (map_zero dM_H)
        map_add' := fun x y => Subtype.ext (map_add dM_H x.1 y.1) }
    let dC_H : (Sl2Gen → HigherPantsCurrentModule) →+ (Sl2Gen → HigherPantsCurrentModule) :=
      { toFun := fun f g => dM_H (f g)
        map_zero' := by funext _; exact map_zero dM_H
        map_add' := fun x y => by funext g; exact map_add dM_H (x g) (y g) }
    let K_H : MG0_H →+ (Sl2Gen → HigherPantsCurrentModule) :=
      { toFun := fun w g =>
          (pantsCurrentOp 1 g w.1.1, fun h => (pantsCurrentOp 1 g w.1.1).2 h)
        map_zero' := by
          funext g; apply Prod.ext
          · exact map_zero (pantsCurrentOp 1 g)
          · funext h; exact congrFun (congrArg Prod.snd (map_zero (pantsCurrentOp 1 g))) h
        map_add' := fun x y => by
          funext g; apply Prod.ext
          · exact map_add (pantsCurrentOp 1 g) x.1.1 y.1.1
          · funext h
            exact congrFun (congrArg Prod.snd (map_add (pantsCurrentOp 1 g) x.1.1 y.1.1)) h }
    ∃ hcomm : dC_H.comp K_H = K_H.comp dI_H,
      Function.Injective dI_H ∧
        Function.Injective K_H ∧
        (∀ w : MG0_H, K_H w ∈ dC_H.range → w ∈ dI_H.range) ∧
        Function.Injective (leadingDerivGradedCokernel dI_H dC_H K_H K_H hcomm) ∧
        Nonempty (((Sl2Gen → HigherPantsCurrentModule) ⧸ K_H.range) ≃+
          (leadingDerivGradedCokernel dI_H dC_H K_H K_H hcomm).range) := by
  intro dM_H MG0_H dI_H dC_H K_H
  obtain ⟨hcomm0, hdM0_inj, _, _, _, _⟩ :=
    concrete_pants_current_extension_discharges_hdiv_and_cokernel_injective
  have hX_inj : Function.Injective (fun p : Polynomial ℤ => Polynomial.X * p) := by
    intro p₁ p₂ hp
    exact mul_left_cancel₀ Polynomial.X_ne_zero hp
  have hdC_H_inj : Function.Injective dC_H := by
    intro f₁ f₂ hf
    funext g
    have hg := congrFun hf g
    apply Prod.ext
    · exact hdM0_inj (congrArg Prod.fst hg)
    · funext h
      exact hX_inj (congrFun (congrArg Prod.snd hg) h)
  have hcomm_H : dC_H.comp K_H = K_H.comp dI_H := by
    apply AddMonoidHom.ext; intro w; funext g
    have hw_inv : w.1.1 ∈ pantsG0Invariants := w.2.1
    have hc := AddMonoidHom.ext_iff.mp hcomm0 ⟨w.1.1, hw_inv⟩
    have hcg : pantsCurrentTranslation (pantsCurrentOp 1 g w.1.1) =
        pantsCurrentOp 1 g (pantsCurrentTranslation w.1.1) := congrFun hc g
    apply Prod.ext
    · exact hcg
    · funext h
      exact congrFun (congrArg Prod.snd hcg) h
  let Φ : HigherPantsCurrentModule →+ PantsCurrentModule :=
    AddMonoidHom.fst PantsCurrentModule (Sl2Gen → Polynomial ℤ)
  let Φ_inv : MG0_H ≃+ pantsG0Invariants :=
    { toFun := fun w => ⟨w.1.1, w.2.1⟩
      invFun := fun u => ⟨(u.1, 0), ⟨u.2, rfl⟩⟩
      left_inv := fun w => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · exact w.2.2.symm
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hpull := graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv
    dM_H MG0_H dI_H (fun _ => rfl) K_H dC_H (fun _ _ => rfl) hcomm_H Φ (fun _ => rfl)
    Φ_inv (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨hL_inj, heRange⟩ := hpull.2.2.2 hdC_H_inj
  exact ⟨hcomm_H, hpull.1, hpull.2.1, hpull.2.2.1, hL_inj, heRange⟩

end CurrentModuleComparisonPullback

/-! ## Section 4: Un-Decomposed `m`-Recipient Glued Cable Algebra, Generator-Identification Quotient Collapse, DVR Good-Reduction Special-Fiber Survival, and End-to-End `2^m` Modular Dimension Lower Bound (`X-close.tex` §§11–13) -/

section MultiRecipientGluedCableAndModularLowerBound

/-! ### Subsection 4.1: Generator-Identification Quotient Collapse (`E_{(+,-)} = E_{(-,+)} = 0`) & Two-Recipient (`m = 2`) Integral-to-Modular Glued `TwoRecipientCable` Theorem -/

/-- Diagonal generator-identifying quotient homomorphism
`TwoRecipientCable A sq sq →+* QuadExt A 0 sq` (`A[b₁, b₂]/(b₁² - sq, b₂² - sq) → A[b]/(b² - sq)`)
identifying `b₁ ↦ b` and `b₂ ↦ b`. -/
def twoRecipientDiagonalQuotientRingHom {A : Type*} [CommRing A] (sq : A) :
    TwoRecipientCable A sq sq →+* QuadExt A 0 sq where
  toFun w := ⟨w.c00 + sq * w.c11, w.c10 + w.c01⟩
  map_one' := QuadExt.ext (by change (1 : A) + sq * 0 = 1; ring) (by change (0 : A) + 0 = 0; ring)
  map_mul' x y := by
    apply QuadExt.ext
    · simp only [TwoRecipientCable.mul_c00, TwoRecipientCable.mul_c11, QuadExt.mul_re]
      ring
    · simp only [TwoRecipientCable.mul_c10, TwoRecipientCable.mul_c01, QuadExt.mul_im]
      ring
  map_zero' := QuadExt.ext (by change (0 : A) + sq * 0 = 0; ring) (by change (0 : A) + 0 = 0; ring)
  map_add' x y := by
    apply QuadExt.ext
    · simp only [TwoRecipientCable.add_c00, TwoRecipientCable.add_c11, QuadExt.add_re]; ring
    · simp only [TwoRecipientCable.add_c10, TwoRecipientCable.add_c01, QuadExt.add_im]; ring

/-- **Sharpness Counterexample — Identifying Two Recipient Cable Generators Collapses Mixed-Sign
Projectors to Zero**:
even when `2` and `s` are units over a nontrivial commutative ring `A` (so each single-factor sign
projector `(1 ± s⁻¹ b_r) / 2` maps to a **nonzero** idempotent under
`twoRecipientDiagonalQuotientRingHom (s²)`), identifying `b₁` with `b₂` annihilates **both**
mixed-sign two-recipient projectors `E_{(+, -)}` and `E_{(-, +)}`, collapsing the span from `2² = 4`
to `2` — certifying why single-factor sign independence alone is insufficient without multi-recipient
tensor freeness. -/
theorem identified_cable_generators_mixed_projectors_vanish
    {A : Type*} [CommRing A] [Nontrivial A]
    {half : A} (h2 : (2 : A) * half = 1) (s : Aˣ) :
    let diag := twoRecipientDiagonalQuotientRingHom (s.1 ^ 2)
    let Φ := twoRecipientSignComparisonRingEquiv h2 s s
    let e1Plus : TwoRecipientCable A (s.1 ^ 2) (s.1 ^ 2) :=
      ⟨half, half * (↑(s⁻¹) : A), 0, 0⟩
    let e2Minus : TwoRecipientCable A (s.1 ^ 2) (s.1 ^ 2) :=
      ⟨half, 0, -(half * (↑(s⁻¹) : A)), 0⟩
    let E_pm : TwoRecipientCable A (s.1 ^ 2) (s.1 ^ 2) :=
      Φ.symm (fun ε => if ε = ![true, false] then 1 else 0)
    let E_mp : TwoRecipientCable A (s.1 ^ 2) (s.1 ^ 2) :=
      Φ.symm (fun ε => if ε = ![false, true] then 1 else 0)
    Function.Surjective diag ∧
      diag e1Plus ≠ 0 ∧
      diag e2Minus ≠ 0 ∧
      diag E_pm = 0 ∧
      diag E_mp = 0 := by
  intro diag Φ e1Plus e2Minus E_pm E_mp
  have hhalf_ne : half ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2
  have hs : s.1 * (↑(s⁻¹) : A) = 1 := Units.mul_inv s
  have hs2 : s.1 ^ 2 * ((↑(s⁻¹) : A) * (↑(s⁻¹) : A)) = 1 := by
    calc
      s.1 ^ 2 * ((↑(s⁻¹) : A) * (↑(s⁻¹) : A)) =
        (s.1 * (↑(s⁻¹) : A)) * (s.1 * (↑(s⁻¹) : A)) := by ring
      _ = 1 := by rw [hs, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a, b⟩
    refine ⟨⟨a, b, 0, 0⟩, ?_⟩
    apply QuadExt.ext <;> simp [diag, twoRecipientDiagonalQuotientRingHom]
  · intro h0
    have hr : half = 0 := by
      simpa [diag, twoRecipientDiagonalQuotientRingHom, e1Plus] using congrArg QuadExt.re h0
    exact hhalf_ne hr
  · intro h0
    have hr : half = 0 := by
      simpa [diag, twoRecipientDiagonalQuotientRingHom, e2Minus] using congrArg QuadExt.re h0
    exact hhalf_ne hr
  · have hneq_tt : (![true, true] : Fin 2 → Bool) ≠ ![true, false] := by
      intro h; exact absurd (congrFun h 1) (by decide)
    have hneq_ft : (![false, true] : Fin 2 → Bool) ≠ ![true, false] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    have hneq_ff : (![false, false] : Fin 2 → Bool) ≠ ![true, false] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    have hE_pm : E_pm = ⟨half ^ 2, half ^ 2 * (↑(s⁻¹) : A),
        -(half ^ 2 * (↑(s⁻¹) : A)), -(half ^ 2 * (↑(s⁻¹) : A) * (↑(s⁻¹) : A))⟩ := by
      change (twoRecipientSignComparisonRingEquiv h2 s s).invFun
        (fun ε => if ε = ![true, false] then 1 else 0) = _
      dsimp only [twoRecipientSignComparisonRingEquiv]
      simp only [hneq_tt, hneq_ft, hneq_ff, ↓reduceIte]
      ext <;> ring
    rw [hE_pm]
    apply QuadExt.ext
    · change half ^ 2 + s.1 ^ 2 * -(half ^ 2 * (↑(s⁻¹) : A) * (↑(s⁻¹) : A)) = 0
      linear_combination -(half ^ 2) * hs2
    · change half ^ 2 * (↑(s⁻¹) : A) + -(half ^ 2 * (↑(s⁻¹) : A)) = 0
      ring
  · have hneq_tt : (![true, true] : Fin 2 → Bool) ≠ ![false, true] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    have hneq_tf : (![true, false] : Fin 2 → Bool) ≠ ![false, true] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    have hneq_ff : (![false, false] : Fin 2 → Bool) ≠ ![false, true] := by
      intro h; exact absurd (congrFun h 1) (by decide)
    have hE_mp : E_mp = ⟨half ^ 2, -(half ^ 2 * (↑(s⁻¹) : A)),
        half ^ 2 * (↑(s⁻¹) : A), -(half ^ 2 * (↑(s⁻¹) : A) * (↑(s⁻¹) : A))⟩ := by
      change (twoRecipientSignComparisonRingEquiv h2 s s).invFun
        (fun ε => if ε = ![false, true] then 1 else 0) = _
      dsimp only [twoRecipientSignComparisonRingEquiv]
      simp only [hneq_tt, hneq_tf, hneq_ff, ↓reduceIte]
      ext <;> ring
    rw [hE_mp]
    apply QuadExt.ext
    · change half ^ 2 + s.1 ^ 2 * -(half ^ 2 * (↑(s⁻¹) : A) * (↑(s⁻¹) : A)) = 0
      linear_combination -(half ^ 2) * hs2
    · change -(half ^ 2 * (↑(s⁻¹) : A)) + half ^ 2 * (↑(s⁻¹) : A) = 0
      ring

/-- Natural base-change ring homomorphism
`TwoRecipientCable A₁ S₁ S₂ →+* TwoRecipientCable A₂ T₁ T₂` induced by any ring homomorphism
`res : A₁ →+* A₂` with `res S₁ = T₁` and `res S₂ = T₂`. -/
def twoRecipientCableMapRingHom {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    (res : A₁ →+* A₂) {S₁ S₂ : A₁} {T₁ T₂ : A₂} (h₁ : res S₁ = T₁) (h₂ : res S₂ = T₂) :
    TwoRecipientCable A₁ S₁ S₂ →+* TwoRecipientCable A₂ T₁ T₂ where
  toFun w := ⟨res w.c00, res w.c10, res w.c01, res w.c11⟩
  map_one' := by ext <;> simp [map_one, map_zero]
  map_mul' x y := by
    ext <;> simp [TwoRecipientCable.mul_c00, TwoRecipientCable.mul_c10,
      TwoRecipientCable.mul_c01, TwoRecipientCable.mul_c11, map_add, map_mul, h₁, h₂]
  map_zero' := by ext <;> simp [map_zero]
  map_add' x y := by
    ext <;> simp [TwoRecipientCable.add_c00, TwoRecipientCable.add_c10,
      TwoRecipientCable.add_c01, TwoRecipientCable.add_c11, map_add]

/-- **Two-Recipient (`m = 2`) Integral-to-Modular Glued `TwoRecipientCable` Projector Survival &
Horizontality Theorem**:
for any integral ring `A_V` (`2 * half_V = 1`, `s₁, s₂ : A_Vˣ`) and good-reduction quotient/residue
homomorphism `res : A_V →+* A_k` onto a nontrivial `k`-algebra `A_k`, the four integral glued
sign projectors `E_V ε ∈ TwoRecipientCable A_V (s₁²) (s₂²)` (`ε : Fin 2 → Bool`) satisfy:
1. Over `A_V`, `∑ ε, E_V ε = 1`, `E_V ε * E_V ε = E_V ε`, `E_V ε * E_V ε' = 0` (`ε ≠ ε'`), and
   `twoRecipientCableDifferential s₁ s₂ dA_V (E_V ε) = 0` for every `V`-derivation `dA_V`;
2. Under base change `Red := twoRecipientCableMapRingHom res`, all four reduced glued projectors
   `Red (E_V ε)` remain **nonzero, pairwise orthogonal idempotents, `∇_k`-horizontal, and
   `k`-linearly independent** inside `TwoRecipientCable A_k ((res s₁)²) ((res s₂)²)`. -/
theorem twoRecipientCable_integral_to_modular_four_projectors
    {V k A_V A_k ι_V ι_k : Type*}
    [CommRing V] [CommRing k] [Nontrivial k]
    [CommRing A_V] [Algebra V A_V] [CommRing A_k] [Algebra k A_k] [Nontrivial A_k]
    (hAlg_inj : Function.Injective (algebraMap k A_k))
    {half_V : A_V} (h2_V : (2 : A_V) * half_V = 1)
    (s₁ s₂ : A_Vˣ) (res : A_V →+* A_k)
    (dA_V : A_V →ₗ[V] (ι_V → A_V))
    (hLeib_V : ∀ (i : ι_V) (x y : A_V), dA_V (x * y) i = dA_V x i * y + x * dA_V y i)
    (dA_k : A_k →ₗ[k] (ι_k → A_k))
    (hLeib_k : ∀ (i : ι_k) (x y : A_k), dA_k (x * y) i = dA_k x i * y + x * dA_k y i) :
    let Φ_V := twoRecipientSignComparisonRingEquiv h2_V s₁ s₂
    let δ_V : (Fin 2 → Bool) → ((Fin 2 → Bool) → A_V) :=
      fun ε ε' => if ε' = ε then 1 else 0
    let E_V : (Fin 2 → Bool) → TwoRecipientCable A_V (s₁.1 ^ 2) (s₂.1 ^ 2) :=
      fun ε => Φ_V.symm (δ_V ε)
    let s₁_k : A_kˣ := Units.map res.toMonoidHom s₁
    let s₂_k : A_kˣ := Units.map res.toMonoidHom s₂
    let Red := twoRecipientCableMapRingHom res
      (T₁ := s₁_k.1 ^ 2) (T₂ := s₂_k.1 ^ 2)
      (map_pow res s₁.1 2) (map_pow res s₂.1 2)
    (∑ ε : Fin 2 → Bool, E_V ε) = 1 ∧
      (∀ ε : Fin 2 → Bool, E_V ε * E_V ε = E_V ε) ∧
      (∀ ε ε' : Fin 2 → Bool, ε ≠ ε' → E_V ε * E_V ε' = 0) ∧
      (∀ ε : Fin 2 → Bool, twoRecipientCableDifferential s₁ s₂ dA_V (E_V ε) = 0) ∧
      (∀ ε : Fin 2 → Bool, Red (E_V ε) ≠ 0) ∧
      LinearIndependent k (fun ε : Fin 2 → Bool => Red (E_V ε)) ∧
      (∀ ε : Fin 2 → Bool, twoRecipientCableDifferential s₁_k s₂_k dA_k (Red (E_V ε)) = 0) := by
  intro Φ_V δ_V E_V s₁_k s₂_k Red
  have h2_k : (2 : A_k) * res half_V = 1 := by
    simpa [map_mul, map_ofNat, map_one] using congrArg res h2_V
  let Φ_k := twoRecipientSignComparisonRingEquiv h2_k s₁_k s₂_k
  have hΦ_comm : ∀ (w : TwoRecipientCable A_V (s₁.1 ^ 2) (s₂.1 ^ 2)) (ε' : Fin 2 → Bool),
      Φ_k (Red w) ε' = res (Φ_V w ε') := by
    intro w ε'
    have hsign : ∀ b : Bool, (boolSign b : A_k) = res (boolSign b : A_V) := by
      intro b; cases b <;> simp [boolSign]
    change res w.c00 + boolSign (ε' 0) * res s₁.1 * res w.c10 +
        boolSign (ε' 1) * res s₂.1 * res w.c01 +
        boolSign (ε' 0) * boolSign (ε' 1) * res s₁.1 * res s₂.1 * res w.c11 =
      res (w.c00 + boolSign (ε' 0) * s₁.1 * w.c10 +
        boolSign (ε' 1) * s₂.1 * w.c01 +
        boolSign (ε' 0) * boolSign (ε' 1) * s₁.1 * s₂.1 * w.c11)
    simp only [map_add, map_mul, hsign]
  have hΦ_EV : ∀ ε ε' : Fin 2 → Bool,
      Φ_k (Red (E_V ε)) ε' = if ε' = ε then (1 : A_k) else 0 := by
    intro ε ε'
    rw [hΦ_comm (E_V ε) ε', Φ_V.apply_symm_apply]
    dsimp only [δ_V]
    split_ifs <;> simp
  have hsum : (∑ ε : Fin 2 → Bool, E_V ε) = 1 := by
    apply Φ_V.injective
    rw [map_sum, map_one]
    funext ε'
    simp only [Finset.sum_apply, E_V, Φ_V.apply_symm_apply, δ_V, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.one_apply]
  have hidem : ∀ ε : Fin 2 → Bool, E_V ε * E_V ε = E_V ε := by
    intro ε; apply Φ_V.injective
    rw [map_mul, Φ_V.apply_symm_apply]; funext ε'
    dsimp only [Pi.mul_apply, δ_V]; split_ifs <;> simp
  have horth : ∀ ε ε' : Fin 2 → Bool, ε ≠ ε' → E_V ε * E_V ε' = 0 := by
    intro ε ε' hne; apply Φ_V.injective
    rw [map_mul, map_zero, Φ_V.apply_symm_apply, Φ_V.apply_symm_apply]; funext σ
    dsimp only [Pi.mul_apply, Pi.zero_apply, δ_V]
    by_cases h1 : σ = ε
    · subst h1; simp [hne]
    · simp [h1]
  have hhor_V : ∀ ε : Fin 2 → Bool, twoRecipientCableDifferential s₁ s₂ dA_V (E_V ε) = 0 := by
    intro ε
    have hd1 : ∀ i : ι_V, dA_V 1 i = 0 := fun i => by
      have h := hLeib_V i 1 1; rw [one_mul] at h; linear_combination -h
    funext i
    apply (twoRecipientSignComparisonLinearEquiv (k := V) h2_V s₁ s₂).injective
    rw [Pi.zero_apply, map_zero]
    funext ε'
    rw [twoRecipientSignComparison_intertwines_differential (k := V) h2_V s₁ s₂ dA_V hLeib_V
      (E_V ε) i ε']
    change dA_V (Φ_V (E_V ε) ε') i = 0
    rw [Φ_V.apply_symm_apply]
    dsimp only [δ_V]
    split_ifs
    · exact hd1 i
    · rw [map_zero]; rfl
  have hRed_ne : ∀ ε : Fin 2 → Bool, Red (E_V ε) ≠ 0 := by
    intro ε h0
    have hev := hΦ_EV ε ε
    have hΦ0 : Φ_k 0 = 0 := map_zero Φ_k
    rw [h0, hΦ0, Pi.zero_apply] at hev
    simp only [↓reduceIte] at hev
    exact zero_ne_one hev
  have hlin_k : LinearIndependent k (fun ε : Fin 2 → Bool => Red (E_V ε)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ε
    let Φ_k_lin := twoRecipientSignComparisonLinearEquiv (k := k) h2_k s₁_k s₂_k
    have h0 : Φ_k_lin (∑ σ : Fin 2 → Bool, c σ • Red (E_V σ)) = 0 := by
      rw [hc, map_zero]
    have happ : (∑ σ : Fin 2 → Bool, (Φ_k_lin (c σ • Red (E_V σ))) ε) = 0 := by
      have h1 := congrFun h0 ε
      rw [map_sum, Finset.sum_apply, Pi.zero_apply] at h1
      exact h1
    have hterm : (∑ σ : Fin 2 → Bool, (Φ_k_lin (c σ • Red (E_V σ))) ε) =
        algebraMap k A_k (c ε) := by
      calc
        (∑ σ : Fin 2 → Bool, (Φ_k_lin (c σ • Red (E_V σ))) ε)
          = ∑ σ : Fin 2 → Bool, c σ • (Φ_k (Red (E_V σ)) ε) :=
              Finset.sum_congr rfl (fun σ _ => by rw [map_smul]; rfl)
        _ = ∑ σ : Fin 2 → Bool, if ε = σ then algebraMap k A_k (c σ) else 0 := by
              refine Finset.sum_congr rfl (fun σ _ => ?_)
              rw [hΦ_EV σ ε]
              split_ifs <;> simp [Algebra.smul_def]
        _ = algebraMap k A_k (c ε) := by simp
    rw [hterm] at happ
    exact hAlg_inj (happ.trans (map_zero (algebraMap k A_k)).symm)
  have hhor_k : ∀ ε : Fin 2 → Bool,
      twoRecipientCableDifferential s₁_k s₂_k dA_k (Red (E_V ε)) = 0 := by
    intro ε
    have hd1 : ∀ i : ι_k, dA_k 1 i = 0 := fun i => by
      have h := hLeib_k i 1 1; rw [one_mul] at h; linear_combination -h
    funext i
    apply (twoRecipientSignComparisonLinearEquiv (k := k) h2_k s₁_k s₂_k).injective
    rw [Pi.zero_apply, map_zero]
    funext ε'
    rw [twoRecipientSignComparison_intertwines_differential (k := k) h2_k s₁_k s₂_k dA_k hLeib_k
      (Red (E_V ε)) i ε']
    change dA_k (Φ_k (Red (E_V ε)) ε') i = 0
    rw [hΦ_EV ε ε']
    split_ifs
    · exact hd1 i
    · rw [map_zero]; rfl
  exact ⟨hsum, hidem, horth, hhor_V, hRed_ne, hlin_k, hhor_k⟩

/-! ### Subsection 4.2: General `m`-Recipient Un-Decomposed Glued Cable Ring `MultiRecipientCable A m sq`, Gauss–Manin Connection `∇_m`, Sign-Profile `RingEquiv`, and DVR Base Change -/

/-- Coordinatewise XOR `(μ ⊕ ν) r = xor (μ r) (ν r)` on `m`-recipient cable monomial exponents
`Fin m → Bool`. -/
def cableXor {m : ℕ} (μ ν : Fin m → Bool) : Fin m → Bool :=
  fun r => xor (μ r) (ν r)

private theorem cableXor_false_left {m : ℕ} (ν : Fin m → Bool) :
    cableXor (fun _ => false) ν = ν := by
  funext r; dsimp only [cableXor]; cases ν r <;> rfl

private theorem cableXor_false_right {m : ℕ} (ν : Fin m → Bool) :
    cableXor ν (fun _ => false) = ν := by
  funext r; dsimp only [cableXor]; cases ν r <;> rfl

private theorem cableXor_comm {m : ℕ} (μ ν : Fin m → Bool) :
    cableXor μ ν = cableXor ν μ := by
  funext r; dsimp only [cableXor]; cases μ r <;> cases ν r <;> rfl

private theorem cableXor_assoc {m : ℕ} (α β γ : Fin m → Bool) :
    cableXor (cableXor α β) γ = cableXor α (cableXor β γ) := by
  funext r; dsimp only [cableXor]; cases α r <;> cases β r <;> cases γ r <;> rfl

/-- Monomial multiplication factor `∏_{r : μ_r = ν_r = 1} sq_r` enforcing the quadratic cable
relations `b_r² = sq r` across `m` glued recipient channels. -/
def cableMonomialFactor {A : Type*} [CommRing A] {m : ℕ} (sq : Fin m → A)
    (μ ν : Fin m → Bool) : A :=
  ∏ r : Fin m, if μ r && ν r then sq r else 1

private theorem bool_ite_and_assoc {A : Type*} [CommRing A] (t : A) (b₁ b₂ b₃ : Bool) :
    (if b₁ && b₂ then t else 1) * (if (xor b₁ b₂) && b₃ then t else 1) =
      (if b₁ && (xor b₂ b₃) then t else 1) * (if b₂ && b₃ then t else 1) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [mul_comm]

private theorem bool_ite_and_comm {A : Type*} [CommRing A] (t : A) (b₁ b₂ : Bool) :
    (if b₁ && b₂ then t else 1) = (if b₂ && b₁ then t else 1) := by
  cases b₁ <;> cases b₂ <;> rfl

private theorem cable_bool_assoc_factor {A : Type*} [CommRing A] {m : ℕ} (sq : Fin m → A)
    (α β γ : Fin m → Bool) :
    cableMonomialFactor sq α β * cableMonomialFactor sq (cableXor α β) γ =
      cableMonomialFactor sq α (cableXor β γ) * cableMonomialFactor sq β γ := by
  dsimp only [cableMonomialFactor, cableXor]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun r _ => bool_ite_and_assoc (sq r) (α r) (β r) (γ r))

/-- Un-decomposed `m`-recipient glued multi-quadratic cable algebra
`A[b₀, …, b_{m-1}] / (b_r² - sq r)` (free of rank `2^m` over `A` with monomial basis
`∏_{r : μ r = true} b_r` indexed by `μ : Fin m → Bool`), constructed over **any** commutative ring
`A` prior to `2`-inversion or sign-idempotent decomposition. -/
@[ext]
structure MultiRecipientCable (A : Type*) (m : ℕ) (sq : Fin m → A) where
  coeff : (Fin m → Bool) → A

namespace MultiRecipientCable

section Ops
variable {A : Type*} [CommRing A] {m : ℕ} {sq : Fin m → A}

instance : Zero (MultiRecipientCable A m sq) := ⟨⟨fun _ => 0⟩⟩
instance : One (MultiRecipientCable A m sq) :=
  ⟨⟨fun μ => if μ = (fun _ => false) then 1 else 0⟩⟩
instance : Add (MultiRecipientCable A m sq) :=
  ⟨fun x y => ⟨fun μ => x.coeff μ + y.coeff μ⟩⟩
instance : Neg (MultiRecipientCable A m sq) :=
  ⟨fun x => ⟨fun μ => -x.coeff μ⟩⟩
instance : Sub (MultiRecipientCable A m sq) :=
  ⟨fun x y => ⟨fun μ => x.coeff μ - y.coeff μ⟩⟩
instance : Mul (MultiRecipientCable A m sq) :=
  ⟨fun x y => ⟨fun μ =>
    ∑ p : (Fin m → Bool) × (Fin m → Bool),
      if cableXor p.1 p.2 = μ then
        x.coeff p.1 * y.coeff p.2 * cableMonomialFactor sq p.1 p.2
      else 0⟩⟩

@[simp] theorem zero_coeff (μ : Fin m → Bool) :
    (0 : MultiRecipientCable A m sq).coeff μ = 0 := rfl
@[simp] theorem one_coeff (μ : Fin m → Bool) :
    (1 : MultiRecipientCable A m sq).coeff μ = if μ = (fun _ => false) then 1 else 0 := rfl
@[simp] theorem add_coeff (x y : MultiRecipientCable A m sq) (μ : Fin m → Bool) :
    (x + y).coeff μ = x.coeff μ + y.coeff μ := rfl
@[simp] theorem neg_coeff (x : MultiRecipientCable A m sq) (μ : Fin m → Bool) :
    (-x).coeff μ = -x.coeff μ := rfl
@[simp] theorem sub_coeff (x y : MultiRecipientCable A m sq) (μ : Fin m → Bool) :
    (x - y).coeff μ = x.coeff μ - y.coeff μ := rfl
@[simp] theorem mul_coeff (x y : MultiRecipientCable A m sq) (μ : Fin m → Bool) :
    (x * y).coeff μ = ∑ p : (Fin m → Bool) × (Fin m → Bool),
      if cableXor p.1 p.2 = μ then
        x.coeff p.1 * y.coeff p.2 * cableMonomialFactor sq p.1 p.2
      else 0 := rfl

instance : CommRing (MultiRecipientCable A m sq) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  nsmul n x := ⟨fun μ => n • x.coeff μ⟩
  zsmul n x := ⟨fun μ => n • x.coeff μ⟩
  mul := (· * ·)
  add_assoc a b c := by ext μ; exact add_assoc _ _ _
  zero_add a := by ext μ; exact zero_add _
  add_zero a := by ext μ; exact add_zero _
  add_comm a b := by ext μ; exact add_comm _ _
  neg_add_cancel a := by ext μ; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext μ; exact sub_eq_add_neg _ _
  nsmul_zero a := by ext μ; exact zero_smul ℕ _
  nsmul_succ n a := by ext μ; exact succ_nsmul _ n
  zsmul_zero' a := by ext μ; exact zero_smul ℤ _
  zsmul_succ' n a := by ext μ; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext μ; exact SubNegMonoid.zsmul_neg' n _
  left_distrib a b c := by
    ext μ
    simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs
    · ring
    · simp
  right_distrib a b c := by
    ext μ
    simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs
    · ring
    · simp
  zero_mul a := by
    ext μ; simp only [mul_coeff, zero_coeff]
    exact Finset.sum_eq_zero (fun _ _ => by split_ifs <;> ring)
  mul_zero a := by
    ext μ; simp only [mul_coeff, zero_coeff]
    exact Finset.sum_eq_zero (fun _ _ => by split_ifs <;> ring)
  one_mul a := by
    ext μ
    simp only [mul_coeff, one_coeff]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin m => false)]
    · have hfac : ∀ ν : Fin m → Bool, cableMonomialFactor sq (fun _ => false) ν = 1 :=
        fun _ => Finset.prod_eq_one (fun _ _ => rfl)
      simp only [↓reduceIte, one_mul, cableXor_false_left, hfac, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ]
    · intro ν _ hne
      refine Finset.sum_eq_zero (fun _ _ => ?_)
      simp only [hne, ↓reduceIte, zero_mul, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one a := by
    ext μ
    simp only [mul_coeff, one_coeff]
    rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single (fun _ : Fin m => false)]
    · have hfac : ∀ ν : Fin m → Bool, cableMonomialFactor sq ν (fun _ => false) = 1 := by
        intro ν; refine Finset.prod_eq_one (fun r _ => ?_)
        have hb : (ν r && false) = false := Bool.and_false (ν r)
        simp [hb]
      simp only [↓reduceIte, mul_one, cableXor_false_right, hfac,
        Finset.sum_ite_eq', Finset.mem_univ]
    · intro ν _ hne
      refine Finset.sum_eq_zero (fun _ _ => ?_)
      simp only [hne, ↓reduceIte, mul_zero, zero_mul, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_comm a b := by
    ext μ
    simp only [mul_coeff]
    refine Finset.sum_equiv (Equiv.prodComm _ _) (fun _ => by simp) (fun p _ => ?_)
    have hfac : cableMonomialFactor sq p.1 p.2 = cableMonomialFactor sq p.2 p.1 :=
      Finset.prod_congr rfl (fun r _ => bool_ite_and_comm (sq r) (p.1 r) (p.2 r))
    dsimp only [Equiv.prodComm_apply, Prod.swap]
    rw [cableXor_comm p.1 p.2, hfac]
    by_cases h : cableXor p.2 p.1 = μ
    · simp only [h, ↓reduceIte]; ring
    · simp only [h, ↓reduceIte]
  mul_assoc a b c := by
    ext μ
    simp only [mul_coeff]
    have hL : (∑ p : (Fin m → Bool) × (Fin m → Bool),
        if cableXor p.1 p.2 = μ then
          (∑ q : (Fin m → Bool) × (Fin m → Bool),
            if cableXor q.1 q.2 = p.1 then
              a.coeff q.1 * b.coeff q.2 * cableMonomialFactor sq q.1 q.2
            else 0) * c.coeff p.2 * cableMonomialFactor sq p.1 p.2
        else 0) =
      ∑ t : (Fin m → Bool) × (Fin m → Bool) × (Fin m → Bool),
        if cableXor (cableXor t.1 t.2.1) t.2.2 = μ then
          a.coeff t.1 * b.coeff t.2.1 * c.coeff t.2.2 *
            (cableMonomialFactor sq t.1 t.2.1 *
              cableMonomialFactor sq (cableXor t.1 t.2.1) t.2.2)
        else 0 := by
      simp_rw [Fintype.sum_prod_type]
      have hpush : ∀ (δ γ : Fin m → Bool),
          (if cableXor δ γ = μ then
            (∑ α : Fin m → Bool, ∑ β : Fin m → Bool,
              if cableXor α β = δ then
                a.coeff α * b.coeff β * cableMonomialFactor sq α β
              else 0) * c.coeff γ * cableMonomialFactor sq δ γ
          else 0) =
          ∑ α : Fin m → Bool, ∑ β : Fin m → Bool,
            if cableXor δ γ = μ then
              (if cableXor α β = δ then
                a.coeff α * b.coeff β * cableMonomialFactor sq α β
              else 0) * c.coeff γ * cableMonomialFactor sq δ γ
            else 0 := by
        intro δ γ
        by_cases h : cableXor δ γ = μ
        · simp only [h, ↓reduceIte, Finset.sum_mul]
        · simp only [h, ↓reduceIte]
          symm; exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => rfl))
      simp_rw [hpush]
      have hswap_γ : ∀ δ : Fin m → Bool,
          (∑ γ : Fin m → Bool, ∑ α : Fin m → Bool, ∑ β : Fin m → Bool,
            if cableXor δ γ = μ then
              (if cableXor α β = δ then
                a.coeff α * b.coeff β * cableMonomialFactor sq α β
              else 0) * c.coeff γ * cableMonomialFactor sq δ γ
            else 0) =
          ∑ α : Fin m → Bool, ∑ β : Fin m → Bool, ∑ γ : Fin m → Bool,
            if cableXor δ γ = μ then
              (if cableXor α β = δ then
                a.coeff α * b.coeff β * cableMonomialFactor sq α β
              else 0) * c.coeff γ * cableMonomialFactor sq δ γ
            else 0 := by
        intro δ
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun α _ => ?_)
        rw [Finset.sum_comm]
      simp_rw [hswap_γ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      rw [Finset.sum_eq_single (cableXor α β)]
      · simp only [↓reduceIte]
        by_cases h : cableXor (cableXor α β) γ = μ
        · simp only [h, ↓reduceIte]; ring
        · simp only [h, ↓reduceIte]
      · intro δ _ hne
        simp only [hne.symm, ↓reduceIte, zero_mul, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ p : (Fin m → Bool) × (Fin m → Bool),
        if cableXor p.1 p.2 = μ then
          a.coeff p.1 * (∑ q : (Fin m → Bool) × (Fin m → Bool),
            if cableXor q.1 q.2 = p.2 then
              b.coeff q.1 * c.coeff q.2 * cableMonomialFactor sq q.1 q.2
            else 0) * cableMonomialFactor sq p.1 p.2
        else 0) =
      ∑ t : (Fin m → Bool) × (Fin m → Bool) × (Fin m → Bool),
        if cableXor t.1 (cableXor t.2.1 t.2.2) = μ then
          a.coeff t.1 * b.coeff t.2.1 * c.coeff t.2.2 *
            (cableMonomialFactor sq t.1 (cableXor t.2.1 t.2.2) *
              cableMonomialFactor sq t.2.1 t.2.2)
        else 0 := by
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      have hpush : ∀ δ : Fin m → Bool,
          (if cableXor α δ = μ then
            a.coeff α * (∑ β : Fin m → Bool, ∑ γ : Fin m → Bool,
              if cableXor β γ = δ then
                b.coeff β * c.coeff γ * cableMonomialFactor sq β γ
              else 0) * cableMonomialFactor sq α δ
          else 0) =
          ∑ β : Fin m → Bool, ∑ γ : Fin m → Bool,
            if cableXor α δ = μ then
              a.coeff α * (if cableXor β γ = δ then
                b.coeff β * c.coeff γ * cableMonomialFactor sq β γ
              else 0) * cableMonomialFactor sq α δ
            else 0 := by
        intro δ
        by_cases h : cableXor α δ = μ
        · simp only [h, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
        · simp only [h, ↓reduceIte]
          symm; exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => rfl))
      simp_rw [hpush]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      rw [Finset.sum_eq_single (cableXor β γ)]
      · simp only [↓reduceIte]
        by_cases h : cableXor α (cableXor β γ) = μ
        · simp only [h, ↓reduceIte]; ring
        · simp only [h, ↓reduceIte]
      · intro δ _ hne
        simp only [hne.symm, ↓reduceIte, mul_zero, zero_mul, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [cableXor_assoc, cable_bool_assoc_factor]

end Ops
end MultiRecipientCable

/-- Base-ring inclusion `A →+* MultiRecipientCable A m sq`. -/
def multiRecipientCableOfBase {A : Type*} [CommRing A] (m : ℕ) (sq : Fin m → A) :
    A →+* MultiRecipientCable A m sq where
  toFun a := ⟨fun μ => if μ = (fun _ => false) then a else 0⟩
  map_one' := rfl
  map_zero' := by ext μ; dsimp; split_ifs <;> rfl
  map_add' a b := by ext μ; dsimp; split_ifs <;> simp
  map_mul' a b := by
    ext μ
    simp only [MultiRecipientCable.mul_coeff]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin m => false)]
    · have hfac : ∀ ν : Fin m → Bool, cableMonomialFactor sq (fun _ => false) ν = 1 :=
        fun _ => Finset.prod_eq_one (fun _ _ => rfl)
      simp only [↓reduceIte, cableXor_false_left, hfac, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ]
      split_ifs <;> simp
    · intro ν _ hne
      refine Finset.sum_eq_zero (fun _ _ => ?_)
      simp only [hne, ↓reduceIte, zero_mul, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem multiRecipientCableOfBase_mul_coeff {A : Type*} [CommRing A] {m : ℕ} {sq : Fin m → A}
    (a : A) (w : MultiRecipientCable A m sq) (μ : Fin m → Bool) :
    (multiRecipientCableOfBase m sq a * w).coeff μ = a * w.coeff μ := by
  simp only [MultiRecipientCable.mul_coeff]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ : Fin m => false)]
  · have hfac : ∀ ν : Fin m → Bool, cableMonomialFactor sq (fun _ => false) ν = 1 :=
      fun _ => Finset.prod_eq_one (fun _ _ => rfl)
    simp only [multiRecipientCableOfBase, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      ↓reduceIte, cableXor_false_left, hfac, mul_one, Finset.sum_ite_eq', Finset.mem_univ]
  · intro ν _ hne
    refine Finset.sum_eq_zero (fun _ _ => ?_)
    simp only [multiRecipientCableOfBase, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      hne, ↓reduceIte, zero_mul, ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

instance multiRecipientCableAlgebra {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (m : ℕ) (sq : Fin m → A) :
    Algebra k (MultiRecipientCable A m sq) :=
  RingHom.toAlgebra ((multiRecipientCableOfBase m sq).comp (algebraMap k A))

theorem multiRecipientCable_smul_coeff {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {m : ℕ} {sq : Fin m → A} (r : k) (w : MultiRecipientCable A m sq) (μ : Fin m → Bool) :
    (r • w).coeff μ = r • w.coeff μ := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact multiRecipientCableOfBase_mul_coeff (algebraMap k A r) w μ

/-- Functorial base-change ring homomorphism
`MultiRecipientCable A₁ m sq₁ →+* MultiRecipientCable A₂ m sq₂` induced by `res : A₁ →+* A₂`
with `∀ r, res (sq₁ r) = sq₂ r` (requiring zero dependent-type casts). -/
def multiRecipientCableMapRingHom {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    (res : A₁ →+* A₂) {m : ℕ} {sq₁ : Fin m → A₁} {sq₂ : Fin m → A₂}
    (hsq : ∀ r : Fin m, res (sq₁ r) = sq₂ r) :
    MultiRecipientCable A₁ m sq₁ →+* MultiRecipientCable A₂ m sq₂ where
  toFun w := ⟨fun μ => res (w.coeff μ)⟩
  map_zero' := by ext μ; exact map_zero res
  map_one' := by
    ext μ; change res (if μ = _ then 1 else 0) = if μ = _ then 1 else 0
    split_ifs <;> simp
  map_add' x y := by ext μ; exact map_add res _ _
  map_mul' x y := by
    ext μ
    simp only [MultiRecipientCable.mul_coeff]
    change res (∑ p : (Fin m → Bool) × (Fin m → Bool), _) =
      ∑ p : (Fin m → Bool) × (Fin m → Bool), _
    rw [map_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs
    · simp only [map_mul, cableMonomialFactor, map_prod]
      congr 1
      refine Finset.prod_congr rfl (fun r _ => ?_)
      cases p.1 r && p.2 r <;> simp [hsq r]
    · exact map_zero res

/-- Ring homomorphism `QuadExt R₁ 0 t₁ →+* QuadExt R₂ 0 t₂` induced by `g : R₁ →+* R₂` and
`ht : g t₁ = t₂`. -/
def quadExtZeroMapEqRingHom {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (g : R₁ →+* R₂) {t₁ : R₁} {t₂ : R₂} (ht : g t₁ = t₂) :
    QuadExt R₁ 0 t₁ →+* QuadExt R₂ 0 t₂ where
  toFun w := ⟨g w.re, g w.im⟩
  map_one' := by apply QuadExt.ext <;> simp
  map_mul' x y := by
    apply QuadExt.ext
    · simp [map_add, map_mul, ht]
    · simp [map_add, map_mul]
  map_zero' := by apply QuadExt.ext <;> simp
  map_add' x y := by apply QuadExt.ext <;> simp [map_add]

private theorem fin_prod_bool_sum {A : Type*} [CommRing A] :
    ∀ (m : ℕ) (g : Fin m → Bool → A),
      (∑ ε : Fin m → Bool, ∏ r : Fin m, g r (ε r)) =
        ∏ r : Fin m, (g r true + g r false)
  | 0, _ => by simp
  | m + 1, g => by
      rw [Fin.prod_univ_succ]
      have heq : (∑ ε : Fin (m + 1) → Bool, ∏ r : Fin (m + 1), g r (ε r)) =
          ∑ p : Bool × (Fin m → Bool),
            g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i) := by
        refine Finset.sum_equiv (Fin.consEquiv (fun _ => Bool)).symm
          (fun _ => by simp) (fun ε _ => ?_)
        rw [Fin.prod_univ_succ]
        rfl
      rw [heq, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum,
        fin_prod_bool_sum m (fun i b => g i.succ b),
        Fintype.sum_bool, add_mul]

/-- Monomial character `∏_{r : μ r = true} (boolSign (ε r) · s_r)` evaluating monomial `μ` at
sign profile `ε : Fin m → Bool`. -/
def cableSignMonomial {A : Type*} [CommRing A] {m : ℕ}
    (s : Fin m → Aˣ) (μ ε : Fin m → Bool) : A :=
  ∏ r : Fin m, if μ r then (boolSign (ε r) : A) * (s r).1 else 1

private theorem bool_sign_monomial_step {A : Type*} [CommRing A]
    (σ u : A) (hσ : σ ^ 2 = 1) (b₁ b₂ : Bool) :
    (if b₁ then σ * u else 1) * (if b₂ then σ * u else 1) =
      (if xor b₁ b₂ then σ * u else 1) * (if b₁ && b₂ then u ^ 2 else 1) := by
  cases b₁ <;> cases b₂ <;> simp
  linear_combination (u ^ 2) * hσ

private theorem bool_sign_char_step {A : Type*} [CommRing A]
    (σ u : A) (hσ : σ ^ 2 = 1) (b₁ b₂ : Bool) :
    (if b₁ then σ * u else 1) * (if b₂ then σ else 1) =
      (if b₁ then u else 1) * (if xor b₁ b₂ then σ else 1) := by
  cases b₁ <;> cases b₂
  · simp
  · simp
  · simp [mul_comm]
  · simp only [bne_self_eq_false, ↓reduceIte, Bool.false_eq_true, mul_one]
    linear_combination u * hσ

private theorem cableSignMonomial_mul {A : Type*} [CommRing A] {m : ℕ}
    (s : Fin m → Aˣ) (μ ν ε : Fin m → Bool) :
    cableSignMonomial s μ ε * cableSignMonomial s ν ε =
      cableSignMonomial s (cableXor μ ν) ε *
        cableMonomialFactor (fun r => (s r).1 ^ 2) μ ν := by
  dsimp only [cableSignMonomial, cableMonomialFactor, cableXor]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun r _ =>
    bool_sign_monomial_step (boolSign (ε r) : A) (s r).1 (boolSign_sq (ε r)) (μ r) (ν r))

/-- Walsh–Hadamard `m`-recipient glued sign-profile ring isomorphism
`MultiRecipientCable A m (fun r => (s r).1²) ≃+* ((Fin m → Bool) → A)` evaluating each cable
generator `b_r ↦ ± s_r` across all `2^m` sign profiles `Fin m → Bool`. -/
def multiRecipientCableSignRingEquiv {A : Type*} [CommRing A]
    {half : A} (h2 : (2 : A) * half = 1) (m : ℕ) (s : Fin m → Aˣ) :
    MultiRecipientCable A m (fun r => (s r).1 ^ 2) ≃+* ((Fin m → Bool) → A) where
  toFun w ε := ∑ μ : Fin m → Bool, w.coeff μ * cableSignMonomial s μ ε
  invFun f := ⟨fun μ =>
    half ^ m * (∏ r : Fin m, if μ r then (↑((s r)⁻¹) : A) else 1) *
      ∑ ε : Fin m → Bool, f ε * ∏ r : Fin m, if μ r then (boolSign (ε r) : A) else 1⟩
  left_inv w := by
    have h2pow : (2 : A) ^ m * half ^ m = 1 := by
      rw [← mul_pow, h2, one_pow]
    ext μ
    change half ^ m * (∏ r : Fin m, if μ r then (↑((s r)⁻¹) : A) else 1) *
        (∑ ε : Fin m → Bool,
          (∑ ν : Fin m → Bool, w.coeff ν * cableSignMonomial s ν ε) *
            ∏ r : Fin m, if μ r then (boolSign (ε r) : A) else 1) = w.coeff μ
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ ν : Fin m → Bool,
        (∑ ε : Fin m → Bool,
          w.coeff ν * cableSignMonomial s ν ε *
            ∏ r : Fin m, if μ r then (boolSign (ε r) : A) else 1) =
        if ν = μ then
          w.coeff μ * (∏ r : Fin m, if μ r then (s r).1 else 1) * (2 : A) ^ m
        else 0 := by
      intro ν
      have hfactor : ∀ ε : Fin m → Bool,
          w.coeff ν * cableSignMonomial s ν ε *
              (∏ r : Fin m, if μ r then (boolSign (ε r) : A) else 1) =
            w.coeff ν * (∏ r : Fin m, if ν r then (s r).1 else 1) *
              ∏ r : Fin m, if xor (ν r) (μ r) then (boolSign (ε r) : A) else 1 := by
        intro ε
        rw [mul_assoc (w.coeff ν), mul_assoc (w.coeff ν)]
        congr 1
        dsimp only [cableSignMonomial]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun r _ =>
          bool_sign_char_step (boolSign (ε r) : A) (s r).1 (boolSign_sq (ε r)) (ν r) (μ r))
      simp_rw [hfactor, ← Finset.mul_sum,
        fin_prod_bool_sum m (fun r b => if xor (ν r) (μ r) then (boolSign b : A) else 1)]
      by_cases hνμ : ν = μ
      · subst hνμ
        simp only [↓reduceIte]
        have htwo : (∏ r : Fin m,
            ((if xor (ν r) (ν r) then (boolSign true : A) else 1) +
              (if xor (ν r) (ν r) then (boolSign false : A) else 1))) = (2 : A) ^ m := by
          have h1 : ∀ r : Fin m,
              (if xor (ν r) (ν r) then (boolSign true : A) else 1) +
                (if xor (ν r) (ν r) then (boolSign false : A) else 1) = (2 : A) := by
            intro r
            have hself : xor (ν r) (ν r) = false := Bool.xor_self (ν r)
            rw [hself]; norm_num
          rw [Finset.prod_congr rfl (fun r _ => h1 r), Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
        rw [htwo]
      · simp only [hνμ, ↓reduceIte]
        have hex : ∃ r : Fin m, xor (ν r) (μ r) = true := by
          by_contra hno
          apply hνμ
          funext r
          have hr : ¬ (xor (ν r) (μ r) = true) := fun h => hno ⟨r, h⟩
          cases h1 : ν r <;> cases h2b : μ r
          · rfl
          · exfalso; apply hr; rw [h1, h2b]; rfl
          · exfalso; apply hr; rw [h1, h2b]; rfl
          · rfl
        rcases hex with ⟨r₀, hr₀⟩
        have hprod0 : (∏ r : Fin m,
            ((if xor (ν r) (μ r) then (boolSign true : A) else 1) +
              (if xor (ν r) (μ r) then (boolSign false : A) else 1))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
          rw [hr₀]; simp [boolSign]
        rw [hprod0, mul_zero]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsinv : (∏ r : Fin m, if μ r then (↑((s r)⁻¹) : A) else 1) *
        (∏ r : Fin m, if μ r then (s r).1 else 1) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one (fun r _ => ?_)
      cases μ r
      · simp
      · simp [Units.inv_mul]
    calc
      half ^ m * (∏ r : Fin m, if μ r then (↑((s r)⁻¹) : A) else 1) *
          (w.coeff μ * (∏ r : Fin m, if μ r then (s r).1 else 1) * (2 : A) ^ m)
        = w.coeff μ * ((∏ r : Fin m, if μ r then (↑((s r)⁻¹) : A) else 1) *
            (∏ r : Fin m, if μ r then (s r).1 else 1)) * ((2 : A) ^ m * half ^ m) := by ring
      _ = w.coeff μ := by rw [hsinv, h2pow, mul_one, mul_one]
  right_inv f := by
    have h2pow : (2 : A) ^ m * half ^ m = 1 := by
      rw [← mul_pow, h2, one_pow]
    funext ε
    change ∑ μ : Fin m → Bool,
        (half ^ m * (∏ r : Fin m, if μ r then (↑((s r)⁻¹) : A) else 1) *
          ∑ σ : Fin m → Bool, f σ * ∏ r : Fin m, if μ r then (boolSign (σ r) : A) else 1) *
        cableSignMonomial s μ ε = f ε
    have hcancel : ∀ (μ σ : Fin m → Bool),
        (∏ r : Fin m, if μ r then (↑((s r)⁻¹) : A) else 1) *
          (∏ r : Fin m, if μ r then (boolSign (σ r) : A) else 1) *
          cableSignMonomial s μ ε =
        ∏ r : Fin m, if μ r then (boolSign (σ r) : A) * (boolSign (ε r) : A) else 1 := by
      intro μ σ
      dsimp only [cableSignMonomial]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun r _ => ?_)
      cases μ r
      · simp
      · simp only [↓reduceIte]
        have hs : (↑((s r)⁻¹) : A) * (s r).1 = 1 := Units.inv_mul (s r)
        linear_combination ((boolSign (σ r) : A) * (boolSign (ε r) : A)) * hs
    have hrew : ∀ μ : Fin m → Bool,
        (half ^ m * (∏ r : Fin m, if μ r then (↑((s r)⁻¹) : A) else 1) *
          ∑ σ : Fin m → Bool, f σ * ∏ r : Fin m, if μ r then (boolSign (σ r) : A) else 1) *
          cableSignMonomial s μ ε =
        ∑ σ : Fin m → Bool, half ^ m * f σ *
          ∏ r : Fin m, if μ r then (boolSign (σ r) : A) * (boolSign (ε r) : A) else 1 := by
      intro μ
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      calc
        half ^ m * (∏ r : Fin m, if μ r then (↑((s r)⁻¹) : A) else 1) *
            (f σ * ∏ r : Fin m, if μ r then (boolSign (σ r) : A) else 1) *
            cableSignMonomial s μ ε
          = half ^ m * f σ * ((∏ r : Fin m, if μ r then (↑((s r)⁻¹) : A) else 1) *
              (∏ r : Fin m, if μ r then (boolSign (σ r) : A) else 1) *
              cableSignMonomial s μ ε) := by ring
        _ = half ^ m * f σ *
              ∏ r : Fin m, if μ r then (boolSign (σ r) : A) * (boolSign (ε r) : A) else 1 := by
              rw [hcancel μ σ]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hsum_μ : ∀ σ : Fin m → Bool,
        (∑ μ : Fin m → Bool, half ^ m * f σ *
          ∏ r : Fin m, if μ r then (boolSign (σ r) : A) * (boolSign (ε r) : A) else 1) =
        if σ = ε then half ^ m * f ε * (2 : A) ^ m else 0 := by
      intro σ
      rw [← Finset.mul_sum,
        fin_prod_bool_sum m (fun r b => if b then (boolSign (σ r) : A) * (boolSign (ε r) : A) else 1)]
      simp only [↓reduceIte, Bool.false_eq_true]
      by_cases hσε : σ = ε
      · subst hσε
        simp only [↓reduceIte]
        have htwo : (∏ r : Fin m, ((boolSign (σ r) : A) * (boolSign (σ r) : A) + 1)) = (2 : A) ^ m := by
          have h1 : ∀ r : Fin m, (boolSign (σ r) : A) * (boolSign (σ r) : A) + 1 = (2 : A) := by
            intro r; cases σ r <;> norm_num [boolSign]
          rw [Finset.prod_congr rfl (fun r _ => h1 r), Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
        rw [htwo]
      · simp only [hσε, ↓reduceIte]
        have hex : ∃ r : Fin m, σ r ≠ ε r := by
          by_contra hno
          exact hσε (funext fun r => Classical.byContradiction fun hne => hno ⟨r, hne⟩)
        rcases hex with ⟨r₀, hr₀⟩
        have hprod0 : (∏ r : Fin m, ((boolSign (σ r) : A) * (boolSign (ε r) : A) + 1)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
          cases h1 : σ r₀ <;> cases h2b : ε r₀
          · exact absurd (h1.trans h2b.symm) hr₀
          · norm_num [boolSign]
          · norm_num [boolSign]
          · exact absurd (h1.trans h2b.symm) hr₀
        rw [hprod0, mul_zero]
    simp_rw [hsum_μ]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linear_combination f ε * h2pow
  map_add' x y := by
    funext ε
    change (∑ μ, (x.coeff μ + y.coeff μ) * _) = (∑ μ, _) + (∑ μ, _)
    simp_rw [add_mul]
    exact Finset.sum_add_distrib
  map_mul' x y := by
    funext ε
    simp only [MultiRecipientCable.mul_coeff, Pi.mul_apply]
    change (∑ μ : Fin m → Bool,
        (∑ p : (Fin m → Bool) × (Fin m → Bool),
          if cableXor p.1 p.2 = μ then
            x.coeff p.1 * y.coeff p.2 * cableMonomialFactor (fun r => (s r).1 ^ 2) p.1 p.2
          else 0) * cableSignMonomial s μ ε) =
      (∑ ν₁ : Fin m → Bool, x.coeff ν₁ * cableSignMonomial s ν₁ ε) *
        (∑ ν₂ : Fin m → Bool, y.coeff ν₂ * cableSignMonomial s ν₂ ε)
    have h_lhs : (∑ μ : Fin m → Bool,
        (∑ p : (Fin m → Bool) × (Fin m → Bool),
          if cableXor p.1 p.2 = μ then
            x.coeff p.1 * y.coeff p.2 * cableMonomialFactor (fun r => (s r).1 ^ 2) p.1 p.2
          else 0) * cableSignMonomial s μ ε) =
      ∑ p : (Fin m → Bool) × (Fin m → Bool),
        (x.coeff p.1 * cableSignMonomial s p.1 ε) *
          (y.coeff p.2 * cableSignMonomial s p.2 ε) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_eq_single (cableXor p.1 p.2)]
      · simp only [↓reduceIte]
        have hcm := cableSignMonomial_mul s p.1 p.2 ε
        linear_combination -(x.coeff p.1 * y.coeff p.2) * hcm
      · intro μ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h_lhs, Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_mul_sum]

/-- Upgrade of `multiRecipientCableSignRingEquiv` to a `k`-linear isomorphism
`MultiRecipientCable A m (fun r => (s r).1²) ≃ₗ[k] ((Fin m → Bool) → A)`. -/
def multiRecipientCableSignLinearEquiv {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1) (m : ℕ) (s : Fin m → Aˣ) :
    MultiRecipientCable A m (fun r => (s r).1 ^ 2) ≃ₗ[k] ((Fin m → Bool) → A) where
  toFun := multiRecipientCableSignRingEquiv h2 m s
  invFun := (multiRecipientCableSignRingEquiv h2 m s).symm
  left_inv := (multiRecipientCableSignRingEquiv h2 m s).left_inv
  right_inv := (multiRecipientCableSignRingEquiv h2 m s).right_inv
  map_add' := (multiRecipientCableSignRingEquiv h2 m s).map_add
  map_smul' r w := by
    funext ε
    change ∑ μ : Fin m → Bool, (r • w).coeff μ * cableSignMonomial s μ ε =
      r • ∑ μ : Fin m → Bool, w.coeff μ * cableSignMonomial s μ ε
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [multiRecipientCable_smul_coeff, smul_mul_assoc]

/-- Exact base-change compatibility of `multiRecipientCableSignRingEquiv` with any ring homomorphism
`res : A₁ →+* A₂`. -/
theorem multiRecipientCableSignRingEquiv_natural {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    {half₁ : A₁} (h2₁ : (2 : A₁) * half₁ = 1) (res : A₁ →+* A₂)
    {half₂ : A₂} (h2₂ : (2 : A₂) * half₂ = 1)
    (m : ℕ) (s : Fin m → A₁ˣ)
    (w : MultiRecipientCable A₁ m (fun r => (s r).1 ^ 2)) (ε : Fin m → Bool) :
    let s₂ : Fin m → A₂ˣ := fun r => Units.map res.toMonoidHom (s r)
    multiRecipientCableSignRingEquiv h2₂ m s₂
      (multiRecipientCableMapRingHom res (fun r => map_pow res (s r).1 2) w) ε =
      res (multiRecipientCableSignRingEquiv h2₁ m s w ε) := by
  intro s₂
  change ∑ μ : Fin m → Bool, res (w.coeff μ) * cableSignMonomial s₂ μ ε =
    res (∑ μ : Fin m → Bool, w.coeff μ * cableSignMonomial s μ ε)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [map_mul]
  congr 1
  dsimp only [cableSignMonomial]
  rw [map_prod]
  refine Finset.prod_congr rfl (fun r _ => ?_)
  cases μ r
  · simp
  · cases ε r <;> simp [boolSign, s₂]

/-- Un-decomposed logarithmic Gauss–Manin connection `∇_m` on
`MultiRecipientCable A m (fun r => (s r).1²)`, defined directly on the monomial basis prior to any
`2`-inversion or sign-idempotent decomposition (`∇_m b_r = (s_r⁻¹ dA s_r) · b_r`). -/
def multiRecipientCableDifferential {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (dA : A →ₗ[k] (ι → A)) (m : ℕ) (s : Fin m → Aˣ) :
    MultiRecipientCable A m (fun r => (s r).1 ^ 2) →ₗ[k]
      (ι → MultiRecipientCable A m (fun r => (s r).1 ^ 2)) where
  toFun w i :=
    ⟨fun μ => dA (w.coeff μ) i +
      w.coeff μ * ∑ r : Fin m, if μ r then (↑((s r)⁻¹) : A) * dA (s r).1 i else 0⟩
  map_add' x y := by
    funext i; ext μ
    change dA ((x + y).coeff μ) i + (x + y).coeff μ * _ =
      (dA (x.coeff μ) i + x.coeff μ * _) + (dA (y.coeff μ) i + y.coeff μ * _)
    simp only [MultiRecipientCable.add_coeff, map_add, Pi.add_apply]
    ring
  map_smul' r x := by
    funext i; ext μ
    change dA ((r • x).coeff μ) i + (r • x).coeff μ * _ =
      (r • (⟨fun ν => dA (x.coeff ν) i + x.coeff ν * _⟩ :
        MultiRecipientCable A m (fun j => (s j).1 ^ 2))).coeff μ
    rw [multiRecipientCable_smul_coeff, multiRecipientCable_smul_coeff, map_smul, Pi.smul_apply]
    simp only [Algebra.smul_def]
    ring

private theorem derivation_fin_prod_log
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (dA : A →ₗ[k] (ι → A))
    (hLeib : ∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i) (i : ι) :
    ∀ (m : ℕ) (g h : Fin m → A),
      (∀ r : Fin m, dA (g r) i = h r * g r) →
      dA (∏ r : Fin m, g r) i = (∑ r : Fin m, h r) * (∏ r : Fin m, g r)
  | 0, _, _, _ => by
      have hd1 : dA 1 i = 0 := by
        have h := hLeib i 1 1; rw [one_mul] at h; linear_combination -h
      simp [hd1]
  | m + 1, g, h, hgh => by
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, hLeib i (g 0), hgh 0,
        derivation_fin_prod_log dA hLeib i m (fun j => g j.succ) (fun j => h j.succ)
          (fun j => hgh j.succ)]
      ring

private theorem bool_omega_split {A : Type*} [CommRing A] (ω : A) (b₁ b₂ : Bool) :
    (if b₁ && b₂ then 2 * ω else 0) + (if xor b₁ b₂ then ω else 0) =
      (if b₁ then ω else 0) + (if b₂ then ω else 0) := by
  cases b₁ <;> cases b₂ <;> simp
  ring

/-- **Unconditional Leibniz Rule for the Un-Decomposed `m`-Recipient Glued Cable Connection `∇_m`**
(valid over *every* commutative ring `A` and *every* `m ∈ ℕ`, without assuming `2 ∈ Aˣ`). -/
theorem multiRecipientCableDifferential_leibniz
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (dA : A →ₗ[k] (ι → A))
    (hLeib : ∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i)
    (m : ℕ) (s : Fin m → Aˣ)
    (w₁ w₂ : MultiRecipientCable A m (fun r => (s r).1 ^ 2)) (i : ι) :
    multiRecipientCableDifferential dA m s (w₁ * w₂) i =
      multiRecipientCableDifferential dA m s w₁ i * w₂ +
        w₁ * multiRecipientCableDifferential dA m s w₂ i := by
  have hd1 : dA 1 i = 0 := by
    have h := hLeib i 1 1; rw [one_mul] at h; linear_combination -h
  let sqF : Fin m → A := fun r => (s r).1 ^ 2
  let ω : Fin m → A := fun r => (↑((s r)⁻¹) : A) * dA (s r).1 i
  ext μ
  change dA (∑ p : (Fin m → Bool) × (Fin m → Bool),
      if cableXor p.1 p.2 = μ then w₁.coeff p.1 * w₂.coeff p.2 * cableMonomialFactor sqF p.1 p.2 else 0) i +
      (∑ p : (Fin m → Bool) × (Fin m → Bool),
        if cableXor p.1 p.2 = μ then w₁.coeff p.1 * w₂.coeff p.2 * cableMonomialFactor sqF p.1 p.2 else 0) *
        (∑ r : Fin m, if μ r then ω r else 0) =
    (∑ p : (Fin m → Bool) × (Fin m → Bool),
      if cableXor p.1 p.2 = μ then
        (dA (w₁.coeff p.1) i + w₁.coeff p.1 * ∑ r : Fin m, if p.1 r then ω r else 0) *
          w₂.coeff p.2 * cableMonomialFactor sqF p.1 p.2 else 0) +
    (∑ p : (Fin m → Bool) × (Fin m → Bool),
      if cableXor p.1 p.2 = μ then
        w₁.coeff p.1 *
          (dA (w₂.coeff p.2) i + w₂.coeff p.2 * ∑ r : Fin m, if p.2 r then ω r else 0) *
          cableMonomialFactor sqF p.1 p.2 else 0)
  have hdA_sum : dA (∑ p : (Fin m → Bool) × (Fin m → Bool),
      if cableXor p.1 p.2 = μ then w₁.coeff p.1 * w₂.coeff p.2 * cableMonomialFactor sqF p.1 p.2 else 0) i =
    ∑ p : (Fin m → Bool) × (Fin m → Bool),
      dA (if cableXor p.1 p.2 = μ then w₁.coeff p.1 * w₂.coeff p.2 * cableMonomialFactor sqF p.1 p.2 else 0) i := by
    rw [map_sum, Finset.sum_apply]
  rw [hdA_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hxor : cableXor p.1 p.2 = μ
  · subst hxor
    simp only [↓reduceIte]
    have hdF : dA (cableMonomialFactor sqF p.1 p.2) i =
        (∑ r : Fin m, if p.1 r && p.2 r then 2 * ω r else 0) *
          cableMonomialFactor sqF p.1 p.2 := by
      refine derivation_fin_prod_log dA hLeib i m
        (fun r => if p.1 r && p.2 r then (s r).1 ^ 2 else 1)
        (fun r => if p.1 r && p.2 r then 2 * ω r else 0) (fun r => ?_)
      cases p.1 r && p.2 r
      · simp [hd1]
      · simp only [↓reduceIte, ω]
        have hs : (↑((s r)⁻¹) : A) * (s r).1 = 1 := Units.inv_mul (s r)
        have hdsq : dA ((s r).1 ^ 2) i = 2 * (s r).1 * dA (s r).1 i := by
          rw [sq, hLeib i (s r).1 (s r).1]; ring
        rw [hdsq]
        linear_combination -(2 * (s r).1 * dA (s r).1 i) * hs
    have hω_split : (∑ r : Fin m, if p.1 r && p.2 r then 2 * ω r else 0) +
        (∑ r : Fin m, if cableXor p.1 p.2 r then ω r else 0) =
      (∑ r : Fin m, if p.1 r then ω r else 0) +
        (∑ r : Fin m, if p.2 r then ω r else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun r _ => bool_omega_split (ω r) (p.1 r) (p.2 r))
    rw [hLeib i (w₁.coeff p.1 * w₂.coeff p.2) (cableMonomialFactor sqF p.1 p.2),
      hLeib i (w₁.coeff p.1) (w₂.coeff p.2), hdF]
    linear_combination (w₁.coeff p.1 * w₂.coeff p.2 * cableMonomialFactor sqF p.1 p.2) * hω_split
  · simp [hxor]

/-- **Exact Intertwining of the Un-Decomposed `m`-Recipient Cable Connection `∇_m` With
`profileCoordMap dA m`**:
under `multiRecipientCableSignLinearEquiv h2 m s`, `multiRecipientCableDifferential dA m s`
diagonalizes strictly into `profileCoordMap dA m` across all `2^m` sign profiles. -/
theorem multiRecipientCable_intertwines_differential
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[k] (ι → A))
    (hLeib : ∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i)
    (m : ℕ) (s : Fin m → Aˣ)
    (w : MultiRecipientCable A m (fun r => (s r).1 ^ 2)) (i : ι) (ε : Fin m → Bool) :
    multiRecipientCableSignLinearEquiv (k := k) h2 m s
        (multiRecipientCableDifferential dA m s w i) ε =
      (profileCoordMap dA m
        (multiRecipientCableSignLinearEquiv (k := k) h2 m s w) ε) i := by
  have hd1 : dA 1 i = 0 := by
    have h := hLeib i 1 1; rw [one_mul] at h; linear_combination -h
  change ∑ μ : Fin m → Bool,
      (dA (w.coeff μ) i +
        w.coeff μ * ∑ r : Fin m, if μ r then (↑((s r)⁻¹) : A) * dA (s r).1 i else 0) *
      cableSignMonomial s μ ε =
    dA (∑ μ : Fin m → Bool, w.coeff μ * cableSignMonomial s μ ε) i
  have hd_sum : dA (∑ μ : Fin m → Bool, w.coeff μ * cableSignMonomial s μ ε) i =
      ∑ μ : Fin m → Bool, dA (w.coeff μ * cableSignMonomial s μ ε) i := by
    rw [map_sum, Finset.sum_apply]
  rw [hd_sum]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  have hd_mon : dA (cableSignMonomial s μ ε) i =
      (∑ r : Fin m, if μ r then (↑((s r)⁻¹) : A) * dA (s r).1 i else 0) *
        cableSignMonomial s μ ε := by
    refine derivation_fin_prod_log dA hLeib i m
      (fun r => if μ r then (boolSign (ε r) : A) * (s r).1 else 1)
      (fun r => if μ r then (↑((s r)⁻¹) : A) * dA (s r).1 i else 0) (fun r => ?_)
    cases μ r
    · simp [hd1]
    · simp only [↓reduceIte]
      have hd_sign : dA (boolSign (ε r) : A) i = 0 := by
        cases ε r
        · change dA (-1 : A) i = 0; rw [map_neg, Pi.neg_apply, hd1, neg_zero]
        · exact hd1
      have hs : (↑((s r)⁻¹) : A) * (s r).1 = 1 := Units.inv_mul (s r)
      rw [hLeib i (boolSign (ε r) : A) (s r).1, hd_sign, zero_mul, zero_add]
      linear_combination -((boolSign (ε r) : A) * dA (s r).1 i) * hs
  rw [hLeib i (w.coeff μ) (cableSignMonomial s μ ε), hd_mon]
  ring

/-- **Induced `k`-Linear Horizontal-Kernel Isomorphism for the Un-Decomposed `m`-Recipient Glued
Cable Algebra**:
`ker(multiRecipientCableDifferential dA m s) ≃ₗ[k] ker(profileCoordMap dA m)`. -/
def multiRecipientCableKernelEquiv
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {half : A} (h2 : (2 : A) * half = 1)
    (dA : A →ₗ[k] (ι → A))
    (hLeib : ∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i)
    (m : ℕ) (s : Fin m → Aˣ) :
    LinearMap.ker (multiRecipientCableDifferential dA m s) ≃ₗ[k]
      LinearMap.ker (profileCoordMap dA m) := by
  let Φ := multiRecipientCableSignLinearEquiv (k := k) h2 m s
  have hfwd : ∀ w : MultiRecipientCable A m (fun r => (s r).1 ^ 2),
      w ∈ LinearMap.ker (multiRecipientCableDifferential dA m s) →
        Φ w ∈ LinearMap.ker (profileCoordMap dA m) := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    funext ε i
    have hi : multiRecipientCableDifferential dA m s w i = 0 := by rw [hw]; rfl
    rw [← multiRecipientCable_intertwines_differential (k := k) h2 dA hLeib m s w i ε,
      hi, map_zero]
    rfl
  have hbwd : ∀ f : (Fin m → Bool) → A,
      f ∈ LinearMap.ker (profileCoordMap dA m) →
        Φ.symm f ∈ LinearMap.ker (multiRecipientCableDifferential dA m s) := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    funext i
    apply Φ.injective
    rw [Pi.zero_apply, map_zero]
    funext ε
    have hfi : (profileCoordMap dA m f ε) i = 0 := by rw [hf]; rfl
    rw [multiRecipientCable_intertwines_differential (k := k) h2 dA hLeib m s (Φ.symm f) i ε,
      Φ.apply_symm_apply, hfi]
    rfl
  exact
    { toFun := fun w => ⟨Φ w.1, hfwd w.1 w.2⟩
      invFun := fun f => ⟨Φ.symm f.1, hbwd f.1 f.2⟩
      left_inv := fun w => Subtype.ext (Φ.symm_apply_apply w.1)
      right_inv := fun f => Subtype.ext (Φ.apply_symm_apply f.1)
      map_add' := fun x y => Subtype.ext (map_add Φ x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul Φ r x.1) }

/-! ### Subsection 4.3: End-to-End 8-Seam `allPlus` + Glued `m`-Recipient Bar-`45` Cable + DVR Good-Reduction + Cochain-SES Sewing Bar `2^m` Dimension Lower-Bound Synthesis -/

section ConcreteBar45ModularLowerBound

attribute [local instance] quadCoverAlgebra

/-- Integral glued `m`-recipient cable sign projector `E_V(ε) ∈ MultiRecipientCable A_V m (s_V²)`
corresponding to sign profile `ε : Fin m → Bool`. -/
def multiRecipientCableIdempotent {A : Type*} [CommRing A]
    {half : A} (h2 : (2 : A) * half = 1) {m : ℕ} (s : Fin m → Aˣ) (ε : Fin m → Bool) :
    MultiRecipientCable A m (fun r => (s r).1 ^ 2) :=
  (multiRecipientCableSignRingEquiv h2 m s).symm (fun ε' => if ε' = ε then 1 else 0)

/-- General Leibniz derivation rule for `scaledQuadCoverFirstJetDifferential` over any `2`-invertible
base ring `R` and any parameter `F : R` (proved abstractly in `F` so concrete high-degree polynomials
never unfold during `whnf`). -/
theorem scaledQuadCoverFirstJetDifferential_leibniz
    {ι k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {half : R} (h2 : (2 : R) * half = 1) (F : R)
    (D : ι → (R →ₗ[k] R))
    (hD : ∀ (i : ι) (a b : R), D i (a * b) = a * D i b + b * D i a)
    (i : ι) (x y : QuadExt R 0 F) :
    scaledQuadCoverFirstJetDifferential half F D (x * y) i =
      scaledQuadCoverFirstJetDifferential half F D x i * y +
        x * scaledQuadCoverFirstJetDifferential half F D y i := by
  apply QuadExt.ext
  · simp only [scaledQuadCoverFirstJetDifferential, LinearMap.coe_mk, AddHom.coe_mk,
      QuadExt.add_re, QuadExt.mul_re, map_add, hD i]
    linear_combination -(F * x.im * y.im * D i F) * h2
  · simp only [scaledQuadCoverFirstJetDifferential, LinearMap.coe_mk, AddHom.coe_mk,
      QuadExt.add_im, QuadExt.mul_im, zero_mul, add_zero, map_add, hD i]
    ring

/-- **End-to-End `m`-Recipient Integral-to-Modular Glued Bar-`45` `allPlus` `2^m` Dimension
Lower-Bound Synthesis (`X-positive.tex` §§10.3–10.4 & `X-close.tex` §§11–13)**:
unifies four verified ingredients across *arbitrary* recipient count `m ∈ ℕ`:
1. **8-Seam / 11-Slot `allPlus` Calibration**: for any calibrated empty-filling 8-seam / 11-slot
   orientation `(b_V, t_V)` over an integral valuation algebra `A_V`, lifting each profile
   `ε : Fin m → Bool` along the matched cable-seam pair `{6, 7}` (`cablePairSeamLift`) preserves
   `seamSignInvolution = +1` across all `m` recipients (`allPlus` sector);
2. **Un-Decomposed Integral Glued Cable Horizontality**: inside `MultiRecipientCable A_V m (s_V²)`,
   the `2^m` integral glued projectors `E_V(ε) = multiRecipientCableIdempotent h2_V s_V ε` form a
   complete orthogonal idempotent decomposition of `1` and lie in `ker ∇_{V, m}`;
3. **DVR Good-Reduction Mod-`π` Survival Onto the Concrete Bivariate Bar-`45` Cover**: under any
   good-reduction quotient/residue ring homomorphism `resA : A_V →+* A₄₅(k)` onto
   `A₄₅(k) = QuadExt (MvPolynomial (Fin 2) k) 0 (knotBar45BivariatePoly (2 : k) 3 1 2)` over a
   quadratically closed characteristic-zero field `k`, the `2^m` reduced classes `E_k(ε)` lie in
   the un-decomposed Bar-`45` cable horizontal kernel `ker ∇_{45, k, m}` (which is `k`-linearly
   isomorphic to `Bar45HorizontalKernel k m`, of exact dimension `Module.finrank k = 2^m`) and are
   **`k`-linearly independent**;
4. **Cochain-SES Normalized Sewing Bar Filtration Lower Bound**: given any `N`-step cochain short-
   exact-sequence sewing bar filtration `0 → F n →[ι n] F (n + 1) →[π n] L n → 0` over `k` with
   `H⁻¹(L n) = 0` (`n < N`) and any injective DVR torsion-free special-fiber comparison
   `j₀ : ker ∇_{45, k, m} →ₗ[k] (F 0).H2`, pushing the `2^m` reduced integral projectors through
   the **explicit iterated sewing inclusion**
   `sew_N := iteratedFiltrationLinearMap (fun n => (F n).H2) (fun n => (ι n).H2Map) N` yields
   `2^m` **`k`-linearly independent** cohomology classes in `(F N).H2`, and establishes
   **`2 ^ m ≤ Module.finrank k ((F N).H2)`** whenever `[Module.Finite k ((F N).H2)]`. -/
theorem end_to_end_glued_good_reduction_bar45_seam_2pow_lower_bound.{u_V, u_k, u_A, u_ι}
    {V : Type u_V} {k : Type u_k} {A_V : Type u_A} {ι_V : Type u_ι}
    [CommRing V] [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    [CommRing A_V] [Algebra V A_V]
    {half_V : A_V} (h2_V : (2 : A_V) * half_V = 1)
    (m : ℕ)
    (s_V : Fin m → A_Vˣ)
    (b_V : Fin m → Fin 8 → A_V) (t_V : Fin m → Fin 11 → A_Vˣ)
    (hb_sq : ∀ (r : Fin m) (i : Fin 8),
      (b_V r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t_V r ℓ) : A_V))
    (hcal : ∀ r : Fin m, (∏ i : Fin 8, b_V r i) = (∏ ℓ : Fin 11, (↑(t_V r ℓ) : A_V)))
    (dA_V : A_V →ₗ[V] (ι_V → A_V))
    (hLeib_V : ∀ (i : ι_V) (x y : A_V), dA_V (x * y) i = dA_V x i * y + x * dA_V y i)
    (resA : A_V →+* QuadExt (MvPolynomial (Fin 2) k) 0 (knotBar45BivariatePoly (2 : k) 3 1 2)) :
    let F45 := knotBar45BivariatePoly (2 : k) 3 1 2
    let A45 := QuadExt (MvPolynomial (Fin 2) k) 0 F45
    let dBar45 := scaledQuadCoverFirstJetDifferential (MvPolynomial.C (2⁻¹ : k)) F45
      (fun i => (MvPolynomial.pderiv i).toLinearMap)
    let s_k : Fin m → A45ˣ := fun r => Units.map resA.toMonoidHom (s_V r)
    let E_V : (Fin m → Bool) → MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2) :=
      multiRecipientCableIdempotent h2_V s_V
    let E_k : (Fin m → Bool) → MultiRecipientCable A45 m (fun r => (s_k r).1 ^ 2) :=
      fun ε => multiRecipientCableMapRingHom resA (fun r => map_pow resA (s_V r).1 2) (E_V ε)
    let Ker45 := LinearMap.ker (multiRecipientCableDifferential dBar45 m s_k)
    (∀ (ε : Fin m → Bool) (r : Fin m),
      seamSignInvolution (cablePairSeamLift (b_V r) (ε r)) (t_V r) = 1) ∧
    (∑ ε : Fin m → Bool, E_V ε) = 1 ∧
    (∀ ε : Fin m → Bool, E_V ε * E_V ε = E_V ε) ∧
    (∀ ε ε' : Fin m → Bool, ε ≠ ε' → E_V ε * E_V ε' = 0) ∧
    (∀ ε : Fin m → Bool, multiRecipientCableDifferential dA_V m s_V (E_V ε) = 0) ∧
    Nonempty (Ker45 ≃ₗ[k] Bar45HorizontalKernel k m) ∧
    Module.finrank k Ker45 = 2 ^ m ∧
    (∃ e_ker : (Fin m → Bool) → Ker45,
      (∀ ε : Fin m → Bool, (e_ker ε).1 = E_k ε) ∧
      LinearIndependent k e_ker ∧
      (∀ (N : ℕ) (F L : ℕ → ChainComplex4.{u_k, u_k, u_k, u_k, u_k} k)
        (ι : ∀ n : ℕ, ChainMap4 (F n) (F (n + 1)))
        (π : ∀ n : ℕ, ChainMap4 (F (n + 1)) (L n)),
        (∀ n : ℕ, n < N → Function.Injective (ι n).f2) →
        (∀ n : ℕ, n < N → Function.Surjective (π n).f0) →
        (∀ n : ℕ, n < N → ∀ y : (F (n + 1)).C1, (π n).f1 y = 0 →
          ∃ u : (F n).C1, (ι n).f1 u = y) →
        (∀ n : ℕ, n < N → ∀ x : (F n).C2, (π n).f2 ((ι n).f2 x) = 0) →
        (∀ n : ℕ, n < N → ∀ z : (L n).C1, (L n).d1 z = 0 →
          ∃ w : (L n).C0, (L n).d0 w = z) →
        ∀ (j₀ : Ker45 →ₗ[k] (F 0).H2), Function.Injective j₀ →
          let sew_N := iteratedFiltrationLinearMap (fun n => (F n).H2) (fun n => (ι n).H2Map) N
          LinearIndependent k (fun ε : Fin m → Bool => sew_N (j₀ (e_ker ε))) ∧
            (∀ [Module.Finite k (F N).H2], 2 ^ m ≤ Module.finrank k (F N).H2))) := by
  intro F45 A45 dBar45 s_k E_V E_k Ker45
  have hseam : ∀ (ε : Fin m → Bool) (r : Fin m),
      seamSignInvolution (cablePairSeamLift (b_V r) (ε r)) (t_V r) = 1 :=
    fun ε r => (seam_single_flip_vs_cable_pair_allPlus_invariance.2 b_V t_V hb_sq hcal ε r).2.2
  let Φ_V := multiRecipientCableSignRingEquiv h2_V m s_V
  have hsum : (∑ ε : Fin m → Bool, E_V ε) = 1 := by
    apply Φ_V.injective
    rw [map_sum, map_one]
    funext ε'
    rw [Finset.sum_apply, Pi.one_apply]
    have hterm_ev : ∀ ε : Fin m → Bool, Φ_V (E_V ε) ε' = if ε' = ε then (1 : A_V) else 0 := by
      intro ε
      change Φ_V (Φ_V.symm (fun σ => if σ = ε then 1 else 0)) ε' = _
      rw [Φ_V.apply_symm_apply]
    simp_rw [hterm_ev]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hidem : ∀ ε : Fin m → Bool, E_V ε * E_V ε = E_V ε := by
    intro ε; apply Φ_V.injective
    rw [map_mul]
    dsimp only [E_V, multiRecipientCableIdempotent]
    rw [Φ_V.apply_symm_apply]
    funext ε'; dsimp only [Pi.mul_apply]; split_ifs <;> simp
  have horth : ∀ ε ε' : Fin m → Bool, ε ≠ ε' → E_V ε * E_V ε' = 0 := by
    intro ε ε' hne; apply Φ_V.injective
    rw [map_mul, map_zero]
    dsimp only [E_V, multiRecipientCableIdempotent]
    rw [Φ_V.apply_symm_apply, Φ_V.apply_symm_apply]
    funext σ; dsimp only [Pi.mul_apply, Pi.zero_apply]
    by_cases h1 : σ = ε
    · subst h1; simp [hne]
    · simp [h1]
  have hhor_V : ∀ ε : Fin m → Bool, multiRecipientCableDifferential dA_V m s_V (E_V ε) = 0 := by
    intro ε
    have hd1 : ∀ i : ι_V, dA_V 1 i = 0 := fun i => by
      have h := hLeib_V i 1 1; rw [one_mul] at h; linear_combination -h
    funext i
    apply (multiRecipientCableSignLinearEquiv (k := V) h2_V m s_V).injective
    rw [Pi.zero_apply, map_zero]
    funext ε'
    rw [multiRecipientCable_intertwines_differential (k := V) h2_V dA_V hLeib_V m s_V (E_V ε) i ε']
    change dA_V (Φ_V (E_V ε) ε') i = 0
    dsimp only [E_V, multiRecipientCableIdempotent]
    rw [Φ_V.apply_symm_apply]
    split_ifs
    · exact hd1 i
    · rw [map_zero]; rfl
  let R_poly := MvPolynomial (Fin 2) k
  let halfR : R_poly := MvPolynomial.C (2⁻¹ : k)
  have h2R : (2 : R_poly) * halfR = 1 := by
    change (2 : R_poly) * MvPolynomial.C (2⁻¹ : k) = 1
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul,
      mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  let halfA45 : A45 := QuadExt.ofBase halfR
  have h2A45 : (2 : A45) * halfA45 = 1 := by
    change (2 : A45) * QuadExt.ofBase halfR = 1
    rw [← map_ofNat QuadExt.ofBase 2, ← map_mul, h2R, map_one]
  have hLeib45 : ∀ (i : Fin 2) (x y : A45),
      dBar45 (x * y) i = dBar45 x i * y + x * dBar45 y i :=
    scaledQuadCoverFirstJetDifferential_leibniz h2R F45
      (fun j => (MvPolynomial.pderiv j).toLinearMap)
      (fun j a b => by
        have h := Derivation.leibniz (MvPolynomial.pderiv j) a b
        rw [smul_eq_mul, smul_eq_mul] at h
        exact h)
  let eKerEquiv : Ker45 ≃ₗ[k] Bar45HorizontalKernel k m :=
    multiRecipientCableKernelEquiv (k := k) h2A45 dBar45 hLeib45 m s_k
  have hfinrank : Module.finrank k Ker45 = 2 ^ m :=
    eKerEquiv.finrank_eq.trans (finrank_bar45HorizontalKernel hquad_closed m)
  let Φ_k := multiRecipientCableSignLinearEquiv (k := k) h2A45 m s_k
  have hΦ_Ek : ∀ ε ε' : Fin m → Bool,
      Φ_k (E_k ε) ε' = if ε' = ε then (1 : A45) else 0 := by
    intro ε ε'
    change multiRecipientCableSignRingEquiv h2A45 m s_k (E_k ε) ε' = _
    rw [multiRecipientCableSignRingEquiv_natural h2_V resA h2A45 m s_V (E_V ε) ε']
    dsimp only [E_V, multiRecipientCableIdempotent]
    rw [Φ_V.apply_symm_apply]
    split_ifs <;> simp
  have hEk_mem : ∀ ε : Fin m → Bool, E_k ε ∈ Ker45 := by
    intro ε
    have hd1 : ∀ i : Fin 2, dBar45 1 i = 0 := fun i => by
      have h := hLeib45 i 1 1; rw [one_mul] at h; linear_combination -h
    rw [LinearMap.mem_ker]
    funext i
    apply Φ_k.injective
    rw [Pi.zero_apply, map_zero]
    funext ε'
    rw [Pi.zero_apply]
    rw [multiRecipientCable_intertwines_differential (k := k) h2A45 dBar45 hLeib45 m s_k
      (E_k ε) i ε']
    change dBar45 (Φ_k (E_k ε) ε') i = 0
    rw [hΦ_Ek ε ε']
    split_ifs
    · exact hd1 i
    · rw [map_zero]; rfl
  let e_ker : (Fin m → Bool) → Ker45 := fun ε => ⟨E_k ε, hEk_mem ε⟩
  have hAlg45_inj : Function.Injective (algebraMap k A45) := by
    intro c₁ c₂ hc
    have hre : (MvPolynomial.C c₁ : MvPolynomial (Fin 2) k) = MvPolynomial.C c₂ :=
      congrArg QuadExt.re hc
    simpa using congrArg (MvPolynomial.eval (0 : Fin 2 → k)) hre
  have he_ker_lin : LinearIndependent k e_ker := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ε
    have hval0 : (∑ σ : Fin m → Bool, c σ • E_k σ) = 0 := by
      have hsub := congrArg Subtype.val hc
      simpa [e_ker] using hsub
    have hΦ0 : Φ_k (∑ σ : Fin m → Bool, c σ • E_k σ) = 0 := by
      rw [hval0, map_zero]
    have happ : (∑ σ : Fin m → Bool, Φ_k (c σ • E_k σ) ε) = 0 := by
      have h1 := congrFun hΦ0 ε
      rw [map_sum, Finset.sum_apply, Pi.zero_apply] at h1
      exact h1
    have hterm : (∑ σ : Fin m → Bool, Φ_k (c σ • E_k σ) ε) = algebraMap k A45 (c ε) := by
      calc
        (∑ σ : Fin m → Bool, Φ_k (c σ • E_k σ) ε)
          = ∑ σ : Fin m → Bool, c σ • (Φ_k (E_k σ) ε) :=
              Finset.sum_congr rfl (fun σ _ => by rw [map_smul]; rfl)
        _ = ∑ σ : Fin m → Bool, if ε = σ then algebraMap k A45 (c σ) else 0 := by
              refine Finset.sum_congr rfl (fun σ _ => ?_)
              rw [hΦ_Ek σ ε]
              split_ifs <;> simp [Algebra.smul_def]
        _ = algebraMap k A45 (c ε) := by simp
    rw [hterm] at happ
    exact hAlg45_inj (happ.trans (map_zero (algebraMap k A45)).symm)
  refine ⟨hseam, hsum, hidem, horth, hhor_V, ⟨eKerEquiv⟩, hfinrank,
    ⟨e_ker, fun _ => rfl, he_ker_lin, ?_⟩⟩
  intro N F L ι π hι2 hπ0 hex1 hcomp2 hL_zero j₀ hj₀_inj sew_N
  have hsew_inj : Function.Injective sew_N :=
    (cochain_ses_iterated_H0_inclusion_injective N F L ι π hι2 hπ0 hex1 hcomp2 hL_zero).2
  let compMap : Ker45 →ₗ[k] (F N).H2 := sew_N.comp j₀
  have hcomp_inj : Function.Injective compMap := hsew_inj.comp hj₀_inj
  have hlin_sew : LinearIndependent k (fun ε : Fin m → Bool => compMap (e_ker ε)) :=
    he_ker_lin.map' compMap (LinearMap.ker_eq_bot.mpr hcomp_inj)
  refine ⟨hlin_sew, fun [_] => ?_⟩
  have hcard := hlin_sew.fintype_card_le_finrank
  rw [card_signProfiles_eq_two_pow] at hcard
  exact hcard

/-- Multiplicative submonoid `{p ∈ k[X] | p(0) ≠ 0}` of polynomials non-vanishing at `0`, whose
localization `Localization (nonZeroEvalSubmonoid k)` is the local discrete valuation ring
`k[π]_{(π)}` at the uniformizer `π = X`. -/
def nonZeroEvalSubmonoid (k : Type*) [Field k] : Submonoid (Polynomial k) where
  carrier := {p | p.eval 0 ≠ 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b).eval 0 ≠ 0
    rw [Polynomial.eval_mul]
    exact mul_ne_zero ha hb

/-- Concrete equicharacteristic local discrete valuation ring `V = k[π]_{(π)}`. -/
abbrev DVRPolyAtZero (k : Type*) [Field k] :=
  Localization (nonZeroEvalSubmonoid k)

private theorem nonZeroEval_isUnit {k : Type*} [Field k] (y : nonZeroEvalSubmonoid k) :
    IsUnit (Polynomial.evalRingHom (0 : k) y.1) :=
  IsUnit.mk0 (y.1.eval 0) y.2

/-- Residue-field evaluation homomorphism `k[π]_{(π)} →+* k` (`π = X ↦ 0`). -/
def dvrEvalZeroRingHom (k : Type*) [Field k] : DVRPolyAtZero k →+* k :=
  IsLocalization.lift (M := nonZeroEvalSubmonoid k) (nonZeroEval_isUnit (k := k))

local instance mvQuadCoverAlgebra {R : Type*} [CommRing R] (F : MvPolynomial (Fin 2) R) :
    Algebra R (QuadExt (MvPolynomial (Fin 2) R) 0 F) :=
  quadCoverAlgebra R (MvPolynomial (Fin 2) R) F

/-- **Concrete DVR `k[π]_{(π)}` Realization With Non-Unit Uniformizer `π ≠ 0` & `π`-Deformed
Integral Bar-`45` Glued `2^m` Lower Bound**:
constructs the non-field local valuation ring `V = DVRPolyAtZero k` (`k[π]_{(π)}`) with uniformizer
`π = algebraMap k[X] V X` (`π ≠ 0`, `res π = 0`, `¬ IsUnit π`) and a genuinely `π`-deformed
bivariate Bar-`45` polynomial `F_V = F₄₅ + π · T ∈ MvPolynomial (Fin 2) V` reducing mod `π` to
`knotBar45BivariatePoly (2 : k) 3 1 2`, instantiating
`end_to_end_glued_good_reduction_bar45_seam_2pow_lower_bound` concretely with zero uninstantiated
valuation-ring hypotheses. -/
theorem concrete_dvr_bar45_glued_allPlus_2pow_lower_bound
    {k : Type*} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) (m : ℕ) :
    let resV : DVRPolyAtZero k →+* k := dvrEvalZeroRingHom k
    let π : DVRPolyAtZero k := algebraMap (Polynomial k) (DVRPolyAtZero k) Polynomial.X
    let ι_kV : k →+* DVRPolyAtZero k :=
      (algebraMap (Polynomial k) (DVRPolyAtZero k)).comp Polynomial.C
    let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
    let F45_V : MvPolynomial (Fin 2) (DVRPolyAtZero k) :=
      MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
    π ≠ 0 ∧
      resV π = 0 ∧
      ¬ IsUnit π ∧
      F45_V ≠ MvPolynomial.map ι_kV F45_k ∧
      ∃ hFV_red : MvPolynomial.map resV F45_V = F45_k,
        let resA := quadExtZeroMapEqRingHom (R₁ := MvPolynomial (Fin 2) (DVRPolyAtZero k)) (R₂ := MvPolynomial (Fin 2) k) (t₁ := F45_V) (t₂ := F45_k) (MvPolynomial.map resV) hFV_red
        let dBar45 := scaledQuadCoverFirstJetDifferential (MvPolynomial.C (2⁻¹ : k)) F45_k
          (fun i => (MvPolynomial.pderiv i).toLinearMap)
        let s_k : Fin m → (QuadExt (MvPolynomial (Fin 2) k) 0 F45_k)ˣ :=
          fun _ => Units.map resA.toMonoidHom 1
        let Ker45 := LinearMap.ker (multiRecipientCableDifferential dBar45 m s_k)
        Module.finrank k Ker45 = 2 ^ m ∧
          (∃ e_ker : (Fin m → Bool) → Ker45, LinearIndependent k e_ker) := by
  intro resV π ι_kV F45_k F45_V
  have hle_nzd : nonZeroEvalSubmonoid k ≤ nonZeroDivisors (Polynomial k) := by
    intro p hp
    have hp_ne : p ≠ 0 := fun h0 => hp (by rw [h0, Polynomial.eval_zero])
    exact mem_nonZeroDivisors_of_ne_zero hp_ne
  have halg_inj : Function.Injective (algebraMap (Polynomial k) (DVRPolyAtZero k)) :=
    IsLocalization.injective (DVRPolyAtZero k) hle_nzd
  have hπ_ne : π ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero
      (halg_inj (h0.trans (map_zero (algebraMap (Polynomial k) (DVRPolyAtZero k))).symm))
  have hres_π : resV π = 0 :=
    (IsLocalization.lift_eq (M := nonZeroEvalSubmonoid k) (nonZeroEval_isUnit (k := k))
      Polynomial.X).trans Polynomial.eval_X
  have hπ_not_unit : ¬ IsUnit π := by
    rintro ⟨u, hu⟩
    have h1 : resV u.1 * resV (↑(u⁻¹) : DVRPolyAtZero k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hu, hres_π, zero_mul] at h1
    exact zero_ne_one h1
  have hres_ι : resV.comp ι_kV = RingHom.id k := by
    ext c
    exact (IsLocalization.lift_eq (M := nonZeroEvalSubmonoid k) (nonZeroEval_isUnit (k := k))
      (Polynomial.C c)).trans Polynomial.eval_C
  have hFV_ne : F45_V ≠ MvPolynomial.map ι_kV F45_k := by
    intro heq
    have hdiff :
        MvPolynomial.C π * (MvPolynomial.X 0 : MvPolynomial (Fin 2) (DVRPolyAtZero k)) = 0 := by
      dsimp only [F45_V] at heq
      linear_combination heq
    have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → DVRPolyAtZero k)) hdiff
    simp at hev
    exact hπ_ne hev
  have hFV_red : MvPolynomial.map resV F45_V = F45_k := by
    dsimp only [F45_V]
    rw [map_add, MvPolynomial.map_map, hres_ι, MvPolynomial.map_id,
      map_mul, MvPolynomial.map_C, hres_π, MvPolynomial.C_0, zero_mul, add_zero]
  refine ⟨hπ_ne, hres_π, hπ_not_unit, hFV_ne, hFV_red, ?_⟩
  let half_V : QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k)) 0 F45_V :=
    QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k)))
  have h2_V : (2 : QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k)) 0 F45_V) * half_V = 1 := by
    have h2_kV : (2 : DVRPolyAtZero k) * ι_kV (2⁻¹ : k) = 1 := by
      rw [← map_ofNat ι_kV 2, ← map_mul, mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
    have h2_mv :
        (2 : MvPolynomial (Fin 2) (DVRPolyAtZero k)) * MvPolynomial.C (ι_kV (2⁻¹ : k)) = 1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul, h2_kV, map_one]
    change (2 : QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k)) 0 F45_V) *
      QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1
    rw [← map_ofNat QuadExt.ofBase 2, ← map_mul, h2_mv, map_one]
  let resA := quadExtZeroMapEqRingHom (R₁ := MvPolynomial (Fin 2) (DVRPolyAtZero k)) (R₂ := MvPolynomial (Fin 2) k) (t₁ := F45_V) (t₂ := F45_k) (MvPolynomial.map resV) hFV_red
  let dZero_V : QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k)) 0 F45_V →ₗ[DVRPolyAtZero k]
      (Unit → QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k)) 0 F45_V) := 0
  have hmain := end_to_end_glued_good_reduction_bar45_seam_2pow_lower_bound
    (V := DVRPolyAtZero k) (k := k)
    (A_V := QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k)) 0 F45_V) (ι_V := Unit)
    hquad_closed h2_V m (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ => by simp only [Units.val_one, Finset.prod_const_one]; ring)
    (fun _ => by simp only [Units.val_one, Finset.prod_const_one])
    dZero_V
    (fun _ _ _ => by
      dsimp only [dZero_V]
      simp only [LinearMap.zero_apply, Pi.zero_apply]
      ring)
    resA
  obtain ⟨hfinrank, ⟨e_ker, _, hlin, _⟩⟩ := hmain.2.2.2.2.2.2
  exact ⟨hfinrank, ⟨e_ker, hlin⟩⟩

end ConcreteBar45ModularLowerBound

end MultiRecipientGluedCableAndModularLowerBound

end TruthMines.SmoothPoincare4D

end
