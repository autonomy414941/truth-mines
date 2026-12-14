/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.DiagramReidemeister2AndTwoStepCone

/-!
# Pillar XXI (Part D): 3-Step Cone Factorization & General `(n + 3)`-Crossing Reidemeister Move III Invariance

Importing `DiagramReidemeister2AndTwoStepCone.lean` (and transitively
`DiagramSubdivisionAndReidemeister1.lean` and `DiagramConeAndGaussianElimination.lean`), this module
completes the **Reidemeister I, II, III chain-homotopy invariance suite** on the general
`n`-crossing planar link diagram-to-hypercube compiler
(`CheckerboardLinkDiagram.toNatCochainComplex R h t`) over *every* commutative ring `R` and
arbitrary deformed Bar-Natan Frobenius parameters `h, t : R`:

1. **Universal 3-Step Mapping-Cone Factorization (`diagramThreeStepConeIso`) & 3D Cube Transport**:
   - Factors *every* `(n + 3)`-crossing diagram `D₃ : CheckerboardLinkDiagram (n + 3) M` into a
     3-fold `twoStateOuterCone` of its eight `n`-crossing resolutions.
   - `threeStepCone_transportIso`, `r3ThreeCubeBigon_general_sdr`, and `r3Reduced5Complex_congrIso`.
2. **General `(n + 3)`-Crossing Reidemeister Move III (`r3BraidLeft` vs `r3BraidRight`)**:
   - `r3BraidLeft_to_reduced5_sdr` contracts the 8-slice 3-cube of `D.r3BraidLeft a b c` onto the
     5-summand Bar-Natan reduced complex `r3Reduced5Complex` over *every* `CommRing R`.
   - `diagram_reidemeister3_braid_natChainHomotopyEquiv`: unshifted two-sided `R`-linear
     chain-homotopy equivalence
     `(D.r3BraidLeft a b c ...).toNatCochainComplex R h t ≃_h (D.r3BraidRight a b c ...).toNatCochainComplex R h t`
     across all cohomological degrees `ℕ`.
3. **Unified Reidemeister I, II, III Summary & Concrete Multi-Crossing Hopf / Trefoil Instantiations**:
   - Unified theorem `compiledPlanarLinkDiagram_reidemeister123_invariance_summary` packaging R1
     (right & left curls), R2 (bigon poke), and R3 (3-strand braid move) across arbitrary background
     crossing counts `n`, plus concrete multi-crossing Hopf-link (`n = 2 → 3, 4, 5`) and
     trefoil-knot (`n = 3 → 4, 5, 6`) instantiations.
-/

namespace TruthMines.SmoothPoincare4D

noncomputable section

universe u v

/-! ## Section 1: Generalized 3D Bigon SDR, 3-Step Cone Factorization & Cube Transport -/

section ThreeStepConeAndTransport

/-- Generalized 3D bigon-cube Reidemeister-III strong deformation retraction allowing distinct
splitting endomorphisms `αXh_B` (along `(0, 0, 1) → (0, 1, 1)`) and `αXh_C`
(along `(0, 1, 0) → (0, 1, 1)`) on `U₂` — essential when `(a, b)` splits a single circle of `D` into
two distinct circles of `U₂ = D.saddleSwap a b`. -/
def r3ThreeCubeBigon_general_sdr {R : Type u} [CommRing R]
    {A₀ U₁ U₂ W₁ W₂ : NatCochainComplex.{u, v} R}
    (u₁ : NatChainMap A₀ U₁) (u₂ : NatChainMap A₀ U₂)
    (m₁₁ : NatChainMap U₁ W₁) (m₂₁ : NatChainMap U₂ W₁)
    (m₁₂ : NatChainMap U₁ W₂) (m₂₂ : NatChainMap U₂ W₂)
    (αX αXh_B αXh_C : NatChainEndo U₂)
    (s_w1 : NatChainMap W₁ U₂) (s_w2 : NatChainMap W₂ U₂)
    (hsq₁ : ∀ n : ℕ, (m₂₁.f n).comp (u₂.f n) = (m₁₁.f n).comp (u₁.f n))
    (hsq₂ : ∀ n : ℕ, (m₂₂.f n).comp (u₂.f n) = (m₁₂.f n).comp (u₁.f n))
    (hsq_top : ∀ n : ℕ,
      ((outerCircleMergeNatMap αX).f n).comp ((outerCircleSplitNatMap αXh_B).f n) =
        (s_w2.f n).comp (m₂₂.f n))
    (hsq_c1 : ∀ n : ℕ,
      ((outerCircleMergeNatMap αX).f n).comp ((outerCircleSplitNatMap αXh_C).f n) =
        (s_w1.f n).comp (m₂₁.f n))
    (hsq_cube : ∀ n : ℕ,
      ((twoStateOuterCone_mapOfSquare m₂₂ (outerCircleMergeNatMap αX)
          (outerCircleSplitNatMap αXh_B) s_w2 hsq_top).f n).comp
        ((twoStateOuterCone_mapOfSquare u₁ m₂₂ u₂ m₁₂ hsq₂).f n) =
      ((twoStateOuterCone_mapOfSquare m₂₁ (outerCircleMergeNatMap αX)
          (outerCircleSplitNatMap αXh_C) s_w1 hsq_c1).f n).comp
        ((twoStateOuterCone_mapOfSquare u₁ m₂₁ u₂ m₁₁ hsq₁).f n)) :
    NatStrongDR
      (twoStateOuterCone
        (twoStateOuterCone_mapOfSquare
          (twoStateOuterCone_mapOfSquare u₁ m₂₁ u₂ m₁₁ hsq₁)
          (twoStateOuterCone_mapOfSquare m₂₂ (outerCircleMergeNatMap αX)
            (outerCircleSplitNatMap αXh_B) s_w2 hsq_top)
          (twoStateOuterCone_mapOfSquare u₁ m₂₂ u₂ m₁₂ hsq₂)
          (twoStateOuterCone_mapOfSquare m₂₁ (outerCircleMergeNatMap αX)
            (outerCircleSplitNatMap αXh_C) s_w1 hsq_c1)
          hsq_cube))
      (r3Reduced5Complex u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂ hsq₁ hsq₂) :=
  let Φ_B0 := twoStateOuterCone_mapOfSquare u₁ m₂₁ u₂ m₁₁ hsq₁
  let Φ_B1 := twoStateOuterCone_mapOfSquare m₂₂ (outerCircleMergeNatMap αX)
    (outerCircleSplitNatMap αXh_B) s_w2 hsq_top
  let Φ_C0 := twoStateOuterCone_mapOfSquare u₁ m₂₂ u₂ m₁₂ hsq₂
  let Φ_C1 := twoStateOuterCone_mapOfSquare m₂₁ (outerCircleMergeNatMap αX)
    (outerCircleSplitNatMap αXh_C) s_w1 hsq_c1
  let Φ_C := twoStateOuterCone_mapOfSquare Φ_B0 Φ_B1 Φ_C0 Φ_C1 hsq_cube
  let E_half1 : NatStrongDR (twoStateOuterCone Φ_B1) (shiftSuccNatComplex W₂) :=
    r2TwoSquareBigon_sdr m₂₂ s_w2 αX αXh_B hsq_top
  let E_outer := twoStateOuterCone_rightSDR Φ_C E_half1
  have hconn : ∀ n : ℕ,
      (E_half1.fChainMap.comp Φ_C).f n =
        (r3Reduced5ConnectingMap u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂ hsq₁ hsq₂).f n := by
    intro n
    cases n with
    | zero =>
        apply LinearMap.ext; intro _; rfl
    | succ k =>
        cases k with
        | zero =>
            apply LinearMap.ext; intro ⟨⟨a, x₁⟩, x₂⟩
            change (-1 : R) ^ 0 • (m₁₂.f 0 x₁ - m₂₂.f 0 x₂) = m₁₂.f 0 x₁ - m₂₂.f 0 x₂
            simp
        | succ m =>
            apply LinearMap.ext; intro ⟨⟨a, x₁⟩, ⟨x₂, w₁⟩⟩
            rfl
  E_outer.trans (NatStrongDR.ofIso (twoStateOuterCone_congrIso hconn))

/-- Congruence `NatChainIso` on `shiftSuccNatComplex`. -/
def shiftSuccNatComplex_natChainIso {R : Type u} [CommRing R]
    {C D : NatCochainComplex.{u, v} R} (E : NatChainIso C D) :
    NatChainIso (shiftSuccNatComplex C) (shiftSuccNatComplex D) where
  equiv
    | 0 => LinearEquiv.refl R (ULift.{v} PUnit)
    | k + 1 => E.equiv k
  comm
    | 0 => by
        apply LinearMap.ext; intro _
        exact (map_zero (E.equiv 0)).symm
    | k + 1 => E.comm k

/-- Congruence `NatChainIso` on `r3Reduced5Complex` along five vertex `NatChainIso`s. -/
def r3Reduced5Complex_congrIso {R : Type u} [CommRing R]
    {A₀ U₁ U₂ W₁ W₂ A'₀ U'₁ U'₂ W'₁ W'₂ : NatCochainComplex.{u, v} R}
    (eA : NatChainIso A₀ A'₀) (eU₁ : NatChainIso U₁ U'₁) (eU₂ : NatChainIso U₂ U'₂)
    (eW₁ : NatChainIso W₁ W'₁) (eW₂ : NatChainIso W₂ W'₂)
    (u₁ : NatChainMap A₀ U₁) (u₂ : NatChainMap A₀ U₂)
    (m₁₁ : NatChainMap U₁ W₁) (m₂₁ : NatChainMap U₂ W₁)
    (m₁₂ : NatChainMap U₁ W₂) (m₂₂ : NatChainMap U₂ W₂)
    (hsq₁ : ∀ k : ℕ, (m₂₁.f k).comp (u₂.f k) = (m₁₁.f k).comp (u₁.f k))
    (hsq₂ : ∀ k : ℕ, (m₂₂.f k).comp (u₂.f k) = (m₁₂.f k).comp (u₁.f k))
    (u'₁ : NatChainMap A'₀ U'₁) (u'₂ : NatChainMap A'₀ U'₂)
    (m'₁₁ : NatChainMap U'₁ W'₁) (m'₂₁ : NatChainMap U'₂ W'₁)
    (m'₁₂ : NatChainMap U'₁ W'₂) (m'₂₂ : NatChainMap U'₂ W'₂)
    (hsq'₁ : ∀ k : ℕ, (m'₂₁.f k).comp (u'₂.f k) = (m'₁₁.f k).comp (u'₁.f k))
    (hsq'₂ : ∀ k : ℕ, (m'₂₂.f k).comp (u'₂.f k) = (m'₁₂.f k).comp (u'₁.f k))
    (hu₁ : ∀ k, (eU₁.equiv k).toLinearMap.comp (u₁.f k) = (u'₁.f k).comp (eA.equiv k).toLinearMap)
    (hu₂ : ∀ k, (eU₂.equiv k).toLinearMap.comp (u₂.f k) = (u'₂.f k).comp (eA.equiv k).toLinearMap)
    (hm₁₁ : ∀ k, (eW₁.equiv k).toLinearMap.comp (m₁₁.f k) = (m'₁₁.f k).comp (eU₁.equiv k).toLinearMap)
    (hm₂₁ : ∀ k, (eW₁.equiv k).toLinearMap.comp (m₂₁.f k) = (m'₂₁.f k).comp (eU₂.equiv k).toLinearMap)
    (hm₁₂ : ∀ k, (eW₂.equiv k).toLinearMap.comp (m₁₂.f k) = (m'₁₂.f k).comp (eU₁.equiv k).toLinearMap)
    (hm₂₂ : ∀ k, (eW₂.equiv k).toLinearMap.comp (m₂₂.f k) = (m'₂₂.f k).comp (eU₂.equiv k).toLinearMap) :
    NatChainIso
      (r3Reduced5Complex u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂ hsq₁ hsq₂)
      (r3Reduced5Complex u'₁ u'₂ m'₁₁ m'₂₁ m'₁₂ m'₂₂ hsq'₁ hsq'₂) := by
  let E_half0 := twoStepCone_transportIso eA eU₁ eU₂ eW₁
    u'₁ m'₂₁ u'₂ m'₁₁ hsq'₁ u₁ m₂₁ u₂ m₁₁ hu₁ hm₂₁ hu₂ hm₁₁
  let E_shift := shiftSuccNatComplex_natChainIso eW₂
  let C_lhs := r3Reduced5ConnectingMap u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂
    (transportSquare_comm eA eU₁ eU₂ eW₁ hsq'₁ hu₁ hm₂₁ hu₂ hm₁₁) hsq₂
  let C_rhs := r3Reduced5ConnectingMap u'₁ u'₂ m'₁₁ m'₂₁ m'₁₂ m'₂₂ hsq'₁ hsq'₂
  have hconn : ∀ k : ℕ,
      (E_shift.equiv k).toLinearMap.comp (C_lhs.f k) =
        (C_rhs.f k).comp (E_half0.equiv k).toLinearMap := by
    intro k
    cases k with
    | zero =>
        apply LinearMap.ext; intro _; rfl
    | succ k' =>
        cases k' with
        | zero =>
            apply LinearMap.ext; intro ⟨⟨a, x₁⟩, x₂⟩
            let x₂' : U₂.obj 0 := x₂
            have h1 := LinearMap.congr_fun (hm₁₂ 0) x₁
            have h2 := LinearMap.congr_fun (hm₂₂ 0) x₂'
            dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
            change eW₂.equiv 0 (m₁₂.f 0 x₁ - m₂₂.f 0 x₂') =
              m'₁₂.f 0 (eU₁.equiv 0 x₁) - m'₂₂.f 0 (eU₂.equiv 0 x₂')
            rw [map_sub, h1, h2]
        | succ m =>
            apply LinearMap.ext; intro ⟨⟨a, x₁⟩, ⟨x₂, _⟩⟩
            have h1 := LinearMap.congr_fun (hm₁₂ (m + 1)) x₁
            have h2 := LinearMap.congr_fun (hm₂₂ (m + 1)) x₂
            dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
            change eW₂.equiv (m + 1)
                ((-1 : R) ^ (m + 1) • (m₁₂.f (m + 1) x₁ - m₂₂.f (m + 1) x₂)) =
              (-1 : R) ^ (m + 1) •
                (m'₁₂.f (m + 1) (eU₁.equiv (m + 1) x₁) -
                 m'₂₂.f (m + 1) (eU₂.equiv (m + 1) x₂))
            rw [map_smul, map_sub, h1, h2]
  exact twoStateOuterCone_natChainIso E_half0 E_shift C_lhs C_rhs hconn

/-- Helper proving `twoStateOuterCone_mapOfSquare` equality on the 3D cube from the two `b₁`-faces. -/
theorem cubeSquare_comm_of_faces {R : Type u} [CommRing R]
    {C₀₀₀ C₁₀₀ C₀₁₀ C₁₁₀ C₀₀₁ C₁₀₁ C₀₁₁ C₁₁₁ : NatCochainComplex.{u, v} R}
    (eA_00 : NatChainMap C₀₀₀ C₁₀₀) (eA_10 : NatChainMap C₀₁₀ C₁₁₀)
    (eA_01 : NatChainMap C₀₀₁ C₁₀₁) (eA_11 : NatChainMap C₀₁₁ C₁₁₁)
    (eB_00 : NatChainMap C₀₀₀ C₀₁₀) (eB_10 : NatChainMap C₁₀₀ C₁₁₀)
    (eB_01 : NatChainMap C₀₀₁ C₀₁₁) (eB_11 : NatChainMap C₁₀₁ C₁₁₁)
    (eC_00 : NatChainMap C₀₀₀ C₀₀₁) (eC_10 : NatChainMap C₁₀₀ C₁₀₁)
    (eC_01 : NatChainMap C₀₁₀ C₀₁₁) (eC_11 : NatChainMap C₁₁₀ C₁₁₁)
    (hAB_0 : ∀ k, (eA_10.f k).comp (eB_00.f k) = (eB_10.f k).comp (eA_00.f k))
    (hAB_1 : ∀ k, (eA_11.f k).comp (eB_01.f k) = (eB_11.f k).comp (eA_01.f k))
    (hAC_0 : ∀ k, (eA_01.f k).comp (eC_00.f k) = (eC_10.f k).comp (eA_00.f k))
    (hAC_1 : ∀ k, (eA_11.f k).comp (eC_01.f k) = (eC_11.f k).comp (eA_10.f k))
    (hBC_0 : ∀ k, (eB_01.f k).comp (eC_00.f k) = (eC_01.f k).comp (eB_00.f k))
    (hBC_1 : ∀ k, (eB_11.f k).comp (eC_10.f k) = (eC_11.f k).comp (eB_10.f k)) :
    ∀ k : ℕ,
      ((twoStateOuterCone_mapOfSquare eA_01 eA_11 eB_01 eB_11 hAB_1).f k).comp
        ((twoStateOuterCone_mapOfSquare eA_00 eA_01 eC_00 eC_10 hAC_0).f k) =
      ((twoStateOuterCone_mapOfSquare eA_10 eA_11 eC_01 eC_11 hAC_1).f k).comp
        ((twoStateOuterCone_mapOfSquare eA_00 eA_10 eB_00 eB_10 hAB_0).f k) := by
  intro k
  cases k with
  | zero => exact hBC_0 0
  | succ m =>
      apply LinearMap.ext; intro ⟨a, b⟩
      apply Prod.ext
      · exact LinearMap.congr_fun (hBC_0 (m + 1)) a
      · exact LinearMap.congr_fun (hBC_1 m) b

theorem smoothedPerm_resolveLast3_lastSwap {n M : ℕ}
    (D₃ : CheckerboardLinkDiagram (n + 3) M) (b₀ b₁ : Bool) (v : CubeVertex n) :
    smoothedPerm (((D₃.resolveLast true).resolveLast b₁).resolveLast b₀) v =
      smoothedPerm (((D₃.resolveLast false).resolveLast b₁).resolveLast b₀) v *
        Equiv.swap (D₃.dartA (Fin.last (n + 2))) (D₃.dartB (Fin.last (n + 2))) := by
  rw [← smoothedPerm_snocVertex ((D₃.resolveLast true).resolveLast b₁) v b₀,
      ← smoothedPerm_snocVertex ((D₃.resolveLast false).resolveLast b₁) v b₀]
  exact smoothedPerm_resolveLast2_lastSwap D₃ b₁ (snocVertex v b₀)

/-- Outer-crossing `Fin.last (n + 2)` `NatChainMap` between `n`-crossing slices of `D₃`. -/
def resolveLast3OuterMap {n M : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D₃ : CheckerboardLinkDiagram (n + 3) M) (b₀ b₁ : Bool) :
    NatChainMap ((((D₃.resolveLast false).resolveLast b₁).resolveLast b₀).toNatCochainComplex R h t)
                ((((D₃.resolveLast true).resolveLast b₁).resolveLast b₀).toNatCochainComplex R h t) :=
  disjointSwapChainMap R h t
    (((D₃.resolveLast false).resolveLast b₁).resolveLast b₀)
    (((D₃.resolveLast true).resolveLast b₁).resolveLast b₀)
    (D₃.dartA (Fin.last (n + 2))) (D₃.dartB (Fin.last (n + 2)))
    (D₃.dart_ne (Fin.last (n + 2))) rfl rfl
    (smoothedPerm_resolveLast3_lastSwap D₃ b₀ b₁)

theorem resolveLast3_faceAC_comm {n M : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D₃ : CheckerboardLinkDiagram (n + 3) M) (b₁ : Bool) :
    ∀ k : ℕ,
      ((((D₃.resolveLast true).resolveLast b₁).lastCrossingChainMap R h t).f k).comp
        ((resolveLast3OuterMap R h t D₃ false b₁).f k) =
      ((resolveLast3OuterMap R h t D₃ true b₁).f k).comp
        ((((D₃.resolveLast false).resolveLast b₁).lastCrossingChainMap R h t).f k) := by
  let iA : Fin (n + 3) := Fin.castSucc (Fin.castSucc (Fin.last n))
  have h0_eq : ((D₃.resolveLast false).resolveLast b₁).lastCrossingChainMap R h t =
      disjointSwapChainMap R h t
        (((D₃.resolveLast false).resolveLast b₁).resolveLast false)
        (((D₃.resolveLast false).resolveLast b₁).resolveLast true)
        (D₃.dartA iA) (D₃.dartB iA) (D₃.dart_ne iA) rfl rfl
        (smoothedPerm_resolveLast_true_eq ((D₃.resolveLast false).resolveLast b₁)) := rfl
  have h1_eq : ((D₃.resolveLast true).resolveLast b₁).lastCrossingChainMap R h t =
      disjointSwapChainMap R h t
        (((D₃.resolveLast true).resolveLast b₁).resolveLast false)
        (((D₃.resolveLast true).resolveLast b₁).resolveLast true)
        (D₃.dartA iA) (D₃.dartB iA) (D₃.dart_ne iA) rfl rfl
        (smoothedPerm_resolveLast_true_eq ((D₃.resolveLast true).resolveLast b₁)) := rfl
  rw [h0_eq, h1_eq]
  exact disjointSwapChainMap_square_comm R h t
    (((D₃.resolveLast false).resolveLast b₁).resolveLast false)
    (((D₃.resolveLast false).resolveLast b₁).resolveLast true)
    (((D₃.resolveLast true).resolveLast b₁).resolveLast false)
    (((D₃.resolveLast true).resolveLast b₁).resolveLast true)
    (D₃.dartA iA) (D₃.dartB iA)
    (D₃.dartA (Fin.last (n + 2))) (D₃.dartB (Fin.last (n + 2)))
    (D₃.dart_ne iA) (D₃.dart_ne (Fin.last (n + 2)))
    rfl rfl rfl rfl rfl rfl
    (smoothedPerm_resolveLast_true_eq ((D₃.resolveLast false).resolveLast b₁))
    (smoothedPerm_resolveLast3_lastSwap D₃ false b₁)
    (smoothedPerm_resolveLast_true_eq ((D₃.resolveLast true).resolveLast b₁))
    (smoothedPerm_resolveLast3_lastSwap D₃ true b₁)

theorem resolveLast3_faceBC_comm {n M : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D₃ : CheckerboardLinkDiagram (n + 3) M) (b₀ : Bool) :
    ∀ k : ℕ,
      ((resolveLast2OuterMap R h t (D₃.resolveLast true) b₀).f k).comp
        ((resolveLast3OuterMap R h t D₃ b₀ false).f k) =
      ((resolveLast3OuterMap R h t D₃ b₀ true).f k).comp
        ((resolveLast2OuterMap R h t (D₃.resolveLast false) b₀).f k) :=
  disjointSwapChainMap_square_comm R h t
    (((D₃.resolveLast false).resolveLast false).resolveLast b₀)
    (((D₃.resolveLast false).resolveLast true).resolveLast b₀)
    (((D₃.resolveLast true).resolveLast false).resolveLast b₀)
    (((D₃.resolveLast true).resolveLast true).resolveLast b₀)
    (D₃.dartA (Fin.castSucc (Fin.last (n + 1)))) (D₃.dartB (Fin.castSucc (Fin.last (n + 1))))
    (D₃.dartA (Fin.last (n + 2))) (D₃.dartB (Fin.last (n + 2)))
    (D₃.dart_ne (Fin.castSucc (Fin.last (n + 1)))) (D₃.dart_ne (Fin.last (n + 2)))
    rfl rfl rfl rfl rfl rfl
    (smoothedPerm_resolveLast2_lastSwap (D₃.resolveLast false) b₀)
    (smoothedPerm_resolveLast3_lastSwap D₃ b₀ false)
    (smoothedPerm_resolveLast2_lastSwap (D₃.resolveLast true) b₀)
    (smoothedPerm_resolveLast3_lastSwap D₃ b₀ true)

private theorem diagramSuccConeIso_intertwines_resolveLast3_slice {n M : ℕ}
    (R : Type u) [CommRing R] (h t : R)
    (D₃ : CheckerboardLinkDiagram (n + 3) M) (b₁ : Bool) :
    ∀ k : ℕ,
      ((diagramSuccConeIso R h t ((D₃.resolveLast true).resolveLast b₁)).equiv k).toLinearMap.comp
        ((twoStateOuterCone_mapOfSquare
          (((D₃.resolveLast false).resolveLast b₁).lastCrossingChainMap R h t)
          (((D₃.resolveLast true).resolveLast b₁).lastCrossingChainMap R h t)
          (resolveLast3OuterMap R h t D₃ false b₁)
          (resolveLast3OuterMap R h t D₃ true b₁)
          (resolveLast3_faceAC_comm R h t D₃ b₁)).f k) =
      ((resolveLast2OuterMap R h t D₃ b₁).f k).comp
        ((diagramSuccConeIso R h t ((D₃.resolveLast false).resolveLast b₁)).equiv k).toLinearMap := by
  let gMap (v : CubeVertex (n + 1)) :=
    (permSwapValidSaddle
      (smoothedPerm ((D₃.resolveLast false).resolveLast b₁) v)
      (smoothedPerm ((D₃.resolveLast true).resolveLast b₁) v)
      (D₃.dartA (Fin.last (n + 2))) (D₃.dartB (Fin.last (n + 2)))
      (D₃.dart_ne (Fin.last (n + 2)))
      (smoothedPerm_resolveLast2_lastSwap D₃ b₁ v)).toPlanarSaddleEdge.eval h t
  intro k
  cases k with
  | zero =>
      refine LinearMap.ext (fun a => funext (fun w => ?_))
      let fa : DiagramDegObj R (((D₃.resolveLast true).resolveLast b₁).resolveLast false) 0 :=
        (resolveLast3OuterMap R h t D₃ false b₁).f 0 a
      let a' : DiagramDegObj R (((D₃.resolveLast false).resolveLast b₁).resolveLast false) 0 := a
      by_cases hw : w.1 (Fin.last n) = false
      · change diagramConeZeroToFun R ((D₃.resolveLast true).resolveLast b₁) fa w =
          gMap w.1 (diagramConeZeroToFun R ((D₃.resolveLast false).resolveLast b₁) a' w)
        rw [diagramConeZeroToFun_of_false _ _ _ _ hw,
            diagramConeZeroToFun_of_false _ _ _ _ hw]
        exact (castPermState_permSwapValidSaddle_vertex h t
          (((D₃.resolveLast false).resolveLast b₁).resolveLast false)
          (((D₃.resolveLast true).resolveLast b₁).resolveLast false)
          ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩
          ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩
          rfl (initVertex w.1)
          (smoothedPerm ((D₃.resolveLast false).resolveLast b₁) w.1)
          (smoothedPerm ((D₃.resolveLast true).resolveLast b₁) w.1)
          _ _
          (D₃.dartA (Fin.last (n + 2))) (D₃.dartB (Fin.last (n + 2)))
          (D₃.dart_ne (Fin.last (n + 2)))
          (smoothedPerm_resolveLast3_lastSwap D₃ false b₁ (initVertex w.1))
          (smoothedPerm_resolveLast2_lastSwap D₃ b₁ w.1) a').symm
      · have hwt : w.1 (Fin.last n) = true := Bool.eq_true_of_not_eq_false hw
        have hbad := (cubeWeight_initVertex_add_one_of_last_true w.1 hwt).trans w.2
        omega
  | succ m =>
      refine LinearMap.ext (fun p => funext (fun w => ?_))
      rcases p with ⟨a, b⟩
      let a' : DiagramDegObj R (((D₃.resolveLast false).resolveLast b₁).resolveLast false) (m + 1) := a
      let b' : DiagramDegObj R (((D₃.resolveLast false).resolveLast b₁).resolveLast true) m := b
      let fa : DiagramDegObj R (((D₃.resolveLast true).resolveLast b₁).resolveLast false) (m + 1) :=
        (resolveLast3OuterMap R h t D₃ false b₁).f (m + 1) a
      let fb : DiagramDegObj R (((D₃.resolveLast true).resolveLast b₁).resolveLast true) m :=
        (resolveLast3OuterMap R h t D₃ true b₁).f m b
      change diagramConeSuccToFun R ((D₃.resolveLast true).resolveLast b₁) m (fa, fb) w =
        gMap w.1 (diagramConeSuccToFun R ((D₃.resolveLast false).resolveLast b₁) m (a', b') w)
      by_cases hw : w.1 (Fin.last n) = false
      · rw [diagramConeSuccToFun_of_false _ _ _ _ _ hw,
            diagramConeSuccToFun_of_false _ _ _ _ _ hw]
        exact (castPermState_permSwapValidSaddle_vertex h t
          (((D₃.resolveLast false).resolveLast b₁).resolveLast false)
          (((D₃.resolveLast true).resolveLast b₁).resolveLast false)
          ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩
          ⟨initVertex w.1, (cubeWeight_initVertex_of_last_false w.1 hw).trans w.2⟩
          rfl (initVertex w.1)
          (smoothedPerm ((D₃.resolveLast false).resolveLast b₁) w.1)
          (smoothedPerm ((D₃.resolveLast true).resolveLast b₁) w.1)
          _ _
          (D₃.dartA (Fin.last (n + 2))) (D₃.dartB (Fin.last (n + 2)))
          (D₃.dart_ne (Fin.last (n + 2)))
          (smoothedPerm_resolveLast3_lastSwap D₃ false b₁ (initVertex w.1))
          (smoothedPerm_resolveLast2_lastSwap D₃ b₁ w.1) a').symm
      · have hwt : w.1 (Fin.last n) = true := Bool.eq_true_of_not_eq_false hw
        rw [diagramConeSuccToFun_of_true _ _ _ _ _ hwt,
            diagramConeSuccToFun_of_true _ _ _ _ _ hwt,
            map_smul]
        congr 1
        exact (castPermState_permSwapValidSaddle_vertex h t
          (((D₃.resolveLast false).resolveLast b₁).resolveLast true)
          (((D₃.resolveLast true).resolveLast b₁).resolveLast true)
          ⟨initVertex w.1,
            Nat.succ.inj ((cubeWeight_initVertex_add_one_of_last_true w.1 hwt).trans w.2)⟩
          ⟨initVertex w.1,
            Nat.succ.inj ((cubeWeight_initVertex_add_one_of_last_true w.1 hwt).trans w.2)⟩
          rfl (initVertex w.1)
          (smoothedPerm ((D₃.resolveLast false).resolveLast b₁) w.1)
          (smoothedPerm ((D₃.resolveLast true).resolveLast b₁) w.1)
          _ _
          (D₃.dartA (Fin.last (n + 2))) (D₃.dartB (Fin.last (n + 2)))
          (D₃.dart_ne (Fin.last (n + 2)))
          (smoothedPerm_resolveLast3_lastSwap D₃ true b₁ (initVertex w.1))
          (smoothedPerm_resolveLast2_lastSwap D₃ b₁ w.1) b').symm

/-- **Universal 3-Step Mapping-Cone Factorization (`diagramThreeStepConeIso`)**:
every `(n + 3)`-crossing link diagram `D₃ : CheckerboardLinkDiagram (n + 3) M` is strictly
isomorphic (`NatChainIso`) to the 3-fold `twoStateOuterCone` of its eight `n`-crossing resolutions. -/
def diagramThreeStepConeIso {n M : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D₃ : CheckerboardLinkDiagram (n + 3) M) :
    NatChainIso
      (twoStateOuterCone
        (twoStateOuterCone_mapOfSquare
          (twoStateOuterCone_mapOfSquare
            (((D₃.resolveLast false).resolveLast false).lastCrossingChainMap R h t)
            (((D₃.resolveLast false).resolveLast true).lastCrossingChainMap R h t)
            (resolveLast2OuterMap R h t (D₃.resolveLast false) false)
            (resolveLast2OuterMap R h t (D₃.resolveLast false) true)
            (resolveLast2_square_comm R h t (D₃.resolveLast false)))
          (twoStateOuterCone_mapOfSquare
            (((D₃.resolveLast true).resolveLast false).lastCrossingChainMap R h t)
            (((D₃.resolveLast true).resolveLast true).lastCrossingChainMap R h t)
            (resolveLast2OuterMap R h t (D₃.resolveLast true) false)
            (resolveLast2OuterMap R h t (D₃.resolveLast true) true)
            (resolveLast2_square_comm R h t (D₃.resolveLast true)))
          (twoStateOuterCone_mapOfSquare
            (((D₃.resolveLast false).resolveLast false).lastCrossingChainMap R h t)
            (((D₃.resolveLast true).resolveLast false).lastCrossingChainMap R h t)
            (resolveLast3OuterMap R h t D₃ false false)
            (resolveLast3OuterMap R h t D₃ true false)
            (resolveLast3_faceAC_comm R h t D₃ false))
          (twoStateOuterCone_mapOfSquare
            (((D₃.resolveLast false).resolveLast true).lastCrossingChainMap R h t)
            (((D₃.resolveLast true).resolveLast true).lastCrossingChainMap R h t)
            (resolveLast3OuterMap R h t D₃ false true)
            (resolveLast3OuterMap R h t D₃ true true)
            (resolveLast3_faceAC_comm R h t D₃ true))
          (cubeSquare_comm_of_faces _ _ _ _ _ _ _ _ _ _ _ _
            (resolveLast2_square_comm R h t (D₃.resolveLast false))
            (resolveLast2_square_comm R h t (D₃.resolveLast true))
            (resolveLast3_faceAC_comm R h t D₃ false)
            (resolveLast3_faceAC_comm R h t D₃ true)
            (resolveLast3_faceBC_comm R h t D₃ false)
            (resolveLast3_faceBC_comm R h t D₃ true))))
      (D₃.toNatCochainComplex R h t) := by
  let D_C0 := D₃.resolveLast false
  let D_C1 := D₃.resolveLast true
  let E_C0 := diagramTwoStepConeIso R h t D_C0
  let E_C1 := diagramTwoStepConeIso R h t D_C1
  let Φ_B0 := twoStateOuterCone_mapOfSquare
    ((D_C0.resolveLast false).lastCrossingChainMap R h t)
    ((D_C0.resolveLast true).lastCrossingChainMap R h t)
    (resolveLast2OuterMap R h t D_C0 false)
    (resolveLast2OuterMap R h t D_C0 true)
    (resolveLast2_square_comm R h t D_C0)
  let Φ_B1 := twoStateOuterCone_mapOfSquare
    ((D_C1.resolveLast false).lastCrossingChainMap R h t)
    ((D_C1.resolveLast true).lastCrossingChainMap R h t)
    (resolveLast2OuterMap R h t D_C1 false)
    (resolveLast2OuterMap R h t D_C1 true)
    (resolveLast2_square_comm R h t D_C1)
  let Φ_C0 := twoStateOuterCone_mapOfSquare
    ((D_C0.resolveLast false).lastCrossingChainMap R h t)
    ((D_C1.resolveLast false).lastCrossingChainMap R h t)
    (resolveLast3OuterMap R h t D₃ false false)
    (resolveLast3OuterMap R h t D₃ true false)
    (resolveLast3_faceAC_comm R h t D₃ false)
  let Φ_C1 := twoStateOuterCone_mapOfSquare
    ((D_C0.resolveLast true).lastCrossingChainMap R h t)
    ((D_C1.resolveLast true).lastCrossingChainMap R h t)
    (resolveLast3OuterMap R h t D₃ false true)
    (resolveLast3OuterMap R h t D₃ true true)
    (resolveLast3_faceAC_comm R h t D₃ true)
  let Φ_cube := twoStateOuterCone_mapOfSquare Φ_B0 Φ_B1 Φ_C0 Φ_C1
    (cubeSquare_comm_of_faces _ _ _ _ _ _ _ _ _ _ _ _
      (resolveLast2_square_comm R h t D_C0)
      (resolveLast2_square_comm R h t D_C1)
      (resolveLast3_faceAC_comm R h t D₃ false)
      (resolveLast3_faceAC_comm R h t D₃ true)
      (resolveLast3_faceBC_comm R h t D₃ false)
      (resolveLast3_faceBC_comm R h t D₃ true))
  have hcomm : ∀ k : ℕ,
      (E_C1.equiv k).toLinearMap.comp (Φ_cube.f k) =
        ((D₃.lastCrossingChainMap R h t).f k).comp (E_C0.equiv k).toLinearMap := by
    intro k
    let Φ_mid := twoStateOuterCone_mapOfSquare
      (D_C0.lastCrossingChainMap R h t)
      (D_C1.lastCrossingChainMap R h t)
      (resolveLast2OuterMap R h t D₃ false)
      (resolveLast2OuterMap R h t D₃ true)
      (resolveLast2_square_comm R h t D₃)
    have hstep2 := diagramSuccConeIso_intertwines_resolveLast2 R h t D₃ k
    have hstep1_0 := diagramSuccConeIso_intertwines_resolveLast3_slice R h t D₃ false
    have hstep1_1 := diagramSuccConeIso_intertwines_resolveLast3_slice R h t D₃ true
    let E_mid0 := twoStateOuterCone_natChainIso
      (diagramSuccConeIso R h t (D_C0.resolveLast false))
      (diagramSuccConeIso R h t (D_C0.resolveLast true))
      Φ_B0 (D_C0.lastCrossingChainMap R h t)
      (diagramSuccConeIso_intertwines_resolveLast2 R h t D_C0)
    let E_mid1 := twoStateOuterCone_natChainIso
      (diagramSuccConeIso R h t (D_C1.resolveLast false))
      (diagramSuccConeIso R h t (D_C1.resolveLast true))
      Φ_B1 (D_C1.lastCrossingChainMap R h t)
      (diagramSuccConeIso_intertwines_resolveLast2 R h t D_C1)
    have hmid : (E_mid1.equiv k).toLinearMap.comp (Φ_cube.f k) =
        (Φ_mid.f k).comp (E_mid0.equiv k).toLinearMap := by
      cases k with
      | zero => exact hstep1_0 0
      | succ m =>
          apply LinearMap.ext; intro ⟨p₀, p₁⟩
          apply Prod.ext
          · exact LinearMap.congr_fun (hstep1_0 (m + 1)) p₀
          · exact LinearMap.congr_fun (hstep1_1 m) p₁
    apply LinearMap.ext; intro x
    have hm := LinearMap.congr_fun hmid x
    have hs := LinearMap.congr_fun hstep2 (E_mid0.equiv k x)
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm hs ⊢
    change (diagramSuccConeIso R h t D_C1).equiv k (E_mid1.equiv k (Φ_cube.f k x)) =
      (D₃.lastCrossingChainMap R h t).f k
        ((diagramSuccConeIso R h t D_C0).equiv k (E_mid0.equiv k x))
    rw [hm, hs]
  exact (twoStateOuterCone_natChainIso E_C0 E_C1 Φ_cube (D₃.lastCrossingChainMap R h t) hcomm).trans
    (diagramSuccConeIso R h t D₃)

/-- Transport a commuting 3D cube of `NatChainMap`s along eight vertex `NatChainIso`s. -/
def threeStepCone_transportIso {R : Type u} [CommRing R]
    {M₀₀₀ M₁₀₀ M₀₁₀ M₁₁₀ M₀₀₁ M₁₀₁ M₀₁₁ M₁₁₁
     C₀₀₀ C₁₀₀ C₀₁₀ C₁₁₀ C₀₀₁ C₁₀₁ C₀₁₁ C₁₁₁ : NatCochainComplex.{u, v} R}
    (E₀₀₀ : NatChainIso M₀₀₀ C₀₀₀) (E₁₀₀ : NatChainIso M₁₀₀ C₁₀₀)
    (E₀₁₀ : NatChainIso M₀₁₀ C₀₁₀) (E₁₁₀ : NatChainIso M₁₁₀ C₁₁₀)
    (E₀₀₁ : NatChainIso M₀₀₁ C₀₀₁) (E₁₀₁ : NatChainIso M₁₀₁ C₁₀₁)
    (E₀₁₁ : NatChainIso M₀₁₁ C₀₁₁) (E₁₁₁ : NatChainIso M₁₁₁ C₁₁₁)
    (eA_00 : NatChainMap C₀₀₀ C₁₀₀) (eA_10 : NatChainMap C₀₁₀ C₁₁₀)
    (eA_01 : NatChainMap C₀₀₁ C₁₀₁) (eA_11 : NatChainMap C₀₁₁ C₁₁₁)
    (eB_00 : NatChainMap C₀₀₀ C₀₁₀) (eB_10 : NatChainMap C₁₀₀ C₁₁₀)
    (eB_01 : NatChainMap C₀₀₁ C₀₁₁) (eB_11 : NatChainMap C₁₀₁ C₁₁₁)
    (eC_00 : NatChainMap C₀₀₀ C₀₀₁) (eC_10 : NatChainMap C₁₀₀ C₁₀₁)
    (eC_01 : NatChainMap C₀₁₀ C₀₁₁) (eC_11 : NatChainMap C₁₁₀ C₁₁₁)
    (hAB_0 : ∀ k, (eA_10.f k).comp (eB_00.f k) = (eB_10.f k).comp (eA_00.f k))
    (hAB_1 : ∀ k, (eA_11.f k).comp (eB_01.f k) = (eB_11.f k).comp (eA_01.f k))
    (hAC_0 : ∀ k, (eA_01.f k).comp (eC_00.f k) = (eC_10.f k).comp (eA_00.f k))
    (hAC_1 : ∀ k, (eA_11.f k).comp (eC_01.f k) = (eC_11.f k).comp (eA_10.f k))
    (hBC_0 : ∀ k, (eB_01.f k).comp (eC_00.f k) = (eC_01.f k).comp (eB_00.f k))
    (hBC_1 : ∀ k, (eB_11.f k).comp (eC_10.f k) = (eC_11.f k).comp (eB_10.f k))
    (mA_00 : NatChainMap M₀₀₀ M₁₀₀) (mA_10 : NatChainMap M₀₁₀ M₁₁₀)
    (mA_01 : NatChainMap M₀₀₁ M₁₀₁) (mA_11 : NatChainMap M₀₁₁ M₁₁₁)
    (mB_00 : NatChainMap M₀₀₀ M₀₁₀) (mB_10 : NatChainMap M₁₀₀ M₁₁₀)
    (mB_01 : NatChainMap M₀₀₁ M₀₁₁) (mB_11 : NatChainMap M₁₀₁ M₁₁₁)
    (mC_00 : NatChainMap M₀₀₀ M₀₀₁) (mC_10 : NatChainMap M₁₀₀ M₁₀₁)
    (mC_01 : NatChainMap M₀₁₀ M₀₁₁) (mC_11 : NatChainMap M₁₁₀ M₁₁₁)
    (iA_00 : ∀ k, (E₁₀₀.equiv k).toLinearMap.comp (mA_00.f k) = (eA_00.f k).comp (E₀₀₀.equiv k).toLinearMap)
    (iA_10 : ∀ k, (E₁₁₀.equiv k).toLinearMap.comp (mA_10.f k) = (eA_10.f k).comp (E₀₁₀.equiv k).toLinearMap)
    (iA_01 : ∀ k, (E₁₀₁.equiv k).toLinearMap.comp (mA_01.f k) = (eA_01.f k).comp (E₀₀₁.equiv k).toLinearMap)
    (iA_11 : ∀ k, (E₁₁₁.equiv k).toLinearMap.comp (mA_11.f k) = (eA_11.f k).comp (E₀₁₁.equiv k).toLinearMap)
    (iB_00 : ∀ k, (E₀₁₀.equiv k).toLinearMap.comp (mB_00.f k) = (eB_00.f k).comp (E₀₀₀.equiv k).toLinearMap)
    (iB_10 : ∀ k, (E₁₁₀.equiv k).toLinearMap.comp (mB_10.f k) = (eB_10.f k).comp (E₁₀₀.equiv k).toLinearMap)
    (iB_01 : ∀ k, (E₀₁₁.equiv k).toLinearMap.comp (mB_01.f k) = (eB_01.f k).comp (E₀₀₁.equiv k).toLinearMap)
    (iB_11 : ∀ k, (E₁₁₁.equiv k).toLinearMap.comp (mB_11.f k) = (eB_11.f k).comp (E₁₀₁.equiv k).toLinearMap)
    (iC_00 : ∀ k, (E₀₀₁.equiv k).toLinearMap.comp (mC_00.f k) = (eC_00.f k).comp (E₀₀₀.equiv k).toLinearMap)
    (iC_10 : ∀ k, (E₁₀₁.equiv k).toLinearMap.comp (mC_10.f k) = (eC_10.f k).comp (E₁₀₀.equiv k).toLinearMap)
    (iC_01 : ∀ k, (E₀₁₁.equiv k).toLinearMap.comp (mC_01.f k) = (eC_01.f k).comp (E₀₁₀.equiv k).toLinearMap)
    (iC_11 : ∀ k, (E₁₁₁.equiv k).toLinearMap.comp (mC_11.f k) = (eC_11.f k).comp (E₁₁₀.equiv k).toLinearMap) :
    NatChainIso
      (twoStateOuterCone
        (twoStateOuterCone_mapOfSquare
          (twoStateOuterCone_mapOfSquare mA_00 mA_10 mB_00 mB_10
            (transportSquare_comm E₀₀₀ E₁₀₀ E₀₁₀ E₁₁₀ hAB_0 iA_00 iA_10 iB_00 iB_10))
          (twoStateOuterCone_mapOfSquare mA_01 mA_11 mB_01 mB_11
            (transportSquare_comm E₀₀₁ E₁₀₁ E₀₁₁ E₁₁₁ hAB_1 iA_01 iA_11 iB_01 iB_11))
          (twoStateOuterCone_mapOfSquare mA_00 mA_01 mC_00 mC_10
            (transportSquare_comm E₀₀₀ E₁₀₀ E₀₀₁ E₁₀₁ hAC_0 iA_00 iA_01 iC_00 iC_10))
          (twoStateOuterCone_mapOfSquare mA_10 mA_11 mC_01 mC_11
            (transportSquare_comm E₀₁₀ E₁₁₀ E₀₁₁ E₁₁₁ hAC_1 iA_10 iA_11 iC_01 iC_11))
          (cubeSquare_comm_of_faces _ _ _ _ _ _ _ _ _ _ _ _
            (transportSquare_comm E₀₀₀ E₁₀₀ E₀₁₀ E₁₁₀ hAB_0 iA_00 iA_10 iB_00 iB_10)
            (transportSquare_comm E₀₀₁ E₁₀₁ E₀₁₁ E₁₁₁ hAB_1 iA_01 iA_11 iB_01 iB_11)
            (transportSquare_comm E₀₀₀ E₁₀₀ E₀₀₁ E₁₀₁ hAC_0 iA_00 iA_01 iC_00 iC_10)
            (transportSquare_comm E₀₁₀ E₁₁₀ E₀₁₁ E₁₁₁ hAC_1 iA_10 iA_11 iC_01 iC_11)
            (transportSquare_comm E₀₀₀ E₀₁₀ E₀₀₁ E₀₁₁ hBC_0 iB_00 iB_01 iC_00 iC_01)
            (transportSquare_comm E₁₀₀ E₁₁₀ E₁₀₁ E₁₁₁ hBC_1 iB_10 iB_11 iC_10 iC_11))))
      (twoStateOuterCone
        (twoStateOuterCone_mapOfSquare
          (twoStateOuterCone_mapOfSquare eA_00 eA_10 eB_00 eB_10 hAB_0)
          (twoStateOuterCone_mapOfSquare eA_01 eA_11 eB_01 eB_11 hAB_1)
          (twoStateOuterCone_mapOfSquare eA_00 eA_01 eC_00 eC_10 hAC_0)
          (twoStateOuterCone_mapOfSquare eA_10 eA_11 eC_01 eC_11 hAC_1)
          (cubeSquare_comm_of_faces _ _ _ _ _ _ _ _ _ _ _ _
            hAB_0 hAB_1 hAC_0 hAC_1 hBC_0 hBC_1))) := by
  let E_A00 := twoStateOuterCone_natChainIso E₀₀₀ E₁₀₀ mA_00 eA_00 iA_00
  let E_A10 := twoStateOuterCone_natChainIso E₀₁₀ E₁₁₀ mA_10 eA_10 iA_10
  let E_A01 := twoStateOuterCone_natChainIso E₀₀₁ E₁₀₁ mA_01 eA_01 iA_01
  let E_A11 := twoStateOuterCone_natChainIso E₀₁₁ E₁₁₁ mA_11 eA_11 iA_11
  have iB0 : ∀ k, (E_A10.equiv k).toLinearMap.comp
      ((twoStateOuterCone_mapOfSquare mA_00 mA_10 mB_00 mB_10
        (transportSquare_comm E₀₀₀ E₁₀₀ E₀₁₀ E₁₁₀ hAB_0 iA_00 iA_10 iB_00 iB_10)).f k) =
      ((twoStateOuterCone_mapOfSquare eA_00 eA_10 eB_00 eB_10 hAB_0).f k).comp
        (E_A00.equiv k).toLinearMap := by
    intro k; cases k with
    | zero => exact iB_00 0
    | succ m =>
        apply LinearMap.ext; intro ⟨a, b⟩
        exact Prod.ext (LinearMap.congr_fun (iB_00 (m + 1)) a) (LinearMap.congr_fun (iB_10 m) b)
  have iB1 : ∀ k, (E_A11.equiv k).toLinearMap.comp
      ((twoStateOuterCone_mapOfSquare mA_01 mA_11 mB_01 mB_11
        (transportSquare_comm E₀₀₁ E₁₀₁ E₀₁₁ E₁₁₁ hAB_1 iA_01 iA_11 iB_01 iB_11)).f k) =
      ((twoStateOuterCone_mapOfSquare eA_01 eA_11 eB_01 eB_11 hAB_1).f k).comp
        (E_A01.equiv k).toLinearMap := by
    intro k; cases k with
    | zero => exact iB_01 0
    | succ m =>
        apply LinearMap.ext; intro ⟨a, b⟩
        exact Prod.ext (LinearMap.congr_fun (iB_01 (m + 1)) a) (LinearMap.congr_fun (iB_11 m) b)
  have iC0 : ∀ k, (E_A01.equiv k).toLinearMap.comp
      ((twoStateOuterCone_mapOfSquare mA_00 mA_01 mC_00 mC_10
        (transportSquare_comm E₀₀₀ E₁₀₀ E₀₀₁ E₁₀₁ hAC_0 iA_00 iA_01 iC_00 iC_10)).f k) =
      ((twoStateOuterCone_mapOfSquare eA_00 eA_01 eC_00 eC_10 hAC_0).f k).comp
        (E_A00.equiv k).toLinearMap := by
    intro k; cases k with
    | zero => exact iC_00 0
    | succ m =>
        apply LinearMap.ext; intro ⟨a, b⟩
        exact Prod.ext (LinearMap.congr_fun (iC_00 (m + 1)) a) (LinearMap.congr_fun (iC_10 m) b)
  have iC1 : ∀ k, (E_A11.equiv k).toLinearMap.comp
      ((twoStateOuterCone_mapOfSquare mA_10 mA_11 mC_01 mC_11
        (transportSquare_comm E₀₁₀ E₁₁₀ E₀₁₁ E₁₁₁ hAC_1 iA_10 iA_11 iC_01 iC_11)).f k) =
      ((twoStateOuterCone_mapOfSquare eA_10 eA_11 eC_01 eC_11 hAC_1).f k).comp
        (E_A10.equiv k).toLinearMap := by
    intro k; cases k with
    | zero => exact iC_01 0
    | succ m =>
        apply LinearMap.ext; intro ⟨a, b⟩
        exact Prod.ext (LinearMap.congr_fun (iC_01 (m + 1)) a) (LinearMap.congr_fun (iC_11 m) b)
  exact twoStepCone_transportIso E_A00 E_A10 E_A01 E_A11
    _ _ _ _
    (cubeSquare_comm_of_faces _ _ _ _ _ _ _ _ _ _ _ _ hAB_0 hAB_1 hAC_0 hAC_1 hBC_0 hBC_1)
    _ _ _ _ iB0 iB1 iC0 iC1

end ThreeStepConeAndTransport

/-! ## Section 2: General `(n + 3)`-Crossing Reidemeister Move III (`r3BraidLeft` vs `r3BraidRight`) -/

section ReidemeisterMoveThree

private abbrev emb3 {m : ℕ} (x : Fin m) : Fin (m + 3) :=
  x.castSucc.castSucc.castSucc

private def r3Support6 {m : ℕ} (a b c : Fin m) : Fin 6 → Fin (m + 3)
  | 0 => emb3 a
  | 1 => emb3 b
  | 2 => emb3 c
  | 3 => (Fin.last m).castSucc.castSucc
  | 4 => (Fin.last (m + 1)).castSucc
  | 5 => Fin.last (m + 2)

private theorem emb3_inj {m : ℕ} : Function.Injective (emb3 (m := m)) :=
  fun _ _ h => Fin.castSucc_inj.mp (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))

private theorem r3Support6_injective {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (r3Support6 a b c) := by
  intro i j hij
  by_cases h : i = j
  · exact h
  · exfalso
    have h01 : emb3 a ≠ emb3 b := fun e => hab (emb3_inj e)
    have h02 : emb3 a ≠ emb3 c := fun e => hac (emb3_inj e)
    have h12 : emb3 b ≠ emb3 c := fun e => hbc (emb3_inj e)
    have h03 : emb3 a ≠ (Fin.last m).castSucc.castSucc :=
      fun e => Fin.castSucc_ne_last a (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp e))
    have h13 : emb3 b ≠ (Fin.last m).castSucc.castSucc :=
      fun e => Fin.castSucc_ne_last b (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp e))
    have h23 : emb3 c ≠ (Fin.last m).castSucc.castSucc :=
      fun e => Fin.castSucc_ne_last c (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp e))
    have h04 : emb3 a ≠ (Fin.last (m + 1)).castSucc :=
      fun e => Fin.castSucc_ne_last a.castSucc (Fin.castSucc_inj.mp e)
    have h14 : emb3 b ≠ (Fin.last (m + 1)).castSucc :=
      fun e => Fin.castSucc_ne_last b.castSucc (Fin.castSucc_inj.mp e)
    have h24 : emb3 c ≠ (Fin.last (m + 1)).castSucc :=
      fun e => Fin.castSucc_ne_last c.castSucc (Fin.castSucc_inj.mp e)
    have h34 : (Fin.last m).castSucc.castSucc ≠ (Fin.last (m + 1)).castSucc :=
      fun e => Fin.castSucc_ne_last (Fin.last m) (Fin.castSucc_inj.mp e)
    have h05 : emb3 a ≠ Fin.last (m + 2) := Fin.castSucc_ne_last _
    have h15 : emb3 b ≠ Fin.last (m + 2) := Fin.castSucc_ne_last _
    have h25 : emb3 c ≠ Fin.last (m + 2) := Fin.castSucc_ne_last _
    have h35 : (Fin.last m).castSucc.castSucc ≠ Fin.last (m + 2) := Fin.castSucc_ne_last _
    have h45 : (Fin.last (m + 1)).castSucc ≠ Fin.last (m + 2) := Fin.castSucc_ne_last _
    fin_cases i <;> fin_cases j <;>
      (try exact h rfl) <;>
      (dsimp [r3Support6] at hij) <;>
      first
      | exact h01 hij | exact h01 hij.symm
      | exact h02 hij | exact h02 hij.symm
      | exact h12 hij | exact h12 hij.symm
      | exact h03 hij | exact h03 hij.symm
      | exact h13 hij | exact h13 hij.symm
      | exact h23 hij | exact h23 hij.symm
      | exact h04 hij | exact h04 hij.symm
      | exact h14 hij | exact h14 hij.symm
      | exact h24 hij | exact h24 hij.symm
      | exact h34 hij | exact h34 hij.symm
      | exact h05 hij | exact h05 hij.symm
      | exact h15 hij | exact h15 hij.symm
      | exact h25 hij | exact h25 hij.symm
      | exact h35 hij | exact h35 hij.symm
      | exact h45 hij | exact h45 hij.symm

private theorem r3Support3_injective {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → Fin m) := by
  intro i j hij
  by_cases h : i = j
  · exact h
  · exfalso
    fin_cases i <;> fin_cases j <;>
      (try exact h rfl) <;>
      (dsimp at hij) <;>
      first
      | exact hab hij | exact hab hij.symm
      | exact hac hij | exact hac hij.symm
      | exact hbc hij | exact hbc hij.symm

/-- General `(n + 3)`-crossing **Reidemeister-III left 3-strand braid** (`σ₁ σ₂ σ₁`) across three
pairwise distinct crossing-free darts `a, b, c : Fin m` (introducing three local darts
`u = m, v = m + 1, w = m + 2` and three local crossings `e_A = (v, c)`, `e_B = (a, w)`, `e_C = (b, u)`). -/
def CheckerboardLinkDiagram.r3BraidLeft {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    CheckerboardLinkDiagram (n + 3) (m + 3) where
  basePerm :=
    subdividePerm
      (subdividePerm (liftFinPerm (D.basePerm * Equiv.swap a b)) (Fin.last m))
      (Fin.last (m + 1)) *
      Equiv.swap (emb3 b) ((Fin.last m).castSucc.castSucc) *
      Equiv.swap (emb3 a) (Fin.last (m + 2))
  dartA :=
    Fin.lastCases (emb3 b)
      (Fin.lastCases (emb3 a)
        (Fin.lastCases ((Fin.last (m + 1)).castSucc)
          (fun i => emb3 (D.dartA i))))
  dartB :=
    Fin.lastCases ((Fin.last m).castSucc.castSucc)
      (Fin.lastCases (Fin.last (m + 2))
        (Fin.lastCases (emb3 c)
          (fun i => emb3 (D.dartB i))))
  dart_ne i := by
    have hS := r3Support6_injective hab hac hbc
    have hne : ∀ (p q : Fin 6), p ≠ q → r3Support6 a b c p ≠ r3Support6 a b c q :=
      fun p q hpq e => hpq (hS e)
    refine Fin.lastCases ?_ (fun i₂ => Fin.lastCases ?_ (fun i₁ => Fin.lastCases ?_ (fun i₀ => ?_) i₁) i₂) i
    · simp only [Fin.lastCases_last]
      exact hne 1 3 (by decide)
    · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      exact hne 0 5 (by decide)
    · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      exact hne 4 2 (by decide)
    · simp only [Fin.lastCases_castSucc]
      exact fun e => D.dart_ne i₀ (emb3_inj e)
  disjoint_crossings {i j} hij := by
    have hS := r3Support6_injective hab hac hbc
    have hne : ∀ (p q : Fin 6), p ≠ q → r3Support6 a b c p ≠ r3Support6 a b c q :=
      fun p q hpq e => hpq (hS e)
    have hbgA : ∀ (k : Fin n) (p : Fin 6),
        p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 →
        emb3 (D.dartA k) ≠ r3Support6 a b c p := by
      intro k p _
      fin_cases p <;> dsimp [r3Support6]
      · exact fun e => (ha k).1 (emb3_inj e)
      · exact fun e => (hb k).1 (emb3_inj e)
      · exact fun e => (hc k).1 (emb3_inj e)
      · exact fun e => Fin.castSucc_ne_last (D.dartA k) (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp e))
      · exact fun e => Fin.castSucc_ne_last (D.dartA k).castSucc (Fin.castSucc_inj.mp e)
      · exact Fin.castSucc_ne_last _
    have hbgB : ∀ (k : Fin n) (p : Fin 6),
        emb3 (D.dartB k) ≠ r3Support6 a b c p := by
      intro k p
      fin_cases p <;> dsimp [r3Support6]
      · exact fun e => (ha k).2 (emb3_inj e)
      · exact fun e => (hb k).2 (emb3_inj e)
      · exact fun e => (hc k).2 (emb3_inj e)
      · exact fun e => Fin.castSucc_ne_last (D.dartB k) (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp e))
      · exact fun e => Fin.castSucc_ne_last (D.dartB k).castSucc (Fin.castSucc_inj.mp e)
      · exact Fin.castSucc_ne_last _
    revert hij
    refine Fin.lastCases ?_ (fun i₂ => Fin.lastCases ?_ (fun i₁ => Fin.lastCases ?_ (fun i₀ => ?_) i₁) i₂) i <;>
      refine Fin.lastCases ?_ (fun j₂ => Fin.lastCases ?_ (fun j₁ => Fin.lastCases ?_ (fun j₀ => ?_) j₁) j₂) j <;>
      intro hij
    · exact absurd rfl hij
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨hne 1 0 (by decide), hne 1 5 (by decide), hne 3 0 (by decide), hne 3 5 (by decide)⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨hne 1 4 (by decide), hne 1 2 (by decide), hne 3 4 (by decide), hne 3 2 (by decide)⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨(hbgA j₀ 1 (by decide)).symm, (hbgB j₀ 1).symm,
             (hbgA j₀ 3 (by decide)).symm, (hbgB j₀ 3).symm⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨hne 0 1 (by decide), hne 0 3 (by decide), hne 5 1 (by decide), hne 5 3 (by decide)⟩
    · exact absurd rfl hij
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨hne 0 4 (by decide), hne 0 2 (by decide), hne 5 4 (by decide), hne 5 2 (by decide)⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨(hbgA j₀ 0 (by decide)).symm, (hbgB j₀ 0).symm,
             (hbgA j₀ 5 (by decide)).symm, (hbgB j₀ 5).symm⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨hne 4 1 (by decide), hne 4 3 (by decide), hne 2 1 (by decide), hne 2 3 (by decide)⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨hne 4 0 (by decide), hne 4 5 (by decide), hne 2 0 (by decide), hne 2 5 (by decide)⟩
    · exact absurd rfl hij
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨(hbgA j₀ 4 (by decide)).symm, (hbgB j₀ 4).symm,
             (hbgA j₀ 2 (by decide)).symm, (hbgB j₀ 2).symm⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨hbgA i₀ 1 (by decide), hbgA i₀ 3 (by decide), hbgB i₀ 1, hbgB i₀ 3⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨hbgA i₀ 0 (by decide), hbgA i₀ 5 (by decide), hbgB i₀ 0, hbgB i₀ 5⟩
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact ⟨hbgA i₀ 4 (by decide), hbgA i₀ 2 (by decide), hbgB i₀ 4, hbgB i₀ 2⟩
    · simp only [Fin.lastCases_castSucc]
      obtain ⟨h1, h2, h3, h4⟩ := D.disjoint_crossings
        (fun h => hij (congrArg emb3 h))
      exact ⟨fun e => h1 (emb3_inj e), fun e => h2 (emb3_inj e),
             fun e => h3 (emb3_inj e), fun e => h4 (emb3_inj e)⟩

/-- General `(n + 3)`-crossing **Reidemeister-III right 3-strand braid** (`σ₂ σ₁ σ₂`), obtained
by exchanging the outer braid strands `a` and `c` around the central strand `b`. -/
def CheckerboardLinkDiagram.r3BraidRight {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    CheckerboardLinkDiagram (n + 3) (m + 3) :=
  D.r3BraidLeft c b a hbc.symm hac.symm hab.symm hc hb ha

private def subdivide3 {n m : ℕ} (E : CheckerboardLinkDiagram n m)
    (d₁ : Fin m) (d₂ : Fin (m + 1)) (d₃ : Fin (m + 2)) :
    CheckerboardLinkDiagram n (m + 3) :=
  ((E.subdivideDart d₁).subdivideDart d₂).subdivideDart d₃

private def subdivide3IsoInv {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (E : CheckerboardLinkDiagram n m)
    (d₁ : Fin m) (d₂ : Fin (m + 1)) (d₃ : Fin (m + 2))
    (hd₁ : IsCrossingFreeDart E d₁)
    (hd₂ : IsCrossingFreeDart (E.subdivideDart d₁) d₂)
    (hd₃ : IsCrossingFreeDart ((E.subdivideDart d₁).subdivideDart d₂) d₃) :
    NatChainIso (E.toNatCochainComplex R h t)
                ((subdivide3 E d₁ d₂ d₃).toNatCochainComplex R h t) :=
  ((subdivideDart_natChainIso_inv R h t E d₁ hd₁).trans
    (subdivideDart_natChainIso_inv R h t (E.subdivideDart d₁) d₂ hd₂)).trans
    (subdivideDart_natChainIso_inv R h t ((E.subdivideDart d₁).subdivideDart d₂) d₃ hd₃)

private theorem smoothedPerm_subdivide3 {n m : ℕ}
    (E : CheckerboardLinkDiagram n m)
    (d₁ : Fin m) (d₂ : Fin (m + 1)) (d₃ : Fin (m + 2))
    (hd₁ : IsCrossingFreeDart E d₁)
    (hd₂ : IsCrossingFreeDart (E.subdivideDart d₁) d₂)
    (hd₃ : IsCrossingFreeDart ((E.subdivideDart d₁).subdivideDart d₂) d₃)
    (v : CubeVertex n) :
    smoothedPerm (subdivide3 E d₁ d₂ d₃) v =
      subdividePerm (subdividePerm (subdividePerm (smoothedPerm E v) d₁) d₂) d₃ := by
  unfold subdivide3
  rw [smoothedPerm_subdivideDart _ _ hd₃,
      smoothedPerm_subdivideDart _ _ hd₂,
      smoothedPerm_subdivideDart _ _ hd₁]

private theorem r3BraidLeft_slice_dartA {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c)
    (bC bB bA : Bool) :
    ((((D.r3BraidLeft a b c hab hac hbc ha hb hc).resolveLast bC).resolveLast bB).resolveLast bA).dartA =
      fun i => emb3 (D.dartA i) := by
  funext i; simp [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r3BraidLeft]

private theorem r3BraidLeft_slice_dartB {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c)
    (bC bB bA : Bool) :
    ((((D.r3BraidLeft a b c hab hac hbc ha hb hc).resolveLast bC).resolveLast bB).resolveLast bA).dartB =
      fun i => emb3 (D.dartB i) := by
  funext i; simp [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r3BraidLeft]

private theorem r3Slice_word_eq {m : ℕ} (base : Equiv.Perm (Fin m))
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (l₁ l₂ : List (Fin 6 × Fin 6))
    (hdec : ∀ i : Fin 6, evalSwapWord l₁ i = evalSwapWord l₂ i) :
    liftFinPerm (liftFinPerm (liftFinPerm base)) * evalSwapWordIn (r3Support6 a b c) l₁ =
      liftFinPerm (liftFinPerm (liftFinPerm base)) * evalSwapWordIn (r3Support6 a b c) l₂ :=
  congrArg (liftFinPerm (liftFinPerm (liftFinPerm base)) * ·)
    (evalSwapWordIn_eq_of_evalSwapWord_eq (r3Support6 a b c)
      (r3Support6_injective hab hac hbc) l₁ l₂ hdec)

theorem r3BraidLeft_slice_000 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    (((D.r3BraidLeft a b c hab hac hbc ha hb hc).resolveLast false).resolveLast false).resolveLast false =
      subdivide3 D a b.castSucc (Fin.last (m + 1)) := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r3BraidLeft_slice_dartA D a b c hab hac hbc ha hb hc false false false)
    (r3BraidLeft_slice_dartB D a b c hab hac hbc ha hb hc false false false)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r3BraidLeft,
    subdivide3, CheckerboardLinkDiagram.subdivideDart, subdividePerm]
  simp only [Bool.false_eq_true, ↓reduceIte, liftFinPerm_mul, liftFinPerm_swap, mul_assoc]
  have hw := r3Slice_word_eq D.basePerm hab hac hbc
    [(0, 1), (3, 4), (4, 5), (1, 3), (0, 5)] [(0, 3), (1, 4), (4, 5)] (by decide)
  dsimp only [evalSwapWordIn, r3Support6, emb3, List.map, List.prod_cons, List.prod_nil] at hw
  simp only [mul_one] at hw; exact hw

theorem r3BraidLeft_slice_100 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    (((D.r3BraidLeft a b c hab hac hbc ha hb hc).resolveLast false).resolveLast false).resolveLast true =
      subdivide3 (D.saddleSwap b c) a b.castSucc c.castSucc.castSucc := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r3BraidLeft_slice_dartA D a b c hab hac hbc ha hb hc false false true)
    (r3BraidLeft_slice_dartB D a b c hab hac hbc ha hb hc false false true)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r3BraidLeft,
    subdivide3, CheckerboardLinkDiagram.subdivideDart, CheckerboardLinkDiagram.saddleSwap, subdividePerm]
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc,
    liftFinPerm_mul, liftFinPerm_swap, mul_assoc]
  have hw := r3Slice_word_eq D.basePerm hab hac hbc
    [(0, 1), (3, 4), (4, 5), (1, 3), (0, 5), (4, 2)] [(1, 2), (0, 3), (1, 4), (2, 5)] (by decide)
  dsimp only [evalSwapWordIn, r3Support6, emb3, List.map, List.prod_cons, List.prod_nil] at hw
  simp only [mul_one] at hw; exact hw

theorem r3BraidLeft_slice_010 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    (((D.r3BraidLeft a b c hab hac hbc ha hb hc).resolveLast false).resolveLast true).resolveLast false =
      subdivide3 (D.saddleSwap a b) b b.castSucc (Fin.last (m + 1)) := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r3BraidLeft_slice_dartA D a b c hab hac hbc ha hb hc false true false)
    (r3BraidLeft_slice_dartB D a b c hab hac hbc ha hb hc false true false)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r3BraidLeft,
    subdivide3, CheckerboardLinkDiagram.subdivideDart, CheckerboardLinkDiagram.saddleSwap, subdividePerm]
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc,
    liftFinPerm_mul, liftFinPerm_swap, mul_assoc]
  have hw := r3Slice_word_eq D.basePerm hab hac hbc
    [(0, 1), (3, 4), (4, 5), (1, 3), (0, 5), (0, 5)] [(0, 1), (1, 3), (1, 4), (4, 5)] (by decide)
  dsimp only [evalSwapWordIn, r3Support6, emb3, List.map, List.prod_cons, List.prod_nil] at hw
  simp only [mul_one] at hw; exact hw

theorem r3BraidLeft_slice_110 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    (((D.r3BraidLeft a b c hab hac hbc ha hb hc).resolveLast false).resolveLast true).resolveLast true =
      subdivide3 ((D.saddleSwap a b).saddleSwap b c) c b.castSucc c.castSucc.castSucc := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r3BraidLeft_slice_dartA D a b c hab hac hbc ha hb hc false true true)
    (r3BraidLeft_slice_dartB D a b c hab hac hbc ha hb hc false true true)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r3BraidLeft,
    subdivide3, CheckerboardLinkDiagram.subdivideDart, CheckerboardLinkDiagram.saddleSwap, subdividePerm]
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc,
    liftFinPerm_mul, liftFinPerm_swap, mul_assoc]
  have hw := r3Slice_word_eq D.basePerm hab hac hbc
    [(0, 1), (3, 4), (4, 5), (1, 3), (0, 5), (0, 5), (4, 2)]
    [(0, 1), (1, 2), (2, 3), (1, 4), (2, 5)] (by decide)
  dsimp only [evalSwapWordIn, r3Support6, emb3, List.map, List.prod_cons, List.prod_nil] at hw
  simp only [mul_one] at hw; exact hw

theorem r3BraidLeft_slice_001 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    (((D.r3BraidLeft a b c hab hac hbc ha hb hc).resolveLast true).resolveLast false).resolveLast false =
      subdivide3 (D.saddleSwap a b) a (Fin.last m) (Fin.last (m + 1)) := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r3BraidLeft_slice_dartA D a b c hab hac hbc ha hb hc true false false)
    (r3BraidLeft_slice_dartB D a b c hab hac hbc ha hb hc true false false)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r3BraidLeft,
    subdivide3, CheckerboardLinkDiagram.subdivideDart, CheckerboardLinkDiagram.saddleSwap, subdividePerm]
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.lastCases_last,
    liftFinPerm_mul, liftFinPerm_swap, mul_assoc]
  have hw := r3Slice_word_eq D.basePerm hab hac hbc
    [(0, 1), (3, 4), (4, 5), (1, 3), (0, 5), (1, 3)] [(0, 1), (0, 3), (3, 4), (4, 5)] (by decide)
  dsimp only [evalSwapWordIn, r3Support6, emb3, List.map, List.prod_cons, List.prod_nil] at hw
  simp only [mul_one] at hw; exact hw

theorem r3BraidLeft_slice_101 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    (((D.r3BraidLeft a b c hab hac hbc ha hb hc).resolveLast true).resolveLast false).resolveLast true =
      subdivide3 ((D.saddleSwap b c).saddleSwap a b) a (Fin.last m) c.castSucc.castSucc := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r3BraidLeft_slice_dartA D a b c hab hac hbc ha hb hc true false true)
    (r3BraidLeft_slice_dartB D a b c hab hac hbc ha hb hc true false true)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r3BraidLeft,
    subdivide3, CheckerboardLinkDiagram.subdivideDart, CheckerboardLinkDiagram.saddleSwap, subdividePerm]
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc,
    liftFinPerm_mul, liftFinPerm_swap, mul_assoc]
  have hw := r3Slice_word_eq D.basePerm hab hac hbc
    [(0, 1), (3, 4), (4, 5), (1, 3), (0, 5), (1, 3), (4, 2)]
    [(1, 2), (0, 1), (0, 3), (3, 4), (2, 5)] (by decide)
  dsimp only [evalSwapWordIn, r3Support6, emb3, List.map, List.prod_cons, List.prod_nil] at hw
  simp only [mul_one] at hw; exact hw

theorem r3BraidLeft_slice_011 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    (((D.r3BraidLeft a b c hab hac hbc ha hb hc).resolveLast true).resolveLast true).resolveLast false =
      (((D.saddleSwap a b).addIsolatedCircle).subdivideDart (Fin.last m)).subdivideDart
        (Fin.last (m + 1)) := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r3BraidLeft_slice_dartA D a b c hab hac hbc ha hb hc true true false)
    (r3BraidLeft_slice_dartB D a b c hab hac hbc ha hb hc true true false)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r3BraidLeft,
    CheckerboardLinkDiagram.subdivideDart, CheckerboardLinkDiagram.addIsolatedCircle,
    CheckerboardLinkDiagram.saddleSwap, subdividePerm]
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc,
    liftFinPerm_mul, liftFinPerm_swap, mul_assoc]
  have hw := r3Slice_word_eq D.basePerm hab hac hbc
    [(0, 1), (3, 4), (4, 5), (1, 3), (0, 5), (1, 3), (0, 5)]
    [(0, 1), (3, 4), (4, 5)] (by decide)
  dsimp only [evalSwapWordIn, r3Support6, emb3, List.map, List.prod_cons, List.prod_nil] at hw
  simp only [mul_one] at hw; exact hw

theorem r3BraidLeft_slice_111 {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    (((D.r3BraidLeft a b c hab hac hbc ha hb hc).resolveLast true).resolveLast true).resolveLast true =
      subdivide3 (D.saddleSwap a b) c (Fin.last m) c.castSucc.castSucc := by
  refine CheckerboardLinkDiagram.ext_basePerm ?_
    (r3BraidLeft_slice_dartA D a b c hab hac hbc ha hb hc true true true)
    (r3BraidLeft_slice_dartB D a b c hab hac hbc ha hb hc true true true)
  dsimp only [CheckerboardLinkDiagram.resolveLast, CheckerboardLinkDiagram.r3BraidLeft,
    subdivide3, CheckerboardLinkDiagram.subdivideDart, CheckerboardLinkDiagram.saddleSwap, subdividePerm]
  simp only [↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc,
    liftFinPerm_mul, liftFinPerm_swap, mul_assoc]
  have hw := r3Slice_word_eq D.basePerm hab hac hbc
    [(0, 1), (3, 4), (4, 5), (1, 3), (0, 5), (1, 3), (0, 5), (4, 2)]
    [(0, 1), (2, 3), (3, 4), (2, 5)] (by decide)
  dsimp only [evalSwapWordIn, r3Support6, emb3, List.map, List.prod_cons, List.prod_nil] at hw
  simp only [mul_one] at hw; exact hw

/-! ### The Six Reduced Reidemeister-III Edge `NatChainMap`s & Symmetry Under `(a, c) ↔ (c, a)` -/

theorem smoothedPerm_saddleSwap_bc_to_ab_bc {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c)
    (v : CubeVertex n) :
    smoothedPerm ((D.saddleSwap a b).saddleSwap b c) v =
      smoothedPerm (D.saddleSwap b c) v * Equiv.swap a c := by
  rw [smoothedPerm_saddleSwap (D.saddleSwap a b) b c hb hc v,
      smoothedPerm_saddleSwap D a b ha hb v,
      smoothedPerm_saddleSwap D b c hb hc v,
      mul_assoc, mul_assoc]
  have hw := evalSwapWordIn_eq_of_evalSwapWord_eq (![a, b, c])
    (r3Support3_injective hab hac hbc) [(0, 1), (1, 2)] [(1, 2), (0, 2)] (by decide)
  dsimp only [evalSwapWordIn, List.map, List.prod_cons, List.prod_nil] at hw
  simp only [mul_one] at hw
  exact congrArg (smoothedPerm D v * ·) hw

theorem smoothedPerm_saddleSwap_ab_to_bc_ab {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c)
    (v : CubeVertex n) :
    smoothedPerm ((D.saddleSwap b c).saddleSwap a b) v =
      smoothedPerm (D.saddleSwap a b) v * Equiv.swap a c := by
  rw [smoothedPerm_saddleSwap (D.saddleSwap b c) a b ha hb v,
      smoothedPerm_saddleSwap D b c hb hc v,
      smoothedPerm_saddleSwap D a b ha hb v,
      mul_assoc, mul_assoc]
  have hw := evalSwapWordIn_eq_of_evalSwapWord_eq (![a, b, c])
    (r3Support3_injective hab hac hbc) [(1, 2), (0, 1)] [(0, 1), (0, 2)] (by decide)
  dsimp only [evalSwapWordIn, List.map, List.prod_cons, List.prod_nil] at hw
  simp only [mul_one] at hw
  exact congrArg (smoothedPerm D v * ·) hw

def r3Map_u1 {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (b c : Fin m) (hbc : b ≠ c)
    (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    NatChainMap (D.toNatCochainComplex R h t) ((D.saddleSwap b c).toNatCochainComplex R h t) :=
  disjointSwapChainMap R h t D (D.saddleSwap b c) b c hbc rfl rfl
    (smoothedPerm_saddleSwap D b c hb hc)

def r3Map_u2 {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    NatChainMap (D.toNatCochainComplex R h t) ((D.saddleSwap a b).toNatCochainComplex R h t) :=
  disjointSwapChainMap R h t D (D.saddleSwap a b) a b hab rfl rfl
    (smoothedPerm_saddleSwap D a b ha hb)

def r3Map_m11 {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    NatChainMap ((D.saddleSwap b c).toNatCochainComplex R h t)
                (((D.saddleSwap a b).saddleSwap b c).toNatCochainComplex R h t) :=
  disjointSwapChainMap R h t (D.saddleSwap b c) ((D.saddleSwap a b).saddleSwap b c)
    a c hac rfl rfl (smoothedPerm_saddleSwap_bc_to_ab_bc D a b c hab hac hbc ha hb hc)

def r3Map_m21 {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m) (hbc : b ≠ c)
    (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    NatChainMap ((D.saddleSwap a b).toNatCochainComplex R h t)
                (((D.saddleSwap a b).saddleSwap b c).toNatCochainComplex R h t) :=
  disjointSwapChainMap R h t (D.saddleSwap a b) ((D.saddleSwap a b).saddleSwap b c)
    b c hbc rfl rfl (smoothedPerm_saddleSwap (D.saddleSwap a b) b c hb hc)

def r3Map_m12 {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    NatChainMap ((D.saddleSwap b c).toNatCochainComplex R h t)
                (((D.saddleSwap b c).saddleSwap a b).toNatCochainComplex R h t) :=
  disjointSwapChainMap R h t (D.saddleSwap b c) ((D.saddleSwap b c).saddleSwap a b)
    a b hab rfl rfl (smoothedPerm_saddleSwap (D.saddleSwap b c) a b ha hb)

def r3Map_m22 {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    NatChainMap ((D.saddleSwap a b).toNatCochainComplex R h t)
                (((D.saddleSwap b c).saddleSwap a b).toNatCochainComplex R h t) :=
  disjointSwapChainMap R h t (D.saddleSwap a b) ((D.saddleSwap b c).saddleSwap a b)
    a c hac rfl rfl (smoothedPerm_saddleSwap_ab_to_bc_ab D a b c hab hac hbc ha hb hc)

/-! ### Vertex `NatChainIso`s & Edge Intertwiners for `D.r3BraidLeft a b c` -/

/-- Strong deformation retraction from `(D.r3BraidLeft a b c ...).toNatCochainComplex R h t` onto
the 5-summand Bar-Natan reduced complex `r3Reduced5Complex u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂`. -/
theorem r3BraidLeft_to_reduced5_sdr {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    ∃ (hsq₁ : ∀ k : ℕ,
        ((r3Map_m21 R h t D a b c hbc hb hc).f k).comp
          ((r3Map_u2 R h t D a b hab ha hb).f k) =
        ((r3Map_m11 R h t D a b c hab hac hbc ha hb hc).f k).comp
          ((r3Map_u1 R h t D b c hbc hb hc).f k))
      (hsq₂ : ∀ k : ℕ,
        ((r3Map_m22 R h t D a b c hab hac hbc ha hb hc).f k).comp
          ((r3Map_u2 R h t D a b hab ha hb).f k) =
        ((r3Map_m12 R h t D a b c hab ha hb).f k).comp
          ((r3Map_u1 R h t D b c hbc hb hc).f k)),
      Nonempty (NatStrongDR
        ((D.r3BraidLeft a b c hab hac hbc ha hb hc).toNatCochainComplex R h t)
        (r3Reduced5Complex
          (r3Map_u1 R h t D b c hbc hb hc)
          (r3Map_u2 R h t D a b hab ha hb)
          (r3Map_m11 R h t D a b c hab hac hbc ha hb hc)
          (r3Map_m21 R h t D a b c hbc hb hc)
          (r3Map_m12 R h t D a b c hab ha hb)
          (r3Map_m22 R h t D a b c hab hac hbc ha hb hc)
          hsq₁ hsq₂)) := by
  let D₃ := D.r3BraidLeft a b c hab hac hbc ha hb hc
  let U₁_d := D.saddleSwap b c
  let U₂_d := D.saddleSwap a b
  let W₁_d := U₂_d.saddleSwap b c
  let W₂_d := U₁_d.saddleSwap a b
  have h000 := r3BraidLeft_slice_000 D a b c hab hac hbc ha hb hc
  have h100 := r3BraidLeft_slice_100 D a b c hab hac hbc ha hb hc
  have h010 := r3BraidLeft_slice_010 D a b c hab hac hbc ha hb hc
  have h110 := r3BraidLeft_slice_110 D a b c hab hac hbc ha hb hc
  have h001 := r3BraidLeft_slice_001 D a b c hab hac hbc ha hb hc
  have h101 := r3BraidLeft_slice_101 D a b c hab hac hbc ha hb hc
  have h011 := r3BraidLeft_slice_011 D a b c hab hac hbc ha hb hc
  have h111 := r3BraidLeft_slice_111 D a b c hab hac hbc ha hb hc
  have haU1 : IsCrossingFreeDart U₁_d a := ha
  have hbU1 : IsCrossingFreeDart U₁_d b := hb
  have hcU1 : IsCrossingFreeDart U₁_d c := hc
  have haU2 : IsCrossingFreeDart U₂_d a := ha
  have hbU2 : IsCrossingFreeDart U₂_d b := hb
  have hcU2 : IsCrossingFreeDart U₂_d c := hc
  have hbW1 : IsCrossingFreeDart W₁_d b := hb
  have hcW1 : IsCrossingFreeDart W₁_d c := hc
  have haW2 : IsCrossingFreeDart W₂_d a := ha
  have hcW2 : IsCrossingFreeDart W₂_d c := hc
  let E₀₀₀ := (subdivide3IsoInv R h t D a b.castSucc (Fin.last (m + 1))
    ha (hb.castSucc_subdivideDart a) (IsCrossingFreeDart.last_subdivideDart _ _)).trans
    (diagramCongrIso R h t h000.symm)
  let E₁₀₀ := (subdivide3IsoInv R h t U₁_d a b.castSucc c.castSucc.castSucc
    haU1 (hbU1.castSucc_subdivideDart a)
    ((hcU1.castSucc_subdivideDart a).castSucc_subdivideDart b.castSucc)).trans
    (diagramCongrIso R h t h100.symm)
  let E₀₁₀ := (subdivide3IsoInv R h t U₂_d b b.castSucc (Fin.last (m + 1))
    hbU2 (hbU2.castSucc_subdivideDart b) (IsCrossingFreeDart.last_subdivideDart _ _)).trans
    (diagramCongrIso R h t h010.symm)
  let E₁₁₀ := (subdivide3IsoInv R h t W₁_d c b.castSucc c.castSucc.castSucc
    hcW1 (hbW1.castSucc_subdivideDart c)
    ((hcW1.castSucc_subdivideDart c).castSucc_subdivideDart b.castSucc)).trans
    (diagramCongrIso R h t h110.symm)
  let E₀₀₁ := (subdivide3IsoInv R h t U₂_d a (Fin.last m) (Fin.last (m + 1))
    haU2 (IsCrossingFreeDart.last_subdivideDart U₂_d a)
    (IsCrossingFreeDart.last_subdivideDart _ _)).trans
    (diagramCongrIso R h t h001.symm)
  let E₁₀₁ := (subdivide3IsoInv R h t W₂_d a (Fin.last m) c.castSucc.castSucc
    haW2 (IsCrossingFreeDart.last_subdivideDart W₂_d a)
    ((hcW2.castSucc_subdivideDart a).castSucc_subdivideDart (Fin.last m))).trans
    (diagramCongrIso R h t h101.symm)
  let E₀₁₁ := (((addIsolatedCircle_natChainIso_inv R h t U₂_d).trans
    (subdivideDart_natChainIso_inv R h t U₂_d.addIsolatedCircle (Fin.last m)
      (IsCrossingFreeDart.last_addIsolatedCircle U₂_d))).trans
    (subdivideDart_natChainIso_inv R h t (U₂_d.addIsolatedCircle.subdivideDart (Fin.last m))
      (Fin.last (m + 1)) (IsCrossingFreeDart.last_subdivideDart _ _))).trans
    (diagramCongrIso R h t h011.symm)
  let E₁₁₁ := (subdivide3IsoInv R h t U₂_d c (Fin.last m) c.castSucc.castSucc
    hcU2 (IsCrossingFreeDart.last_subdivideDart U₂_d c)
    ((hcU2.castSucc_subdivideDart c).castSucc_subdivideDart (Fin.last m))).trans
    (diagramCongrIso R h t h111.symm)
  let eA_00 := ((D₃.resolveLast false).resolveLast false).lastCrossingChainMap R h t
  let eA_10 := ((D₃.resolveLast false).resolveLast true).lastCrossingChainMap R h t
  let eA_01 := ((D₃.resolveLast true).resolveLast false).lastCrossingChainMap R h t
  let eA_11 := ((D₃.resolveLast true).resolveLast true).lastCrossingChainMap R h t
  let eB_00 := resolveLast2OuterMap R h t (D₃.resolveLast false) false
  let eB_10 := resolveLast2OuterMap R h t (D₃.resolveLast false) true
  let eB_01 := resolveLast2OuterMap R h t (D₃.resolveLast true) false
  let eB_11 := resolveLast2OuterMap R h t (D₃.resolveLast true) true
  let eC_00 := resolveLast3OuterMap R h t D₃ false false
  let eC_10 := resolveLast3OuterMap R h t D₃ true false
  let eC_01 := resolveLast3OuterMap R h t D₃ false true
  let eC_11 := resolveLast3OuterMap R h t D₃ true true
  let u₁ := r3Map_u1 R h t D b c hbc hb hc
  let u₂ := r3Map_u2 R h t D a b hab ha hb
  let m₁₁ := r3Map_m11 R h t D a b c hab hac hbc ha hb hc
  let m₂₁ := r3Map_m21 R h t D a b c hbc hb hc
  let m₁₂ := r3Map_m12 R h t D a b c hab ha hb
  let m₂₂ := r3Map_m22 R h t D a b c hab hac hbc ha hb hc
  let αX := diagramDartMulEndo R h t U₂_d c ⟨0, 1⟩
  let αXh_B := diagramDartMulEndo R h t U₂_d a ⟨-h, 1⟩
  let αXh_C := diagramDartMulEndo R h t U₂_d b ⟨-h, 1⟩
  let s_w1 := pullbackNatChainMap E₁₁₀ E₁₁₁ eC_11
  let s_w2 := pullbackNatChainMap E₁₀₁ E₁₁₁ eB_11
  have hA_A : ∀ (bC bB : Bool),
      ((D₃.resolveLast bC).resolveLast bB).dartA (Fin.last n) = (Fin.last (m + 1)).castSucc := by
    intro bC bB; dsimp only [D₃, CheckerboardLinkDiagram.resolveLast,
      CheckerboardLinkDiagram.r3BraidLeft]; simp
  have hB_A : ∀ (bC bB : Bool),
      ((D₃.resolveLast bC).resolveLast bB).dartB (Fin.last n) = emb3 c := by
    intro bC bB; dsimp only [D₃, CheckerboardLinkDiagram.resolveLast,
      CheckerboardLinkDiagram.r3BraidLeft]; simp
  have hA_B : ∀ bC : Bool,
      (D₃.resolveLast bC).dartA (Fin.last (n + 1)) = emb3 a := by
    intro bC; dsimp only [D₃, CheckerboardLinkDiagram.resolveLast,
      CheckerboardLinkDiagram.r3BraidLeft]; simp
  have hB_B : ∀ bC : Bool,
      (D₃.resolveLast bC).dartB (Fin.last (n + 1)) = Fin.last (m + 2) := by
    intro bC; dsimp only [D₃, CheckerboardLinkDiagram.resolveLast,
      CheckerboardLinkDiagram.r3BraidLeft]; simp
  have hA_C : D₃.dartA (Fin.last (n + 2)) = emb3 b := by
    dsimp only [D₃, CheckerboardLinkDiagram.r3BraidLeft]; simp
  have hB_C : D₃.dartB (Fin.last (n + 2)) = (Fin.last m).castSucc.castSucc := by
    dsimp only [D₃, CheckerboardLinkDiagram.r3BraidLeft]; simp
  have iA_00 : ∀ k, (E₁₀₀.equiv k).toLinearMap.comp (u₁.f k) =
      (eA_00.f k).comp (E₀₀₀.equiv k).toLinearMap := by
    intro k; refine LinearMap.ext (fun g => funext (fun u => ?_))
    have hp0 : smoothedPerm (((D₃.resolveLast false).resolveLast false).resolveLast false) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm D u.1) a) b.castSucc)
          (Fin.last (m + 1)) := by
      rw [h000]; exact smoothedPerm_subdivide3 D _ _ _ ha (hb.castSucc_subdivideDart a)
        (IsCrossingFreeDart.last_subdivideDart _ _) u.1
    have hp1 : smoothedPerm (((D₃.resolveLast false).resolveLast false).resolveLast true) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm U₁_d u.1) a) b.castSucc)
          c.castSucc.castSucc := by
      rw [h100]; exact smoothedPerm_subdivide3 U₁_d _ _ _ haU1 (hbU1.castSucc_subdivideDart a)
        ((hcU1.castSucc_subdivideDart a).castSucc_subdivideDart b.castSucc) u.1

    let H0' := ((((SameBaseCycles.refl (smoothedPerm D u.1)).subdivide a).subdivide b.castSucc).subdivide
      (Fin.last (m + 1))).ofEq hp0.symm
    let H1' := ((((SameBaseCycles.refl (smoothedPerm U₁_d u.1)).subdivide a).subdivide b.castSucc).subdivide
      c.castSucc.castSucc).ofEq hp1.symm
    exact (sameBaseCycles_intertwines_permSwap h t H0' H1' b c hbc
      (smoothedPerm_saddleSwap D b c hb hc u.1)
      (((D₃.resolveLast false).resolveLast false).dartA (Fin.last n))
      (((D₃.resolveLast false).resolveLast false).dartB (Fin.last n))
      (((D₃.resolveLast false).resolveLast false).dart_ne (Fin.last n))
      (smoothedPerm_resolveLast_true_eq ((D₃.resolveLast false).resolveLast false) u.1)
      (Or.inl ⟨(cycleRepOf_congr_arg _ (hA_A false false)).trans (Subtype.ext (by
        refine (cycleMin_congr_perm hp0 _).trans ?_
        rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_last,
            cycleMin_subdividePerm_castSucc]; rfl)),
        (cycleRepOf_congr_arg _ (hB_A false false)).trans (H0'.baseRep_cycleRepOf c).symm⟩)
      (Or.inl ⟨(cycleRepOf_congr_arg _ (hA_A false false)).trans (Subtype.ext (by
        refine (cycleMin_congr_perm hp1 _).trans ?_
        rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_last,
            cycleMin_subdividePerm_castSucc]; rfl)),
        (cycleRepOf_congr_arg _ (hB_A false false)).trans (H1'.baseRep_cycleRepOf c).symm⟩)
      (g u)).symm
  have iA_10 : ∀ k, (E₁₁₀.equiv k).toLinearMap.comp (m₂₁.f k) =
      (eA_10.f k).comp (E₀₁₀.equiv k).toLinearMap := by
    intro k; refine LinearMap.ext (fun g => funext (fun u => ?_))
    have hp0 : smoothedPerm (((D₃.resolveLast false).resolveLast true).resolveLast false) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm U₂_d u.1) b) b.castSucc)
          (Fin.last (m + 1)) := by
      rw [h010]; exact smoothedPerm_subdivide3 U₂_d _ _ _ hbU2 (hbU2.castSucc_subdivideDart b)
        (IsCrossingFreeDart.last_subdivideDart _ _) u.1
    have hp1 : smoothedPerm (((D₃.resolveLast false).resolveLast true).resolveLast true) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm W₁_d u.1) c) b.castSucc)
          c.castSucc.castSucc := by
      rw [h110]; exact smoothedPerm_subdivide3 W₁_d _ _ _ hcW1 (hbW1.castSucc_subdivideDart c)
        ((hcW1.castSucc_subdivideDart c).castSucc_subdivideDart b.castSucc) u.1
    let H0' := ((((SameBaseCycles.refl (smoothedPerm U₂_d u.1)).subdivide b).subdivide b.castSucc).subdivide
      (Fin.last (m + 1))).ofEq hp0.symm
    let H1' := ((((SameBaseCycles.refl (smoothedPerm W₁_d u.1)).subdivide c).subdivide b.castSucc).subdivide
      c.castSucc.castSucc).ofEq hp1.symm
    exact (sameBaseCycles_intertwines_permSwap h t H0' H1' b c hbc
      (smoothedPerm_saddleSwap U₂_d b c hbU2 hcU2 u.1)
      (((D₃.resolveLast false).resolveLast true).dartA (Fin.last n))
      (((D₃.resolveLast false).resolveLast true).dartB (Fin.last n))
      (((D₃.resolveLast false).resolveLast true).dart_ne (Fin.last n))
      (smoothedPerm_resolveLast_true_eq ((D₃.resolveLast false).resolveLast true) u.1)
      (Or.inl ⟨(cycleRepOf_congr_arg _ (hA_A false true)).trans (Subtype.ext (by
        refine (cycleMin_congr_perm hp0 _).trans ?_
        rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_last,
            cycleMin_subdividePerm_castSucc]; rfl)),
        (cycleRepOf_congr_arg _ (hB_A false true)).trans (H0'.baseRep_cycleRepOf c).symm⟩)
      (Or.inl ⟨(cycleRepOf_congr_arg _ (hA_A false true)).trans (Subtype.ext (by
        refine (cycleMin_congr_perm hp1 _).trans ?_
        rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_last,
            cycleMin_subdividePerm_castSucc]; rfl)),
        (cycleRepOf_congr_arg _ (hB_A false true)).trans (H1'.baseRep_cycleRepOf c).symm⟩)
      (g u)).symm
  have iA_01 : ∀ k, (E₁₀₁.equiv k).toLinearMap.comp (m₂₂.f k) =
      (eA_01.f k).comp (E₀₀₁.equiv k).toLinearMap := by
    intro k; refine LinearMap.ext (fun g => funext (fun u => ?_))
    have hp0 : smoothedPerm (((D₃.resolveLast true).resolveLast false).resolveLast false) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm U₂_d u.1) a) (Fin.last m))
          (Fin.last (m + 1)) := by
      rw [h001]; exact smoothedPerm_subdivide3 U₂_d _ _ _ haU2
        (IsCrossingFreeDart.last_subdivideDart U₂_d a)
        (IsCrossingFreeDart.last_subdivideDart _ _) u.1
    have hp1 : smoothedPerm (((D₃.resolveLast true).resolveLast false).resolveLast true) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm W₂_d u.1) a) (Fin.last m))
          c.castSucc.castSucc := by
      rw [h101]; exact smoothedPerm_subdivide3 W₂_d _ _ _ haW2
        (IsCrossingFreeDart.last_subdivideDart W₂_d a)
        ((hcW2.castSucc_subdivideDart a).castSucc_subdivideDart (Fin.last m)) u.1
    let H0' := ((((SameBaseCycles.refl (smoothedPerm U₂_d u.1)).subdivide a).subdivide (Fin.last m)).subdivide
      (Fin.last (m + 1))).ofEq hp0.symm
    let H1' := ((((SameBaseCycles.refl (smoothedPerm W₂_d u.1)).subdivide a).subdivide (Fin.last m)).subdivide
      c.castSucc.castSucc).ofEq hp1.symm
    exact (sameBaseCycles_intertwines_permSwap h t H0' H1' a c hac
      (smoothedPerm_saddleSwap_ab_to_bc_ab D a b c hab hac hbc ha hb hc u.1)
      (((D₃.resolveLast true).resolveLast false).dartA (Fin.last n))
      (((D₃.resolveLast true).resolveLast false).dartB (Fin.last n))
      (((D₃.resolveLast true).resolveLast false).dart_ne (Fin.last n))
      (smoothedPerm_resolveLast_true_eq ((D₃.resolveLast true).resolveLast false) u.1)
      (Or.inl ⟨(cycleRepOf_congr_arg _ (hA_A true false)).trans (Subtype.ext (by
        refine (cycleMin_congr_perm hp0 _).trans ?_
        rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_last,
            cycleMin_subdividePerm_last]; rfl)),
        (cycleRepOf_congr_arg _ (hB_A true false)).trans (H0'.baseRep_cycleRepOf c).symm⟩)
      (Or.inl ⟨(cycleRepOf_congr_arg _ (hA_A true false)).trans (Subtype.ext (by
        refine (cycleMin_congr_perm hp1 _).trans ?_
        rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_last,
            cycleMin_subdividePerm_last]; rfl)),
        (cycleRepOf_congr_arg _ (hB_A true false)).trans (H1'.baseRep_cycleRepOf c).symm⟩)
      (g u)).symm
  have iA_11 : ∀ k, (E₁₁₁.equiv k).toLinearMap.comp ((outerCircleMergeNatMap αX).f k) =
      (eA_11.f k).comp (E₀₁₁.equiv k).toLinearMap := by
    intro k; refine LinearMap.ext (fun φ => funext (fun u => ?_))
    have hp_iso : smoothedPerm (((D₃.resolveLast true).resolveLast true).resolveLast false) u.1 =
        subdividePerm (subdividePerm (liftFinPerm (smoothedPerm U₂_d u.1)) (Fin.last m))
          (Fin.last (m + 1)) := by
      rw [h011, smoothedPerm_subdivideDart _ _ (IsCrossingFreeDart.last_subdivideDart _ _),
          smoothedPerm_subdivideDart _ _ (IsCrossingFreeDart.last_addIsolatedCircle U₂_d),
          smoothedPerm_addIsolatedCircle]
    have hp_sub : smoothedPerm (((D₃.resolveLast true).resolveLast true).resolveLast true) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm U₂_d u.1) c) (Fin.last m))
          c.castSucc.castSucc := by
      rw [h111]; exact smoothedPerm_subdivide3 U₂_d _ _ _ hcU2
        (IsCrossingFreeDart.last_subdivideDart U₂_d c)
        ((hcU2.castSucc_subdivideDart c).castSucc_subdivideDart (Fin.last m)) u.1
    let Hiso : SameBasePlusBigon (Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc)
        (Fin.last m).castSucc.castSucc
        (smoothedPerm U₂_d u.1)
        (smoothedPerm (((D₃.resolveLast true).resolveLast true).resolveLast false) u.1) :=
      (((SameBasePlusBigon.ofLift (smoothedPerm U₂_d u.1)).subdivideBigon (Fin.last m)
        (cycleMin_liftFinPerm_last _)).subdivideBigon (Fin.last (m + 1))
        (by rw [cycleMin_subdividePerm_last, cycleMin_liftFinPerm_last])).ofEq hp_iso.symm
    let Hsub : SameBaseCycles (Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc)
        (smoothedPerm U₂_d u.1)
        (smoothedPerm (((D₃.resolveLast true).resolveLast true).resolveLast true) u.1) :=
      ((((SameBaseCycles.refl (smoothedPerm U₂_d u.1)).subdivide c).subdivide (Fin.last m)).subdivide
        c.castSucc.castSucc).ofEq hp_sub.symm
    exact (sameBasePlusBigon_intertwines_bigonMerge h t Hiso Hsub c
      (((D₃.resolveLast true).resolveLast true).dartA (Fin.last n))
      (((D₃.resolveLast true).resolveLast true).dartB (Fin.last n))
      (((D₃.resolveLast true).resolveLast true).dart_ne (Fin.last n))
      (smoothedPerm_resolveLast_true_eq ((D₃.resolveLast true).resolveLast true) u.1)
      (Or.inr ⟨(cycleRepOf_congr_arg _ (hA_A true true)).trans (Subtype.ext (by
        refine (cycleMin_congr_perm hp_iso _).trans ?_
        rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_last,
            cycleMin_liftFinPerm_last]
        rfl)),
        (cycleRepOf_congr_arg _ (hB_A true true)).trans (Hiso.baseRep_cycleRepOf c).symm⟩)
      ((cycleRepOf_congr_arg _ (hA_A true true)).trans (Subtype.ext (by
        refine (cycleMin_congr_perm hp_sub _).trans ?_
        rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_last,
            cycleMin_subdividePerm_last]; rfl)))
      (fun idx => φ idx u)).symm
  have iB_00 : ∀ k, (E₀₁₀.equiv k).toLinearMap.comp (u₂.f k) =
      (eB_00.f k).comp (E₀₀₀.equiv k).toLinearMap := by
    intro k; refine LinearMap.ext (fun g => funext (fun u => ?_))
    have hp0 : smoothedPerm (((D₃.resolveLast false).resolveLast false).resolveLast false) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm D u.1) a) b.castSucc)
          (Fin.last (m + 1)) := by
      rw [h000]; exact smoothedPerm_subdivide3 D _ _ _ ha (hb.castSucc_subdivideDart a)
        (IsCrossingFreeDart.last_subdivideDart _ _) u.1
    have hp1 : smoothedPerm (((D₃.resolveLast false).resolveLast true).resolveLast false) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm U₂_d u.1) b) b.castSucc)
          (Fin.last (m + 1)) := by
      rw [h010]; exact smoothedPerm_subdivide3 U₂_d _ _ _ hbU2 (hbU2.castSucc_subdivideDart b)
        (IsCrossingFreeDart.last_subdivideDart _ _) u.1
    let H0' := ((((SameBaseCycles.refl (smoothedPerm D u.1)).subdivide a).subdivide b.castSucc).subdivide
      (Fin.last (m + 1))).ofEq hp0.symm
    let H1' := ((((SameBaseCycles.refl (smoothedPerm U₂_d u.1)).subdivide b).subdivide b.castSucc).subdivide
      (Fin.last (m + 1))).ofEq hp1.symm
    exact (sameBaseCycles_intertwines_permSwap h t H0' H1' a b hab
      (smoothedPerm_saddleSwap D a b ha hb u.1)
      ((D₃.resolveLast false).dartA (Fin.last (n + 1)))
      ((D₃.resolveLast false).dartB (Fin.last (n + 1)))
      ((D₃.resolveLast false).dart_ne (Fin.last (n + 1)))
      (smoothedPerm_resolveLast2_lastSwap (D₃.resolveLast false) false u.1)
      (Or.inl ⟨(cycleRepOf_congr_arg _ (hA_B false)).trans (H0'.baseRep_cycleRepOf a).symm,
        (cycleRepOf_congr_arg _ (hB_B false)).trans (Subtype.ext (by
          refine (cycleMin_congr_perm hp0 _).trans ?_
          rw [cycleMin_subdividePerm_last, cycleMin_subdividePerm_last,
              cycleMin_subdividePerm_castSucc]; rfl))⟩)
      (Or.inl ⟨(cycleRepOf_congr_arg _ (hA_B false)).trans (H1'.baseRep_cycleRepOf a).symm,
        (cycleRepOf_congr_arg _ (hB_B false)).trans (Subtype.ext (by
          refine (cycleMin_congr_perm hp1 _).trans ?_
          rw [cycleMin_subdividePerm_last, cycleMin_subdividePerm_last,
              cycleMin_subdividePerm_castSucc]; rfl))⟩)
      (g u)).symm
  have iB_10 : ∀ k, (E₁₁₀.equiv k).toLinearMap.comp (m₁₁.f k) =
      (eB_10.f k).comp (E₁₀₀.equiv k).toLinearMap := by
    intro k; refine LinearMap.ext (fun g => funext (fun u => ?_))
    have hp0 : smoothedPerm (((D₃.resolveLast false).resolveLast false).resolveLast true) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm U₁_d u.1) a) b.castSucc)
          c.castSucc.castSucc := by
      rw [h100]; exact smoothedPerm_subdivide3 U₁_d _ _ _ haU1 (hbU1.castSucc_subdivideDart a)
        ((hcU1.castSucc_subdivideDart a).castSucc_subdivideDart b.castSucc) u.1
    have hp1 : smoothedPerm (((D₃.resolveLast false).resolveLast true).resolveLast true) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm W₁_d u.1) c) b.castSucc)
          c.castSucc.castSucc := by
      rw [h110]; exact smoothedPerm_subdivide3 W₁_d _ _ _ hcW1 (hbW1.castSucc_subdivideDart c)
        ((hcW1.castSucc_subdivideDart c).castSucc_subdivideDart b.castSucc) u.1
    let H0' := ((((SameBaseCycles.refl (smoothedPerm U₁_d u.1)).subdivide a).subdivide b.castSucc).subdivide
      c.castSucc.castSucc).ofEq hp0.symm
    let H1' := ((((SameBaseCycles.refl (smoothedPerm W₁_d u.1)).subdivide c).subdivide b.castSucc).subdivide
      c.castSucc.castSucc).ofEq hp1.symm
    exact (sameBaseCycles_intertwines_permSwap h t H0' H1' a c hac
      (smoothedPerm_saddleSwap_bc_to_ab_bc D a b c hab hac hbc ha hb hc u.1)
      ((D₃.resolveLast false).dartA (Fin.last (n + 1)))
      ((D₃.resolveLast false).dartB (Fin.last (n + 1)))
      ((D₃.resolveLast false).dart_ne (Fin.last (n + 1)))
      (smoothedPerm_resolveLast2_lastSwap (D₃.resolveLast false) true u.1)
      (Or.inl ⟨(cycleRepOf_congr_arg _ (hA_B false)).trans (H0'.baseRep_cycleRepOf a).symm,
        (cycleRepOf_congr_arg _ (hB_B false)).trans (Subtype.ext (by
          refine (cycleMin_congr_perm hp0 _).trans ?_
          rw [cycleMin_subdividePerm_last, cycleMin_subdividePerm_castSucc,
              cycleMin_subdividePerm_castSucc]; rfl))⟩)
      (Or.inl ⟨(cycleRepOf_congr_arg _ (hA_B false)).trans (H1'.baseRep_cycleRepOf a).symm,
        (cycleRepOf_congr_arg _ (hB_B false)).trans (Subtype.ext (by
          refine (cycleMin_congr_perm hp1 _).trans ?_
          rw [cycleMin_subdividePerm_last, cycleMin_subdividePerm_castSucc,
              cycleMin_subdividePerm_castSucc]; rfl))⟩)
      (g u)).symm
  have iB_01 : ∀ k, (E₀₁₁.equiv k).toLinearMap.comp ((outerCircleSplitNatMap αXh_B).f k) =
      (eB_01.f k).comp (E₀₀₁.equiv k).toLinearMap := by
    intro k; refine LinearMap.ext (fun g => funext (fun u => ?_))
    have hp_sub : smoothedPerm (((D₃.resolveLast true).resolveLast false).resolveLast false) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm U₂_d u.1) a) (Fin.last m))
          (Fin.last (m + 1)) := by
      rw [h001]; exact smoothedPerm_subdivide3 U₂_d _ _ _ haU2
        (IsCrossingFreeDart.last_subdivideDart U₂_d a)
        (IsCrossingFreeDart.last_subdivideDart _ _) u.1
    have hp_iso : smoothedPerm (((D₃.resolveLast true).resolveLast true).resolveLast false) u.1 =
        subdividePerm (subdividePerm (liftFinPerm (smoothedPerm U₂_d u.1)) (Fin.last m))
          (Fin.last (m + 1)) := by
      rw [h011, smoothedPerm_subdivideDart _ _ (IsCrossingFreeDart.last_subdivideDart _ _),
          smoothedPerm_subdivideDart _ _ (IsCrossingFreeDart.last_addIsolatedCircle U₂_d),
          smoothedPerm_addIsolatedCircle]
    let Hsub : SameBaseCycles (Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc)
        (smoothedPerm U₂_d u.1)
        (smoothedPerm (((D₃.resolveLast true).resolveLast false).resolveLast false) u.1) :=
      ((((SameBaseCycles.refl (smoothedPerm U₂_d u.1)).subdivide a).subdivide (Fin.last m)).subdivide
        (Fin.last (m + 1))).ofEq hp_sub.symm
    let Hiso : SameBasePlusBigon (Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc)
        (Fin.last m).castSucc.castSucc
        (smoothedPerm U₂_d u.1)
        (smoothedPerm (((D₃.resolveLast true).resolveLast true).resolveLast false) u.1) :=
      (((SameBasePlusBigon.ofLift (smoothedPerm U₂_d u.1)).subdivideBigon (Fin.last m)
        (cycleMin_liftFinPerm_last _)).subdivideBigon (Fin.last (m + 1))
        (by rw [cycleMin_subdividePerm_last, cycleMin_liftFinPerm_last])).ofEq hp_iso.symm
    have hinter := sameBasePlusBigon_intertwines_bigonSplit h t Hsub Hiso a
      ((D₃.resolveLast true).dartA (Fin.last (n + 1)))
      ((D₃.resolveLast true).dartB (Fin.last (n + 1)))
      ((D₃.resolveLast true).dart_ne (Fin.last (n + 1)))
      (smoothedPerm_resolveLast2_lastSwap (D₃.resolveLast true) false u.1)
      ((cycleRepOf_congr_arg _ (hA_B true)).trans (Hsub.baseRep_cycleRepOf a).symm)
      ((cycleRepOf_congr_arg _ (hB_B true)).trans (Subtype.ext (by
        refine (cycleMin_congr_perm hp_sub _).trans ?_
        rw [cycleMin_subdividePerm_last, cycleMin_subdividePerm_last,
            cycleMin_subdividePerm_last]; rfl)))
      (Or.inl ⟨(cycleRepOf_congr_arg _ (hA_B true)).trans (Hiso.baseRep_cycleRepOf a).symm,
        (cycleRepOf_congr_arg _ (hB_B true)).trans (Subtype.ext (by
          refine (cycleMin_congr_perm hp_iso _).trans ?_
          rw [cycleMin_subdividePerm_last, cycleMin_subdividePerm_last,
              cycleMin_liftFinPerm_last]
          rfl))⟩)
      (g u)
    have hite :
        Hiso.stateBackEquiv R (fun idx => ((outerCircleSplitNatMap αXh_B).f k g idx) u) =
          Hiso.stateBackEquiv R (fun idx =>
            if idx.down = 0 then
              circleFrobeniusMul h t (cycleRepOf (smoothedPerm U₂_d u.1) a) ⟨-h, 1⟩ (g u)
            else g u) := by
      congr 1; funext idx
      change (if idx.down = 0 then (αXh_B.f k) g else g) u =
        if idx.down = 0 then ((αXh_B.f k) g) u else g u
      by_cases h0' : idx.down = 0 <;> simp [h0']
    exact hite.trans hinter.symm
  have iB_11 : ∀ k, (E₁₁₁.equiv k).toLinearMap.comp (s_w2.f k) =
      (eB_11.f k).comp (E₁₀₁.equiv k).toLinearMap :=
    pullbackNatChainMap_intertwines E₁₀₁ E₁₁₁ eB_11
  have iC_00 : ∀ k, (E₀₀₁.equiv k).toLinearMap.comp (u₂.f k) =
      (eC_00.f k).comp (E₀₀₀.equiv k).toLinearMap := by
    intro k; refine LinearMap.ext (fun g => funext (fun u => ?_))
    have hp0 : smoothedPerm (((D₃.resolveLast false).resolveLast false).resolveLast false) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm D u.1) a) b.castSucc)
          (Fin.last (m + 1)) := by
      rw [h000]; exact smoothedPerm_subdivide3 D _ _ _ ha (hb.castSucc_subdivideDart a)
        (IsCrossingFreeDart.last_subdivideDart _ _) u.1
    have hp1 : smoothedPerm (((D₃.resolveLast true).resolveLast false).resolveLast false) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm U₂_d u.1) a) (Fin.last m))
          (Fin.last (m + 1)) := by
      rw [h001]; exact smoothedPerm_subdivide3 U₂_d _ _ _ haU2
        (IsCrossingFreeDart.last_subdivideDart U₂_d a)
        (IsCrossingFreeDart.last_subdivideDart _ _) u.1
    let H0' := ((((SameBaseCycles.refl (smoothedPerm D u.1)).subdivide a).subdivide b.castSucc).subdivide
      (Fin.last (m + 1))).ofEq hp0.symm
    let H1' := ((((SameBaseCycles.refl (smoothedPerm U₂_d u.1)).subdivide a).subdivide (Fin.last m)).subdivide
      (Fin.last (m + 1))).ofEq hp1.symm
    exact (sameBaseCycles_intertwines_permSwap h t H0' H1' a b hab
      (smoothedPerm_saddleSwap D a b ha hb u.1)
      (D₃.dartA (Fin.last (n + 2))) (D₃.dartB (Fin.last (n + 2)))
      (D₃.dart_ne (Fin.last (n + 2)))
      (smoothedPerm_resolveLast3_lastSwap D₃ false false u.1)
      (Or.inr ⟨(cycleRepOf_congr_arg _ hA_C).trans (H0'.baseRep_cycleRepOf b).symm,
        (cycleRepOf_congr_arg _ hB_C).trans (Subtype.ext (by
          refine (cycleMin_congr_perm hp0 _).trans ?_
          rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_castSucc,
              cycleMin_subdividePerm_last]; rfl))⟩)
      (Or.inr ⟨(cycleRepOf_congr_arg _ hA_C).trans (H1'.baseRep_cycleRepOf b).symm,
        (cycleRepOf_congr_arg _ hB_C).trans (Subtype.ext (by
          refine (cycleMin_congr_perm hp1 _).trans ?_
          rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_castSucc,
              cycleMin_subdividePerm_last]; rfl))⟩)
      (g u)).symm
  have iC_10 : ∀ k, (E₁₀₁.equiv k).toLinearMap.comp (m₁₂.f k) =
      (eC_10.f k).comp (E₁₀₀.equiv k).toLinearMap := by
    intro k; refine LinearMap.ext (fun g => funext (fun u => ?_))
    have hp0 : smoothedPerm (((D₃.resolveLast false).resolveLast false).resolveLast true) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm U₁_d u.1) a) b.castSucc)
          c.castSucc.castSucc := by
      rw [h100]; exact smoothedPerm_subdivide3 U₁_d _ _ _ haU1 (hbU1.castSucc_subdivideDart a)
        ((hcU1.castSucc_subdivideDart a).castSucc_subdivideDart b.castSucc) u.1
    have hp1 : smoothedPerm (((D₃.resolveLast true).resolveLast false).resolveLast true) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm W₂_d u.1) a) (Fin.last m))
          c.castSucc.castSucc := by
      rw [h101]; exact smoothedPerm_subdivide3 W₂_d _ _ _ haW2
        (IsCrossingFreeDart.last_subdivideDart W₂_d a)
        ((hcW2.castSucc_subdivideDart a).castSucc_subdivideDart (Fin.last m)) u.1
    let H0' := ((((SameBaseCycles.refl (smoothedPerm U₁_d u.1)).subdivide a).subdivide b.castSucc).subdivide
      c.castSucc.castSucc).ofEq hp0.symm
    let H1' := ((((SameBaseCycles.refl (smoothedPerm W₂_d u.1)).subdivide a).subdivide (Fin.last m)).subdivide
      c.castSucc.castSucc).ofEq hp1.symm
    exact (sameBaseCycles_intertwines_permSwap h t H0' H1' a b hab
      (smoothedPerm_saddleSwap U₁_d a b haU1 hbU1 u.1)
      (D₃.dartA (Fin.last (n + 2))) (D₃.dartB (Fin.last (n + 2)))
      (D₃.dart_ne (Fin.last (n + 2)))
      (smoothedPerm_resolveLast3_lastSwap D₃ true false u.1)
      (Or.inr ⟨(cycleRepOf_congr_arg _ hA_C).trans (H0'.baseRep_cycleRepOf b).symm,
        (cycleRepOf_congr_arg _ hB_C).trans (Subtype.ext (by
          refine (cycleMin_congr_perm hp0 _).trans ?_
          rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_castSucc,
              cycleMin_subdividePerm_last]; rfl))⟩)
      (Or.inr ⟨(cycleRepOf_congr_arg _ hA_C).trans (H1'.baseRep_cycleRepOf b).symm,
        (cycleRepOf_congr_arg _ hB_C).trans (Subtype.ext (by
          refine (cycleMin_congr_perm hp1 _).trans ?_
          rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_castSucc,
              cycleMin_subdividePerm_last]; rfl))⟩)
      (g u)).symm
  have iC_01 : ∀ k, (E₀₁₁.equiv k).toLinearMap.comp ((outerCircleSplitNatMap αXh_C).f k) =
      (eC_01.f k).comp (E₀₁₀.equiv k).toLinearMap := by
    intro k; refine LinearMap.ext (fun g => funext (fun u => ?_))
    have hp_sub : smoothedPerm (((D₃.resolveLast false).resolveLast true).resolveLast false) u.1 =
        subdividePerm (subdividePerm (subdividePerm (smoothedPerm U₂_d u.1) b) b.castSucc)
          (Fin.last (m + 1)) := by
      rw [h010]; exact smoothedPerm_subdivide3 U₂_d _ _ _ hbU2 (hbU2.castSucc_subdivideDart b)
        (IsCrossingFreeDart.last_subdivideDart _ _) u.1
    have hp_iso : smoothedPerm (((D₃.resolveLast true).resolveLast true).resolveLast false) u.1 =
        subdividePerm (subdividePerm (liftFinPerm (smoothedPerm U₂_d u.1)) (Fin.last m))
          (Fin.last (m + 1)) := by
      rw [h011, smoothedPerm_subdivideDart _ _ (IsCrossingFreeDart.last_subdivideDart _ _),
          smoothedPerm_subdivideDart _ _ (IsCrossingFreeDart.last_addIsolatedCircle U₂_d),
          smoothedPerm_addIsolatedCircle]
    let Hsub : SameBaseCycles (Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc)
        (smoothedPerm U₂_d u.1)
        (smoothedPerm (((D₃.resolveLast false).resolveLast true).resolveLast false) u.1) :=
      ((((SameBaseCycles.refl (smoothedPerm U₂_d u.1)).subdivide b).subdivide b.castSucc).subdivide
        (Fin.last (m + 1))).ofEq hp_sub.symm
    let Hiso : SameBasePlusBigon (Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc)
        (Fin.last m).castSucc.castSucc
        (smoothedPerm U₂_d u.1)
        (smoothedPerm (((D₃.resolveLast true).resolveLast true).resolveLast false) u.1) :=
      (((SameBasePlusBigon.ofLift (smoothedPerm U₂_d u.1)).subdivideBigon (Fin.last m)
        (cycleMin_liftFinPerm_last _)).subdivideBigon (Fin.last (m + 1))
        (by rw [cycleMin_subdividePerm_last, cycleMin_liftFinPerm_last])).ofEq hp_iso.symm
    have hinter := sameBasePlusBigon_intertwines_bigonSplit h t Hsub Hiso b
      (D₃.dartA (Fin.last (n + 2)))
      (D₃.dartB (Fin.last (n + 2)))
      (D₃.dart_ne (Fin.last (n + 2)))
      (smoothedPerm_resolveLast3_lastSwap D₃ false true u.1)
      ((cycleRepOf_congr_arg _ hA_C).trans (Hsub.baseRep_cycleRepOf b).symm)
      ((cycleRepOf_congr_arg _ hB_C).trans (Subtype.ext (by
        refine (cycleMin_congr_perm hp_sub _).trans ?_
        rw [cycleMin_subdividePerm_castSucc, cycleMin_subdividePerm_castSucc,
            cycleMin_subdividePerm_last]; rfl)))
      (Or.inl ⟨(cycleRepOf_congr_arg _ hA_C).trans (Hiso.baseRep_cycleRepOf b).symm,
        (cycleRepOf_congr_arg _ hB_C).trans (Subtype.ext Hiso.hmin_iso)⟩)
      (g u)
    have hite :
        Hiso.stateBackEquiv R (fun idx => ((outerCircleSplitNatMap αXh_C).f k g idx) u) =
          Hiso.stateBackEquiv R (fun idx =>
            if idx.down = 0 then
              circleFrobeniusMul h t (cycleRepOf (smoothedPerm U₂_d u.1) b) ⟨-h, 1⟩ (g u)
            else g u) := by
      congr 1; funext idx
      change (if idx.down = 0 then (αXh_C.f k) g else g) u =
        if idx.down = 0 then ((αXh_C.f k) g) u else g u
      by_cases h0' : idx.down = 0 <;> simp [h0']
    exact hite.trans hinter.symm
  have iC_11 : ∀ k, (E₁₁₁.equiv k).toLinearMap.comp (s_w1.f k) =
      (eC_11.f k).comp (E₁₁₀.equiv k).toLinearMap :=
    pullbackNatChainMap_intertwines E₁₁₀ E₁₁₁ eC_11
  let hAB_0 := resolveLast2_square_comm R h t (D₃.resolveLast false)
  let hAB_1 := resolveLast2_square_comm R h t (D₃.resolveLast true)
  let hAC_0 := resolveLast3_faceAC_comm R h t D₃ false
  let hAC_1 := resolveLast3_faceAC_comm R h t D₃ true
  let hBC_0 := resolveLast3_faceBC_comm R h t D₃ false
  let hBC_1 := resolveLast3_faceBC_comm R h t D₃ true
  let hsq₁ := transportSquare_comm E₀₀₀ E₁₀₀ E₀₁₀ E₁₁₀ hAB_0 iA_00 iA_10 iB_00 iB_10
  let hsq₂ := transportSquare_comm E₀₀₀ E₁₀₀ E₀₀₁ E₁₀₁ hAC_0 iA_00 iA_01 iC_00 iC_10
  let hsq_top := transportSquare_comm E₀₀₁ E₁₀₁ E₀₁₁ E₁₁₁ hAB_1 iA_01 iA_11 iB_01 iB_11
  let hsq_c1 := transportSquare_comm E₀₁₀ E₁₁₀ E₀₁₁ E₁₁₁ hAC_1 iA_10 iA_11 iC_01 iC_11
  let E_cube := threeStepCone_transportIso
    E₀₀₀ E₁₀₀ E₀₁₀ E₁₁₀ E₀₀₁ E₁₀₁ E₀₁₁ E₁₁₁
    eA_00 eA_10 eA_01 eA_11 eB_00 eB_10 eB_01 eB_11 eC_00 eC_10 eC_01 eC_11
    hAB_0 hAB_1 hAC_0 hAC_1 hBC_0 hBC_1
    u₁ m₂₁ m₂₂ (outerCircleMergeNatMap αX)
    u₂ m₁₁ (outerCircleSplitNatMap αXh_B) s_w2
    u₂ m₁₂ (outerCircleSplitNatMap αXh_C) s_w1
    iA_00 iA_10 iA_01 iA_11 iB_00 iB_10 iB_01 iB_11 iC_00 iC_10 iC_01 iC_11
  let E_sdr := r3ThreeCubeBigon_general_sdr u₁ u₂ m₁₁ m₂₁ m₁₂ m₂₂
    αX αXh_B αXh_C s_w1 s_w2 hsq₁ hsq₂ hsq_top hsq_c1
    (cubeSquare_comm_of_faces _ _ _ _ _ _ _ _ _ _ _ _
      hsq₁ hsq_top hsq₂ hsq_c1
      (transportSquare_comm E₀₀₀ E₀₁₀ E₀₀₁ E₀₁₁ hBC_0 iB_00 iB_01 iC_00 iC_01)
      (transportSquare_comm E₁₀₀ E₁₁₀ E₁₀₁ E₁₁₁ hBC_1 iB_10 iB_11 iC_10 iC_11))
  exact ⟨hsq₁, hsq₂,
    ⟨(NatStrongDR.ofIso ((diagramThreeStepConeIso R h t D₃).symm.trans E_cube.symm)).trans E_sdr⟩⟩

/-- Symmetry of `permSwapValidSaddle` evaluation under swapping `(da, db) ↔ (db, da)`. -/
theorem permSwapValidSaddle_comm_eval {R : Type*} [CommRing R] (h t : R)
    {m : ℕ} (π π' : Equiv.Perm (Fin m)) (da db : Fin m)
    (hdab : da ≠ db) (hxy : π' = π * Equiv.swap da db) (hyx : π' = π * Equiv.swap db da) :
    (permSwapValidSaddle π π' da db hdab hxy).toPlanarSaddleEdge.eval h t =
      (permSwapValidSaddle π π' db da hdab.symm hyx).toPlanarSaddleEdge.eval h t := by
  by_cases hsame : cycleRepOf π da = cycleRepOf π db
  · have h1 := permSwapEdge_sameSaddle_split π π' da db hdab hxy hsame
      (cycleRepOf π da) (cycleRepOf π' da) (cycleRepOf π' db) rfl (Or.inl ⟨rfl, rfl⟩)
    have h2 := permSwapEdge_sameSaddle_split π π' db da hdab.symm hyx hsame.symm
      (cycleRepOf π da) (cycleRepOf π' da) (cycleRepOf π' db) hsame (Or.inr ⟨rfl, rfl⟩)
    rw [h1.eval_eq h t, h2.eval_eq h t]
  · have h1 := permSwapEdge_sameSaddle_merge π π' da db hdab hxy hsame
      (cycleRepOf π da) (cycleRepOf π db) (cycleRepOf π' da) (Or.inl ⟨rfl, rfl⟩) rfl
    have hb_not : db ∉ permOrbit π da := fun hb =>
      hsame ((cycleRepOf_eq_iff π da db).mpr (permOrbit_eq_of_mem hb).symm)
    have hm := hxy ▸ permOrbit_mul_swap_merge π da db hb_not
    have hout : cycleRepOf π' da = cycleRepOf π' db :=
      (cycleRepOf_eq_iff π' da db).mpr (hm.1.trans hm.2.symm)
    have h2 := permSwapEdge_sameSaddle_merge π π' db da hdab.symm hyx (Ne.symm hsame)
      (cycleRepOf π da) (cycleRepOf π db) (cycleRepOf π' da) (Or.inr ⟨rfl, rfl⟩) hout
    rw [h1.eval_eq h t, h2.eval_eq h t]

private theorem diagramCongrIso_intertwines_disjointSwap_comm
    {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    {E₀ E'₀ E₁ E'₁ : CheckerboardLinkDiagram n m}
    (h0 : E₀ = E'₀) (h1 : E₁ = E'₁)
    (da db : Fin m) (hdab : da ≠ db)
    (hA : E₁.dartA = E₀.dartA) (hB : E₁.dartB = E₀.dartB)
    (hA' : E'₁.dartA = E'₀.dartA) (hB' : E'₁.dartB = E'₀.dartB)
    (hp : ∀ v, smoothedPerm E₁ v = smoothedPerm E₀ v * Equiv.swap da db)
    (hp' : ∀ v, smoothedPerm E'₁ v = smoothedPerm E'₀ v * Equiv.swap db da) (k : ℕ) :
    ((diagramCongrIso R h t h1).equiv k).toLinearMap.comp
        ((disjointSwapChainMap R h t E₀ E₁ da db hdab hA hB hp).f k) =
      ((disjointSwapChainMap R h t E'₀ E'₁ db da hdab.symm hA' hB' hp').f k).comp
        ((diagramCongrIso R h t h0).equiv k).toLinearMap := by
  subst h0; subst h1
  refine LinearMap.ext (fun x => funext (fun v => ?_))
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, diagramCongrIso,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, disjointSwapChainMap, castPermState]
  have heq := permSwapValidSaddle_comm_eval h t
    (smoothedPerm E₀ v.1) (smoothedPerm E₁ v.1) da db hdab (hp v.1) (hp' v.1)
  exact LinearMap.congr_fun heq (x v)

/-- **General `(n + 3)`-Crossing Reidemeister Move III Chain-Homotopy Equivalence
(`diagram_reidemeister3_braid_natChainHomotopyEquiv`)**:
for *every* `n`-crossing diagram `D : CheckerboardLinkDiagram n m` and any three pairwise distinct
crossing-free darts `a, b, c : Fin m`, the compiled Khovanov cochain complexes of the left and right
3-strand braids `D.r3BraidLeft a b c` (`σ₁ σ₂ σ₁`) and `D.r3BraidRight a b c` (`σ₂ σ₁ σ₂`) are
`R`-linearly **chain-homotopy equivalent across all cohomological degrees `ℕ`** (with zero degree
shift!) over *every* commutative ring `R` and arbitrary deformed Bar-Natan Frobenius parameters
`h, t : R`. -/
def diagram_reidemeister3_braid_natChainHomotopyEquiv
    {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    NatChainHomotopyEquiv
      ((D.r3BraidLeft a b c hab hac hbc ha hb hc).toNatCochainComplex R h t)
      ((D.r3BraidRight a b c hab hac hbc ha hb hc).toNatCochainComplex R h t) := by
  have hL := r3BraidLeft_to_reduced5_sdr R h t D a b c hab hac hbc ha hb hc
  have hR := r3BraidLeft_to_reduced5_sdr R h t D c b a hbc.symm hac.symm hab.symm hc hb ha
  let hsqL₁ := Classical.choose hL
  let hsqL₂ := Classical.choose (Classical.choose_spec hL)
  let sdrL := Classical.choice (Classical.choose_spec (Classical.choose_spec hL))
  let hsqR₁ := Classical.choose hR
  let hsqR₂ := Classical.choose (Classical.choose_spec hR)
  let sdrR := Classical.choice (Classical.choose_spec (Classical.choose_spec hR))
  let e_swap := r3Reduced5SwapIso
    (r3Map_u1 R h t D b c hbc hb hc)
    (r3Map_u2 R h t D a b hab ha hb)
    (r3Map_m11 R h t D a b c hab hac hbc ha hb hc)
    (r3Map_m21 R h t D a b c hbc hb hc)
    (r3Map_m12 R h t D a b c hab ha hb)
    (r3Map_m22 R h t D a b c hab hac hbc ha hb hc)
    hsqL₁ hsqL₂
  have hU2 : D.saddleSwap a b = D.saddleSwap b a := D.saddleSwap_comm a b
  have hU1 : D.saddleSwap b c = D.saddleSwap c b := D.saddleSwap_comm b c
  have hW2 : (D.saddleSwap b c).saddleSwap a b = (D.saddleSwap c b).saddleSwap b a := by
    rw [hU1, CheckerboardLinkDiagram.saddleSwap_comm _ a b]
  have hW1 : (D.saddleSwap a b).saddleSwap b c = (D.saddleSwap b a).saddleSwap c b := by
    rw [hU2, CheckerboardLinkDiagram.saddleSwap_comm _ b c]
  let e_congr := r3Reduced5Complex_congrIso
    (diagramCongrIso R h t (rfl : D = D))
    (diagramCongrIso R h t hU2)
    (diagramCongrIso R h t hU1)
    (diagramCongrIso R h t hW2)
    (diagramCongrIso R h t hW1)
    (r3Map_u2 R h t D a b hab ha hb)
    (r3Map_u1 R h t D b c hbc hb hc)
    (r3Map_m22 R h t D a b c hab hac hbc ha hb hc)
    (r3Map_m12 R h t D a b c hab ha hb)
    (r3Map_m21 R h t D a b c hbc hb hc)
    (r3Map_m11 R h t D a b c hab hac hbc ha hb hc)
    (fun k => (hsqL₂ k).symm) (fun k => (hsqL₁ k).symm)
    (r3Map_u1 R h t D b a hab.symm hb ha)
    (r3Map_u2 R h t D c b hbc.symm hc hb)
    (r3Map_m11 R h t D c b a hbc.symm hac.symm hab.symm hc hb ha)
    (r3Map_m21 R h t D c b a hab.symm hb ha)
    (r3Map_m12 R h t D c b a hbc.symm hc hb)
    (r3Map_m22 R h t D c b a hbc.symm hac.symm hab.symm hc hb ha)
    hsqR₁ hsqR₂
    (diagramCongrIso_intertwines_disjointSwap_comm R h t (rfl : D = D) hU2 a b hab rfl rfl rfl rfl _ _)
    (diagramCongrIso_intertwines_disjointSwap_comm R h t (rfl : D = D) hU1 b c hbc rfl rfl rfl rfl _ _)
    (diagramCongrIso_intertwines_disjointSwap_comm R h t hU2 hW2 a c hac rfl rfl rfl rfl _ _)
    (diagramCongrIso_intertwines_disjointSwap_comm R h t hU1 hW2 a b hab rfl rfl rfl rfl _ _)
    (diagramCongrIso_intertwines_disjointSwap_comm R h t hU2 hW1 b c hbc rfl rfl rfl rfl _ _)
    (diagramCongrIso_intertwines_disjointSwap_comm R h t hU1 hW1 a c hac rfl rfl rfl rfl _ _)
  exact (sdrL.toNatChainHomotopyEquiv.trans (e_swap.trans e_congr).toNatChainHomotopyEquiv).trans
    sdrR.toNatChainHomotopyEquiv.symm

end ReidemeisterMoveThree

/-! ## Section 3: Unified Reidemeister I, II, III Summary & Concrete Multi-Crossing Hopf / Trefoil Instantiations -/

section UnifiedReidemeisterSummaryAndExamples

/-- **Master Reidemeister I, II, III Chain-Homotopy Invariance Theorem on Compiled Planar Link
Diagrams (`compiledPlanarLinkDiagram_reidemeister123_invariance_summary`)**:
packages all four general-`n` Reidemeister chain-homotopy equivalences over *every* commutative ring
`R` and arbitrary deformed Bar-Natan Frobenius parameters `h, t : R`:
1. **Reidemeister I (right curl, unshifted)**: `(D.r1RightCurl d₀) ≃_h D`.
2. **Reidemeister I (left curl, writhe-shifted `[+1]`)**: `(D.r1LeftCurl d₀) ≃_h D[-1]`.
3. **Reidemeister II (bigon poke, writhe-shifted `[+1]`)**: `(D.r2BigonPoke a b) ≃_h D[-1]`.
4. **Reidemeister III (3-strand braid, unshifted)**: `(D.r3BraidLeft a b c) ≃_h (D.r3BraidRight a b c)`. -/
theorem compiledPlanarLinkDiagram_reidemeister123_invariance_summary
    (R : Type u) [CommRing R] (h t : R) :
    (∀ {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀),
      Nonempty (NatChainHomotopyEquiv
        ((D.r1RightCurl d₀ hd₀).toNatCochainComplex R h t)
        (D.toNatCochainComplex R h t))) ∧
    (∀ {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀),
      Nonempty (NatChainHomotopyEquiv
        ((D.r1LeftCurl d₀ hd₀).toNatCochainComplex R h t)
        (shiftSuccNatComplex (D.toNatCochainComplex R h t)))) ∧
    (∀ {n m : ℕ} (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
        (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b),
      Nonempty (NatChainHomotopyEquiv
        ((D.r2BigonPoke a b hab ha hb).toNatCochainComplex R h t)
        (shiftSuccNatComplex (D.toNatCochainComplex R h t)))) ∧
    (∀ {n m : ℕ} (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
        (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c),
      Nonempty (NatChainHomotopyEquiv
        ((D.r3BraidLeft a b c hab hac hbc ha hb hc).toNatCochainComplex R h t)
        ((D.r3BraidRight a b c hab hac hbc ha hb hc).toNatCochainComplex R h t))) :=
  ⟨fun D d₀ hd₀ => ⟨diagram_reidemeister1_right_natChainHomotopyEquiv R h t D d₀ hd₀⟩,
   fun D d₀ hd₀ => ⟨diagram_reidemeister1_left_shifted_natChainHomotopyEquiv R h t D d₀ hd₀⟩,
   fun D a b hab ha hb =>
     ⟨diagram_reidemeister2_bigon_shifted_natChainHomotopyEquiv R h t D a b hab ha hb⟩,
   fun D a b c hab hac hbc ha hb hc =>
     ⟨diagram_reidemeister3_braid_natChainHomotopyEquiv R h t D a b c hab hac hbc ha hb hc⟩⟩

/-- Subdivided Hopf link diagram (`2` background crossings, `7` darts: `4, 5, 6` crossing-free) for
concrete multi-crossing (`n = 3, 4, 5`) Reidemeister I, II, and III instantiations. -/
def subdividedHopfDiagram : CheckerboardLinkDiagram 2 7 :=
  ((hopfLinkDiagram.subdivideDart 0).subdivideDart 1).subdivideDart 2

/-- Subdivided trefoil knot diagram (`3` background crossings, `9` darts: `6, 7, 8` crossing-free)
for concrete multi-crossing (`n = 4, 5, 6`) Reidemeister I, II, and III instantiations. -/
def subdividedTrefoilDiagram : CheckerboardLinkDiagram 3 9 :=
  ((trefoilKnotDiagram.subdivideDart 0).subdivideDart 1).subdivideDart 2

theorem subdividedHopf_freeDarts :
    IsCrossingFreeDart subdividedHopfDiagram 4 ∧
    IsCrossingFreeDart subdividedHopfDiagram 5 ∧
    IsCrossingFreeDart subdividedHopfDiagram 6 := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    (fin_cases i <;> decide)

theorem subdividedTrefoil_freeDarts :
    IsCrossingFreeDart subdividedTrefoilDiagram 6 ∧
    IsCrossingFreeDart subdividedTrefoilDiagram 7 ∧
    IsCrossingFreeDart subdividedTrefoilDiagram 8 := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    (fin_cases i <;> decide)

/-- Concrete `5`-crossing Hopf-link Reidemeister-III braid chain-homotopy equivalence over *every*
commutative ring `R` and arbitrary `h, t : R`. -/
def hopf5Crossing_reidemeister3_natChainHomotopyEquiv (R : Type u) [CommRing R] (h t : R) :
    NatChainHomotopyEquiv
      ((subdividedHopfDiagram.r3BraidLeft 4 5 6 (by decide) (by decide) (by decide)
        subdividedHopf_freeDarts.1 subdividedHopf_freeDarts.2.1
        subdividedHopf_freeDarts.2.2).toNatCochainComplex R h t)
      ((subdividedHopfDiagram.r3BraidRight 4 5 6 (by decide) (by decide) (by decide)
        subdividedHopf_freeDarts.1 subdividedHopf_freeDarts.2.1
        subdividedHopf_freeDarts.2.2).toNatCochainComplex R h t) :=
  diagram_reidemeister3_braid_natChainHomotopyEquiv R h t subdividedHopfDiagram 4 5 6
    (by decide) (by decide) (by decide)
    subdividedHopf_freeDarts.1 subdividedHopf_freeDarts.2.1 subdividedHopf_freeDarts.2.2

/-- Concrete `6`-crossing trefoil-knot Reidemeister-III braid chain-homotopy equivalence over *every*
commutative ring `R` and arbitrary `h, t : R`. -/
def trefoil6Crossing_reidemeister3_natChainHomotopyEquiv (R : Type u) [CommRing R] (h t : R) :
    NatChainHomotopyEquiv
      ((subdividedTrefoilDiagram.r3BraidLeft 6 7 8 (by decide) (by decide) (by decide)
        subdividedTrefoil_freeDarts.1 subdividedTrefoil_freeDarts.2.1
        subdividedTrefoil_freeDarts.2.2).toNatCochainComplex R h t)
      ((subdividedTrefoilDiagram.r3BraidRight 6 7 8 (by decide) (by decide) (by decide)
        subdividedTrefoil_freeDarts.1 subdividedTrefoil_freeDarts.2.1
        subdividedTrefoil_freeDarts.2.2).toNatCochainComplex R h t) :=
  diagram_reidemeister3_braid_natChainHomotopyEquiv R h t subdividedTrefoilDiagram 6 7 8
    (by decide) (by decide) (by decide)
    subdividedTrefoil_freeDarts.1 subdividedTrefoil_freeDarts.2.1 subdividedTrefoil_freeDarts.2.2

end UnifiedReidemeisterSummaryAndExamples

end

end TruthMines.SmoothPoincare4D
