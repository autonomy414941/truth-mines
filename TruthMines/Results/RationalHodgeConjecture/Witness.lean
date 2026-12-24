/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TruthMines.Core.Geometry.Hodge.ChernWeil.HolomorphicChernTypes
public import TruthMines.Core.NumberTheory.Transcendence.Geo.Betti.Chain
public import TruthMines.Results.RationalHodgeConjecture.Statement

/-!
# Witnesses, Period Calibration & Positive-Dimensional Checks for `RationalHodgeConjecture`

Machine-checked sanity, calibration, non-vacuity, and compatibility theorems (`0` incomplete
proofs) accompanying `TruthMines.Results.RationalHodgeConjecture.Statement`:

1. **Simplicial Face Identity & Boundary Square-Zero (`smoothSingularBoundary_comp_eq_zero`)**:
   Proves `simplexFaceMap (k + 1) j.succ (simplexFaceMap k i t) =
   simplexFaceMap (k + 1) i.castSucc (simplexFaceMap k j t)` for all `i ≤ j` in `Fin (k + 2)` and
   deduces `(smoothSingularBoundary k).comp (smoothSingularBoundary (k + 1)) = 0` on smooth
   singular `(k + 2)`-chains of every smooth manifold `M`.
2. **Compatibility with `Core` Holomorphic Chern Characters
   (`isHodgePPClass_bundleChernCharacterComponent`)**:
   Connects `TruthMines.Core.Geometry.Hodge.nativeHolomorphicChernTypes` directly to
   `IsHodgePPClass`, certifying that every finite-rank native holomorphic vector bundle on a
   compact Hausdorff complex subvariety `X ⊆ ℙ^N(ℂ)` has its degree-`2p` Chern character component
   in `IsHodgePPClass X n p`.
3. **Geometric Satisfiability, Non-Triviality & Full Verification on `ℙ⁰(ℂ)`**:
   - `isSmoothProjectiveVariety_p0` & `isIrreducibleProjectiveVariety_p0`: `ℙ⁰(ℂ)` (`N = 0, n = 0`)
     satisfies `IsSmoothProjectiveVariety` and `IsIrreducibleProjectiveVariety`.
   - `exists_nonzero_rational_hodge_class_p0`: exhibits a nonzero cohomology class `γ₁ ≠ 0` on
     `ℙ⁰(ℂ)` satisfying both `IsRationalDeRhamClass` and `IsHodgePPClass` (premise non-vacuity).
   - `exists_hodge_not_rational_class_p0` & `not_isRationalSupportedInCodimension_p0_I`: exhibits a
     Hodge `(0, 0)`-class `γ_I` (`value = i`) on `ℙ⁰(ℂ)` failing both `IsRationalDeRhamClass` and
     `IsRationalSupportedInCodimension` (period rationality non-triviality at `p = 0`).
   - `not_hasCodimensionAtLeast_p0_succ`: proves `¬ HasCodimensionAtLeast p0Set p0Set (p + 1)`.
   - `rationalHodgeConjecture_p0`: proves `IsRationalSupportedInCodimension` on `ℙ⁰(ℂ)` across all
     codimensions `p : ℕ`.
4. **Comparison Bridge to `Core` Singular Chains (`smoothToBettiChain_boundary`)**:
   Constructs the chain-level comparison homomorphism `smoothToBettiChain` from smooth singular
   `k`-chains to `TruthMines.Core.NumberTheory.Transcendence.Betti.chain ℤ M` and proves
   intertwining of `smoothSingularBoundary` with `(Betti.chain ℤ M).d`.
5. **Period Calibration & 1D Stokes (`simplexIntegral_eq_of_smooth_ext`,
   `chainIntegral_one_exteriorDerivative`, `chainIntegral_one_eq_of_deRhamClass_eq`)**:
   Proves that `simplexIntegral` is independent of the chosen smooth extension `Φ` off `Δ^k`, and
   proves the 1D Stokes identity `chainIntegral c (dη) = chainIntegral (∂c) η` calibrating face
   signs against `Core`'s `SmoothForm.exteriorDerivative`, yielding representative-independence of
   `1`-cycle periods.
6. **Positive-Dimensional (`N = 1, n = 1, p = 1`) Sanity Witnesses on `ℙ¹(ℂ)`**:
   - Constructs the two-chart complex manifold atlas `{p1Chart0, p1Chart1}` on `ℙ¹(ℂ)` with
     holomorphic transition `w ↦ w⁻¹`, proves connectedness, Zariski irreducibility
     (`isIrreducibleProjectiveVariety_p1`), and `isSmoothProjectiveVariety_p1`.
   - Proves exact codimension `1` of a point (`hasCodimensionAtLeast_p1Point`,
     `not_hasCodimensionAtLeast_p1_one`, `not_hasCodimensionAtLeast_p1Point_two`).
   - Constructs an explicit non-exact closed `(1, 1)`-form `p1ClosedForm` on `ℙ¹(ℂ)`
     (`p1HodgeClass_ne_zero`, `isHodgePPClass_p1HodgeClass`), proves exactness on the open
     complement `ℙ¹(ℂ) \ {[0 : 1]}` (`isExactOnOpen_p1ClosedForm_compl`), and exhibits an explicit
     smooth singular `2`-cycle `p1Cycle` with nonzero rational period
     `chainIntegral p1Cycle p1ClosedForm.val = ((1 : ℚ) : ℂ)` (checking period calibration on the
     fundamental cycle without formalizing `H_2(ℙ¹(ℂ), ℤ) ≅ ℤ`), plus full verification of
     `Claim.rationalHodgeConjecture` on `ℙ¹(ℂ)` for `p = 0` and all `p ≥ 2`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.RationalHodgeConjecture

open Set Filter Topology TopologicalSpace MeasureTheory Bundle
open TruthMines.Core.Geometry.Hodge
open scoped Manifold ContDiff LinearAlgebra.Projectivization BigOperators

/-! ## 1. Simplicial Face Identity and `∂_k ∘ ∂_{k+1} = 0` on Smooth Singular Chains -/

private theorem insertNth_const_apply {m : ℕ} (p : Fin (m + 1)) (x : ℝ) (f : Fin m → ℝ)
    (r : Fin (m + 1)) :
    (@Fin.insertNth m (fun _ => ℝ) p x f) r =
      if hlt : r.1 < p.1 then f ⟨r.1, by have := p.2; omega⟩
      else if heq : r.1 = p.1 then x
      else f ⟨r.1 - 1, by have := r.2; omega⟩ := by
  by_cases hlt : r.1 < p.1
  · simp only [hlt, ↓reduceDIte]
    let q : Fin m := ⟨r.1, by have := p.2; omega⟩
    change (@Fin.insertNth m (fun _ => ℝ) p x f) r = f q
    have hpq : p.succAbove q = r := by
      ext
      simp [Fin.succAbove, Fin.lt_def, q, hlt]
    rw [← hpq, Fin.insertNth_apply_succAbove]
  · simp only [hlt, ↓reduceDIte]
    by_cases heq : r.1 = p.1
    · simp only [heq, ↓reduceDIte]
      have hrp : r = p := Fin.ext heq
      rw [hrp, Fin.insertNth_apply_same]
    · simp only [heq, ↓reduceDIte]
      let q : Fin m := ⟨r.1 - 1, by have := r.2; omega⟩
      change (@Fin.insertNth m (fun _ => ℝ) p x f) r = f q
      have hpq : p.succAbove q = r := by
        ext
        have hnot : ¬(r.1 - 1 < p.1) := by omega
        simp [Fin.succAbove, Fin.lt_def, q, hnot]
        omega
      rw [← hpq, Fin.insertNth_apply_succAbove]

private theorem insertNth_const_comp_le {k : ℕ} (a b : Fin (k + 1)) (hab : a.1 ≤ b.1)
    (t : Fin k → ℝ) (r : Fin (k + 2)) :
    (@Fin.insertNth (k + 1) (fun _ => ℝ) b.succ 0
      (@Fin.insertNth k (fun _ => ℝ) a 0 t)) r =
    (@Fin.insertNth (k + 1) (fun _ => ℝ) a.castSucc 0
      (@Fin.insertNth k (fun _ => ℝ) b 0 t)) r := by
  have hb_val : (b.succ : Fin (k + 2)).1 = b.1 + 1 := rfl
  have ha_val : (a.castSucc : Fin (k + 2)).1 = a.1 := rfl
  by_cases hra : r.1 < a.1
  · have hrb1 : r.1 < (b.succ : Fin (k + 2)).1 := by omega
    have hra1 : r.1 < (a.castSucc : Fin (k + 2)).1 := hra
    have hrb0 : r.1 < b.1 := by omega
    have hlhs : (@Fin.insertNth (k + 1) (fun _ => ℝ) b.succ 0
        (@Fin.insertNth k (fun _ => ℝ) a 0 t)) r = t ⟨r.1, by have := a.2; omega⟩ := by
      rw [insertNth_const_apply]
      simp only [hrb1, ↓reduceDIte]
      rw [insertNth_const_apply]
      simp only [hra, ↓reduceDIte]
    have hrhs : (@Fin.insertNth (k + 1) (fun _ => ℝ) a.castSucc 0
        (@Fin.insertNth k (fun _ => ℝ) b 0 t)) r = t ⟨r.1, by have := a.2; omega⟩ := by
      rw [insertNth_const_apply]
      simp only [hra1, ↓reduceDIte]
      rw [insertNth_const_apply]
      simp only [hrb0, ↓reduceDIte]
    exact hlhs.trans hrhs.symm
  · by_cases hreqa : r.1 = a.1
    · have hrb1 : r.1 < (b.succ : Fin (k + 2)).1 := by omega
      have hreqa1 : r.1 = (a.castSucc : Fin (k + 2)).1 := hreqa
      have hlhs : (@Fin.insertNth (k + 1) (fun _ => ℝ) b.succ 0
          (@Fin.insertNth k (fun _ => ℝ) a 0 t)) r = 0 := by
        rw [insertNth_const_apply]
        simp only [hrb1, ↓reduceDIte]
        rw [insertNth_const_apply]
        simp [hreqa]
      have hrhs : (@Fin.insertNth (k + 1) (fun _ => ℝ) a.castSucc 0
          (@Fin.insertNth k (fun _ => ℝ) b 0 t)) r = 0 := by
        rw [insertNth_const_apply]
        simp [hreqa1]
      exact hlhs.trans hrhs.symm
    · by_cases hrb : r.1 < b.1 + 1
      · have hrb1 : r.1 < (b.succ : Fin (k + 2)).1 := hrb
        have hnra1 : ¬(r.1 < (a.castSucc : Fin (k + 2)).1) := hra
        have hnea1 : r.1 ≠ (a.castSucc : Fin (k + 2)).1 := hreqa
        have hrb0 : r.1 - 1 < b.1 := by omega
        have hlhs : (@Fin.insertNth (k + 1) (fun _ => ℝ) b.succ 0
            (@Fin.insertNth k (fun _ => ℝ) a 0 t)) r = t ⟨r.1 - 1, by have := b.2; omega⟩ := by
          rw [insertNth_const_apply]
          simp only [hrb1, ↓reduceDIte]
          rw [insertNth_const_apply]
          simp only [hra, hreqa, ↓reduceDIte]
        have hrhs : (@Fin.insertNth (k + 1) (fun _ => ℝ) a.castSucc 0
            (@Fin.insertNth k (fun _ => ℝ) b 0 t)) r = t ⟨r.1 - 1, by have := b.2; omega⟩ := by
          rw [insertNth_const_apply]
          simp only [hnra1, hnea1, ↓reduceDIte]
          rw [insertNth_const_apply]
          simp only [hrb0, ↓reduceDIte]
        exact hlhs.trans hrhs.symm
      · by_cases hreqb : r.1 = b.1 + 1
        · have hreqb1 : r.1 = (b.succ : Fin (k + 2)).1 := hreqb
          have hnra1 : ¬(r.1 < (a.castSucc : Fin (k + 2)).1) := hra
          have hnea1 : r.1 ≠ (a.castSucc : Fin (k + 2)).1 := hreqa
          have hreqb0 : r.1 - 1 = b.1 := by omega
          have hlhs : (@Fin.insertNth (k + 1) (fun _ => ℝ) b.succ 0
              (@Fin.insertNth k (fun _ => ℝ) a 0 t)) r = 0 := by
            rw [insertNth_const_apply]
            simp [hreqb1]
          have hrhs : (@Fin.insertNth (k + 1) (fun _ => ℝ) a.castSucc 0
              (@Fin.insertNth k (fun _ => ℝ) b 0 t)) r = 0 := by
            rw [insertNth_const_apply]
            simp only [hnra1, hnea1, ↓reduceDIte]
            rw [insertNth_const_apply]
            simp [hreqb0]
          exact hlhs.trans hrhs.symm
        · have hnrb1 : ¬(r.1 < (b.succ : Fin (k + 2)).1) := hrb
          have hneb1 : r.1 ≠ (b.succ : Fin (k + 2)).1 := hreqb
          have hnra1 : ¬(r.1 < (a.castSucc : Fin (k + 2)).1) := hra
          have hnea1 : r.1 ≠ (a.castSucc : Fin (k + 2)).1 := hreqa
          have hnra0 : ¬(r.1 - 1 < a.1) := by omega
          have hnea0 : r.1 - 1 ≠ a.1 := by omega
          have hnrb0 : ¬(r.1 - 1 < b.1) := by omega
          have hneb0 : r.1 - 1 ≠ b.1 := by omega
          have hlhs : (@Fin.insertNth (k + 1) (fun _ => ℝ) b.succ 0
              (@Fin.insertNth k (fun _ => ℝ) a 0 t)) r =
              t ⟨r.1 - 1 - 1, by have := r.2; omega⟩ := by
            rw [insertNth_const_apply]
            simp only [hnrb1, hneb1, ↓reduceDIte]
            rw [insertNth_const_apply]
            simp only [hnra0, hnea0, ↓reduceDIte]
          have hrhs : (@Fin.insertNth (k + 1) (fun _ => ℝ) a.castSucc 0
              (@Fin.insertNth k (fun _ => ℝ) b 0 t)) r =
              t ⟨r.1 - 1 - 1, by have := r.2; omega⟩ := by
            rw [insertNth_const_apply]
            simp only [hnra1, hnea1, ↓reduceDIte]
            rw [insertNth_const_apply]
            simp only [hnrb0, hneb0, ↓reduceDIte]
          exact hlhs.trans hrhs.symm

/-- Simplicial cosimplicial face identity `δ_{j+1} ∘ δ_i = δ_i ∘ δ_j` for `i ≤ j` in `Fin (k + 2)`. -/
theorem simplexFaceMap_comp_le {k : ℕ} {i j : Fin (k + 2)} (hij : i ≤ j) (t : Fin k → ℝ) :
    simplexFaceMap (k + 1) j.succ (simplexFaceMap k i t) =
      simplexFaceMap (k + 1) i.castSucc (simplexFaceMap k j t) := by
  revert hij
  refine Fin.cases ?_ ?_ i
  · intro _
    refine Fin.cases ?_ ?_ j
    · funext r
      simp only [simplexFaceMap, Fin.cases_zero, Fin.cases_succ, Fin.castSucc_zero]
      refine Fin.cases ?_ ?_ r
      · rw [insertNth_const_apply]
        simp
      · intro s
        rw [insertNth_const_apply]
        have hnot : ¬(s.1 + 1 < 0) := by omega
        have hne : s.1 + 1 ≠ 0 := by omega
        simp only [Fin.val_succ, Fin.val_zero, hnot, hne, ↓reduceDIte, Fin.cons_succ]
        rfl
    · intro m
      funext r
      simp only [simplexFaceMap, Fin.cases_zero, Fin.cases_succ, Fin.castSucc_zero]
      refine Fin.cases ?_ ?_ r
      · rw [insertNth_const_apply]
        have h0 : (0 : ℕ) < m.1 + 1 := by omega
        simp only [Fin.val_zero, Fin.val_succ, h0, ↓reduceDIte, Fin.cons_zero]
        change 1 - ∑ u : Fin k, t u = 1 - ∑ u : Fin (k + 1), (@Fin.insertNth k (fun _ => ℝ) m 0 t) u
        simp [Fin.sum_univ_succAbove _ m]
      · intro s
        simp only [Fin.cons_succ]
        rw [insertNth_const_apply, insertNth_const_apply]
        by_cases hlt : s.1 < m.1
        · have hlt' : s.1 + 1 < m.1 + 1 := by omega
          simp only [Fin.val_succ, hlt, hlt', ↓reduceDIte]
          have hcons : (@Fin.cons k (fun _ => ℝ) (1 - ∑ u : Fin k, t u) t) ⟨s.1 + 1, by omega⟩ =
              t ⟨s.1, by omega⟩ := by
            change (@Fin.cons k (fun _ => ℝ) (1 - ∑ u : Fin k, t u) t)
              (⟨s.1, by omega⟩ : Fin k).succ = t ⟨s.1, by omega⟩
            exact Fin.cons_succ _ _ _
          exact hcons
        · by_cases heq : s.1 = m.1
          · simp [Fin.val_succ, heq]
          · have hnot' : ¬(s.1 + 1 < m.1 + 1) := by omega
            have hne' : s.1 + 1 ≠ m.1 + 1 := by omega
            simp only [Fin.val_succ, hlt, hnot', heq, hne', ↓reduceDIte]
            have hidx : (⟨s.1 + 1 - 1, by have := s.2; omega⟩ : Fin (k + 1)) =
                (⟨s.1 - 1, by have := s.2; omega⟩ : Fin k).succ := by
              ext; dsimp; omega
            rw [hidx, Fin.cons_succ]
  · intro a
    refine Fin.cases ?_ ?_ j
    · intro h0
      exact False.elim (Nat.not_succ_le_zero a.1 (Fin.le_iff_val_le_val.mp h0))
    · intro b hab
      have hab' : a.1 ≤ b.1 :=
        Nat.le_of_succ_le_succ (Fin.le_iff_val_le_val.mp hab)
      funext r
      simp only [simplexFaceMap, Fin.cases_succ, Fin.castSucc_succ]
      exact insertNth_const_comp_le a b hab' t r

/-- Face-of-face identity on `SmoothSingularSimplex`: `(σ.face j.succ).face i =
(σ.face i.castSucc).face j` whenever `i ≤ j`. -/
theorem SmoothSingularSimplex.face_face_le {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ}
    (σ : SmoothSingularSimplex E M (k + 2)) {i j : Fin (k + 2)} (hij : i ≤ j) :
    (σ.face j.succ).face i = (σ.face i.castSucc).face j := by
  cases h1 : (σ.face j.succ).face i with
  | mk f1 e1 =>
    cases h2 : (σ.face i.castSucc).face j with
    | mk f2 e2 =>
      have hf : f1 = f2 := by
        funext t
        have ht1 : f1 t = σ.toFun ⟨simplexFaceMap (k + 1) j.succ (simplexFaceMap k i t.1),
            simplexFaceMap_mem j.succ (simplexFaceMap_mem i t.2)⟩ := by
          simpa [SmoothSingularSimplex.face] using
            congrFun (congrArg SmoothSingularSimplex.toFun h1.symm) t
        have ht2 : f2 t = σ.toFun ⟨simplexFaceMap (k + 1) i.castSucc (simplexFaceMap k j t.1),
            simplexFaceMap_mem i.castSucc (simplexFaceMap_mem j t.2)⟩ := by
          simpa [SmoothSingularSimplex.face] using
            congrFun (congrArg SmoothSingularSimplex.toFun h2.symm) t
        rw [ht1, ht2]
        congr 1
        exact Subtype.ext (simplexFaceMap_comp_le hij t.1)
      subst hf
      rfl

private def boundaryInvPair (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) :
    Fin (k + 3) × Fin (k + 2) :=
  if h : p.2.1 < p.1.1 then
    (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩)
  else
    (p.2.succ, ⟨p.1.1, by omega⟩)

/-- Boundary of a boundary vanishes (`∂_k ∘ ∂_{k+1} = 0`) on smooth singular `(k + 2)`-chains of
every smooth manifold `M`. -/
theorem smoothSingularBoundary_comp_eq_zero {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (k : ℕ) :
    (smoothSingularBoundary (E := E) (M := M) k).comp
      (smoothSingularBoundary (E := E) (M := M) (k + 1)) = 0 := by
  apply Finsupp.addHom_ext'
  intro σ
  apply AddMonoidHom.ext_int
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.zero_apply,
    Finsupp.singleAddHom_apply]
  have hstep1 :
      smoothSingularBoundary (E := E) (M := M) (k + 1) (Finsupp.single σ (1 : ℤ)) =
        ∑ x : Fin (k + 3), (-1 : ℤ) ^ (x : ℕ) • Finsupp.single (σ.face x) (1 : ℤ) := by
    unfold smoothSingularBoundary
    rw [Finsupp.liftAddHom_apply, Finsupp.sum_single_index (by simp), AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have hstep2 : ∀ τ : SmoothSingularSimplex E M (k + 1),
      smoothSingularBoundary (E := E) (M := M) k (Finsupp.single τ (1 : ℤ)) =
        ∑ y : Fin (k + 2), (-1 : ℤ) ^ (y : ℕ) • Finsupp.single (τ.face y) (1 : ℤ) := by
    intro τ
    unfold smoothSingularBoundary
    rw [Finsupp.liftAddHom_apply, Finsupp.sum_single_index (by simp), AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp
  rw [hstep1, map_sum]
  simp_rw [map_zsmul, hstep2]
  have hsum :
      (∑ x : Fin (k + 3), (-1 : ℤ) ^ (x : ℕ) •
        ∑ y : Fin (k + 2), (-1 : ℤ) ^ (y : ℕ) • Finsupp.single ((σ.face x).face y) (1 : ℤ)) =
      ∑ p : Fin (k + 3) × Fin (k + 2),
        ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) • Finsupp.single ((σ.face p.1).face p.2) (1 : ℤ) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, pow_add]
  rw [hsum]
  have hinv : ∀ p : Fin (k + 3) × Fin (k + 2), boundaryInvPair k (boundaryInvPair k p) = p := by
    rintro ⟨x, y⟩
    by_cases h1 : y.1 < x.1
    · have hp1 : boundaryInvPair k (x, y) = (y.castSucc, ⟨x.1 - 1, by omega⟩) := by
        simp [boundaryInvPair, h1]
      rw [hp1]
      have h2 : ¬((⟨x.1 - 1, by omega⟩ : Fin (k + 2)).1 < (y.castSucc : Fin (k + 3)).1) := by
        dsimp
        omega
      simp only [boundaryInvPair, h2, ↓reduceDIte]
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp))
    · have hp1 : boundaryInvPair k (x, y) = (y.succ, ⟨x.1, by omega⟩) := by
        simp [boundaryInvPair, h1]
      rw [hp1]
      have h2 : (⟨x.1, by omega⟩ : Fin (k + 2)).1 < (y.succ : Fin (k + 3)).1 := by
        dsimp
        omega
      simp only [boundaryInvPair, h2, ↓reduceDIte]
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  refine Finset.sum_involution (fun p _ => boundaryInvPair k p) ?_ ?_
    (fun _ _ => Finset.mem_univ _) (fun p _ => hinv p)
  · rintro ⟨x, y⟩ _
    by_cases h : y.1 < x.1
    · have hp : boundaryInvPair k (x, y) = (y.castSucc, ⟨x.1 - 1, by omega⟩) := by
        simp [boundaryInvPair, h]
      rw [hp]
      let z : Fin (k + 2) := ⟨x.1 - 1, by omega⟩
      change ((-1 : ℤ) ^ (x.1 + y.1)) • Finsupp.single ((σ.face x).face y) (1 : ℤ) +
        ((-1 : ℤ) ^ (y.1 + z.1)) • Finsupp.single ((σ.face y.castSucc).face z) (1 : ℤ) = 0
      have hyz : y ≤ z := Fin.le_iff_val_le_val.mpr (by dsimp [z]; omega)
      have hx_eq : z.succ = x := by ext; dsimp [z]; omega
      have hface : (σ.face x).face y = (σ.face y.castSucc).face z := by
        have hf := σ.face_face_le hyz
        rwa [hx_eq] at hf
      have hexp : x.1 + y.1 = (y.1 + z.1) + 1 := by dsimp [z]; omega
      rw [hface, hexp, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
    · have hp : boundaryInvPair k (x, y) = (y.succ, ⟨x.1, by omega⟩) := by
        simp [boundaryInvPair, h]
      rw [hp]
      let z : Fin (k + 2) := ⟨x.1, by omega⟩
      change ((-1 : ℤ) ^ (x.1 + y.1)) • Finsupp.single ((σ.face x).face y) (1 : ℤ) +
        ((-1 : ℤ) ^ ((y.1 + 1) + z.1)) • Finsupp.single ((σ.face y.succ).face z) (1 : ℤ) = 0
      have hzy : z ≤ y := Fin.le_iff_val_le_val.mpr (by dsimp [z]; omega)
      have hx_eq : z.castSucc = x := by ext; rfl
      have hface : (σ.face y.succ).face z = (σ.face x).face y := by
        have hf := σ.face_face_le hzy
        rwa [hx_eq] at hf
      have hexp : (y.1 + 1) + z.1 = (x.1 + y.1) + 1 := by dsimp [z]; omega
      rw [hface, hexp, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  · rintro ⟨x, y⟩ _ _ hfp
    by_cases h : y.1 < x.1
    · simp only [boundaryInvPair, h, ↓reduceDIte] at hfp
      have h1 := congrArg (fun q => q.1.1) hfp
      dsimp at h1
      omega
    · simp only [boundaryInvPair, h, ↓reduceDIte] at hfp
      have h1 := congrArg (fun q => q.1.1) hfp
      dsimp at h1
      omega

/-! ## 2. Compatibility with `Core` Holomorphic Vector-Bundle Chern Characters -/

/-- Every degree-`2p` Chern character component `bundleChernCharacterComponent V p` of a
finite-rank native holomorphic vector bundle `V` on a compact Hausdorff complex subvariety
`X ⊆ ℙ^N(ℂ)` satisfies `IsHodgePPClass X n p`. -/
theorem isHodgePPClass_bundleChernCharacterComponent {N n p : ℕ}
    (X : Set (ComplexProjectiveSpace N))
    [ChartedSpace (Fin n → ℂ) ↥X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ ↥X]
    [T2Space ↥X] [CompactSpace ↥X]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (V : ↥X → Type*)
    [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommMonoid (V x)] [∀ x, Module ℂ (V x)]
    [FiberBundle (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
    [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℂ, Fin n → ℂ)] :
    letI (x : ↥X) : AddCommGroup (V x) := Module.addCommMonoidToAddCommGroup ℂ
    letI (x : ↥X) : Module ℝ (V x) := Module.restrictScalars ℝ ℂ (V x)
    letI (x : ↥X) : IsScalarTower ℝ ℂ (V x) := IsScalarTower.restrictScalars ℝ ℂ (V x)
    letI : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ ↥X := isManifold_real_of_complex
    letI : VectorBundle ℝ (κ → ℂ) V := nativeVectorBundleRealification (V := V)
    letI : ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, Fin n → ℂ) := nativeSmoothBundleRealification
    IsHodgePPClass X n p (bundleChernCharacterComponent (E := Fin n → ℂ) (κ := κ) (V := V) p) := by
  simpa [IsHodgePPClass] using nativeHolomorphicChernTypes (Fin n → ℂ) ↥X κ V p

/-! ## 3. Concrete Witness `ℙ⁰(ℂ)` (`N = 0, n = 0`): Non-Vacuity, Exclusions & Full Verification -/

/-- `ℙ⁰(ℂ)` has a unique point `[1]`. -/
def p0Point : ComplexProjectiveSpace 0 :=
  Projectivization.mk ℂ (fun _ : Fin 1 => (1 : ℂ)) (fun h => one_ne_zero (congrFun h 0))

theorem complexProjectiveSpace_zero_eq_p0Point (x : ComplexProjectiveSpace 0) : x = p0Point := by
  induction x using Projectivization.ind with
  | h v hv =>
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i; exact h0)
    rw [p0Point, Projectivization.mk_eq_mk_iff']
    refine ⟨v 0, funext fun i => ?_⟩
    fin_cases i
    simp

instance instUniqueComplexProjectiveSpaceZero : Unique (ComplexProjectiveSpace 0) where
  default := p0Point
  uniq := complexProjectiveSpace_zero_eq_p0Point

/-- Full projective zero-space `X = ℙ⁰(ℂ)` as a subset of `ComplexProjectiveSpace 0`. -/
def p0Set : Set (ComplexProjectiveSpace 0) := Set.univ

instance instUniqueP0Subtype : Unique ↥p0Set where
  default := ⟨p0Point, trivial⟩
  uniq x := Subtype.ext (complexProjectiveSpace_zero_eq_p0Point x.1)

instance instConnectedSpaceP0Subtype : ConnectedSpace ↥p0Set where
  isPreconnected_univ := fun u v _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => by
    rw [Subsingleton.elim a ⟨p0Point, trivial⟩] at ha
    rw [Subsingleton.elim b ⟨p0Point, trivial⟩] at hb
    exact ⟨⟨p0Point, trivial⟩, trivial, ha.2, hb.2⟩
  toNonempty := ⟨⟨p0Point, trivial⟩⟩

/-- Canonical `0`-dimensional complex chart on `↥p0Set ≃ (Fin 0 → ℂ)`. -/
def p0Homeomorph : ↥p0Set ≃ₜ (Fin 0 → ℂ) where
  toFun _ := 0
  invFun _ := ⟨p0Point, trivial⟩
  left_inv x := Subsingleton.elim _ x
  right_inv y := Subsingleton.elim _ y
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

instance instChartedSpaceP0 : ChartedSpace (Fin 0 → ℂ) ↥p0Set :=
  p0Homeomorph.isOpenEmbedding.singletonChartedSpace

instance instIsManifoldComplexP0 : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ∞ ↥p0Set :=
  p0Homeomorph.isOpenEmbedding.isManifold_singleton

instance instIsManifoldRealP0 : IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ ↥p0Set :=
  isManifold_real_of_complex

local instance instAddCommGroupClosedFormsP0 (k : ℕ) :
    AddCommGroup ↥(closedForms (E := Fin 0 → ℂ) (M := ↥p0Set) k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm (Fin 0 → ℂ) ↥p0Set k)
    (closedForms (E := Fin 0 → ℂ) (M := ↥p0Set) k)

/-- `ℙ⁰(ℂ)` is an irreducible projective algebraic variety. -/
theorem isIrreducibleProjectiveVariety_p0 : IsIrreducibleProjectiveVariety p0Set := by
  refine ⟨⟨p0Point, trivial⟩, ⟨∅, fun _ h => False.elim h, ?_⟩, ?_⟩
  · ext x
    simp [p0Set, projectiveZeroLocus]
  · intro A B _ _ hsub
    rcases hsub (show p0Point ∈ p0Set from trivial) with hA | hB
    · left
      intro x _
      rwa [complexProjectiveSpace_zero_eq_p0Point x]
    · right
      intro x _
      rwa [complexProjectiveSpace_zero_eq_p0Point x]

/-- Positive geometric witness: `ℙ⁰(ℂ)` satisfies `IsSmoothProjectiveVariety p0Set 0`. -/
theorem isSmoothProjectiveVariety_p0 : IsSmoothProjectiveVariety p0Set 0 := by
  refine ⟨isIrreducibleProjectiveVariety_p0.2.1, inferInstance, inferInstance, ?_⟩
  intro x i _
  have hconst : (fun y : ↥p0Set => affineCoord i y.1) = fun _ => affineCoord i p0Point := by
    funext y
    rw [Subsingleton.elim y ⟨p0Point, trivial⟩]
  rw [hconst]
  refine ⟨contMDiffAt_const (c := affineCoord i p0Point),
    Set.univ, fun _ => ⟨p0Point, trivial⟩, isOpen_univ, trivial,
    contMDiffOn_const (c := (⟨p0Point, trivial⟩ : ↥p0Set)),
    Filter.Eventually.of_forall fun y => ⟨trivial, Subsingleton.elim _ y⟩⟩

/-- Codimension bound non-triviality: `p0Set = ℙ⁰(ℂ)` does not have codimension `≥ p + 1`. -/
theorem not_hasCodimensionAtLeast_p0_succ (p : ℕ) :
    ¬ HasCodimensionAtLeast p0Set p0Set (p + 1) := by
  rintro ⟨_, _, hchain⟩
  obtain ⟨V, _, hV, hstrict⟩ := hchain p0Set isIrreducibleProjectiveVariety_p0 Subset.rfl
  obtain ⟨y, hy0⟩ := (hV (0 : Fin (p + 1)).castSucc).1.1
  have hsub : V (0 : Fin (p + 1)).succ ⊆ V (0 : Fin (p + 1)).castSucc := by
    intro z _
    rwa [complexProjectiveSpace_zero_eq_p0Point z, ← complexProjectiveSpace_zero_eq_p0Point y]
  exact (hstrict 0).2 hsub

/-- Unique smooth singular `0`-simplex on `ℙ⁰(ℂ)`. -/
def p0ZeroSimplex : SmoothSingularSimplex (Fin 0 → ℂ) ↥p0Set 0 where
  toFun _ := ⟨p0Point, trivial⟩
  exists_smooth_ext :=
    ⟨Set.univ, fun _ => ⟨p0Point, trivial⟩, isOpen_univ, subset_univ _,
      contMDiffOn_const (c := (⟨p0Point, trivial⟩ : ↥p0Set)), fun _ => rfl⟩

theorem stdGeomSimplex_zero_eq_univ : stdGeomSimplex 0 = Set.univ := by
  ext t
  simp [stdGeomSimplex]

theorem simplexIntegral_p0_constantZeroForm (c : ℂ)
    (σ : SmoothSingularSimplex (Fin 0 → ℂ) ↥p0Set 0) :
    simplexIntegral σ (constantZeroForm (E := Fin 0 → ℂ) (M := ↥p0Set) c) = c := by
  unfold simplexIntegral
  have hval : ∀ t : Fin 0 → ℝ,
      (constantZeroForm (E := Fin 0 → ℂ) (M := ↥p0Set) c).field
        (Classical.choose (Classical.choose_spec σ.exists_smooth_ext) t)
        (fun i : Fin 0 => mfderiv 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, Fin 0 → ℂ)
          (Classical.choose (Classical.choose_spec σ.exists_smooth_ext)) t (Pi.single i (1 : ℝ))) =
        c :=
    fun _ => constantZeroForm_apply c _ _
  have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
    rw [Measure.real, MeasureTheory.volume_pi, Measure.pi_univ]
    simp
  simp_rw [hval, stdGeomSimplex_zero_eq_univ, Measure.restrict_univ, MeasureTheory.integral_const,
    hvol, one_smul]

/-- Premise non-vacuity: there exists a **nonzero** cohomology class `γ₁ ≠ 0` on `ℙ⁰(ℂ)` that is
simultaneously rational (`IsRationalDeRhamClass`) and Hodge `(0, 0)` (`IsHodgePPClass`). -/
theorem exists_nonzero_rational_hodge_class_p0 :
    ∃ γ : VarietyDeRhamCohomology p0Set 0 0,
      γ ≠ 0 ∧ IsRationalDeRhamClass p0Set 0 0 γ ∧ IsHodgePPClass p0Set 0 0 γ := by
  let α1 : ↥(closedForms (E := Fin 0 → ℂ) (M := ↥p0Set) 0) :=
    closedConstantZeroForm (E := Fin 0 → ℂ) (M := ↥p0Set) (1 : ℂ)
  refine ⟨deRhamClass α1, ?_, ?_, ?_⟩
  · intro hzero
    rw [← deRhamClass_zero (E := Fin 0 → ℂ) (M := ↥p0Set) 0, deRhamClass_eq_iff] at hzero
    have hα0 : α1 = 0 := sub_eq_zero.mp (by simpa [exactForms] using hzero)
    have hα0_val : α1.val = 0 := congrArg Subtype.val hα0
    have heval : α1.val.field ⟨p0Point, trivial⟩ Fin.elim0 =
        (0 : SmoothForm (Fin 0 → ℂ) ↥p0Set 0).field ⟨p0Point, trivial⟩ Fin.elim0 :=
      congrArg (fun β : SmoothForm (Fin 0 → ℂ) ↥p0Set 0 =>
        β.field ⟨p0Point, trivial⟩ Fin.elim0) hα0_val
    have h1 : α1.val.field ⟨p0Point, trivial⟩ Fin.elim0 = 1 := by
      rw [show α1.val = constantZeroForm (E := Fin 0 → ℂ) (M := ↥p0Set) 1 from
        closedConstantZeroForm_val 1, constantZeroForm_apply]
    have h0 : (0 : SmoothForm (Fin 0 → ℂ) ↥p0Set 0).field ⟨p0Point, trivial⟩ Fin.elim0 = 0 := rfl
    rw [h1, h0] at heval
    exact one_ne_zero heval
  · refine ⟨α1, rfl, fun c _ => ⟨c.sum fun _ m => (m : ℚ), ?_⟩⟩
    change chainIntegral c α1.val = ↑(c.sum fun _ m => (m : ℚ))
    unfold chainIntegral Finsupp.sum
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change ((c σ : ℤ) : ℂ) * simplexIntegral σ α1.val = ↑((c σ : ℚ))
    rw [closedConstantZeroForm_val, simplexIntegral_p0_constantZeroForm, mul_one, Rat.cast_intCast]
  · refine ⟨α1, ?_, rfl⟩
    rw [SmoothForm.hasHodgeType_iff_rotationCharacter]
    intro x v t
    rw [Subsingleton.elim (TorusHodge.rotateSlots (E := Fin 0 → ℂ) v t) v]
    simp [TorusHodge.Spectral.weight]

/-- Period-rationality non-triviality: the Hodge `(0, 0)`-class represented by the imaginary
constant `i ∈ ℂ` on `ℙ⁰(ℂ)` does **not** satisfy `IsRationalDeRhamClass`. -/
theorem exists_hodge_not_rational_class_p0 :
    ∃ γ : VarietyDeRhamCohomology p0Set 0 0,
      IsHodgePPClass p0Set 0 0 γ ∧ ¬ IsRationalDeRhamClass p0Set 0 0 γ := by
  let αI : ↥(closedForms (E := Fin 0 → ℂ) (M := ↥p0Set) (2 * 0)) :=
    closedConstantZeroForm (E := Fin 0 → ℂ) (M := ↥p0Set) Complex.I
  refine ⟨deRhamClass αI, ?_, ?_⟩
  · refine ⟨αI, ?_, rfl⟩
    rw [SmoothForm.hasHodgeType_iff_rotationCharacter]
    intro x v t
    rw [Subsingleton.elim (TorusHodge.rotateSlots (E := Fin 0 → ℂ) v t) v]
    simp [TorusHodge.Spectral.weight]
  · rintro ⟨α, hαeq, hrat⟩
    have hα : α = αI := by
      have hdiff : α - αI ∈ exactForms (E := Fin 0 → ℂ) (M := ↥p0Set) (2 * 0) :=
        (deRhamClass_eq_iff α αI).mp hαeq
      exact sub_eq_zero.mp (by simpa [exactForms] using hdiff)
    subst hα
    obtain ⟨q, hq⟩ := hrat (Finsupp.single p0ZeroSimplex (1 : ℤ)) trivial
    have hval : chainIntegral (Finsupp.single p0ZeroSimplex (1 : ℤ)) αI.val = Complex.I := by
      change (Finsupp.single p0ZeroSimplex (1 : ℤ)).sum
        (fun σ m => (m : ℂ) * simplexIntegral σ αI.val) = Complex.I
      rw [Finsupp.sum_single_index (by simp), Int.cast_one, one_mul,
        show αI.val = constantZeroForm (E := Fin 0 → ℂ) (M := ↥p0Set) Complex.I from
          closedConstantZeroForm_val Complex.I]
      exact simplexIntegral_p0_constantZeroForm Complex.I p0ZeroSimplex
    rw [hval] at hq
    have him := congrArg Complex.im hq
    simp at him

/-- Conclusion non-triviality at `p = 0`: the imaginary constant `(0, 0)`-class on `ℙ⁰(ℂ)` does
**not** satisfy `IsRationalSupportedInCodimension p0Set 0 0` (confirming `ℚ`-linearity of the
conclusion predicate even when `Z = X`). -/
theorem not_isRationalSupportedInCodimension_p0_I :
    ¬ IsRationalSupportedInCodimension p0Set 0 0
      (deRhamClass (closedConstantZeroForm (E := Fin 0 → ℂ) (M := ↥p0Set) Complex.I)) := by
  rintro ⟨⟨α, hαeq, hrat⟩, -⟩
  let αI : ↥(closedForms (E := Fin 0 → ℂ) (M := ↥p0Set) (2 * 0)) :=
    closedConstantZeroForm (E := Fin 0 → ℂ) (M := ↥p0Set) Complex.I
  have hα : α = αI := by
    have hdiff : α - αI ∈ exactForms (E := Fin 0 → ℂ) (M := ↥p0Set) (2 * 0) :=
      (deRhamClass_eq_iff α αI).mp hαeq
    exact sub_eq_zero.mp (by simpa [exactForms] using hdiff)
  subst hα
  obtain ⟨q, hq⟩ := hrat (Finsupp.single p0ZeroSimplex (1 : ℤ)) trivial
  have hval : chainIntegral (Finsupp.single p0ZeroSimplex (1 : ℤ)) αI.val = Complex.I := by
    change (Finsupp.single p0ZeroSimplex (1 : ℤ)).sum
      (fun σ m => (m : ℂ) * simplexIntegral σ αI.val) = Complex.I
    rw [Finsupp.sum_single_index (by simp), Int.cast_one, one_mul,
      show αI.val = constantZeroForm (E := Fin 0 → ℂ) (M := ↥p0Set) Complex.I from
        closedConstantZeroForm_val Complex.I]
    exact simplexIntegral_p0_constantZeroForm Complex.I p0ZeroSimplex
  rw [hval] at hq
  have him := congrArg Complex.im hq
  simp at him

/-- Full verification of `Claim.rationalHodgeConjecture` on `X = ℙ⁰(ℂ)` across all codimensions
`p : ℕ`. -/
theorem rationalHodgeConjecture_p0 (p : ℕ)
    (γ : VarietyDeRhamCohomology p0Set 0 (2 * p))
    (hrat : IsRationalDeRhamClass p0Set 0 p γ)
    (hhodge : IsHodgePPClass p0Set 0 p γ) :
    IsRationalSupportedInCodimension p0Set 0 p γ := by
  refine ⟨hrat, ?_⟩
  rcases hhodge with ⟨α, _, rfl⟩
  cases p with
  | zero =>
    have hcodim : HasCodimensionAtLeast p0Set p0Set 0 :=
      ⟨isIrreducibleProjectiveVariety_p0.2.1, Subset.rfl, fun W hW hWsub =>
        ⟨fun _ => W, rfl, fun _ => ⟨hW, hWsub⟩, fun r => Fin.elim0 r⟩⟩
    refine ⟨p0Set, hcodim, α, rfl, ?_⟩
    intro u
    exact False.elim (u.2 u.1.2)
  | succ m =>
    have hempty_alg : IsProjectiveAlgebraicSet (∅ : Set (ComplexProjectiveSpace 0)) := by
      refine ⟨{MvPolynomial.C (1 : ℂ)}, ?_, ?_⟩
      · intro F hF
        rw [mem_singleton_iff.mp hF]
        exact ⟨0, MvPolynomial.isHomogeneous_C _ _⟩
      · ext x
        simp only [mem_empty_iff_false, projectiveZeroLocus, Set.mem_ofPred_eq, false_iff]
        intro hall
        have h10 := hall (fun _ : Fin 1 => (1 : ℂ))
          (fun h => one_ne_zero (congrFun h 0))
          (complexProjectiveSpace_zero_eq_p0Point x).symm
          (MvPolynomial.C (1 : ℂ)) (mem_singleton _)
        simp at h10
    have hcodim : HasCodimensionAtLeast p0Set ∅ (m + 1) :=
      ⟨hempty_alg, empty_subset _, fun W hW hWsub =>
        False.elim (let ⟨w, hw⟩ := hW.1; hWsub hw)⟩
    refine ⟨∅, hcodim, α, rfl, ?_⟩
    let U : Opens ↥p0Set := complementOpen p0Set ∅ hcodim.1
    refine ⟨(0 : SmoothForm (Fin 0 → ℂ) U (2 * m + 1)), fun u => ?_⟩
    have hd0 : (0 : SmoothForm (Fin 0 → ℂ) U (2 * m + 1)).exteriorDerivative = 0 := by
      rw [← SmoothForm.exteriorDerivativeLinear_apply, map_zero]
    have hsub_const : (Subtype.val : U → ↥p0Set) = fun _ => (⟨p0Point, trivial⟩ : ↥p0Set) :=
      funext fun _ => Subsingleton.elim _ _
    have hmf0 : mfderiv 𝓘(ℝ, Fin 0 → ℂ) 𝓘(ℝ, Fin 0 → ℂ) (Subtype.val : U → ↥p0Set) u = 0 := by
      rw [hsub_const]
      exact mfderiv_const
    rw [hd0, hmf0]
    ext v
    change (0 : SmoothForm (Fin 0 → ℂ) U (2 * (m + 1))).field u v =
      α.val.field u.1 (fun _ => 0)
    have hrhs : α.val.field u.1 (fun _ => 0) = 0 := by
      let i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
      let i1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
      have hne : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
      exact (α.val.field u.1).map_eq_zero_of_eq (fun _ => 0) rfl hne
    rw [hrhs]
    rfl

/-! ## 4. Chain-Map Bridge to `Core` Singular Chains (`Betti.chain`) -/

section BettiChainBridge

open TruthMines.Core.NumberTheory.Transcendence

/-- Continuous coordinate projection from `Core`'s barycentric `k`-simplex
`Betti.simplex k ⊆ (Fin (k + 1) → ℝ)` onto `stdGeomSimplex k ⊆ (Fin k → ℝ)`, dropping the
`0`-th barycentric coordinate `w₀ = 1 - ∑_{i=0}^{k-1} w_{i+1}`. -/
def barycentricToStdSimplex (k : ℕ) : C(Betti.simplex k, stdGeomSimplex k) where
  toFun w := ⟨fun i : Fin k => w.1 i.succ,
    fun i => w.2.1 i.succ,
    by
      have hsum := w.2.2
      rw [Fin.sum_univ_succ] at hsum
      have hw0 : 0 ≤ w.1 0 := w.2.1 0
      linarith⟩
  continuous_toFun :=
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val).subtype_mk _

private theorem betti_face_apply_succAbove {k : ℕ} (j : Fin (k + 2)) (w : Betti.simplex k)
    (p : Fin (k + 1)) :
    (Betti.face j w).1 (j.succAbove p) = w.1 p := by
  change FunOnFinite.linearMap ℝ ℝ j.succAbove w.1 (j.succAbove p) = w.1 p
  rw [FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_single p
    (fun q hsub hqp =>
      False.elim (hqp (Fin.succAbove_right_injective (Finset.mem_filter.mp hsub).2)))
    (fun hp => False.elim (hp (by simp)))

private theorem betti_face_apply_self {k : ℕ} (j : Fin (k + 2)) (w : Betti.simplex k) :
    (Betti.face j w).1 j = 0 := by
  change FunOnFinite.linearMap ℝ ℝ j.succAbove w.1 j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  exact False.elim (Fin.succAbove_ne j p (Finset.mem_filter.mp hp).2)

/-- `barycentricToStdSimplex` intertwines `Core`'s barycentric face map `Betti.face j` with
`Statement.lean`'s affine face map `simplexFaceMap k j` for every `j : Fin (k + 2)`. -/
theorem barycentricToStdSimplex_face {k : ℕ} (j : Fin (k + 2)) (w : Betti.simplex k) :
    (barycentricToStdSimplex (k + 1) (Betti.face j w)).1 =
      simplexFaceMap k j (barycentricToStdSimplex k w).1 := by
  refine Fin.cases ?_ ?_ j
  · funext r
    have h0 : (Betti.face (0 : Fin (k + 2)) w).1 r.succ = w.1 r := by
      simpa [Fin.succAbove_zero] using betti_face_apply_succAbove (0 : Fin (k + 2)) w r
    change (Betti.face (0 : Fin (k + 2)) w).1 r.succ =
      simplexFaceMap k 0 (fun i : Fin k => w.1 i.succ) r
    rw [h0]
    refine Fin.cases ?_ ?_ r
    · simp only [simplexFaceMap, Fin.cases_zero, Fin.cons_zero]
      have hsum := w.2.2
      rw [Fin.sum_univ_succ] at hsum
      linarith
    · intro s
      simp [simplexFaceMap]
  · intro q
    funext r
    change (Betti.face q.succ w).1 r.succ =
      (@Fin.insertNth k (fun _ => ℝ) q 0 (fun i : Fin k => w.1 i.succ)) r
    by_cases hrq : r = q
    · subst hrq
      rw [betti_face_apply_self, Fin.insertNth_apply_same]
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hrq
      have hsucc : q.succ.succAbove s.succ = (q.succAbove s).succ := Fin.succ_succAbove_succ q s
      rw [← hsucc, betti_face_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- Underlying continuous singular `k`-simplex `C(Betti.simplex k, M)` of a smooth singular
`k`-simplex `σ`. -/
def SmoothSingularSimplex.toContinuousSimplex {E M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (σ : SmoothSingularSimplex E M k) : C(Betti.simplex k, M) where
  toFun w := σ.toFun (barycentricToStdSimplex k w)
  continuous_toFun := by
    obtain ⟨U, Φ, _, hUsub, hΦ, hΦeq⟩ := σ.exists_smooth_ext
    have hcontOn : ContinuousOn Φ (stdGeomSimplex k) := hΦ.continuousOn.mono hUsub
    have hcontSub : Continuous (fun t : stdGeomSimplex k => σ.toFun t) := by
      have heq : (fun t : stdGeomSimplex k => σ.toFun t) =
          (stdGeomSimplex k).domRestrict Φ := funext fun t => (hΦeq t).symm
      rw [heq]
      exact continuousOn_iff_continuous_domRestrict.mp hcontOn
    exact hcontSub.comp (barycentricToStdSimplex k).continuous

theorem SmoothSingularSimplex.toContinuousSimplex_face {E M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ}
    (σ : SmoothSingularSimplex E M (k + 1)) (j : Fin (k + 2)) :
    (σ.face j).toContinuousSimplex = σ.toContinuousSimplex.comp (Betti.face j) := by
  ext w
  change σ.toFun ⟨simplexFaceMap k j (barycentricToStdSimplex k w).1, _⟩ =
    σ.toFun (barycentricToStdSimplex (k + 1) (Betti.face j w))
  congr 1
  exact Subtype.ext (barycentricToStdSimplex_face j w).symm

/-- Comparison homomorphism from smooth singular `k`-chains `C_k^∞(M; ℤ)` to `Core`'s topological
singular chain group `(Betti.chain ℤ M).E (-k)`. -/
def smoothToBettiChain {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) :
    (SmoothSingularSimplex E M k →₀ ℤ) →+ (Betti.chain ℤ M).E (-(k : ℤ)) :=
  Finsupp.liftAddHom fun σ => Betti.chainGen k (by omega) σ.toContinuousSimplex

/-- `smoothToBettiChain` is a chain map: it intertwines `smoothSingularBoundary k` with `Core`'s
singular boundary differential `(Betti.chain ℤ M).d`. -/
theorem smoothToBettiChain_boundary {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (k : ℕ)
    (c : SmoothSingularSimplex E M (k + 1) →₀ ℤ) :
    (Betti.chain ℤ M).d (by omega : (-((k + 1 : ℕ) : ℤ)) + 1 = -(k : ℤ))
        (smoothToBettiChain (k + 1) c) =
      smoothToBettiChain k (smoothSingularBoundary k c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂
    rw [map_add, map_add, h₁, h₂, ← map_add, ← map_add]
  · intro σ m
    simp only [smoothToBettiChain, smoothSingularBoundary, Finsupp.liftAddHom_apply_single]
    rw [Betti.d_chainGen (by omega) (by omega), Betti.altSum, AddMonoidHom.finsetSum_apply,
      map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (-1 : ℤ) ^ (j : ℕ) •
        Betti.chainGen k (by omega) (σ.toContinuousSimplex.comp (Betti.face j)) m =
      (Finsupp.liftAddHom fun τ : SmoothSingularSimplex E M k =>
        Betti.chainGen k (by omega) τ.toContinuousSimplex)
        (((-1 : ℤ) ^ (j : ℕ) * m) • Finsupp.single (σ.face j) (1 : ℤ))
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.liftAddHom_apply_single,
      SmoothSingularSimplex.toContinuousSimplex_face, ← smul_eq_mul, map_zsmul]

end BettiChainBridge

/-! ## 5. Period Calibration: Extension-Independence of `simplexIntegral` and 1D Stokes -/

section PeriodCalibration

open IsManifold

private theorem mfderiv_model_eq_fderiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : E₁ → E₂} {t : E₁}
    (hf : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f t) (v : E₁) :
    mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f t v = fderiv ℝ f t v := by
  simp [mfderiv, hf, writtenInExtChartAt, chartAt_self_eq]
  rfl

/-- Open interior `Δ^k_∘ = { t ∈ ℝ^k | (∀ i, 0 < t_i) ∧ ∑_i t_i < 1 }` of `stdGeomSimplex k`. -/
def stdGeomSimplexInterior (k : ℕ) : Set (Fin k → ℝ) :=
  { t | (∀ i : Fin k, 0 < t i) ∧ (∑ i : Fin k, t i) < 1 }

private theorem isOpen_stdGeomSimplexInterior (k : ℕ) : IsOpen (stdGeomSimplexInterior k) := by
  unfold stdGeomSimplexInterior
  have h1 : IsOpen { t : Fin k → ℝ | ∀ i : Fin k, 0 < t i } := by
    have heq : { t : Fin k → ℝ | ∀ i : Fin k, 0 < t i } =
        ⋂ i : Fin k, { t : Fin k → ℝ | 0 < t i } := by
      ext t
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have h2 : IsOpen { t : Fin k → ℝ | (∑ i : Fin k, t i) < 1 } :=
    isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

private theorem stdGeomSimplexInterior_subset (k : ℕ) :
    stdGeomSimplexInterior k ⊆ stdGeomSimplex k :=
  fun _ ⟨hpos, hlt⟩ => ⟨fun i => (hpos i).le, hlt.le⟩

private theorem isCompact_stdGeomSimplex (k : ℕ) : IsCompact (stdGeomSimplex k) := by
  have hclosed : IsClosed (stdGeomSimplex k) := by
    have heq : stdGeomSimplex k =
        (⋂ i : Fin k, { t : Fin k → ℝ | 0 ≤ t i }) ∩
          { t : Fin k → ℝ | (∑ i : Fin k, t i) ≤ 1 } := by
      ext t
      simp [stdGeomSimplex]
    rw [heq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc : IsCompact (Set.Icc (0 : Fin k → ℝ) (fun _ => 1))).of_isClosed_subset
    hclosed ?_
  rintro t ⟨hnonneg, hsum⟩
  refine ⟨hnonneg, fun i => ?_⟩
  exact (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)).trans hsum

private theorem volume_stdGeomSimplex_diff_interior_succ (m : ℕ) :
    (volume : Measure (Fin (m + 1) → ℝ))
      (stdGeomSimplex (m + 1) \ stdGeomSimplexInterior (m + 1)) = 0 := by
  let projR (i : Fin (m + 1)) : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) i
  let Hcoord : Fin (m + 1) → Set (Fin (m + 1) → ℝ) :=
    fun i => ((projR i).ker : Set (Fin (m + 1) → ℝ))
  let Lsum : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin (m + 1), projR i
  let e0 : Fin (m + 1) → ℝ := Pi.single 0 (-1 : ℝ)
  let Hsum : Set (Fin (m + 1) → ℝ) := (fun t => t + e0) ⁻¹' (Lsum.ker : Set (Fin (m + 1) → ℝ))
  have hsub : stdGeomSimplex (m + 1) \ stdGeomSimplexInterior (m + 1) ⊆
      (⋃ i : Fin (m + 1), Hcoord i) ∪ Hsum := by
    rintro t ⟨⟨hnonneg, hle⟩, hnot⟩
    by_cases hall : ∀ i : Fin (m + 1), 0 < t i
    · right
      have hsumlt : ¬ (∑ i : Fin (m + 1), t i) < 1 := fun hlt => hnot ⟨hall, hlt⟩
      have hsumeq : (∑ i : Fin (m + 1), t i) = 1 := le_antisymm hle (not_lt.mp hsumlt)
      change Lsum (t + e0) = 0
      have he0 : Lsum e0 = -1 := by
        simp [Lsum, projR, e0, LinearMap.sum_apply]
      rw [map_add, he0]
      have hLsum : Lsum t = ∑ i : Fin (m + 1), t i := by simp [Lsum, projR, LinearMap.sum_apply]
      linarith
    · left
      rw [not_forall] at hall
      obtain ⟨i, hi⟩ := hall
      rw [not_lt] at hi
      exact mem_iUnion.mpr ⟨i, le_antisymm hi (hnonneg i)⟩
  have hcoord0 : ∀ i : Fin (m + 1), (volume : Measure (Fin (m + 1) → ℝ)) (Hcoord i) = 0 := by
    intro i
    refine Measure.addHaar_submodule volume (projR i).ker fun htop => ?_
    have hmem : Pi.single i (1 : ℝ) ∈ (projR i).ker := by
      rw [htop]
      trivial
    change (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) i = 0 at hmem
    simp at hmem
  have hsum0 : (volume : Measure (Fin (m + 1) → ℝ)) Hsum = 0 := by
    dsimp [Hsum]
    rw [measure_preimage_add_right]
    refine Measure.addHaar_submodule volume Lsum.ker fun htop => ?_
    have hmem : Pi.single (0 : Fin (m + 1)) (1 : ℝ) ∈ Lsum.ker := by
      rw [htop]
      trivial
    change Lsum (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) = 0 at hmem
    simp [Lsum, projR, LinearMap.sum_apply] at hmem
  refine measure_mono_null hsub (measure_union_null ?_ hsum0)
  exact measure_iUnion_null hcoord0

/-- **Extension-Independence of `simplexIntegral`**: `simplexIntegral σ α` gives the same value for
every open neighborhood `U ⊇ Δ^k` and smooth extension `Φ : ℝ^k → M` agreeing with `σ.toFun` on
`Δ^k`. -/
theorem simplexIntegral_eq_of_smooth_ext {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (σ : SmoothSingularSimplex E M k) (α : SmoothForm E M k)
    {U : Set (Fin k → ℝ)} {Φ : (Fin k → ℝ) → M}
    (_hUo : IsOpen U) (_hUsub : stdGeomSimplex k ⊆ U)
    (_hΦ : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ Φ U)
    (hΦeq : ∀ t : stdGeomSimplex k, Φ t.1 = σ.toFun t) :
    simplexIntegral σ α =
      ∫ t in stdGeomSimplex k,
        α.field (Φ t) (fun i : Fin k =>
          mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) Φ t (Pi.single i (1 : ℝ))) := by
  let Φ₀ : (Fin k → ℝ) → M := Classical.choose (Classical.choose_spec σ.exists_smooth_ext)
  have hΦ₀eq : ∀ t : stdGeomSimplex k, Φ₀ t.1 = σ.toFun t :=
    (Classical.choose_spec (Classical.choose_spec σ.exists_smooth_ext)).2.2.2
  change (∫ t in stdGeomSimplex k,
      α.field (Φ₀ t) (fun i : Fin k =>
        mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) Φ₀ t (Pi.single i (1 : ℝ)))) =
    ∫ t in stdGeomSimplex k,
      α.field (Φ t) (fun i : Fin k =>
        mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) Φ t (Pi.single i (1 : ℝ)))
  cases k with
  | zero =>
    congr 1
    funext t
    have ht : t ∈ stdGeomSimplex 0 := by simp [stdGeomSimplex_zero_eq_univ]
    have hpt : Φ₀ t = Φ t := (hΦ₀eq ⟨t, ht⟩).trans (hΦeq ⟨t, ht⟩).symm
    change α.field (Φ₀ t) _ = α.field (Φ t) _
    rw [hpt]
    congr 1
    exact Subsingleton.elim _ _
  | succ m =>
    have hae : ∀ᵐ t ∂(volume.restrict (stdGeomSimplex (m + 1))),
        t ∈ stdGeomSimplexInterior (m + 1) := by
      rw [ae_restrict_iff' (isCompact_stdGeomSimplex (m + 1)).isClosed.measurableSet]
      rw [eventually_iff_exists_mem]
      refine ⟨(stdGeomSimplex (m + 1) \ stdGeomSimplexInterior (m + 1))ᶜ,
        mem_ae_iff.mpr (by simpa using volume_stdGeomSimplex_diff_interior_succ m), ?_⟩
      intro t htc hts
      by_contra hnot
      exact htc ⟨hts, hnot⟩
    refine integral_congr_ae (hae.mono fun t ht => ?_)
    have hts : t ∈ stdGeomSimplex (m + 1) := stdGeomSimplexInterior_subset (m + 1) ht
    have hpt : Φ₀ t = Φ t := (hΦ₀eq ⟨t, hts⟩).trans (hΦeq ⟨t, hts⟩).symm
    have hev : Φ₀ =ᶠ[𝓝 t] Φ := by
      filter_upwards [(isOpen_stdGeomSimplexInterior (m + 1)).mem_nhds ht] with s hs
      have hss : s ∈ stdGeomSimplex (m + 1) := stdGeomSimplexInterior_subset (m + 1) hs
      exact (hΦ₀eq ⟨s, hss⟩).trans (hΦeq ⟨s, hss⟩).symm
    have hmf : mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, E) Φ₀ t =
        mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, E) Φ t := hev.mfderiv_eq
    change α.field (Φ₀ t) (fun i => mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, E) Φ₀ t (Pi.single i 1)) =
      α.field (Φ t) (fun i => mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, E) Φ t (Pi.single i 1))
    rw [hpt, hmf]

/-- Evaluation of `simplexIntegral` for a `0`-form `η` on a `0`-simplex `τ`: equals `η` at the
unique point `τ.toFun ⟨0, _⟩`. -/
theorem simplexIntegral_zero_apply {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (τ : SmoothSingularSimplex E M 0) (η : SmoothForm E M 0) :
    simplexIntegral τ η =
      η.field (τ.toFun ⟨0, ⟨fun i => Fin.elim0 i, by simp⟩⟩) 0 := by
  let pt0 : stdGeomSimplex 0 := ⟨0, ⟨fun i => Fin.elim0 i, by simp⟩⟩
  let Φ₀ : (Fin 0 → ℝ) → M := Classical.choose (Classical.choose_spec τ.exists_smooth_ext)
  have hΦ₀eq : ∀ t : stdGeomSimplex 0, Φ₀ t.1 = τ.toFun t :=
    (Classical.choose_spec (Classical.choose_spec τ.exists_smooth_ext)).2.2.2
  change (∫ t in stdGeomSimplex 0,
      η.field (Φ₀ t)
        (fun i : Fin 0 => mfderiv 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, E) Φ₀ t (Pi.single i (1 : ℝ)))) =
    η.field (τ.toFun pt0) 0
  have hval : ∀ t : Fin 0 → ℝ,
      η.field (Φ₀ t)
        (fun i : Fin 0 => mfderiv 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, E) Φ₀ t (Pi.single i (1 : ℝ))) =
      η.field (τ.toFun pt0) 0 := by
    intro t
    have ht0 : t = pt0.1 := Subsingleton.elim t pt0.1
    rw [ht0]
    have hpt : Φ₀ pt0.1 = τ.toFun pt0 := hΦ₀eq pt0
    change η.field (Φ₀ pt0.1) _ = η.field (τ.toFun pt0) 0
    rw [hpt]
    congr 1
    exact Subsingleton.elim _ _
  have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
    rw [Measure.real, MeasureTheory.volume_pi, Measure.pi_univ]
    simp
  simp_rw [hval, stdGeomSimplex_zero_eq_univ, Measure.restrict_univ, MeasureTheory.integral_const,
    hvol, one_smul]

/-- **1D Simplicial Stokes Theorem**: for every smooth `0`-form `η` and smooth singular `1`-simplex
`σ`, `∫_{Δ¹} σ^*(dη) = ∫_{∂_0 σ} η - ∫_{∂_1 σ} η`. -/
theorem simplexIntegral_one_exteriorDerivative {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (σ : SmoothSingularSimplex E M 1) (η : SmoothForm E M 0) :
    simplexIntegral σ η.exteriorDerivative =
      simplexIntegral (σ.face 0) η - simplexIntegral (σ.face 1) η := by
  obtain ⟨U, Φ, hUo, hUsub, hΦ, hΦeq⟩ := σ.exists_smooth_ext
  have h_ext : simplexIntegral σ η.exteriorDerivative =
      ∫ t in stdGeomSimplex 1,
        η.exteriorDerivative.field (Φ t)
          (fun i : Fin 1 => mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E) Φ t (Pi.single i (1 : ℝ))) :=
    simplexIntegral_eq_of_smooth_ext σ η.exteriorDerivative hUo hUsub hΦ hΦeq
  let emb : ℝ → (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hemb_smooth : ContDiff ℝ ∞ emb :=
    contDiff_pi.mpr fun _ => contDiff_id
  have hpre : emb ⁻¹' stdGeomSimplex 1 = Set.Icc (0 : ℝ) 1 := by
    ext s
    simp [emb, stdGeomSimplex]
  have hmp : MeasurePreserving emb volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have hint_eq :
      (∫ t in stdGeomSimplex 1,
        η.exteriorDerivative.field (Φ t)
          (fun i : Fin 1 => mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E) Φ t (Pi.single i (1 : ℝ)))) =
      ∫ s in Set.Icc (0 : ℝ) 1,
        η.exteriorDerivative.field (Φ (emb s))
          (fun i : Fin 1 => mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E) Φ (emb s) (Pi.single i (1 : ℝ))) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  let g : ℝ → ℂ := fun s => η.field (Φ (emb s)) 0
  let V : Set ℝ := emb ⁻¹' U
  have hIccV : Set.Icc (0 : ℝ) 1 ⊆ V := by
    rw [← hpre]
    exact preimage_mono hUsub
  let evalZeroCLM : (E [⋀^Fin 0]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)
  have hg_deriv : ∀ s ∈ V,
      ContDiffAt ℝ ∞ g s ∧
      deriv g s =
        η.exteriorDerivative.field (Φ (emb s))
          (fun i : Fin 1 => mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E) Φ (emb s) (Pi.single i (1 : ℝ))) := by
    intro s hs
    let t := emb s
    have htU : t ∈ U := hs
    let x : M := Φ t
    let ψ := chartAt E x
    have hx_src : x ∈ ψ.source := mem_chart_source E x
    have hΦ_at : ContMDiffAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E) ∞ Φ t :=
      (hΦ t htU).contMDiffAt (hUo.mem_nhds htU)
    have hψ_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ x :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hx_src
    have hcomp_t : ContDiffAt ℝ ∞ (ψ ∘ Φ) t :=
      contMDiffAt_iff_contDiffAt.mp (hψ_at.comp t hΦ_at)
    have hcomp_s : ContDiffAt ℝ ∞ ((ψ ∘ Φ) ∘ emb) s :=
      ContDiffAt.comp (g := ψ ∘ Φ) (f := emb) s hcomp_t hemb_smooth.contDiffAt
    have hy_tgt : ψ x ∈ ψ.target := ψ.map_source hx_src
    have hchart_at : ContDiffAt ℝ ∞ (chartForm η.field x) (ψ x) :=
      η.contDiffAt_chartForm x hy_tgt
    have heval_chart : ContDiffAt ℝ ∞ (fun y : E => evalZeroCLM (chartForm η.field x y)) (ψ x) :=
      evalZeroCLM.contDiff.contDiffAt.comp (ψ x) hchart_at
    have hloc_eq : g =ᶠ[𝓝 s]
        ((fun y : E => evalZeroCLM (chartForm η.field x y)) ∘ ((ψ ∘ Φ) ∘ emb)) := by
      have hsrc_nhds : ∀ᶠ r : ℝ in 𝓝 s, Φ (emb r) ∈ ψ.source :=
        (hΦ_at.continuousAt.comp (g := Φ) (f := emb) hemb_smooth.continuous.continuousAt).eventually
          (ψ.open_source.mem_nhds hx_src)
      filter_upwards [hsrc_nhds] with r hr
      change η.field (Φ (emb r)) 0 = η.field (ψ.symm (ψ (Φ (emb r)))) _
      rw [ψ.left_inv hr]
      congr 1
      exact Subsingleton.elim _ _
    have hg_smooth : ContDiffAt ℝ ∞ g s :=
      (ContDiffAt.comp (g := fun y : E => evalZeroCLM (chartForm η.field x y))
        (f := (ψ ∘ Φ) ∘ emb) s heval_chart hcomp_s).congr_of_eventuallyEq hloc_eq
    refine ⟨hg_smooth, ?_⟩
    rw [hloc_eq.deriv_eq]
    have hd1 : HasFDerivAt (chartForm η.field x) (fderiv ℝ (chartForm η.field x) (ψ x)) (ψ x) :=
      (hchart_at.differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasFDerivAt (fun y : E => evalZeroCLM (chartForm η.field x y))
        (evalZeroCLM.comp (fderiv ℝ (chartForm η.field x) (ψ x))) (ψ x) :=
      evalZeroCLM.hasFDerivAt.comp (ψ x) hd1
    let embCLM : ℝ →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    have hemb_deriv : HasDerivAt emb (Pi.single (0 : Fin 1) (1 : ℝ)) s := by
      have h1 : embCLM (1 : ℝ) = Pi.single (0 : Fin 1) (1 : ℝ) := by
        funext i
        rw [Fin.eq_zero i]
        simp [embCLM]
      have hfun : (embCLM : ℝ → Fin 1 → ℝ) = emb := by
        funext r i
        simp [embCLM, emb]
      rw [← h1, ← hfun]
      exact embCLM.hasDerivAt
    have hd3 : HasDerivAt ((ψ ∘ Φ) ∘ emb)
        (fderiv ℝ (ψ ∘ Φ) t (Pi.single (0 : Fin 1) (1 : ℝ))) s :=
      ((hcomp_t.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hemb_deriv)
    have hd_all : HasDerivAt ((fun y : E => evalZeroCLM (chartForm η.field x y)) ∘ ((ψ ∘ Φ) ∘ emb))
        ((evalZeroCLM.comp (fderiv ℝ (chartForm η.field x) (ψ x)))
          (fderiv ℝ (ψ ∘ Φ) t (Pi.single (0 : Fin 1) (1 : ℝ)))) s :=
      hd2.comp_hasDerivAt s hd3
    rw [hd_all.deriv]
    have hmf_comp :=
      mfderiv_comp t (hψ_at.mdifferentiableAt (by simp)) (hΦ_at.mdifferentiableAt (by simp))
    have hmf_apply :
        fderiv ℝ (ψ ∘ Φ) t (Pi.single (0 : Fin 1) (1 : ℝ)) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x
            (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E) Φ t (Pi.single (0 : Fin 1) (1 : ℝ))) := by
      rw [← mfderiv_model_eq_fderiv ((hψ_at.comp t hΦ_at).mdifferentiableAt (by simp))]
      exact DFunLike.congr_fun hmf_comp (Pi.single (0 : Fin 1) (1 : ℝ))
    let V1 : Fin 1 → E := fun i =>
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x
        (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E) Φ t (Pi.single i (1 : ℝ)))
    have hV1_0 : fderiv ℝ (ψ ∘ Φ) t (Pi.single (0 : Fin 1) (1 : ℝ)) = V1 0 := hmf_apply
    have hext_v1 :
        extDeriv (chartForm η.field x) (ψ x) V1 =
          (fderiv ℝ (chartForm η.field x) (ψ x) (V1 0)) 0 := by
      rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_one]
      have hpow : (-1 : ℤ) ^ ((0 : Fin 1) : ℕ) = 1 := rfl
      rw [hpow, one_smul]
      congr 1
      exact Subsingleton.elim _ _
    change (fderiv ℝ (chartForm η.field x) (ψ x) (fderiv ℝ (ψ ∘ Φ) t (Pi.single 0 1))) 0 =
      extDeriv (chartForm η.field x) (ψ x) V1
    rw [hext_v1, hV1_0]
  have hg_contDiffOn : ContDiffOn ℝ 1 g (Set.Icc (0 : ℝ) 1) :=
    fun s hs => ((hg_deriv s (hIccV hs)).1.of_le (by decide)).contDiffWithinAt
  have hIcc_eq_Ioc :
      (∫ s in Set.Icc (0 : ℝ) 1,
        η.exteriorDerivative.field (Φ (emb s))
          (fun i : Fin 1 => mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E) Φ (emb s) (Pi.single i (1 : ℝ)))) =
      ∫ s in (0 : ℝ)..1, deriv g s := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hs
    exact (hg_deriv s (hIccV hs)).2.symm
  rw [h_ext, hint_eq, hIcc_eq_Ioc,
    intervalIntegral.integral_deriv_of_contDiffOn_Icc hg_contDiffOn (zero_le_one' ℝ)]
  rw [simplexIntegral_zero_apply (σ.face 0) η, simplexIntegral_zero_apply (σ.face 1) η]
  have hf0 : (σ.face 0).toFun ⟨0, ⟨fun i => Fin.elim0 i, by simp⟩⟩ = Φ (emb 1) := by
    change σ.toFun ⟨simplexFaceMap 0 0 0, _⟩ = Φ (emb 1)
    have hpt : simplexFaceMap 0 0 (0 : Fin 0 → ℝ) = emb 1 := by
      funext i
      rw [Fin.eq_zero i]
      simp [simplexFaceMap, emb]
    rw [← hΦeq]
    exact congrArg Φ hpt
  have hf1 : (σ.face 1).toFun ⟨0, ⟨fun i => Fin.elim0 i, by simp⟩⟩ = Φ (emb 0) := by
    change σ.toFun ⟨simplexFaceMap 0 1 0, _⟩ = Φ (emb 0)
    have hpt : simplexFaceMap 0 1 (0 : Fin 0 → ℝ) = emb 0 := by
      funext i
      rw [Fin.eq_zero i]
      change Fin.cases (@Fin.cons 0 (fun _ => ℝ) (1 - ∑ r : Fin 0, (0 : Fin 0 → ℝ) r) 0)
        (fun j => @Fin.insertNth 0 (fun _ => ℝ) j (0 : ℝ) 0) ((0 : Fin 1).succ) 0 = emb 0 0
      rw [Fin.cases_succ]
      simp [emb]
    rw [← hΦeq]
    exact congrArg Φ hpt
  dsimp [g]
  rw [hf0, hf1]

theorem chainIntegral_zero {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ} (α : SmoothForm E M k) :
    chainIntegral (0 : SmoothSingularSimplex E M k →₀ ℤ) α = 0 := by
  simp [chainIntegral]

theorem chainIntegral_add {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (c₁ c₂ : SmoothSingularSimplex E M k →₀ ℤ) (α : SmoothForm E M k) :
    chainIntegral (c₁ + c₂) α = chainIntegral c₁ α + chainIntegral c₂ α := by
  unfold chainIntegral
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by push_cast; ring)

theorem chainIntegral_smul {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (m : ℤ) (c : SmoothSingularSimplex E M k →₀ ℤ) (α : SmoothForm E M k) :
    chainIntegral (m • c) α = (m : ℂ) * chainIntegral c α := by
  unfold chainIntegral
  rw [Finsupp.sum_smul_index' (by intro _; simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [smul_eq_mul, Int.cast_mul]
  ring

theorem chainIntegral_single {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (σ : SmoothSingularSimplex E M k) (m : ℤ) (α : SmoothForm E M k) :
    chainIntegral (Finsupp.single σ m) α = (m : ℂ) * simplexIntegral σ α := by
  unfold chainIntegral
  exact Finsupp.sum_single_index (by simp)

/-- **1D Chain Stokes Calibration**: `chainIntegral c (dη) = chainIntegral (∂c) η` for every smooth
`0`-form `η` and formal `1`-chain `c`, verifying sign compatibility between
`smoothSingularBoundary 0`, `simplexFaceMap 0`, `chainIntegral`, and `Core`'s
`SmoothForm.exteriorDerivative`. -/
theorem chainIntegral_one_exteriorDerivative {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (c : SmoothSingularSimplex E M 1 →₀ ℤ) (η : SmoothForm E M 0) :
    chainIntegral c η.exteriorDerivative = chainIntegral (smoothSingularBoundary 0 c) η := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp [chainIntegral_zero]
  · intro c₁ c₂ h₁ h₂
    rw [chainIntegral_add, h₁, h₂, map_add, chainIntegral_add]
  · intro σ m
    rw [chainIntegral_single, simplexIntegral_one_exteriorDerivative]
    have hbdry : smoothSingularBoundary 0 (Finsupp.single σ m) =
        m • Finsupp.single (σ.face 0) (1 : ℤ) + (-m) • Finsupp.single (σ.face 1) (1 : ℤ) := by
      unfold smoothSingularBoundary
      rw [Finsupp.liftAddHom_apply_single, AddMonoidHom.finsetSum_apply, Fin.sum_univ_two]
      simp [AddMonoidHom.mk'_apply]
    rw [hbdry, chainIntegral_add, chainIntegral_smul, chainIntegral_smul,
      chainIntegral_single, chainIntegral_single]
    push_cast
    ring

private theorem integrableOn_simplexPullback {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ}
    (σ : SmoothSingularSimplex E M k) (α : SmoothForm E M k) :
    IntegrableOn
      (fun t : Fin k → ℝ =>
        α.field (Classical.choose (Classical.choose_spec σ.exists_smooth_ext) t)
          (fun i : Fin k => mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E)
            (Classical.choose (Classical.choose_spec σ.exists_smooth_ext)) t (Pi.single i 1)))
      (stdGeomSimplex k) volume := by
  let U := Classical.choose σ.exists_smooth_ext
  let Φ := Classical.choose (Classical.choose_spec σ.exists_smooth_ext)
  obtain ⟨hUo, hUsub, hΦ, _⟩ := Classical.choose_spec (Classical.choose_spec σ.exists_smooth_ext)
  change IntegrableOn
    (fun t : Fin k → ℝ =>
      α.field (Φ t)
        (fun i : Fin k => mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) Φ t (Pi.single i (1 : ℝ))))
    (stdGeomSimplex k) volume
  refine (ContinuousOn.integrableOn_compact (isCompact_stdGeomSimplex k)) ?_
  intro t ht
  have htU : t ∈ U := hUsub ht
  let x : M := Φ t
  let ψ := chartAt E x
  have hx_src : x ∈ ψ.source := mem_chart_source E x
  have hy_tgt : ψ x ∈ ψ.target := ψ.map_source hx_src
  have hΦ_at : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ Φ t :=
    (hΦ t htU).contMDiffAt (hUo.mem_nhds htU)
  have hψ_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hx_src
  have hψΦ : ContDiffAt ℝ ∞ (ψ ∘ Φ) t :=
    contMDiffAt_iff_contDiffAt.mp (hψ_at.comp t hΦ_at)
  have hchart : ContinuousAt (chartForm α.field x) (ψ x) :=
    (α.contDiffAt_chartForm x hy_tgt).continuousAt
  have hA : ContinuousAt ((chartForm α.field x) ∘ (ψ ∘ Φ)) t :=
    ContinuousAt.comp (g := chartForm α.field x) (f := ψ ∘ Φ) hchart hψΦ.continuousAt
  have hV : ContinuousAt
      (fun s : Fin k → ℝ => fun i : Fin k => fderiv ℝ (ψ ∘ Φ) s (Pi.single i (1 : ℝ))) t := by
    rw [continuousAt_pi]
    intro i
    have hfderiv : ContinuousAt (fderiv ℝ (ψ ∘ Φ)) t :=
      (hψΦ.fderiv_right (m := 1) (by simp)).continuousAt
    exact hfderiv.clm_apply continuousAt_const
  have hF_cont : ContinuousAt
      (fun s : Fin k → ℝ =>
        (chartForm α.field x (ψ (Φ s)))
          (fun i : Fin k => fderiv ℝ (ψ ∘ Φ) s (Pi.single i (1 : ℝ)))) t := by
    have : ContinuousEval (E [⋀^Fin k]→L[ℝ] ℂ) (Fin k → E) ℂ :=
      ContinuousAlternatingMap.instContinuousEval (𝕜 := ℝ)
    exact ContinuousAt.comp
      (g := fun p : (E [⋀^Fin k]→L[ℝ] ℂ) × (Fin k → E) => p.1 p.2)
      (f := fun s : Fin k → ℝ =>
        (chartForm α.field x (ψ (Φ s)),
          fun i : Fin k => fderiv ℝ (ψ ∘ Φ) s (Pi.single i (1 : ℝ))))
      continuous_eval.continuousAt (hA.prodMk hV)
  have hev :
      (fun s : Fin k → ℝ =>
        (chartForm α.field x (ψ (Φ s)))
          (fun i : Fin k => fderiv ℝ (ψ ∘ Φ) s (Pi.single i (1 : ℝ)))) =ᶠ[𝓝 t]
      (fun s : Fin k → ℝ =>
        α.field (Φ s)
          (fun i : Fin k => mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) Φ s (Pi.single i (1 : ℝ)))) := by
    have hnhds_U : U ∈ 𝓝 t := hUo.mem_nhds htU
    have hnhds_src : ∀ᶠ s in 𝓝 t, Φ s ∈ ψ.source :=
      hΦ_at.continuousAt.eventually (ψ.open_source.mem_nhds hx_src)
    filter_upwards [hnhds_U, hnhds_src] with s hsU hs_src
    have hΦ_s : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ Φ s :=
      (hΦ s hsU).contMDiffAt (hUo.mem_nhds hsU)
    have hψ_s : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ (Φ s) :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hs_src
    have hψ_symm_s : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ.symm : E → M) (ψ (Φ s)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) (ψ.map_source hs_src)
    have hcomp1 :=
      mfderiv_comp s (hψ_s.mdifferentiableAt (by simp)) (hΦ_s.mdifferentiableAt (by simp))
    have hid_ev : (ψ.symm ∘ ψ : M → M) =ᶠ[𝓝 (Φ s)] id := by
      filter_upwards [ψ.open_source.mem_nhds hs_src] with z hz
      exact ψ.left_inv hz
    have hcomp2 := hid_ev.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    rw [mfderiv_comp (Φ s) (hψ_symm_s.mdifferentiableAt (by simp))
      (hψ_s.mdifferentiableAt (by simp)), mfderiv_id] at hcomp2
    change α.field (ψ.symm (ψ (Φ s)))
        (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ.symm : E → M) (ψ (Φ s))
          (fderiv ℝ (ψ ∘ Φ) s (Pi.single i (1 : ℝ)))) =
      α.field (Φ s) (fun i => mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) Φ s (Pi.single i (1 : ℝ)))
    rw [ψ.left_inv hs_src]
    congr 1
    funext i
    have hcomp1_i :
        fderiv ℝ (ψ ∘ Φ) s (Pi.single i (1 : ℝ)) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (Φ s)
            (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) Φ s (Pi.single i (1 : ℝ))) := by
      rw [← mfderiv_model_eq_fderiv ((hψ_s.comp s hΦ_s).mdifferentiableAt (by simp))]
      exact DFunLike.congr_fun hcomp1 (Pi.single i (1 : ℝ))
    rw [hcomp1_i]
    exact DFunLike.congr_fun hcomp2 (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) Φ s (Pi.single i (1 : ℝ)))
  exact (hF_cont.congr hev).continuousWithinAt

/-- Cohomology representative independence on smooth singular `1`-cycles: if `deRhamClass α₁ =
deRhamClass α₂` in `H¹_dR(M, ℂ)`, then `chainIntegral c α₁.val = chainIntegral c α₂.val` on every
smooth `1`-cycle `c`. -/
theorem chainIntegral_one_eq_of_deRhamClass_eq {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (α₁ α₂ : ↥(closedForms (E := E) (M := M) 1))
    (hcls : deRhamClass α₁ = deRhamClass α₂)
    (c : SmoothSingularSimplex E M 1 →₀ ℤ) (hcyc : IsSmoothSingularCycle 1 c) :
    chainIntegral c α₁.val = chainIntegral c α₂.val := by
  let _ : AddCommGroup ↥(closedForms (E := E) (M := M) 1) :=
    Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M 1) (closedForms (E := E) (M := M) 1)
  have hex : α₁ - α₂ ∈ exactForms (E := E) (M := M) 1 :=
    (deRhamClass_eq_iff α₁ α₂).mp hcls
  rcases hex with ⟨η, hη⟩
  have hval : (α₁.val - α₂.val) = η.exteriorDerivative :=
    (congrArg Subtype.val hη).symm
  have hlin : chainIntegral c α₁.val - chainIntegral c α₂.val =
      chainIntegral c (α₁.val - α₂.val) := by
    unfold chainIntegral Finsupp.sum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_sub]
    congr 1
    unfold simplexIntegral
    rw [← integral_sub (integrableOn_simplexPullback σ α₁.val)
      (integrableOn_simplexPullback σ α₂.val)]
    rfl
  apply sub_eq_zero.mp
  rw [hlin, hval, chainIntegral_one_exteriorDerivative]
  change chainIntegral (smoothSingularBoundary 0 c) η = 0
  have hcyc' : smoothSingularBoundary 0 c = 0 := hcyc
  rw [hcyc', chainIntegral_zero]

end PeriodCalibration

/-! ## 6. Positive-Dimensional Witnesses on `ℙ¹(ℂ)` (`N = 1, n = 1`) -/

section ProjectiveLineWitness

open IsManifold

/-- The complex projective line `ℙ¹(ℂ)` embedded as `Set.univ ⊆ ComplexProjectiveSpace 1`. -/
abbrev p1Set : Set (ComplexProjectiveSpace 1) := Set.univ

/-- Base point `[1 : 0] ∈ ℙ¹(ℂ)` (origin of `p1Chart0`). -/
def p1PointZero : ComplexProjectiveSpace 1 :=
  Projectivization.mk ℂ ![1, 0] (by intro h; exact one_ne_zero (congrFun h 0))

/-- Point at infinity `[0 : 1] ∈ ℙ¹(ℂ)` (origin of `p1Chart1`, complement of `p1Chart0`). -/
def p1PointInf : ComplexProjectiveSpace 1 :=
  Projectivization.mk ℂ ![0, 1] (by intro h; exact one_ne_zero (congrFun h 1))

theorem p1PointZero_ne_p1PointInf : p1PointZero ≠ p1PointInf := by
  intro h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ (![1, 0] : Fin 2 → ℂ) ![0, 1] _ _).mp h
  have h0 := congrFun ha 0
  simp at h0

theorem isOpen_inAffineChart {N : ℕ} (i : Fin (N + 1)) :
    IsOpen { x : ComplexProjectiveSpace N | inAffineChart i x } := by
  rw [isOpen_coinduced]
  exact (isOpen_ne.preimage (continuous_apply i)).preimage continuous_subtype_val

theorem continuousOn_affineCoord {N : ℕ} (i : Fin (N + 1)) :
    ContinuousOn (affineCoord i) { x : ComplexProjectiveSpace N | inAffineChart i x } := by
  rw [continuousOn_open_iff (isOpen_inAffineChart i)]
  intro W hWo
  rw [isOpen_coinduced]
  let Uraw : Set { v : Fin (N + 1) → ℂ // v ≠ 0 } := { v | v.1 i ≠ 0 }
  have hUraw : IsOpen Uraw :=
    (isOpen_ne.preimage (continuous_apply i)).preimage continuous_subtype_val
  let graw : { v : Fin (N + 1) → ℂ // v ≠ 0 } → (Fin N → ℂ) :=
    fun v j => v.1 (i.succAbove j) / v.1 i
  have hgraw : ContinuousOn graw Uraw :=
    continuousOn_pi.mpr fun j =>
      ContinuousOn.div
        ((continuous_apply (i.succAbove j)).comp continuous_subtype_val).continuousOn
        ((continuous_apply i).comp continuous_subtype_val).continuousOn
        (fun _ hv => hv)
  exact (continuousOn_open_iff hUraw).mp hgraw W hWo

/-- Inverse parameterization `ℂ¹ → ↥p1Set`, `w ↦ [1 : w₀]`, of standard affine chart `U_0`. -/
def p1Inv0 (w : Fin 1 → ℂ) : ↥p1Set :=
  ⟨Projectivization.mk ℂ ![1, w 0] (by intro h; exact one_ne_zero (congrFun h 0)), trivial⟩

/-- Inverse parameterization `ℂ¹ → ↥p1Set`, `w ↦ [w₀ : 1]`, of standard affine chart `U_1`. -/
def p1Inv1 (w : Fin 1 → ℂ) : ↥p1Set :=
  ⟨Projectivization.mk ℂ ![w 0, 1] (by intro h; exact one_ne_zero (congrFun h 1)), trivial⟩

theorem continuous_p1Inv0 : Continuous p1Inv0 := by
  refine Continuous.subtype_mk (continuous_coinduced_rng.comp ?_) _
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  refine Fin.cases ?_ ?_ k
  · simpa using (continuous_const : Continuous fun _ : Fin 1 → ℂ => (1 : ℂ))
  · intro j
    rw [Fin.eq_zero j]
    simpa using continuous_apply (0 : Fin 1)

theorem continuous_p1Inv1 : Continuous p1Inv1 := by
  refine Continuous.subtype_mk (continuous_coinduced_rng.comp ?_) _
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  refine Fin.cases ?_ ?_ k
  · simpa using continuous_apply (0 : Fin 1)
  · intro j
    rw [Fin.eq_zero j]
    simpa using (continuous_const : Continuous fun _ : Fin 1 → ℂ => (1 : ℂ))

/-- Standard inhomogeneous chart `U_0 = { [z₀ : z₁] | z₀ ≠ 0 } ≃ ℂ¹` (`[z₀ : z₁] ↦ z₁ / z₀`). -/
def p1Chart0 : OpenPartialHomeomorph ↥p1Set (Fin 1 → ℂ) where
  toFun y := affineCoord 0 y.1
  invFun := p1Inv0
  source := { y : ↥p1Set | inAffineChart 0 y.1 }
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := one_ne_zero
  left_inv' := by
    rintro ⟨x, _⟩ hx
    apply Subtype.ext
    induction x using Projectivization.ind with
    | h v hv =>
      have hv0 : v 0 ≠ 0 := hx
      have hc0 : affineCoord 0 (Projectivization.mk ℂ v hv) = fun _ => v 1 / v 0 :=
        funext fun j => by rw [Fin.eq_zero j]; rfl
      change (p1Inv0 (affineCoord 0 (Projectivization.mk ℂ v hv))).1 = Projectivization.mk ℂ v hv
      rw [hc0]
      unfold p1Inv0
      dsimp only
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (v 0)⁻¹ (inv_ne_zero hv0), ?_⟩
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [Units.smul_def, hv0]
      · intro j
        rw [Fin.eq_zero j]
        simp [Units.smul_def, div_eq_inv_mul]
  right_inv' := by
    intro w _
    funext j
    rw [Fin.eq_zero j]
    change (![1, w 0] : Fin 2 → ℂ) 1 / (![1, w 0] : Fin 2 → ℂ) 0 = w 0
    simp
  open_source := (isOpen_inAffineChart 0).preimage continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun :=
    (continuousOn_affineCoord 0).comp continuous_subtype_val.continuousOn (fun _ hy => hy)
  continuousOn_invFun := continuous_p1Inv0.continuousOn

/-- Standard inhomogeneous chart `U_1 = { [z₀ : z₁] | z₀ ≠ 0 } ≃ ℂ¹` (`[z₀ : z₁] ↦ z₀ / z₁`). -/
def p1Chart1 : OpenPartialHomeomorph ↥p1Set (Fin 1 → ℂ) where
  toFun y := affineCoord 1 y.1
  invFun := p1Inv1
  source := { y : ↥p1Set | inAffineChart 1 y.1 }
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := one_ne_zero
  left_inv' := by
    rintro ⟨x, _⟩ hx
    apply Subtype.ext
    induction x using Projectivization.ind with
    | h v hv =>
      have hv1 : v 1 ≠ 0 := hx
      have hc1 : affineCoord 1 (Projectivization.mk ℂ v hv) = fun _ => v 0 / v 1 :=
        funext fun j => by rw [Fin.eq_zero j]; rfl
      change (p1Inv1 (affineCoord 1 (Projectivization.mk ℂ v hv))).1 = Projectivization.mk ℂ v hv
      rw [hc1]
      unfold p1Inv1
      dsimp only
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (v 1)⁻¹ (inv_ne_zero hv1), ?_⟩
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [Units.smul_def, div_eq_inv_mul]
      · intro j
        rw [Fin.eq_zero j]
        simp [Units.smul_def, hv1]
  right_inv' := by
    intro w _
    funext j
    rw [Fin.eq_zero j]
    change (![w 0, 1] : Fin 2 → ℂ) 0 / (![w 0, 1] : Fin 2 → ℂ) 1 = w 0
    simp
  open_source := (isOpen_inAffineChart 1).preimage continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun :=
    (continuousOn_affineCoord 1).comp continuous_subtype_val.continuousOn (fun _ hy => hy)
  continuousOn_invFun := continuous_p1Inv1.continuousOn

theorem inAffineChart_zero_or_one (x : ComplexProjectiveSpace 1) :
    inAffineChart 0 x ∨ inAffineChart 1 x := by
  induction x using Projectivization.ind with
  | h v hv =>
    by_cases h0 : v 0 = 0
    · right
      intro h1
      apply hv
      funext k
      refine Fin.cases h0 (fun j => ?_) k
      rw [Fin.eq_zero j]
      exact h1
    · exact Or.inl h0

theorem not_inAffineChart_zero_iff (x : ComplexProjectiveSpace 1) :
    ¬ inAffineChart 0 x ↔ x = p1PointInf := by
  induction x using Projectivization.ind with
  | h v hv =>
    change ¬ (v 0 ≠ 0) ↔ Projectivization.mk ℂ v hv = p1PointInf
    rw [not_not]
    constructor
    · intro h0
      have hv1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        funext k
        refine Fin.cases h0 (fun j => by rw [Fin.eq_zero j]; exact h1) k
      unfold p1PointInf
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (v 1) hv1, ?_⟩
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [h0]
      · intro j
        rw [Fin.eq_zero j]
        simp [Units.smul_def]
    · intro heq
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ v ![0, 1] hv _).mp heq
      have h0 := congrFun ha 0
      simpa using h0.symm

/-- Two-chart complex atlas `{p1Chart0, p1Chart1}` on `ℙ¹(ℂ)`. -/
instance instChartedSpaceP1 : ChartedSpace (Fin 1 → ℂ) ↥p1Set where
  atlas := { p1Chart0, p1Chart1 }
  chartAt y := by
    classical
    exact if inAffineChart 0 y.1 then p1Chart0 else p1Chart1
  mem_chart_source y := by
    split_ifs with h0
    · exact h0
    · exact (inAffineChart_zero_or_one y.1).resolve_left h0
  chart_mem_atlas y := by
    split_ifs <;> simp

/-- `1`-dimensional complex manifold structure on `ℙ¹(ℂ)` (`w ↦ w⁻¹` holomorphic transition). -/
instance instIsManifoldComplexP1 : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ∞ ↥p1Set := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, Fin 1 → ℂ) ∞ ↥p1Set fun e e' he he' => ?_
  have hinv_smooth : ContDiffOn ℂ ∞ (fun w : Fin 1 → ℂ => fun _ : Fin 1 => (w 0)⁻¹)
      { w : Fin 1 → ℂ | w 0 ≠ 0 } :=
    contDiffOn_pi.mpr fun _ => fun w hw =>
      (ContDiffAt.inv (contDiffAt_apply ℂ (fun _ : Fin 1 => ℂ) 0 w) hw).contDiffWithinAt
  change e ∈ ({p1Chart0, p1Chart1} : Set _) at he
  change e' ∈ ({p1Chart0, p1Chart1} : Set _) at he'
  simp only [mem_insert_iff, mem_singleton_iff] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · have h := (contMDiffOn_of_mem_contDiffGroupoid
      (symm_trans_mem_contDiffGroupoid (I := 𝓘(ℂ, Fin 1 → ℂ)) (n := ∞) p1Chart0)).contDiffOn
    simpa using h
  · refine (hinv_smooth.mono ?_).congr ?_
    · rintro w ⟨⟨_, hw1⟩, _⟩
      exact hw1
    · rintro w ⟨⟨_, hw1⟩, _⟩
      funext j
      rw [Fin.eq_zero j]
      change (![1, w 0] : Fin 2 → ℂ) 0 / (![1, w 0] : Fin 2 → ℂ) 1 = (w 0)⁻¹
      simp [one_div]
  · refine (hinv_smooth.mono ?_).congr ?_
    · rintro w ⟨⟨_, hw0⟩, _⟩
      exact hw0
    · rintro w ⟨⟨_, hw0⟩, _⟩
      funext j
      rw [Fin.eq_zero j]
      change (![w 0, 1] : Fin 2 → ℂ) 1 / (![w 0, 1] : Fin 2 → ℂ) 0 = (w 0)⁻¹
      simp [one_div]
  · have h := (contMDiffOn_of_mem_contDiffGroupoid
      (symm_trans_mem_contDiffGroupoid (I := 𝓘(ℂ, Fin 1 → ℂ)) (n := ∞) p1Chart1)).contDiffOn
    simpa using h

instance instIsManifoldRealP1 : IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ ↥p1Set :=
  isManifold_real_of_complex

instance instConnectedSpaceP1 : ConnectedSpace ↥p1Set := by
  refine Subtype.connectedSpace ?_
  have huniv : (Set.univ : Set (ComplexProjectiveSpace 1)) =
      Set.range (Subtype.val ∘ p1Inv0) ∪ Set.range (Subtype.val ∘ p1Inv1) := by
    ext x
    simp only [mem_univ, mem_union, mem_range, Function.comp_apply, true_iff]
    rcases inAffineChart_zero_or_one x with h0 | h1
    · left
      exact ⟨affineCoord 0 x, congrArg Subtype.val (p1Chart0.left_inv (x := ⟨x, trivial⟩) h0)⟩
    · right
      exact ⟨affineCoord 1 x, congrArg Subtype.val (p1Chart1.left_inv (x := ⟨x, trivial⟩) h1)⟩
  rw [show p1Set = Set.univ from rfl, huniv]
  refine ⟨⟨p1PointZero, Or.inl ⟨0, ?_⟩⟩, ?_⟩
  · change Projectivization.mk ℂ ![1, (0 : ℂ)] _ = p1PointZero
    rfl
  · refine IsPreconnected.union ((p1Inv0 (fun _ => 1)).1) ?_ ?_ ?_ ?_
    · exact ⟨fun _ => 1, rfl⟩
    · refine ⟨fun _ => 1, ?_⟩
      change Projectivization.mk ℂ ![(1 : ℂ), 1] _ = Projectivization.mk ℂ ![1, (1 : ℂ)] _
      rfl
    · exact isPreconnected_range (continuous_subtype_val.comp continuous_p1Inv0)
    · exact isPreconnected_range (continuous_subtype_val.comp continuous_p1Inv1)

/-- Positive-dimensional smooth projective variety witness: `ℙ¹(ℂ)` (`N = 1, n = 1`) satisfies
`IsSmoothProjectiveVariety p1Set 1`. -/
theorem isSmoothProjectiveVariety_p1 : IsSmoothProjectiveVariety p1Set 1 := by
  have halg : IsProjectiveAlgebraicSet p1Set := by
    refine ⟨∅, fun _ h => False.elim h, ?_⟩
    ext x
    simp [p1Set, projectiveZeroLocus]
  refine ⟨halg, ⟨⟨p1PointZero, trivial⟩⟩, inferInstance, ?_⟩
  intro x i hi
  refine Fin.cases ?_ ?_ i hi
  · intro h0
    have hmem : p1Chart0 ∈ maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ∞ ↥p1Set :=
      subset_maximalAtlas (I := 𝓘(ℂ, Fin 1 → ℂ))
        (by change p1Chart0 ∈ ({p1Chart0, p1Chart1} : Set _); simp)
    refine ⟨contMDiffAt_of_mem_maximalAtlas hmem h0,
      Set.univ, p1Inv0, isOpen_univ, trivial,
      contMDiffOn_symm_of_mem_maximalAtlas hmem, ?_⟩
    filter_upwards [p1Chart0.open_source.mem_nhds h0] with y hy
    exact ⟨trivial, p1Chart0.left_inv hy⟩
  · intro j h1
    rw [Fin.eq_zero j] at h1 ⊢
    have hmem : p1Chart1 ∈ maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ∞ ↥p1Set :=
      subset_maximalAtlas (I := 𝓘(ℂ, Fin 1 → ℂ))
        (by change p1Chart1 ∈ ({p1Chart0, p1Chart1} : Set _); simp)
    refine ⟨contMDiffAt_of_mem_maximalAtlas hmem h1,
      Set.univ, p1Inv1, isOpen_univ, trivial,
      contMDiffOn_symm_of_mem_maximalAtlas hmem, ?_⟩
    filter_upwards [p1Chart1.open_source.mem_nhds h1] with y hy
    exact ⟨trivial, p1Chart1.left_inv hy⟩

/-- Dense affine line `range p1Inv0` in `ℙ¹(ℂ)`: if a closed subset `Z ⊆ ℙ¹(ℂ)` contains `[1 : z]`
for every `z ∈ ℂ`, then `Z = Set.univ`. -/
private theorem eq_univ_of_isClosed_of_p1Inv0_mem {Z : Set (ComplexProjectiveSpace 1)}
    (hZc : IsClosed Z) (hall : ∀ z : ℂ, (p1Inv0 (fun _ => z)).1 ∈ Z) :
    Z = Set.univ := by
  ext x
  simp only [mem_univ, iff_true]
  by_cases h0 : inAffineChart 0 x
  · have hleft : (p1Inv0 (affineCoord 0 x)).1 = x :=
      congrArg Subtype.val (p1Chart0.left_inv (x := ⟨x, trivial⟩) h0)
    rw [← hleft]
    have hfun : affineCoord 0 x = fun _ => affineCoord 0 x 0 :=
      funext fun j => by rw [Fin.eq_zero j]
    rw [hfun]
    exact hall (affineCoord 0 x 0)
  · rw [(not_inAffineChart_zero_iff x).mp h0]
    let seq : ℕ → { v : Fin 2 → ℂ // v ≠ 0 } := fun n =>
      ⟨![((n : ℂ) + 1)⁻¹, 1], fun h => one_ne_zero (congrFun h 1)⟩
    let limPt : { v : Fin 2 → ℂ // v ≠ 0 } :=
      ⟨![0, 1], fun h => one_ne_zero (congrFun h 1)⟩
    have htend_inv : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa [Function.comp_def] using hcomp
    have htend_seq : Tendsto seq atTop (𝓝 limPt) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro k
      refine Fin.cases ?_ ?_ k
      · simpa [seq, limPt] using htend_inv
      · intro j
        rw [Fin.eq_zero j]
        simp [seq, limPt]
    have htend_proj :
        Tendsto (fun n : ℕ => Projectivization.mk' ℂ (seq n)) atTop (𝓝 p1PointInf) :=
      (continuous_coinduced_rng.tendsto limPt).comp htend_seq
    refine hZc.mem_of_tendsto htend_proj (Eventually.of_forall fun n => ?_)
    have hnz : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hmk_eq : Projectivization.mk' ℂ (seq n) = (p1Inv0 (fun _ => (n : ℂ) + 1)).1 := by
      change Projectivization.mk ℂ ![((n : ℂ) + 1)⁻¹, 1] _ =
        Projectivization.mk ℂ ![1, (n : ℂ) + 1] _
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 ((n : ℂ) + 1)⁻¹ (inv_ne_zero hnz), ?_⟩
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [Units.smul_def]
      · intro j
        rw [Fin.eq_zero j]
        change ((n : ℂ) + 1)⁻¹ * ((n : ℂ) + 1) = 1
        exact inv_mul_cancel₀ hnz
    rw [hmk_eq]
    exact hall ((n : ℂ) + 1)

/-- Univariate specialization `F(1, T) ∈ ℂ[T]` of a bivariate polynomial `F ∈ ℂ[Z₀, Z₁]`. -/
private def p1EvalLine (F : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (![Polynomial.C (1 : ℂ), Polynomial.X] : Fin 2 → Polynomial ℂ) F

private theorem eval_p1EvalLine (F : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    Polynomial.eval z (p1EvalLine F) = MvPolynomial.eval ![1, z] F := by
  unfold p1EvalLine
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add]
    rw [hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      Polynomial.eval_mul, hp]
    congr 1
    refine Fin.cases ?_ ?_ k
    · simp
    · intro j
      rw [Fin.eq_zero j]
      simp

private theorem p1Inv0_mem_projectiveZeroLocus_iff
    {S : Set (MvPolynomial (Fin 2) ℂ)} (hS : IsHomogeneousSystem 1 S) (z : ℂ) :
    (p1Inv0 (fun _ => z)).1 ∈ projectiveZeroLocus S ↔
      ∀ F ∈ S, Polynomial.eval z (p1EvalLine F) = 0 := by
  constructor
  · intro h F hF
    rw [eval_p1EvalLine]
    exact h ![1, z] (fun h0 => one_ne_zero (congrFun h0 0)) rfl F hF
  · intro h v hv hmk F hF
    obtain ⟨d, hd⟩ := hS F hF
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ v ![1, z] hv _).mp hmk
    have hv_eq : v = (a : ℂ) • ![1, z] := by simpa [Units.smul_def] using ha.symm
    have hscale : MvPolynomial.eval ((a : ℂ) • ![1, z]) F =
        (a : ℂ) ^ d * MvPolynomial.eval ![1, z] F := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hdeg : (∑ i ∈ m.support, m i) = d := by
        simpa [Finsupp.sum, Finsupp.weight_apply] using hd (MvPolynomial.mem_support_iff.mp hm)
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
      ring
    rw [hv_eq, hscale, ← eval_p1EvalLine, h F hF, mul_zero]

/-- Every proper projective algebraic subset `Z ⊂ ℙ¹(ℂ)` (`Z ≠ Set.univ`) is finite. -/
theorem finite_of_isProjectiveAlgebraicSet_p1_ne_univ
    {Z : Set (ComplexProjectiveSpace 1)} (hZ : IsProjectiveAlgebraicSet Z) (hne : Z ≠ Set.univ) :
    Z.Finite := by
  have hZc : IsClosed Z := isClosed_of_isProjectiveAlgebraicSet hZ
  rcases hZ with ⟨S, hS, rfl⟩
  have hex_z : ∃ z₀ : ℂ, (p1Inv0 (fun _ => z₀)).1 ∉ projectiveZeroLocus S := by
    by_contra hall
    rw [not_exists] at hall
    exact hne (eq_univ_of_isClosed_of_p1Inv0_mem hZc fun z => not_not.mp (hall z))
  obtain ⟨z₀, hz₀⟩ := hex_z
  rw [p1Inv0_mem_projectiveZeroLocus_iff hS] at hz₀
  rw [not_forall] at hz₀
  obtain ⟨F, hF_not⟩ := hz₀
  rw [not_imp] at hF_not
  rcases hF_not with ⟨hFS, heval_ne⟩
  have hpoly_ne : p1EvalLine F ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at heval_ne
    exact heval_ne rfl
  let Rf : Finset ℂ := (p1EvalLine F).roots.toFinset
  have hsub : projectiveZeroLocus S ⊆
      {p1PointInf} ∪ (fun z : ℂ => (p1Inv0 (fun _ => z)).1) '' (Rf : Set ℂ) := by
    intro x hx
    by_cases h0 : inAffineChart 0 x
    · right
      have hleft : (p1Inv0 (affineCoord 0 x)).1 = x :=
        congrArg Subtype.val (p1Chart0.left_inv (x := ⟨x, trivial⟩) h0)
      have hfun : affineCoord 0 x = fun _ => affineCoord 0 x 0 :=
        funext fun j => by rw [Fin.eq_zero j]
      rw [hfun] at hleft
      refine ⟨affineCoord 0 x 0, ?_, hleft⟩
      have hx' : (p1Inv0 (fun _ => affineCoord 0 x 0)).1 ∈ projectiveZeroLocus S := by
        rwa [hleft]
      have hroot : Polynomial.IsRoot (p1EvalLine F) (affineCoord 0 x 0) :=
        (p1Inv0_mem_projectiveZeroLocus_iff hS _).mp hx' F hFS
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly_ne).mpr hroot)
    · left
      exact mem_singleton_iff.mpr ((not_inAffineChart_zero_iff x).mp h0)
  exact ((finite_singleton p1PointInf).union (Rf.finite_toSet.image _)).subset hsub

/-- `ℙ¹(ℂ)` is Zariski-irreducible (`IsIrreducibleProjectiveVariety p1Set`). -/
theorem isIrreducibleProjectiveVariety_p1 : IsIrreducibleProjectiveVariety p1Set := by
  refine ⟨⟨p1PointZero, trivial⟩, isSmoothProjectiveVariety_p1.1, ?_⟩
  intro A B hA hB hsub
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnA, hnB⟩
  have hA_ne : A ≠ Set.univ := fun h => hnA (h ▸ subset_univ _)
  have hB_ne : B ≠ Set.univ := fun h => hnB (h ▸ subset_univ _)
  have hfin : (A ∪ B).Finite :=
    (finite_of_isProjectiveAlgebraicSet_p1_ne_univ hA hA_ne).union
      (finite_of_isProjectiveAlgebraicSet_p1_ne_univ hB hB_ne)
  have huniv_fin : (Set.univ : Set (ComplexProjectiveSpace 1)).Finite := hfin.subset hsub
  have hinj : Function.Injective (fun n : ℕ => (p1Inv0 (fun _ => (n : ℂ))).1) := by
    intro m n hmn
    have hsub_eq : p1Inv0 (fun _ => (m : ℂ)) = p1Inv0 (fun _ => (n : ℂ)) := Subtype.ext hmn
    have hcoord := congrArg (fun y : ↥p1Set => p1Chart0 y 0) hsub_eq
    have hm : p1Chart0 (p1Inv0 (fun _ => (m : ℂ))) 0 = (m : ℂ) :=
      congrFun (p1Chart0.right_inv (x := fun _ => (m : ℂ)) trivial) 0
    have hn : p1Chart0 (p1Inv0 (fun _ => (n : ℂ))) 0 = (n : ℂ) :=
      congrFun (p1Chart0.right_inv (x := fun _ => (n : ℂ)) trivial) 0
    rw [hm, hn] at hcoord
    exact Nat.cast_injective hcoord
  exact Set.infinite_univ_iff.mpr (Infinite.of_injective _ hinj) huniv_fin

/-- Every singleton `{pt} ⊆ ℙ¹(ℂ)` is a projective algebraic set (cut out by a linear form
`b Z₀ - a Z₁ = 0`). -/
theorem isProjectiveAlgebraicSet_singleton_p1 (pt : ComplexProjectiveSpace 1) :
    IsProjectiveAlgebraicSet ({pt} : Set (ComplexProjectiveSpace 1)) := by
  induction pt using Projectivization.ind with
  | h w hw =>
    let L : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C (w 1) * MvPolynomial.X 0 - MvPolynomial.C (w 0) * MvPolynomial.X 1
    have hL_hom : L.IsHomogeneous 1 := by
      have h1 : (MvPolynomial.C (w 1) * MvPolynomial.X (0 : Fin 2)).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (w 1)).mul
          (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2))
      have h2 : (MvPolynomial.C (w 0) * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (w 0)).mul
          (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))
      exact h1.sub h2
    refine ⟨{L}, fun F hF => ⟨1, (mem_singleton_iff.mp hF) ▸ hL_hom⟩, ?_⟩
    ext x
    simp only [mem_singleton_iff, projectiveZeroLocus, Set.mem_ofPred_eq]
    constructor
    · rintro rfl v hv hmk F hF
      rw [mem_singleton_iff.mp hF]
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ v w hv hw).mp hmk
      have ha0 : v 0 = (a : ℂ) * w 0 := by simpa [Units.smul_def] using (congrFun ha 0).symm
      have ha1 : v 1 = (a : ℂ) * w 1 := by simpa [Units.smul_def] using (congrFun ha 1).symm
      simp only [L, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [ha0, ha1]
      ring
    · intro hall
      induction x using Projectivization.ind with
      | h v hv =>
        have hdet : w 1 * v 0 - w 0 * v 1 = 0 := by
          simpa [L] using hall v hv rfl L (mem_singleton L)
        rw [Projectivization.mk_eq_mk_iff]
        by_cases hw0 : w 0 = 0
        · have hw1 : w 1 ≠ 0 := fun h1 => hw (funext fun k =>
            Fin.cases hw0 (fun j => by rw [Fin.eq_zero j]; exact h1) k)
          have hv0 : v 0 = 0 := by
            have : w 1 * v 0 = 0 := by linear_combination hdet + v 1 * hw0
            exact (mul_eq_zero.mp this).resolve_left hw1
          have hv1 : v 1 ≠ 0 := fun h1 => hv (funext fun k =>
            Fin.cases hv0 (fun j => by rw [Fin.eq_zero j]; exact h1) k)
          refine ⟨Units.mk0 (v 1 / w 1) (div_ne_zero hv1 hw1), ?_⟩
          funext k
          refine Fin.cases ?_ ?_ k
          · simp [hv0, hw0]
          · intro j
            rw [Fin.eq_zero j]
            simp [Units.smul_def, div_mul_cancel₀ (v 1) hw1]
        · have hv0 : v 0 ≠ 0 := by
            intro h0
            have : w 0 * v 1 = 0 := by linear_combination w 1 * h0 - hdet
            have hv1 : v 1 = 0 := (mul_eq_zero.mp this).resolve_left hw0
            exact hv (funext fun k =>
              Fin.cases h0 (fun j => by rw [Fin.eq_zero j]; exact hv1) k)
          refine ⟨Units.mk0 (v 0 / w 0) (div_ne_zero hv0 hw0), ?_⟩
          funext k
          refine Fin.cases ?_ ?_ k
          · simp [Units.smul_def, div_mul_cancel₀ (v 0) hw0]
          · intro j
            rw [Fin.eq_zero j]
            change (v 0 / w 0) * w 1 = v 1
            rw [div_mul_eq_mul_div, div_eq_iff hw0]
            linear_combination hdet

theorem isIrreducibleProjectiveVariety_singleton_p1 (pt : ComplexProjectiveSpace 1) :
    IsIrreducibleProjectiveVariety ({pt} : Set (ComplexProjectiveSpace 1)) := by
  refine ⟨⟨pt, mem_singleton pt⟩, isProjectiveAlgebraicSet_singleton_p1 pt, ?_⟩
  intro A B _ _ hsub
  rcases hsub (mem_singleton pt) with hA | hB
  · exact Or.inl (singleton_subset_iff.mpr hA)
  · exact Or.inr (singleton_subset_iff.mpr hB)

private theorem isProjectiveAlgebraicSet_union {N : ℕ}
    {A B : Set (ComplexProjectiveSpace N)}
    (hA : IsProjectiveAlgebraicSet A) (hB : IsProjectiveAlgebraicSet B) :
    IsProjectiveAlgebraicSet (A ∪ B) := by
  rcases hA with ⟨SA, hSA, rfl⟩
  rcases hB with ⟨SB, hSB, rfl⟩
  refine ⟨{ P | ∃ F ∈ SA, ∃ G ∈ SB, P = F * G }, ?_, ?_⟩
  · rintro P ⟨F, hF, G, hG, rfl⟩
    obtain ⟨dF, hdF⟩ := hSA F hF
    obtain ⟨dG, hdG⟩ := hSB G hG
    exact ⟨dF + dG, hdF.mul hdG⟩
  · ext x
    simp only [mem_union, projectiveZeroLocus, Set.mem_ofPred_eq]
    constructor
    · rintro (hxA | hxB) v hv hmk P ⟨F, hF, G, hG, rfl⟩
      · rw [map_mul, hxA v hv hmk F hF, zero_mul]
      · rw [map_mul, hxB v hv hmk G hG, mul_zero]
    · intro hall
      by_cases hxA : ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0),
          Projectivization.mk ℂ v hv = x → ∀ F ∈ SA, MvPolynomial.eval v F = 0
      · exact Or.inl hxA
      · right
        rw [not_forall] at hxA; obtain ⟨v₀, hxA⟩ := hxA
        rw [not_forall] at hxA; obtain ⟨hv₀, hxA⟩ := hxA
        rw [not_imp] at hxA; rcases hxA with ⟨hmk₀, hxA⟩
        rw [not_forall] at hxA; obtain ⟨F₀, hxA⟩ := hxA
        rw [not_imp] at hxA; rcases hxA with ⟨hF₀, hF₀_ne⟩
        intro v hv hmk G hG
        obtain ⟨dG, hdG⟩ := hSB G hG
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ v v₀ hv hv₀).mp (hmk.trans hmk₀.symm)
        have hprod := hall v₀ hv₀ hmk₀ (F₀ * G) ⟨F₀, hF₀, G, hG, rfl⟩
        rw [map_mul] at hprod
        have hGv₀ : MvPolynomial.eval v₀ G = 0 := (mul_eq_zero.mp hprod).resolve_left hF₀_ne
        have hv_eq : v = (a : ℂ) • v₀ := by simpa [Units.smul_def] using ha.symm
        have hscale : MvPolynomial.eval ((a : ℂ) • v₀) G =
            (a : ℂ) ^ dG * MvPolynomial.eval v₀ G := by
          rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hdeg : (∑ i ∈ m.support, m i) = dG := by
            simpa [Finsupp.sum, Finsupp.weight_apply] using
              hdG (MvPolynomial.mem_support_iff.mp hm)
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
          ring
        rw [hv_eq, hscale, hGv₀, mul_zero]

private theorem isProjectiveAlgebraicSet_of_finite_p1 {Z : Set (ComplexProjectiveSpace 1)}
    (hfin : Z.Finite) : IsProjectiveAlgebraicSet Z := by
  refine Set.Finite.induction_on Z hfin ?_ ?_
  · refine ⟨{MvPolynomial.C (1 : ℂ)}, fun F hF =>
      ⟨0, (mem_singleton_iff.mp hF) ▸ MvPolynomial.isHomogeneous_C _ _⟩, ?_⟩
    ext x
    simp only [mem_empty_iff_false, projectiveZeroLocus, Set.mem_ofPred_eq, false_iff]
    induction x using Projectivization.ind with
    | h v hv =>
      intro hall
      have h1 := hall v hv rfl (MvPolynomial.C (1 : ℂ)) (mem_singleton _)
      simp at h1
  · intro pt s _ _ hs
    rw [insert_eq]
    exact isProjectiveAlgebraicSet_union (isProjectiveAlgebraicSet_singleton_p1 pt) hs

/-- Every proper irreducible projective subvariety `W ⊂ ℙ¹(ℂ)` (`W ≠ Set.univ`) is a singleton. -/
theorem eq_singleton_of_irreducible_p1_ne_univ {W : Set (ComplexProjectiveSpace 1)}
    (hW : IsIrreducibleProjectiveVariety W) (hne : W ≠ Set.univ) :
    ∃ pt : ComplexProjectiveSpace 1, W = {pt} := by
  obtain ⟨pt, hpt⟩ := hW.1
  refine ⟨pt, ?_⟩
  have hfin : W.Finite := finite_of_isProjectiveAlgebraicSet_p1_ne_univ hW.2.1 hne
  have hsub : W ⊆ {pt} ∪ (W \ {pt}) := fun x hx => by
    by_cases h : x = pt
    · exact Or.inl (mem_singleton_iff.mpr h)
    · exact Or.inr ⟨hx, h⟩
  rcases hW.2.2 {pt} (W \ {pt}) (isProjectiveAlgebraicSet_singleton_p1 pt)
      (isProjectiveAlgebraicSet_of_finite_p1 hfin.sdiff) hsub with h1 | h2
  · exact Subset.antisymm h1 (singleton_subset_iff.mpr hpt)
  · exact False.elim ((h2 hpt).2 (mem_singleton pt))

/-- Codimension check on `ℙ¹(ℂ)`: `{[0 : 1]}` has codimension at least `1` in `ℙ¹(ℂ)`. -/
theorem hasCodimensionAtLeast_p1Point : HasCodimensionAtLeast p1Set {p1PointInf} 1 := by
  refine ⟨isProjectiveAlgebraicSet_singleton_p1 p1PointInf, subset_univ _, ?_⟩
  intro W hW hWsub
  obtain ⟨w, hw⟩ := hW.1
  have hw_eq : w = p1PointInf := mem_singleton_iff.mp (hWsub hw)
  subst hw_eq
  have hWeq : W = {p1PointInf} := Subset.antisymm hWsub (singleton_subset_iff.mpr hw)
  refine ⟨![W, p1Set], rfl, ?_, ?_⟩
  · intro r
    refine Fin.cases ?_ ?_ r
    · exact ⟨hW, subset_univ _⟩
    · intro j
      rw [Fin.eq_zero j]
      exact ⟨isIrreducibleProjectiveVariety_p1, Subset.rfl⟩
  · intro r
    rw [Fin.eq_zero r]
    change W ⊂ p1Set
    rw [hWeq]
    refine ⟨subset_univ _, fun h => ?_⟩
    exact p1PointZero_ne_p1PointInf (mem_singleton_iff.mp (h (mem_univ p1PointZero)))

/-- Codimension bound check on `ℙ¹(ℂ)`: `ℙ¹(ℂ)` itself does **not** have codimension `≥ 1` in
`ℙ¹(ℂ)`. -/
theorem not_hasCodimensionAtLeast_p1_one : ¬ HasCodimensionAtLeast p1Set p1Set 1 := by
  rintro ⟨_, _, hchain⟩
  obtain ⟨V, hV0, hV, hstrict⟩ := hchain p1Set isIrreducibleProjectiveVariety_p1 Subset.rfl
  have h01 : V 0 ⊂ V 1 := hstrict 0
  rw [hV0] at h01
  exact h01.2 (hV 1).2

/-- Exact codimension-`1` check on `ℙ¹(ℂ)`: `{[0 : 1]}` does **not** have codimension `≥ 2` in
`ℙ¹(ℂ)`. -/
theorem not_hasCodimensionAtLeast_p1Point_two :
    ¬ HasCodimensionAtLeast p1Set {p1PointInf} 2 := by
  rintro ⟨_, _, hchain⟩
  obtain ⟨V, hV0, hV, hstrict⟩ :=
    hchain {p1PointInf} (isIrreducibleProjectiveVariety_singleton_p1 p1PointInf) Subset.rfl
  have h01 : V 0 ⊂ V 1 := hstrict 0
  have h12 : V 1 ⊂ V 2 := hstrict 1
  have hV1_ne : V 1 ≠ Set.univ := fun huniv => by
    rw [huniv] at h12
    exact h12.2 (subset_univ _)
  obtain ⟨pt, hV1_eq⟩ := eq_singleton_of_irreducible_p1_ne_univ (hV 1).1 hV1_ne
  rw [hV0, hV1_eq] at h01
  have hpt : p1PointInf = pt := mem_singleton_iff.mp (h01.1 (mem_singleton p1PointInf))
  subst hpt
  exact h01.2 Subset.rfl

/-- **General Codimension-`0` Verification**: for every smooth projective variety `X ⊆ ℙ^N(ℂ)` of
any dimension `n`, every rational `(0, 0)` de Rham class `γ ∈ H^0(X(ℂ), ℚ) ∩ H^{0, 0}(X)` satisfies
`IsRationalSupportedInCodimension X n 0 γ` (supported on `Z = X` of codimension `0`, with empty
open complement `X \ X = ∅`). -/
theorem rationalHodgeConjecture_zero {N n : ℕ} (X : Set (ComplexProjectiveSpace N))
    [ChartedSpace (Fin n → ℂ) ↥X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ ↥X]
    (hX : IsSmoothProjectiveVariety X n)
    (γ : VarietyDeRhamCohomology X n (2 * 0))
    (hrat : IsRationalDeRhamClass X n 0 γ) :
    IsRationalSupportedInCodimension X n 0 γ := by
  have : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ ↥X := isManifold_real_of_complex
  have hcodim : HasCodimensionAtLeast X X 0 :=
    ⟨hX.1, Subset.rfl, fun W hW hWsub =>
      ⟨fun _ => W, rfl, fun _ => ⟨hW, hWsub⟩, fun r => Fin.elim0 r⟩⟩
  obtain ⟨α, hα_cls, _⟩ := id hrat
  exact ⟨hrat, X, hcodim, α, hα_cls, fun u => False.elim (u.2 u.1.2)⟩

/-- Every real-multilinear alternating `(m + 3)`-form on the `2`-dimensional real vector space
`Fin 1 → ℂ` vanishes identically (by expanding the first three slots in `{1, i}`). -/
theorem continuousAlternatingMap_fin1_complex_eq_zero {m : ℕ}
    (A : (Fin 1 → ℂ) [⋀^Fin (m + 3)]→L[ℝ] ℂ) : A = 0 := by
  ext v
  let e0 : Fin 1 → ℂ := fun _ => 1
  let e1 : Fin 1 → ℂ := fun _ => Complex.I
  let i0 : Fin (m + 3) := 0
  let i1 : Fin (m + 3) := (0 : Fin (m + 2)).succ
  let i2 : Fin (m + 3) := ((0 : Fin (m + 1)).succ).succ
  have h01 : i0 ≠ i1 := (Fin.succ_ne_zero _).symm
  have h02 : i0 ≠ i2 := (Fin.succ_ne_zero _).symm
  have h12 : i1 ≠ i2 := fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h).symm
  have hdecomp : ∀ u : Fin 1 → ℂ, u = (u 0).re • e0 + (u 0).im • e1 := fun u => by
    funext j
    rw [Fin.eq_zero j]
    apply Complex.ext <;> simp [e0, e1]
  have hpair : ∀ (w : Fin (m + 3) → (Fin 1 → ℂ)) {a b : Fin (m + 3)},
      a ≠ b → w a = w b → A w = 0 :=
    fun w {a b} hab heq => A.toAlternatingMap.map_eq_zero_of_eq w (i := a) (j := b) heq hab
  have hv0 : v = Function.update v i0 ((v i0 0).re • e0 + (v i0 0).im • e1) := by
    rw [← hdecomp (v i0), Function.update_eq_self]
  have expand2 : ∀ (w : Fin (m + 3) → (Fin 1 → ℂ)),
      (w i0 = e0 ∨ w i0 = e1) → (w i1 = e0 ∨ w i1 = e1) → A w = 0 := by
    intro w hw0 hw1
    have hw2 : w = Function.update w i2 ((w i2 0).re • e0 + (w i2 0).im • e1) := by
      rw [← hdecomp (w i2), Function.update_eq_self]
    rw [hw2]
    change A.toAlternatingMap (Function.update w i2 ((w i2 0).re • e0 + (w i2 0).im • e1)) = 0
    rw [A.toAlternatingMap.map_update_add, A.toAlternatingMap.map_update_smul,
      A.toAlternatingMap.map_update_smul]
    have hz0 : A (Function.update w i2 e0) = 0 := by
      rcases hw0 with h0 | h0
      · exact hpair _ h02 (by simp [Function.update_of_ne h02, h0])
      · rcases hw1 with h1 | h1
        · exact hpair _ h12 (by simp [Function.update_of_ne h12, h1])
        · exact hpair _ h01 (by simp [Function.update_of_ne h02, Function.update_of_ne h12, h0, h1])
    have hz1 : A (Function.update w i2 e1) = 0 := by
      rcases hw0 with h0 | h0
      · rcases hw1 with h1 | h1
        · exact hpair _ h01 (by simp [Function.update_of_ne h02, Function.update_of_ne h12, h0, h1])
        · exact hpair _ h12 (by simp [Function.update_of_ne h12, h1])
      · exact hpair _ h02 (by simp [Function.update_of_ne h02, h0])
    change (w i2 0).re • A (Function.update w i2 e0) +
      (w i2 0).im • A (Function.update w i2 e1) = 0
    rw [hz0, hz1, smul_zero, smul_zero, add_zero]
  have expand1 : ∀ (w : Fin (m + 3) → (Fin 1 → ℂ)), (w i0 = e0 ∨ w i0 = e1) → A w = 0 := by
    intro w hw0
    have hw1 : w = Function.update w i1 ((w i1 0).re • e0 + (w i1 0).im • e1) := by
      rw [← hdecomp (w i1), Function.update_eq_self]
    rw [hw1]
    change A.toAlternatingMap (Function.update w i1 ((w i1 0).re • e0 + (w i1 0).im • e1)) = 0
    rw [A.toAlternatingMap.map_update_add, A.toAlternatingMap.map_update_smul,
      A.toAlternatingMap.map_update_smul]
    have hz0 : A (Function.update w i1 e0) = 0 :=
      expand2 _ (by simpa [Function.update_of_ne h01] using hw0) (Or.inl (by simp))
    have hz1 : A (Function.update w i1 e1) = 0 :=
      expand2 _ (by simpa [Function.update_of_ne h01] using hw0) (Or.inr (by simp))
    change (w i1 0).re • A (Function.update w i1 e0) +
      (w i1 0).im • A (Function.update w i1 e1) = 0
    rw [hz0, hz1, smul_zero, smul_zero, add_zero]
  rw [hv0]
  change A.toAlternatingMap (Function.update v i0 ((v i0 0).re • e0 + (v i0 0).im • e1)) = 0
  rw [A.toAlternatingMap.map_update_add, A.toAlternatingMap.map_update_smul,
    A.toAlternatingMap.map_update_smul]
  have hz0 : A (Function.update v i0 e0) = 0 := expand1 _ (Or.inl (by simp))
  have hz1 : A (Function.update v i0 e1) = 0 := expand1 _ (Or.inr (by simp))
  change (v i0 0).re • A (Function.update v i0 e0) +
    (v i0 0).im • A (Function.update v i0 e1) = 0
  rw [hz0, hz1, smul_zero, smul_zero, add_zero]

/-- Every smooth `2`-form on `ℙ¹(ℂ)` is `d`-closed (`Ω³(ℙ¹(ℂ)) = 0`). -/
theorem exteriorDerivative_two_eq_zero_p1 (α : SmoothForm (Fin 1 → ℂ) ↥p1Set 2) :
    α.exteriorDerivative = 0 := by
  apply SmoothForm.ext
  funext y
  exact continuousAlternatingMap_fin1_complex_eq_zero (m := 0) (α.exteriorDerivative.field y)

/-- Verification of `Claim.rationalHodgeConjecture` on `ℙ¹(ℂ)` for all codimensions `p ≥ 2`
(`H^{2p}_dR(ℙ¹(ℂ), ℂ) = 0`, supported on `Z = ∅`). -/
theorem rationalHodgeConjecture_p1_of_two_le {p : ℕ} (hp : 2 ≤ p)
    (γ : VarietyDeRhamCohomology p1Set 1 (2 * p))
    (hrat : IsRationalDeRhamClass p1Set 1 p γ) :
    IsRationalSupportedInCodimension p1Set 1 p γ := by
  have hempty_alg : IsProjectiveAlgebraicSet (∅ : Set (ComplexProjectiveSpace 1)) :=
    isProjectiveAlgebraicSet_of_finite_p1 finite_empty
  have hcodim : HasCodimensionAtLeast p1Set ∅ p :=
    ⟨hempty_alg, empty_subset _, fun W hW hWsub => by
      obtain ⟨w, hw⟩ := hW.1
      exact False.elim (hWsub hw)⟩
  obtain ⟨α, hα_cls, _⟩ := id hrat
  refine ⟨hrat, ∅, hcodim, α, hα_cls, ?_⟩
  have hα0 : α.val = 0 := by
    apply SmoothForm.ext
    funext y
    rcases Nat.exists_eq_add_of_le (show 3 ≤ 2 * p by omega) with ⟨m, hm'⟩
    rw [add_comm] at hm'
    have hcast : ∀ (k : ℕ) (hk : k = m + 3) (B : (Fin 1 → ℂ) [⋀^Fin k]→L[ℝ] ℂ), B = 0 := by
      rintro _ rfl B
      exact continuousAlternatingMap_fin1_complex_eq_zero B
    exact hcast (2 * p) hm' (α.val.field y)
  rw [hα0]
  rcases Nat.exists_eq_succ_of_ne_zero (show 2 * p ≠ 0 by omega) with ⟨k, hk⟩
  rw [hk]
  refine ⟨0, fun u => ?_⟩
  have hd0 : (0 : SmoothForm (Fin 1 → ℂ) (complementOpen p1Set ∅ hempty_alg) k).exteriorDerivative = 0 :=
    (SmoothForm.exteriorDerivativeLinear k).map_zero
  rw [hd0]
  ext
  rfl

/-- For any open submanifold `U : Opens M` of a smooth manifold `M`, the tangent derivative of the
open inclusion `Subtype.val : U → M` in model coordinates is the identity map. -/
theorem mfderiv_opens_subtype_val {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (U : Opens M) (u : U) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) u = ContinuousLinearMap.id ℝ E := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) u :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := ∞) (U := U) u).mdifferentiableAt (by simp)
  have hev : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) u (Subtype.val : U → M) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) u u)] id := by
    have hsymm := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := E) U (x := u)
    have htgt : (chartAt E u.1).target ∈ 𝓝 (chartAt E u.1 u.1) :=
      (chartAt E u.1).open_target.mem_nhds ((chartAt E u.1).map_source (mem_chart_source E u.1))
    have heq_pt : extChartAt 𝓘(ℝ, E) u u = chartAt E u.1 u.1 := rfl
    rw [heq_pt]
    filter_upwards [hsymm, htgt] with z hz hzt
    change chartAt E u.1 (Subtype.val ((chartAt E u).symm z)) = z
    rw [← Function.comp_apply (f := Subtype.val), ← hz]
    exact (chartAt E u.1).right_inv hzt
  ext w
  classical
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) u) w = w
  rw [mfderiv, ite_eq_left_iff.mpr fun h => (h hmd).elim]
  change (fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) u (Subtype.val : U → M))
    (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) u u)) w = w
  have hrng : range 𝓘(ℝ, E) = Set.univ := by simp
  rw [hrng, fderivWithin_univ, hev.fderiv_eq, fderiv_id]
  rfl

/-! ### 6C. Explicit Non-Exact `(1, 1)`-Form, Rational Period `1`, and Complement Exactness on `ℙ¹(ℂ)` -/

/-- Smooth step function `ℝ → [0, 1]` vanishing on `(-∞, -1/32]` and equal to `1` on `[1/32, ∞)`. -/
def p1Step (x : ℝ) : ℝ :=
  Real.smoothTransition (16 * x + 1 / 2)

/-- Compactly supported `C^∞` bump function `deriv p1Step` supported in `[-1/32, 1/32]` with total
integral `1`. -/
def p1Bump (x : ℝ) : ℝ :=
  deriv p1Step x

theorem contDiff_p1Step : ContDiff ℝ ∞ p1Step :=
  (@Real.smoothTransition.contDiff ⊤).comp ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem contDiff_p1Bump : ContDiff ℝ ∞ p1Bump :=
  (contDiff_infty_iff_deriv.mp contDiff_p1Step).2

theorem p1Step_eq_zero {x : ℝ} (hx : x ≤ -1 / 32) : p1Step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem p1Step_eq_one {x : ℝ} (hx : 1 / 32 ≤ x) : p1Step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem p1Bump_eq_zero_of_abs_ge {x : ℝ} (hx : 1 / 16 ≤ |x|) : p1Bump x = 0 := by
  unfold p1Bump
  rcases le_abs.mp hx with hpos | hneg
  · have hev : p1Step =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds (show (1 / 32 : ℝ) < x by linarith)] with y hy
      exact p1Step_eq_one (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]
  · have hev : p1Step =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds (show x < (-1 / 32 : ℝ) by linarith)] with y hy
      exact p1Step_eq_zero (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]

theorem integral_p1Bump_shift_real : ∫ x : ℝ, p1Bump (x - 1 / 4) = 1 := by
  have hsupp : ∀ x : ℝ, x ∉ Set.Ioc (0 : ℝ) (1 / 2) → p1Bump (x - 1 / 4) = 0 := by
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    apply p1Bump_eq_zero_of_abs_ge
    rcases hx with hle | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun u : ℝ => p1Step (u - 1 / 4)) (p1Bump (x - 1 / 4)) x := by
    intro x _
    have h1 : HasDerivAt p1Step (p1Bump (x - 1 / 4)) (x - 1 / 4) :=
      (contDiff_p1Step.differentiable (by simp) (x - 1 / 4)).hasDerivAt
    have h2 := h1.comp x ((hasDerivAt_id x).sub_const (1 / 4 : ℝ))
    rw [mul_one] at h2
    exact h2
  have hint : IntervalIntegrable (fun x : ℝ => p1Bump (x - 1 / 4)) volume 0 (1 / 2) :=
    (contDiff_p1Bump.continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    p1Step_eq_one (by norm_num : (1 / 32 : ℝ) ≤ 1 / 2 - 1 / 4),
    p1Step_eq_zero (by norm_num : (0 : ℝ) - 1 / 4 ≤ -1 / 32), sub_zero]

theorem integral_p1Bump_shift : ∫ x : ℝ, ((p1Bump (x - 1 / 4) : ℝ) : ℂ) = 1 := by
  change ∫ x : ℝ, Complex.ofRealCLM (p1Bump (x - 1 / 4)) = 1
  rw [ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM]
  · rw [integral_p1Bump_shift_real]
    simp
  · refine (Continuous.integrable_of_hasCompactSupport
      (contDiff_p1Bump.continuous.comp (continuous_id.sub continuous_const)) ?_)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    apply hx
    apply p1Bump_eq_zero_of_abs_ge
    rcases hnot with hlt | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith

def p1ReCLM : (Fin 1 → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))

def p1ImCLM : (Fin 1 → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))

/-- Constant model `1`-form `dv = d(Im z₀)` on `Fin 1 → ℂ`. -/
def p1StdDv : (Fin 1 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 1 → ℂ) ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp p1ImCLM)

theorem p1StdDv_apply (w : Fin 1 → (Fin 1 → ℂ)) : p1StdDv w = ((w 0 0).im : ℂ) := by
  simp [p1StdDv, p1ImCLM]

/-- Constant model `(1, 1)` volume `2`-form `du ∧ dv` on `Fin 1 → ℂ`. -/
def p1StdTwoForm : (Fin 1 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (p1ReCLM.smulRight p1StdDv)

theorem p1StdTwoForm_apply (v : Fin 2 → (Fin 1 → ℂ)) :
    p1StdTwoForm v = (((v 0 0).re * (v 1 0).im - (v 1 0).re * (v 0 0).im : ℝ) : ℂ) := by
  rw [p1StdTwoForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hr0 : Fin.removeNth (0 : Fin 2) v = fun _ => v 1 :=
    funext fun j => by rw [Fin.eq_zero j]; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) v = fun _ => v 0 :=
    funext fun j => by rw [Fin.eq_zero j]; rfl
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, hr0, hr1,
    p1StdDv_apply, p1ReCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply, Complex.real_smul]
  push_cast
  ring

/-- Smooth `1`-form `(p1Step (Re z₀) * p1Bump (Im z₀)) • dv` on `Fin 1 → ℂ` serving as an explicit
primitive of `p1FlatTwoForm` on `ℂ = ℙ¹(ℂ) \ {[0 : 1]}`. -/
def p1FlatOneForm (z : Fin 1 → ℂ) : (Fin 1 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  (p1Step (z 0).re * p1Bump (z 0).im) • p1StdDv

/-- Compactly supported smooth `(1, 1)`-form `(p1Bump (Re z₀) * p1Bump (Im z₀)) • (du ∧ dv)` on
`Fin 1 → ℂ`. -/
def p1FlatTwoForm (z : Fin 1 → ℂ) : (Fin 1 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  (p1Bump (z 0).re * p1Bump (z 0).im) • p1StdTwoForm

theorem contDiff_p1FlatOneForm : ContDiff ℝ ∞ p1FlatOneForm :=
  ((contDiff_p1Step.comp p1ReCLM.contDiff).mul
    (contDiff_p1Bump.comp p1ImCLM.contDiff)).smul contDiff_const

theorem contDiff_p1FlatTwoForm : ContDiff ℝ ∞ p1FlatTwoForm :=
  ((contDiff_p1Bump.comp p1ReCLM.contDiff).mul
    (contDiff_p1Bump.comp p1ImCLM.contDiff)).smul contDiff_const

theorem p1FlatTwoForm_eq_zero_of_norm_ge {z : Fin 1 → ℂ} (hz : (1 / 4 : ℝ) ≤ ‖z 0‖) :
    p1FlatTwoForm z = 0 := by
  have hmax : (1 / 16 : ℝ) ≤ |(z 0).re| ∨ (1 / 16 : ℝ) ≤ |(z 0).im| := by
    by_contra hnot
    rcases not_or.mp hnot with ⟨h1, h2⟩
    have hle := Complex.norm_le_abs_re_add_abs_im (z 0)
    linarith [not_le.mp h1, not_le.mp h2]
  unfold p1FlatTwoForm
  rcases hmax with hre | him
  · rw [p1Bump_eq_zero_of_abs_ge hre, zero_mul]
    exact zero_smul ℝ p1StdTwoForm
  · rw [p1Bump_eq_zero_of_abs_ge him, mul_zero]
    exact zero_smul ℝ p1StdTwoForm

theorem extDeriv_p1FlatOneForm (z : Fin 1 → ℂ) :
    extDeriv p1FlatOneForm z = p1FlatTwoForm z := by
  ext v
  rw [extDeriv_apply (contDiff_p1FlatOneForm.differentiable (by simp) z), Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul]
  let g : (Fin 1 → ℂ) → ℝ := (p1Step ∘ p1ReCLM) * (p1Bump ∘ p1ImCLM)
  have hfd_g : ∀ h : Fin 1 → ℂ,
      fderiv ℝ g z h =
        p1Bump (z 0).re * (h 0).re * p1Bump (z 0).im +
          p1Step (z 0).re * (deriv p1Bump (z 0).im * (h 0).im) := by
    intro h
    have hs : HasFDerivAt (p1Step ∘ p1ReCLM) (p1Bump (p1ReCLM z) • p1ReCLM) z :=
      ((contDiff_p1Step.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt z
        p1ReCLM.hasFDerivAt
    have hb : HasFDerivAt (p1Bump ∘ p1ImCLM) (deriv p1Bump (p1ImCLM z) • p1ImCLM) z :=
      ((contDiff_p1Bump.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt z
        p1ImCLM.hasFDerivAt
    have hmul := (hs.mul hb).fderiv
    change (fderiv ℝ ((p1Step ∘ p1ReCLM) * (p1Bump ∘ p1ImCLM)) z) h = _
    rw [hmul]
    simp only [Function.comp_apply, add_apply, smul_apply, p1ReCLM, p1ImCLM,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul]
    ring
  have hterm : ∀ (i : Fin 2),
      fderiv ℝ (fun u => p1FlatOneForm u (i.removeNth v)) z (v i) =
        ((fderiv ℝ g z (v i) : ℝ) : ℂ) * p1StdDv (i.removeNth v) := by
    intro i
    let L_i : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (p1StdDv (i.removeNth v))
    have hfn : (fun u : Fin 1 → ℂ => p1FlatOneForm u (i.removeNth v)) = L_i ∘ g := by
      funext u
      simp [p1FlatOneForm, L_i, g, p1ReCLM, p1ImCLM, Complex.real_smul]
    have hgd : DifferentiableAt ℝ g z :=
      ((contDiff_p1Step.comp p1ReCLM.contDiff).mul
        (contDiff_p1Bump.comp p1ImCLM.contDiff)).differentiable (by simp) z
    rw [hfn]
    have hc := (L_i.hasFDerivAt.comp z hgd.hasFDerivAt).fderiv
    rw [hc]
    simp [L_i, Complex.real_smul]
  rw [hterm 0, hterm 1, hfd_g (v 0), hfd_g (v 1)]
  have hr0 : p1StdDv (Fin.removeNth (0 : Fin 2) v) = ((v 1 0).im : ℂ) := by
    have h : Fin.removeNth (0 : Fin 2) v = fun _ => v 1 :=
      funext fun j => by rw [Fin.eq_zero j]; rfl
    rw [h, p1StdDv_apply]
  have hr1 : p1StdDv (Fin.removeNth (1 : Fin 2) v) = ((v 0 0).im : ℂ) := by
    have h : Fin.removeNth (1 : Fin 2) v = fun _ => v 0 :=
      funext fun j => by rw [Fin.eq_zero j]; rfl
    rw [h, p1StdDv_apply]
  rw [hr0, hr1]
  simp only [p1FlatTwoForm, ContinuousAlternatingMap.smul_apply, p1StdTwoForm_apply,
    Complex.real_smul]
  push_cast
  ring

private theorem chartAt_p1_of_inAffineChart_zero {y : ↥p1Set} (hy : inAffineChart 0 y.1) :
    chartAt (Fin 1 → ℂ) y = p1Chart0 := by
  classical
  change (if inAffineChart 0 y.1 then p1Chart0 else p1Chart1) = p1Chart0
  exact ite_eq_left_iff.mpr fun h => (h hy).elim

private theorem chartAt_p1_of_not_inAffineChart_zero {y : ↥p1Set} (hy : ¬ inAffineChart 0 y.1) :
    chartAt (Fin 1 → ℂ) y = p1Chart1 := by
  classical
  change (if inAffineChart 0 y.1 then p1Chart0 else p1Chart1) = p1Chart1
  exact ite_eq_right_iff.mpr fun h => (hy h).elim

private theorem mfderiv_p1Chart0_symm (z : Fin 1 → ℂ) :
    mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (p1Chart0.symm : (Fin 1 → ℂ) → ↥p1Set) z =
      ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := by
  have hp0 : inAffineChart 0 p1PointZero := one_ne_zero
  have hmem : p1Chart0 ∈ maximalAtlas 𝓘(ℝ, Fin 1 → ℂ) ∞ ↥p1Set :=
    chartAt_p1_of_inAffineChart_zero (y := ⟨p1PointZero, trivial⟩) hp0 ▸
      chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin 1 → ℂ)) (⟨p1PointZero, trivial⟩ : ↥p1Set)
  have hmd : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
      (p1Chart0.symm : (Fin 1 → ℂ) → ↥p1Set) z :=
    (contMDiffAt_symm_of_mem_maximalAtlas hmem trivial).mdifferentiableAt (by simp)
  have h0 : inAffineChart 0 (p1Chart0.symm z).1 := one_ne_zero
  have hchart : chartAt (Fin 1 → ℂ) (p1Chart0.symm z) = p1Chart0 :=
    chartAt_p1_of_inAffineChart_zero h0
  have hw : writtenInExtChartAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) z
      (p1Chart0.symm : (Fin 1 → ℂ) → ↥p1Set) = id := by
    funext u
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      Function.comp_apply, chartAt_self_eq, hchart, id_eq]
    exact p1Chart0.right_inv trivial
  ext v
  classical
  change (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
    (p1Chart0.symm : (Fin 1 → ℂ) → ↥p1Set) z) v = v
  rw [mfderiv, ite_eq_left_iff.mpr fun h => (h hmd).elim]
  change (fderivWithin ℝ
    (writtenInExtChartAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) z
      (p1Chart0.symm : (Fin 1 → ℂ) → ↥p1Set))
    (range 𝓘(ℝ, Fin 1 → ℂ)) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) z z)) v = v
  have hrng : range 𝓘(ℝ, Fin 1 → ℂ) = Set.univ := by simp
  rw [hrng, fderivWithin_univ, hw, fderiv_id]
  rfl

open scoped Classical in
/-- Smooth `(1, 1)`-form field on `ℙ¹(ℂ)` compactly supported inside `p1Chart0`. -/
def p1TwoFormField (y : ↥p1Set) :
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) y [⋀^Fin 2]→L[ℝ] ℂ :=
  if inAffineChart 0 y.1 then p1FlatTwoForm (p1Chart0 y) else 0

open scoped Classical in
theorem p1TwoFormField_of_in {y : ↥p1Set} (h : inAffineChart 0 y.1) :
    p1TwoFormField y = p1FlatTwoForm (p1Chart0 y) :=
  ite_eq_left_iff.mpr fun h0 => (h0 h).elim

open scoped Classical in
theorem p1TwoFormField_of_not_in {y : ↥p1Set} (h : ¬ inAffineChart 0 y.1) :
    p1TwoFormField y = 0 :=
  ite_eq_right_iff.mpr fun h0 => (h h0).elim

theorem p1StdTwoForm_compContinuousLinearMap (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) :
    p1StdTwoForm.compContinuousLinearMap L =
      ((p1ReCLM (L (fun _ => 1)) * p1ImCLM (L (fun _ => Complex.I)) -
        p1ReCLM (L (fun _ => Complex.I)) * p1ImCLM (L (fun _ => 1))) : ℝ) • p1StdTwoForm := by
  have hdecomp : ∀ u : Fin 1 → ℂ,
      L u = (u 0).re • L (fun _ => 1) + (u 0).im • L (fun _ => Complex.I) := fun u => by
    have hu : u = (u 0).re • (fun _ : Fin 1 => (1 : ℂ)) +
        (u 0).im • (fun _ : Fin 1 => Complex.I) := by
      funext j
      rw [Fin.eq_zero j]
      apply Complex.ext <;> simp
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul]
  ext v
  change p1StdTwoForm (fun i => L (v i)) = _
  rw [ContinuousAlternatingMap.smul_apply, p1StdTwoForm_apply, p1StdTwoForm_apply,
    hdecomp (v 0), hdecomp (v 1)]
  simp only [p1ReCLM, p1ImCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Pi.add_apply, Pi.smul_apply, Complex.add_re,
    Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  push_cast
  ring

/-- Smooth `(1, 1)`-form on `ℙ¹(ℂ)` supported inside `U_0 = ℙ¹(ℂ) \ {[0 : 1]}`. -/
def p1TwoForm : SmoothForm (Fin 1 → ℂ) ↥p1Set 2 :=
  ⟨p1TwoFormField, fun x => by
    classical
    by_cases hx : inAffineChart 0 x.1
    · have hchart : chartAt (Fin 1 → ℂ) x = p1Chart0 := chartAt_p1_of_inAffineChart_zero hx
      have heq : chartForm p1TwoFormField x = p1FlatTwoForm := by
        funext z
        ext v
        rw [chartForm_apply, hchart, mfderiv_p1Chart0_symm]
        have h0 : inAffineChart 0 (p1Chart0.symm z).1 := one_ne_zero
        rw [p1TwoFormField_of_in h0, p1Chart0.right_inv trivial]
        rfl
      rw [heq]
      exact contDiff_p1FlatTwoForm.contDiffOn
    · have hchart : chartAt (Fin 1 → ℂ) x = p1Chart1 := chartAt_p1_of_not_inAffineChart_zero hx
      intro w _
      by_cases hw0 : w 0 = 0
      · have hev0 : chartForm p1TwoFormField x =ᶠ[𝓝 w] 0 := by
          have hball : { u : Fin 1 → ℂ | ‖u 0‖ < 4 } ∈ 𝓝 w :=
            ((isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const)).mem_nhds
              (by simp [hw0])
          filter_upwards [hball] with u hu
          ext v
          rw [chartForm_apply, hchart]
          by_cases hu0 : u 0 = 0
          · have hnot0 : ¬ inAffineChart 0 (p1Chart1.symm u).1 := by
              change ¬ ((![u 0, (1 : ℂ)] : Fin 2 → ℂ) 0 ≠ 0)
              simp [hu0]
            rw [p1TwoFormField_of_not_in hnot0]
            rfl
          · have hin0 : inAffineChart 0 (p1Chart1.symm u).1 := hu0
            have hnorm : (1 / 4 : ℝ) ≤ ‖(p1Chart0 (p1Chart1.symm u)) 0‖ := by
              change (1 / 4 : ℝ) ≤ ‖((![u 0, (1 : ℂ)] : Fin 2 → ℂ) 1 /
                (![u 0, (1 : ℂ)] : Fin 2 → ℂ) 0)‖
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_div, norm_inv]
              rw [inv_le_inv₀ (by norm_num) (norm_pos_iff.mpr hu0)]
              exact le_of_lt hu
            rw [p1TwoFormField_of_in hin0, p1FlatTwoForm_eq_zero_of_norm_ge hnorm]
            rfl
        exact ((contDiffAt_const (c := (0 : (Fin 1 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ))).congr_of_eventuallyEq
          hev0).contDiffWithinAt
      · let invFn : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun u _ => (u 0)⁻¹
        have hinv_at : ContDiffAt ℝ ∞ invFn w := by
          have hc : ContDiffAt ℂ ∞ invFn w :=
            contDiffAt_pi.mpr fun _ =>
              ContDiffAt.inv (contDiffAt_apply ℂ (fun _ : Fin 1 => ℂ) 0 w) hw0
          exact hc.restrict_scalars ℝ
        have hpull_at : ContDiffAt ℝ ∞
            (fun u : Fin 1 → ℂ =>
              (p1FlatTwoForm (invFn u)).compContinuousLinearMap (fderiv ℝ invFn u)) w := by
          have hfd : ContDiffAt ℝ ∞ (fderiv ℝ invFn) w :=
            hinv_at.fderiv_right (m := ∞) (by simp)
          have he0 : ContDiffAt ℝ ∞ (fun u => fderiv ℝ invFn u (fun _ => 1)) w :=
            hfd.clm_apply contDiffAt_const
          have he1 : ContDiffAt ℝ ∞ (fun u => fderiv ℝ invFn u (fun _ => Complex.I)) w :=
            hfd.clm_apply contDiffAt_const
          have hdet : ContDiffAt ℝ ∞
              (fun u =>
                p1ReCLM (fderiv ℝ invFn u (fun _ => 1)) *
                  p1ImCLM (fderiv ℝ invFn u (fun _ => Complex.I)) -
                p1ReCLM (fderiv ℝ invFn u (fun _ => Complex.I)) *
                  p1ImCLM (fderiv ℝ invFn u (fun _ => 1))) w :=
            ((p1ReCLM.contDiff.contDiffAt.comp w he0).mul
              (p1ImCLM.contDiff.contDiffAt.comp w he1)).sub
            ((p1ReCLM.contDiff.contDiffAt.comp w he1).mul
              (p1ImCLM.contDiff.contDiffAt.comp w he0))
          have hcoef : ContDiffAt ℝ ∞
              (fun u => p1Bump (p1ReCLM (invFn u)) * p1Bump (p1ImCLM (invFn u))) w :=
            ((contDiff_p1Bump.contDiffAt.comp w (p1ReCLM.contDiff.contDiffAt.comp w hinv_at)).mul
              (contDiff_p1Bump.contDiffAt.comp w (p1ImCLM.contDiff.contDiffAt.comp w hinv_at)))
          have hfn_eq :
              (fun u : Fin 1 → ℂ =>
                (p1FlatTwoForm (invFn u)).compContinuousLinearMap (fderiv ℝ invFn u)) =
              (fun u : Fin 1 → ℂ =>
                ((p1Bump (p1ReCLM (invFn u)) * p1Bump (p1ImCLM (invFn u))) *
                  (p1ReCLM (fderiv ℝ invFn u (fun _ => 1)) *
                    p1ImCLM (fderiv ℝ invFn u (fun _ => Complex.I)) -
                  p1ReCLM (fderiv ℝ invFn u (fun _ => Complex.I)) *
                    p1ImCLM (fderiv ℝ invFn u (fun _ => 1)))) • p1StdTwoForm) := by
            funext u
            ext v
            change ((p1Bump (invFn u 0).re * p1Bump (invFn u 0).im) •
              (p1StdTwoForm.compContinuousLinearMap (fderiv ℝ invFn u))) v = _
            rw [p1StdTwoForm_compContinuousLinearMap, smul_smul]
            rfl
          rw [hfn_eq]
          exact (hcoef.mul hdet).smul contDiffAt_const
        have hev_inv : chartForm p1TwoFormField x =ᶠ[𝓝 w]
            (fun u : Fin 1 → ℂ =>
              (p1FlatTwoForm (invFn u)).compContinuousLinearMap (fderiv ℝ invFn u)) := by
          have hopen_nz : IsOpen { u : Fin 1 → ℂ | u 0 ≠ 0 } :=
            isOpen_ne.preimage (continuous_apply 0)
          filter_upwards [hopen_nz.mem_nhds hw0] with u hu
          have hin0 : inAffineChart 0 (p1Chart1.symm u).1 := hu
          have hmem1 : p1Chart1 ∈ maximalAtlas 𝓘(ℝ, Fin 1 → ℂ) ∞ ↥p1Set :=
            chartAt_p1_of_not_inAffineChart_zero (y := ⟨p1PointInf, trivial⟩)
              ((not_inAffineChart_zero_iff p1PointInf).mpr rfl) ▸
              chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin 1 → ℂ)) (⟨p1PointInf, trivial⟩ : ↥p1Set)
          have hmd1 : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
              (p1Chart1.symm : (Fin 1 → ℂ) → ↥p1Set) u :=
            (contMDiffAt_symm_of_mem_maximalAtlas hmem1 trivial).mdifferentiableAt (by simp)
          have hchart_u : chartAt (Fin 1 → ℂ) (p1Chart1.symm u) = p1Chart0 :=
            chartAt_p1_of_inAffineChart_zero hin0
          have hw_eq : writtenInExtChartAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) u
              (p1Chart1.symm : (Fin 1 → ℂ) → ↥p1Set) =ᶠ[𝓝 u] invFn := by
            filter_upwards [hopen_nz.mem_nhds hu] with s hs
            funext j
            rw [Fin.eq_zero j]
            simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
              Function.comp_apply, chartAt_self_eq, hchart_u]
            change (![s 0, (1 : ℂ)] : Fin 2 → ℂ) 1 / (![s 0, (1 : ℂ)] : Fin 2 → ℂ) 0 = (s 0)⁻¹
            simp [one_div]
          have hmf_u : mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
              (p1Chart1.symm : (Fin 1 → ℂ) → ↥p1Set) u = fderiv ℝ invFn u := by
            ext v
            change (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
              (p1Chart1.symm : (Fin 1 → ℂ) → ↥p1Set) u) v = (fderiv ℝ invFn u) v
            rw [mfderiv, ite_eq_left_iff.mpr fun h => (h hmd1).elim]
            change (fderivWithin ℝ
              (writtenInExtChartAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) u
                (p1Chart1.symm : (Fin 1 → ℂ) → ↥p1Set))
              (range 𝓘(ℝ, Fin 1 → ℂ)) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) u u)) v =
              (fderiv ℝ invFn u) v
            have hpt : extChartAt 𝓘(ℝ, Fin 1 → ℂ) u u = u := rfl
            have hrng : range 𝓘(ℝ, Fin 1 → ℂ) = Set.univ := by simp
            rw [hrng, fderivWithin_univ, hpt, hw_eq.fderiv_eq]
          have hpt_u : p1Chart0 (p1Chart1.symm u) = invFn u := by
            funext j
            rw [Fin.eq_zero j]
            change (![u 0, (1 : ℂ)] : Fin 2 → ℂ) 1 / (![u 0, (1 : ℂ)] : Fin 2 → ℂ) 0 = (u 0)⁻¹
            simp [one_div]
          ext v
          rw [chartForm_apply, hchart, hmf_u, p1TwoFormField_of_in hin0, hpt_u]
          rfl
        exact (hpull_at.congr_of_eventuallyEq hev_inv).contDiffWithinAt⟩

/-- Closed `(1, 1)`-form on `ℙ¹(ℂ)` representing the fundamental class in `H²_dR(ℙ¹(ℂ), ℂ)`. -/
def p1ClosedForm : ↥(closedForms (E := Fin 1 → ℂ) (M := ↥p1Set) 2) :=
  ⟨p1TwoForm, LinearMap.mem_ker.mpr (exteriorDerivative_two_eq_zero_p1 p1TwoForm)⟩

/-- Cohomology class `[p1ClosedForm] ∈ H²_dR(ℙ¹(ℂ), ℂ)`. -/
def p1HodgeClass : VarietyDeRhamCohomology p1Set 1 (2 * 1) :=
  deRhamClass p1ClosedForm

/-- `p1HodgeClass` has Hodge type `(1, 1)` (`IsHodgePPClass p1Set 1 1 p1HodgeClass`). -/
theorem isHodgePPClass_p1HodgeClass : IsHodgePPClass p1Set 1 1 p1HodgeClass := by
  refine ⟨p1ClosedForm, SmoothForm.hasHodgeType11_of_complexStructure p1TwoForm fun y u v => ?_, rfl⟩
  by_cases h0 : inAffineChart 0 y.1
  · have hf : (p1TwoForm.field y : (Fin 1 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) = p1FlatTwoForm (p1Chart0 y) :=
      p1TwoFormField_of_in h0
    have h1 : (p1TwoForm.field y : (Fin 1 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
        (Matrix.vecCons (Complex.I • u) (fun _ => Complex.I • v)) =
        p1FlatTwoForm (p1Chart0 y) (Matrix.vecCons (Complex.I • u) (fun _ => Complex.I • v)) :=
      DFunLike.congr_fun hf _
    have h2 : (p1TwoForm.field y : (Fin 1 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
        (Matrix.vecCons u (fun _ => v)) =
        p1FlatTwoForm (p1Chart0 y) (Matrix.vecCons u (fun _ => v)) :=
      DFunLike.congr_fun hf _
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [p1FlatTwoForm, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      p1StdTwoForm_apply, p1StdTwoForm_apply]
    congr 1
    apply congrArg Complex.ofReal
    change (Complex.I * u 0).re * (Complex.I * v 0).im -
        (Complex.I * v 0).re * (Complex.I * u 0).im =
      (u 0).re * (v 0).im - (v 0).re * (u 0).im
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  · have hf : (p1TwoForm.field y : (Fin 1 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) = 0 :=
      p1TwoFormField_of_not_in h0
    have h1 : (p1TwoForm.field y : (Fin 1 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
        (Matrix.vecCons (Complex.I • u) (fun _ => Complex.I • v)) = 0 :=
      DFunLike.congr_fun hf _
    have h2 : (p1TwoForm.field y : (Fin 1 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
        (Matrix.vecCons u (fun _ => v)) = 0 :=
      DFunLike.congr_fun hf _
    exact h1.trans h2.symm

/-- Complement exactness witness: `p1ClosedForm` is exact on `ℙ¹(ℂ) \ {[0 : 1]}`
(`IsExactOnOpen (complementOpen p1Set {p1PointInf} _) 2 p1ClosedForm.val`). -/
theorem isExactOnOpen_p1ClosedForm_compl :
    IsExactOnOpen
      (complementOpen p1Set {p1PointInf} (isProjectiveAlgebraicSet_singleton_p1 p1PointInf))
      2 p1ClosedForm.val := by
  classical
  let U0 : Opens ↥p1Set :=
    complementOpen p1Set {p1PointInf} (isProjectiveAlgebraicSet_singleton_p1 p1PointInf)
  have : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ∞ U0 := inferInstance
  have : IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ U0 := isManifold_real_of_complex
  have hU0_chart : ∀ u : U0, inAffineChart 0 u.1.1 := fun u =>
    not_not.mp fun hnot => u.2 (mem_singleton_iff.mpr ((not_inAffineChart_zero_iff u.1.1).mp hnot))
  have hsymm_mem : ∀ z : Fin 1 → ℂ, p1Chart0.symm z ∈ U0 := fun z hz => by
    have heq : (p1Chart0.symm z).1 = p1PointInf := mem_singleton_iff.mp hz
    have h0 : inAffineChart 0 (p1Chart0.symm z).1 := one_ne_zero
    exact ((not_inAffineChart_zero_iff (p1Chart0.symm z).1).mpr heq) h0
  have hchart_val : ∀ (u v : U0), chartAt (Fin 1 → ℂ) u v = p1Chart0 v.1 := by
    intro u v
    have h1 : chartAt (Fin 1 → ℂ) u = (chartAt (Fin 1 → ℂ) u.1).subtypeRestr ⟨u⟩ := rfl
    have h2 : chartAt (Fin 1 → ℂ) u.1 = p1Chart0 := chartAt_p1_of_inAffineChart_zero (hU0_chart u)
    rw [h1, h2]
    rfl
  have hchart_tgt : ∀ (u : U0) (z : Fin 1 → ℂ),
      z ∈ (chartAt (Fin 1 → ℂ) u).target ∧
        (chartAt (Fin 1 → ℂ) u).symm z = ⟨p1Chart0.symm z, hsymm_mem z⟩ := by
    intro u z
    let w : U0 := ⟨p1Chart0.symm z, hsymm_mem z⟩
    have hw_src : w ∈ (chartAt (Fin 1 → ℂ) u).source := by
      have h1 : chartAt (Fin 1 → ℂ) u = (chartAt (Fin 1 → ℂ) u.1).subtypeRestr ⟨u⟩ := rfl
      have h2 : chartAt (Fin 1 → ℂ) u.1 = p1Chart0 :=
        chartAt_p1_of_inAffineChart_zero (hU0_chart u)
      rw [h1, h2]
      exact ⟨trivial, (one_ne_zero : inAffineChart 0 w.1.1)⟩
    have hw_val : chartAt (Fin 1 → ℂ) u w = z := by
      rw [hchart_val u w]
      exact p1Chart0.right_inv trivial
    refine ⟨hw_val ▸ (chartAt (Fin 1 → ℂ) u).map_source hw_src, ?_⟩
    have hleft := (chartAt (Fin 1 → ℂ) u).left_inv hw_src
    rwa [hw_val] at hleft
  let primField : FormField (Fin 1 → ℂ) U0 1 := fun u => p1FlatOneForm (p1Chart0 u.1)
  have hchartForm_prim : ∀ (u : U0) (z : Fin 1 → ℂ), chartForm primField u z = p1FlatOneForm z := by
    intro u z
    have hzt : z ∈ (chartAt (Fin 1 → ℂ) u).target := (hchart_tgt u z).1
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
        ((chartAt (Fin 1 → ℂ) u).symm : (Fin 1 → ℂ) → U0) z :=
      (contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, Fin 1 → ℂ)) (n := ∞)
        (chart_mem_maximalAtlas u) hzt).mdifferentiableAt (by simp)
    have hw_symm : writtenInExtChartAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) z
        ((chartAt (Fin 1 → ℂ) u).symm : (Fin 1 → ℂ) → U0) = id := by
      funext s
      change chartAt (Fin 1 → ℂ) ((chartAt (Fin 1 → ℂ) u).symm z)
        ((chartAt (Fin 1 → ℂ) u).symm s) = s
      rw [hchart_val _ _, (hchart_tgt u s).2]
      exact p1Chart0.right_inv trivial
    have hmfd : mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
        ((chartAt (Fin 1 → ℂ) u).symm : (Fin 1 → ℂ) → U0) z =
        ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := by
      ext v
      change (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
        ((chartAt (Fin 1 → ℂ) u).symm : (Fin 1 → ℂ) → U0) z) v = v
      rw [mfderiv, ite_eq_left_iff.mpr fun h => (h hmd_symm).elim]
      change (fderivWithin ℝ
        (writtenInExtChartAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) z
          ((chartAt (Fin 1 → ℂ) u).symm : (Fin 1 → ℂ) → U0))
        (range 𝓘(ℝ, Fin 1 → ℂ)) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) z z)) v = v
      have hrng : range 𝓘(ℝ, Fin 1 → ℂ) = Set.univ := by simp
      rw [hrng, fderivWithin_univ, hw_symm, fderiv_id]
      rfl
    ext v
    rw [chartForm_apply, hmfd]
    simp only [primField, (hchart_tgt u z).2, p1Chart0.right_inv trivial]
    rfl
  let prim : SmoothForm (Fin 1 → ℂ) U0 1 :=
    ⟨primField, fun u => by
      have heq : chartForm primField u = p1FlatOneForm := funext (hchartForm_prim u)
      rw [heq]
      exact contDiff_p1FlatOneForm.contDiffOn⟩
  refine ⟨prim, fun u => ?_⟩
  rw [mfderiv_opens_subtype_val]
  have hmd_chart : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
      (chartAt (Fin 1 → ℂ) u : U0 → (Fin 1 → ℂ)) u :=
    (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, Fin 1 → ℂ)) (n := ∞) (chart_mem_maximalAtlas u)
      (mem_chart_source _ u)).mdifferentiableAt (by simp)
  have hw_chart : writtenInExtChartAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) u
      (chartAt (Fin 1 → ℂ) u : U0 → (Fin 1 → ℂ)) = id := by
    funext s
    change chartAt (Fin 1 → ℂ) u ((chartAt (Fin 1 → ℂ) u).symm s) = s
    rw [hchart_val u _, (hchart_tgt u s).2]
    exact p1Chart0.right_inv trivial
  have hmfd_chart_u : mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
      (chartAt (Fin 1 → ℂ) u : U0 → (Fin 1 → ℂ)) u =
      ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := by
    ext v
    change (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
      (chartAt (Fin 1 → ℂ) u : U0 → (Fin 1 → ℂ)) u) v = v
    rw [mfderiv, ite_eq_left_iff.mpr fun h => (h hmd_chart).elim]
    change (fderivWithin ℝ
      (writtenInExtChartAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) u
        (chartAt (Fin 1 → ℂ) u : U0 → (Fin 1 → ℂ)))
      (range 𝓘(ℝ, Fin 1 → ℂ)) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) u u)) v = v
    have hrng : range 𝓘(ℝ, Fin 1 → ℂ) = Set.univ := by simp
    rw [hrng, fderivWithin_univ, hw_chart, fderiv_id]
    rfl
  change (extDeriv (chartForm primField u) (chartAt (Fin 1 → ℂ) u u)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (chartAt (Fin 1 → ℂ) u : U0 → (Fin 1 → ℂ)) u) =
    (p1TwoFormField u.1).compContinuousLinearMap (ContinuousLinearMap.id ℝ (Fin 1 → ℂ))
  have heq : chartForm primField u = p1FlatOneForm := funext (hchartForm_prim u)
  rw [heq, hmfd_chart_u, hchart_val u u, extDeriv_p1FlatOneForm,
    p1TwoFormField_of_in (hU0_chart u)]
  rfl

/-! ### 6D. Explicit Smooth `2`-Cycle with Period `1` and Non-Exactness of `p1HodgeClass` -/

def p1RSq (t : Fin 2 → ℝ) : ℝ :=
  (t 0 - 1 / 4) ^ 2 + (t 1 - 1 / 4) ^ 2

def p1Chi (t : Fin 2 → ℝ) : ℝ :=
  Real.smoothTransition (3 - 128 * p1RSq t)

def p1Zeta (t : Fin 2 → ℝ) : ℂ :=
  Complex.ofRealCLM (t 0 - 1 / 4) + Complex.ofRealCLM (t 1 - 1 / 4) * Complex.I

def p1ZetaConj (t : Fin 2 → ℝ) : ℂ :=
  Complex.ofRealCLM (t 0 - 1 / 4) - Complex.ofRealCLM (t 1 - 1 / 4) * Complex.I

theorem contDiff_p1RSq : ContDiff ℝ ∞ p1RSq :=
  (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).sub contDiff_const).pow 2).add
    (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).sub contDiff_const).pow 2)

theorem contDiff_p1Chi : ContDiff ℝ ∞ p1Chi :=
  (@Real.smoothTransition.contDiff ⊤).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_p1RSq))

theorem contDiff_p1Zeta : ContDiff ℝ ∞ p1Zeta :=
  (Complex.ofRealCLM.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).sub contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).sub contDiff_const)).mul contDiff_const)

theorem contDiff_p1ZetaConj : ContDiff ℝ ∞ p1ZetaConj :=
  (Complex.ofRealCLM.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).sub contDiff_const)).sub
    ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).sub contDiff_const)).mul contDiff_const)

theorem p1Zeta_mul_conj (t : Fin 2 → ℝ) :
    p1Zeta t * p1ZetaConj t = ((p1RSq t : ℝ) : ℂ) := by
  simp only [p1Zeta, p1ZetaConj, p1RSq, Complex.ofRealCLM_apply]
  calc (((t 0 - 1 / 4 : ℝ) : ℂ) + ((t 1 - 1 / 4 : ℝ) : ℂ) * Complex.I) *
        (((t 0 - 1 / 4 : ℝ) : ℂ) - ((t 1 - 1 / 4 : ℝ) : ℂ) * Complex.I)
      = ((t 0 - 1 / 4 : ℝ) : ℂ) ^ 2 - ((t 1 - 1 / 4 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = ((((t 0 - 1 / 4) ^ 2 + (t 1 - 1 / 4) ^ 2 : ℝ)) : ℂ) := by
      rw [Complex.I_sq]; push_cast; ring

theorem p1Chi_eq_zero_of_le {t : Fin 2 → ℝ} (h : (3 / 128 : ℝ) ≤ p1RSq t) :
    p1Chi t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem p1Chi_eq_one_of_le {t : Fin 2 → ℝ} (h : p1RSq t ≤ 1 / 64) :
    p1Chi t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem p1MapVec_ne_zero (t : Fin 2 → ℝ) :
    (![((p1Chi t : ℝ) : ℂ), p1Zeta t] : Fin 2 → ℂ) ≠ 0 := by
  intro h
  have h0 : p1Chi t = 0 := Complex.ofReal_eq_zero.mp (by simpa using congrFun h 0)
  have h1 : p1Zeta t = 0 := by simpa using congrFun h 1
  have hrsq : p1RSq t = 0 := by
    have hm := p1Zeta_mul_conj t
    rw [h1, zero_mul] at hm
    exact Complex.ofReal_eq_zero.mp hm.symm
  have hchi1 : p1Chi t = 1 := p1Chi_eq_one_of_le (by linarith)
  linarith

/-- Smooth degree-`1` collapsing map `ℝ² → ℙ¹(ℂ)` sending the disk `p1RSq t ≤ 1/64` inside
`stdGeomSimplex 2` holomorphically to `U_0` (`t ↦ [1 : (t₀ - 1/4) + i(t₁ - 1/4)]`) and collapsing
`{ t | 3/128 ≤ p1RSq t }` (including `∂Δ²` and `ℝ² \ (-3/4, 3/4)²`) to `[0 : 1]`. -/
def p1Map (t : Fin 2 → ℝ) : ↥p1Set :=
  ⟨Projectivization.mk ℂ ![((p1Chi t : ℝ) : ℂ), p1Zeta t] (p1MapVec_ne_zero t), trivial⟩

theorem p1Map_eq_inf_of_chi_zero {t : Fin 2 → ℝ} (hchi : p1Chi t = 0) :
    p1Map t = ⟨p1PointInf, trivial⟩ := by
  have hz : p1Zeta t ≠ 0 := fun h => p1MapVec_ne_zero t (by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [hchi]
    · rw [Fin.eq_zero j]; simp [h])
  apply Subtype.ext
  change Projectivization.mk ℂ ![((p1Chi t : ℝ) : ℂ), p1Zeta t] _ =
    Projectivization.mk ℂ ![0, 1] _
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (p1Zeta t) hz, ?_⟩
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [hchi]
  · rw [Fin.eq_zero j]; simp [Units.smul_def]

theorem p1Map_eq_chart0_of_chi_ne_zero {t : Fin 2 → ℝ} (hchi : p1Chi t ≠ 0) :
    p1Map t = p1Chart0.symm (fun _ => (((p1Chi t)⁻¹ : ℝ) : ℂ) * p1Zeta t) := by
  have hc : ((p1Chi t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hchi
  apply Subtype.ext
  change Projectivization.mk ℂ ![((p1Chi t : ℝ) : ℂ), p1Zeta t] _ =
    Projectivization.mk ℂ ![1, (((p1Chi t)⁻¹ : ℝ) : ℂ) * p1Zeta t] _
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((p1Chi t : ℝ) : ℂ) hc, ?_⟩
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [Units.smul_def]
  · rw [Fin.eq_zero j]
    change ((p1Chi t : ℝ) : ℂ) * ((((p1Chi t)⁻¹ : ℝ) : ℂ) * p1Zeta t) = p1Zeta t
    rw [← mul_assoc]
    have hmul : ((p1Chi t : ℝ) : ℂ) * (((p1Chi t)⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hchi
    rw [hmul, one_mul]

theorem p1Map_eq_chart1_of_rsq_pos {t : Fin 2 → ℝ} (hr : 0 < p1RSq t) :
    p1Map t = p1Chart1.symm (fun _ => ((p1Chi t / p1RSq t : ℝ) : ℂ) * p1ZetaConj t) := by
  have hprod : p1Zeta t * p1ZetaConj t = ((p1RSq t : ℝ) : ℂ) := p1Zeta_mul_conj t
  have hr_ne : p1RSq t ≠ 0 := ne_of_gt hr
  have hz : p1Zeta t ≠ 0 := fun h => by
    rw [h, zero_mul] at hprod
    exact hr_ne (Complex.ofReal_eq_zero.mp hprod.symm)
  apply Subtype.ext
  change Projectivization.mk ℂ ![((p1Chi t : ℝ) : ℂ), p1Zeta t] _ =
    Projectivization.mk ℂ ![((p1Chi t / p1RSq t : ℝ) : ℂ) * p1ZetaConj t, 1] _
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (p1Zeta t) hz, ?_⟩
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Matrix.cons_val_zero, Units.smul_def, Pi.smul_apply, smul_eq_mul]
    calc p1Zeta t * (((p1Chi t / p1RSq t : ℝ) : ℂ) * p1ZetaConj t)
        = ((p1Chi t / p1RSq t : ℝ) : ℂ) * (p1Zeta t * p1ZetaConj t) := by ring
      _ = ((p1Chi t / p1RSq t : ℝ) : ℂ) * ((p1RSq t : ℝ) : ℂ) := by rw [hprod]
      _ = ((p1Chi t : ℝ) : ℂ) := by exact_mod_cast div_mul_cancel₀ (p1Chi t) hr_ne
  · rw [Fin.eq_zero j]
    simp [Units.smul_def]

theorem contMDiff_p1Map : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) ∞ p1Map := by
  have hmem0 : p1Chart0 ∈ maximalAtlas 𝓘(ℝ, Fin 1 → ℂ) ∞ ↥p1Set :=
    chartAt_p1_of_inAffineChart_zero (y := ⟨p1PointZero, trivial⟩) one_ne_zero ▸
      chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin 1 → ℂ)) (⟨p1PointZero, trivial⟩ : ↥p1Set)
  have hsymm0 : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (p1Chart0.symm : (Fin 1 → ℂ) → ↥p1Set) :=
    fun _ => contMDiffAt_symm_of_mem_maximalAtlas hmem0 trivial
  have hmem1 : p1Chart1 ∈ maximalAtlas 𝓘(ℝ, Fin 1 → ℂ) ∞ ↥p1Set :=
    chartAt_p1_of_not_inAffineChart_zero (y := ⟨p1PointInf, trivial⟩)
      ((not_inAffineChart_zero_iff p1PointInf).mpr rfl) ▸
      chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin 1 → ℂ)) (⟨p1PointInf, trivial⟩ : ↥p1Set)
  have hsymm1 : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (p1Chart1.symm : (Fin 1 → ℂ) → ↥p1Set) :=
    fun _ => contMDiffAt_symm_of_mem_maximalAtlas hmem1 trivial
  intro t
  by_cases hchi : p1Chi t ≠ 0
  · let g0 : (Fin 2 → ℝ) → (Fin 1 → ℂ) :=
      fun s _ => Complex.ofRealCLM (p1Chi s)⁻¹ * p1Zeta s
    have hg0 : ContDiffAt ℝ ∞ g0 t :=
      contDiffAt_pi.mpr fun _ =>
        (Complex.ofRealCLM.contDiff.contDiffAt.comp t
          (contDiff_p1Chi.contDiffAt.inv hchi)).mul contDiff_p1Zeta.contDiffAt
    have hev : (p1Chart0.symm ∘ g0) =ᶠ[𝓝 t] p1Map := by
      filter_upwards [(isOpen_ne.preimage contDiff_p1Chi.continuous).mem_nhds hchi] with s hs
      exact (p1Map_eq_chart0_of_chi_ne_zero hs).symm
    exact ((hsymm0 (g0 t)).comp t hg0.contMDiffAt).congr_of_eventuallyEq hev.symm
  · rw [not_ne_iff] at hchi
    have hr_pos : 0 < p1RSq t := by
      have hnonneg : 0 ≤ p1RSq t := by
        unfold p1RSq
        positivity
      rcases lt_or_eq_of_le hnonneg with hlt | heq
      · exact hlt
      · exfalso
        have h1 : p1Chi t = 1 := p1Chi_eq_one_of_le (by linarith)
        linarith
    let g1 : (Fin 2 → ℝ) → (Fin 1 → ℂ) :=
      fun s _ => Complex.ofRealCLM (p1Chi s / p1RSq s) * p1ZetaConj s
    have hg1 : ContDiffAt ℝ ∞ g1 t :=
      contDiffAt_pi.mpr fun _ =>
        (Complex.ofRealCLM.contDiff.contDiffAt.comp t
          (contDiff_p1Chi.contDiffAt.div contDiff_p1RSq.contDiffAt (ne_of_gt hr_pos))).mul
          contDiff_p1ZetaConj.contDiffAt
    have hev : (p1Chart1.symm ∘ g1) =ᶠ[𝓝 t] p1Map := by
      filter_upwards [(isOpen_lt continuous_const contDiff_p1RSq.continuous).mem_nhds hr_pos]
        with s hs
      exact (p1Map_eq_chart1_of_rsq_pos hs).symm
    exact ((hsymm1 (g1 t)).comp t hg1.contMDiffAt).congr_of_eventuallyEq hev.symm

def p1BumpProd (t : Fin 2 → ℝ) : ℂ :=
  ((p1Bump (t 0 - 1 / 4) : ℝ) : ℂ) * ((p1Bump (t 1 - 1 / 4) : ℝ) : ℂ)

theorem p1PullbackIntegrand_eq (t : Fin 2 → ℝ) :
    p1TwoForm.field (p1Map t)
      (fun i : Fin 2 =>
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t (Pi.single i (1 : ℝ))) =
    p1BumpProd t := by
  by_cases hr : p1RSq t < 1 / 64
  · let ζCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℂ) :=
      ContinuousLinearMap.pi fun _ =>
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))) +
        ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight Complex.I)
    let c0 : Fin 1 → ℂ := fun _ =>
      (((-1 / 4 : ℝ)) : ℂ) + (((-1 / 4 : ℝ)) : ℂ) * Complex.I
    let ζFn : (Fin 2 → ℝ) → (Fin 1 → ℂ) := (fun _ : Fin 2 → ℝ => c0) + ⇑ζCLM
    have hζ_eq : ∀ s : Fin 2 → ℝ, ζFn s = fun _ => p1Zeta s := by
      intro s
      funext _
      simp only [ζFn, c0, ζCLM, p1Zeta, Pi.add_apply, ContinuousLinearMap.pi_apply,
        add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.smulRight_apply, Complex.real_smul]
      push_cast
      ring
    have hev : p1Map =ᶠ[𝓝 t] (p1Chart0.symm ∘ ζFn) := by
      filter_upwards [(isOpen_lt contDiff_p1RSq.continuous continuous_const).mem_nhds hr]
        with s hs
      have hchi1 : p1Chi s = 1 := p1Chi_eq_one_of_le (le_of_lt hs)
      rw [p1Map_eq_chart0_of_chi_ne_zero (by linarith), hchi1, inv_one, Complex.ofReal_one,
        Function.comp_apply, hζ_eq s]
      congr 1
      funext _
      exact one_mul _
    have hmem0 : p1Chart0 ∈ maximalAtlas 𝓘(ℝ, Fin 1 → ℂ) ∞ ↥p1Set :=
      chartAt_p1_of_inAffineChart_zero (y := ⟨p1PointZero, trivial⟩) one_ne_zero ▸
        chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin 1 → ℂ)) (⟨p1PointZero, trivial⟩ : ↥p1Set)
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
        (p1Chart0.symm : (Fin 1 → ℂ) → ↥p1Set) (ζFn t) :=
      (contMDiffAt_symm_of_mem_maximalAtlas hmem0 trivial).mdifferentiableAt (by simp)
    have hfd_ζ : HasFDerivAt ζFn ζCLM t := by
      have h := (hasFDerivAt_const c0 t).add ζCLM.hasFDerivAt
      rw [zero_add] at h
      exact h
    have hmd_ζ : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) ζFn t :=
      hfd_ζ.differentiableAt.mdifferentiableAt
    have hmf_apply : ∀ v : Fin 2 → ℝ,
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t v : Fin 1 → ℂ) = ζCLM v := by
      intro v
      have h1 := DFunLike.congr_fun
        (hev.mfderiv_eq (I := 𝓘(ℝ, Fin 2 → ℝ)) (I' := 𝓘(ℝ, Fin 1 → ℂ))) v
      change (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t v : Fin 1 → ℂ) =
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) (p1Chart0.symm ∘ ζFn) t v at h1
      have h2 := DFunLike.congr_fun (mfderiv_comp t hmd_symm hmd_ζ) v
      have h3 := DFunLike.congr_fun (mfderiv_p1Chart0_symm (ζFn t))
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) ζFn t v)
      have h4 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) ζFn t v = ζCLM v := by
        rw [mfderiv_eq_fderiv, hfd_ζ.fderiv]
        rfl
      exact h1.trans (h2.trans (h3.trans h4))
    have hpt : p1Map t = p1Chart0.symm (ζFn t) := hev.eq_of_nhds
    have hin0 : inAffineChart 0 (p1Map t).1 := by
      rw [hpt]
      exact (one_ne_zero : (1 : ℂ) ≠ 0)
    have hcoord : p1Chart0 (p1Map t) = ζFn t := by
      rw [hpt]
      exact p1Chart0.right_inv trivial
    have hre : (ζFn t 0).re = t 0 - 1 / 4 := by
      rw [hζ_eq t]
      simp [p1Zeta]
    have him : (ζFn t 0).im = t 1 - 1 / 4 := by
      rw [hζ_eq t]
      simp [p1Zeta]
    have hstd : p1StdTwoForm (fun i : Fin 2 => ζCLM (Pi.single i (1 : ℝ))) = 1 := by
      rw [p1StdTwoForm_apply]
      simp [ζCLM]
    have hf := DFunLike.congr_fun (p1TwoFormField_of_in hin0)
      (fun i : Fin 2 => mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t (Pi.single i (1 : ℝ)))
    refine hf.trans ?_
    change p1FlatTwoForm (p1Chart0 (p1Map t))
      (fun i : Fin 2 =>
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t (Pi.single i (1 : ℝ)) : Fin 1 → ℂ)) =
      p1BumpProd t
    have hvec : (fun i : Fin 2 =>
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t (Pi.single i (1 : ℝ)) : Fin 1 → ℂ)) =
        fun i : Fin 2 => ζCLM (Pi.single i (1 : ℝ)) :=
      funext fun i => hmf_apply (Pi.single i (1 : ℝ))
    rw [hcoord, hvec, p1FlatTwoForm, ContinuousAlternatingMap.smul_apply, hstd, hre, him]
    simp [p1BumpProd, Complex.real_smul]
  · rw [not_lt] at hr
    have habs : (1 / 16 : ℝ) ≤ |t 0 - 1 / 4| ∨ (1 / 16 : ℝ) ≤ |t 1 - 1 / 4| := by
      by_contra hnot
      rcases not_or.mp hnot with ⟨h0, h1⟩
      rw [not_le] at h0 h1
      have hsq0 : (t 0 - 1 / 4) ^ 2 < (1 / 16 : ℝ) ^ 2 := by
        rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
        exact h0
      have hsq1 : (t 1 - 1 / 4) ^ 2 < (1 / 16 : ℝ) ^ 2 := by
        rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
        exact h1
      unfold p1RSq at hr
      linarith
    have hrhs : p1BumpProd t = 0 := by
      unfold p1BumpProd
      rcases habs with h0 | h1
      · rw [p1Bump_eq_zero_of_abs_ge h0]; simp
      · rw [p1Bump_eq_zero_of_abs_ge h1]; simp
    have hlhs : (p1TwoFormField (p1Map t) : (Fin 1 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) = 0 := by
      by_cases hchi : p1Chi t = 0
      · rw [p1Map_eq_inf_of_chi_zero hchi]
        exact p1TwoFormField_of_not_in ((not_inAffineChart_zero_iff p1PointInf).mpr rfl)
      · have hpos : 0 < p1Chi t :=
          lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm hchi)
        have hle1 : p1Chi t ≤ 1 := Real.smoothTransition.le_one _
        have hinv_ge : (1 : ℝ) ≤ (p1Chi t)⁻¹ := (one_le_inv₀ hpos).mpr hle1
        have hpt := p1Map_eq_chart0_of_chi_ne_zero hchi
        have hin0 : inAffineChart 0 (p1Map t).1 := by
          rw [hpt]
          exact (one_ne_zero : (1 : ℂ) ≠ 0)
        rw [p1TwoFormField_of_in hin0, hpt, p1Chart0.right_inv trivial]
        unfold p1FlatTwoForm
        have hre : ((((p1Chi t)⁻¹ : ℝ) : ℂ) * p1Zeta t).re = (p1Chi t)⁻¹ * (t 0 - 1 / 4) := by
          simp [p1Zeta]
        have him : ((((p1Chi t)⁻¹ : ℝ) : ℂ) * p1Zeta t).im = (p1Chi t)⁻¹ * (t 1 - 1 / 4) := by
          simp [p1Zeta]
        rcases habs with h0 | h1
        · have h0' : (1 / 16 : ℝ) ≤ |((((p1Chi t)⁻¹ : ℝ) : ℂ) * p1Zeta t).re| := by
            rw [hre, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
            nlinarith [abs_nonneg (t 0 - 1 / 4)]
          rw [p1Bump_eq_zero_of_abs_ge h0', zero_mul]
          exact zero_smul ℝ p1StdTwoForm
        · have h1' : (1 / 16 : ℝ) ≤ |((((p1Chi t)⁻¹ : ℝ) : ℂ) * p1Zeta t).im| := by
            rw [him, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
            nlinarith [abs_nonneg (t 1 - 1 / 4)]
          rw [p1Bump_eq_zero_of_abs_ge h1', mul_zero]
          exact zero_smul ℝ p1StdTwoForm
    exact (DFunLike.congr_fun hlhs _).trans hrhs.symm

/-- Smooth singular `2`-simplex on `ℙ¹(ℂ)` wrapping `Δ²` around `ℙ¹(ℂ)` with `∂Δ² ↦ [0 : 1]`. -/
def p1Simplex : SmoothSingularSimplex (Fin 1 → ℂ) ↥p1Set 2 where
  toFun t := p1Map t.1
  exists_smooth_ext :=
    ⟨Set.univ, p1Map, isOpen_univ, subset_univ _, contMDiff_p1Map.contMDiffOn, fun _ => rfl⟩

/-- Degenerate constant `k`-simplex at `[0 : 1] ∈ ℙ¹(ℂ)`. -/
def p1ConstSimplex (k : ℕ) : SmoothSingularSimplex (Fin 1 → ℂ) ↥p1Set k where
  toFun _ := ⟨p1PointInf, trivial⟩
  exists_smooth_ext :=
    ⟨Set.univ, fun _ => ⟨p1PointInf, trivial⟩, isOpen_univ, subset_univ _, contMDiffOn_const,
      fun _ => rfl⟩

private theorem smoothSingularSimplex_ext {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    {σ₁ σ₂ : SmoothSingularSimplex E M k} (h : σ₁.toFun = σ₂.toFun) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; congr

theorem p1Simplex_face_eq (j : Fin 3) : p1Simplex.face j = p1ConstSimplex 1 := by
  apply smoothSingularSimplex_ext
  funext s
  change p1Map (simplexFaceMap 1 j s.1) = ⟨p1PointInf, trivial⟩
  apply p1Map_eq_inf_of_chi_zero
  apply p1Chi_eq_zero_of_le
  refine Fin.cases ?_ (fun i => ?_) j
  · have h0 : simplexFaceMap 1 0 s.1 0 = 1 - s.1 0 := by
      simp [simplexFaceMap]
    have h1 : simplexFaceMap 1 0 s.1 1 = s.1 0 := by
      simp [simplexFaceMap]
    unfold p1RSq
    rw [h0, h1]
    nlinarith [sq_nonneg (s.1 0 - 1 / 2)]
  · refine Fin.cases ?_ (fun r => ?_) i
    · have h0 : simplexFaceMap 1 (Fin.succ 0) s.1 0 = 0 := rfl
      unfold p1RSq
      rw [h0]
      nlinarith [sq_nonneg (simplexFaceMap 1 (Fin.succ 0) s.1 1 - 1 / 4)]
    · rw [Fin.eq_zero r]
      have h1 : simplexFaceMap 1 (Fin.succ (Fin.succ 0)) s.1 1 = 0 := rfl
      unfold p1RSq
      rw [h1]
      nlinarith [sq_nonneg (simplexFaceMap 1 (Fin.succ (Fin.succ 0)) s.1 0 - 1 / 4)]

theorem p1ConstSimplex_face_eq (j : Fin 3) :
    (p1ConstSimplex 2).face j = p1ConstSimplex 1 :=
  smoothSingularSimplex_ext rfl

/-- Fundamental smooth singular `2`-cycle `p1Simplex - p1ConstSimplex 2` on `ℙ¹(ℂ)`. -/
def p1Cycle : SmoothSingularSimplex (Fin 1 → ℂ) ↥p1Set 2 →₀ ℤ :=
  Finsupp.single p1Simplex 1 + Finsupp.single (p1ConstSimplex 2) (-1)

theorem isSmoothSingularCycle_p1Cycle : IsSmoothSingularCycle 2 p1Cycle := by
  change smoothSingularBoundary 1 p1Cycle = 0
  unfold p1Cycle smoothSingularBoundary
  rw [map_add, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single,
    AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [AddMonoidHom.mk'_apply, p1Simplex_face_eq, p1ConstSimplex_face_eq]
  ext τ
  simp

/-- The period of `p1ClosedForm` over the smooth singular `2`-cycle `p1Cycle` equals
`((1 : ℚ) : ℂ)`. -/
theorem chainIntegral_p1Cycle_p1ClosedForm :
    chainIntegral p1Cycle p1ClosedForm.val = ((1 : ℚ) : ℂ) := by
  have hsimp1 : simplexIntegral p1Simplex p1ClosedForm.val = 1 := by
    rw [simplexIntegral_eq_of_smooth_ext p1Simplex p1ClosedForm.val isOpen_univ (subset_univ _)
      contMDiff_p1Map.contMDiffOn (fun _ => rfl)]
    simp_rw [show p1ClosedForm.val = p1TwoForm from rfl, p1PullbackIntegrand_eq]
    have hsupp : ∀ t : Fin 2 → ℝ, t ∉ stdGeomSimplex 2 → p1BumpProd t = 0 := by
      intro t ht
      by_contra hne
      apply ht
      have h0_lt : |t 0 - 1 / 4| < 1 / 16 := by
        by_contra hge
        exact hne (by
          unfold p1BumpProd
          rw [p1Bump_eq_zero_of_abs_ge (not_lt.mp hge)]
          simp)
      have h1_lt : |t 1 - 1 / 4| < 1 / 16 := by
        by_contra hge
        exact hne (by
          unfold p1BumpProd
          rw [p1Bump_eq_zero_of_abs_ge (not_lt.mp hge)]
          simp)
      rcases abs_lt.mp h0_lt with ⟨hl0, hu0⟩
      rcases abs_lt.mp h1_lt with ⟨hl1, hu1⟩
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · linarith
        · rw [Fin.eq_zero j]
          change 0 ≤ t 1
          linarith
      · rw [Fin.sum_univ_two]; linarith
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hprod_eq : ∀ t : Fin 2 → ℝ,
        p1BumpProd t = ∏ i : Fin 2, ((p1Bump (t i - 1 / 4) : ℝ) : ℂ) := by
      intro t
      rw [Fin.prod_univ_two]
      rfl
    simp_rw [hprod_eq]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_pow
        (f := fun u : ℝ => ((p1Bump (u - 1 / 4) : ℝ) : ℂ)),
      integral_p1Bump_shift, Fintype.card_fin]
    norm_num
  have hsimp0 : simplexIntegral (p1ConstSimplex 2) p1ClosedForm.val = 0 := by
    rw [simplexIntegral_eq_of_smooth_ext (p1ConstSimplex 2) p1ClosedForm.val isOpen_univ
      (subset_univ _) contMDiffOn_const (fun _ => rfl)]
    have h0 : (p1ClosedForm.val.field ⟨p1PointInf, trivial⟩ :
        (Fin 1 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) = 0 :=
      p1TwoFormField_of_not_in ((not_inAffineChart_zero_iff p1PointInf).mpr rfl)
    have hfn : ∀ t : Fin 2 → ℝ,
        p1ClosedForm.val.field (⟨p1PointInf, trivial⟩ : ↥p1Set)
          (fun i : Fin 2 =>
            mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ)
              (fun _ : Fin 2 → ℝ => (⟨p1PointInf, trivial⟩ : ↥p1Set)) t (Pi.single i 1)) = 0 :=
      fun _ => DFunLike.congr_fun h0 _
    simp_rw [hfn, MeasureTheory.integral_zero]
  rw [p1Cycle, chainIntegral_add, chainIntegral_single, chainIntegral_single, hsimp1, hsimp0]
  norm_num

private def p1DualForm (i : Fin 2) (c : ℂ) : (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℂ (0 : Fin 1)
    ((ContinuousLinearMap.proj (R := ℝ) i).smulRight c)

private theorem p1OneForm_fin2_decomp (B : (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℂ) :
    B = (B (fun _ => Pi.single 0 1)).re • p1DualForm 0 1 +
        (B (fun _ => Pi.single 0 1)).im • p1DualForm 0 Complex.I +
        (B (fun _ => Pi.single 1 1)).re • p1DualForm 1 1 +
        (B (fun _ => Pi.single 1 1)).im • p1DualForm 1 Complex.I := by
  let e0 : Fin 2 → ℝ := Pi.single 0 1
  let e1 : Fin 2 → ℝ := Pi.single 1 1
  ext w
  have hw : w = Function.update w 0 ((w 0 0) • e0 + (w 0 1) • e1) := by
    funext j
    rw [Fin.eq_zero j, Function.update_self]
    funext k
    refine Fin.cases ?_ (fun r => ?_) k
    · simp [e0, e1]
    · rw [Fin.eq_zero r]; simp [e0, e1]
  have hBw : B w = ((w 0 0 : ℝ) : ℂ) * B (fun _ => e0) + ((w 0 1 : ℝ) : ℂ) * B (fun _ => e1) := by
    conv_lhs => rw [hw]
    change B.toAlternatingMap (Function.update w 0 ((w 0 0) • e0 + (w 0 1) • e1)) = _
    rw [B.toAlternatingMap.map_update_add, B.toAlternatingMap.map_update_smul,
      B.toAlternatingMap.map_update_smul]
    have hu0 : Function.update w 0 e0 = fun _ => e0 := funext fun j => by rw [Fin.eq_zero j]; simp
    have hu1 : Function.update w 0 e1 = fun _ => e1 := funext fun j => by rw [Fin.eq_zero j]; simp
    change (w 0 0) • B (Function.update w 0 e0) + (w 0 1) • B (Function.update w 0 e1) = _
    rw [hu0, hu1, Complex.real_smul, Complex.real_smul]
  change B w = _
  rw [hBw]
  apply Complex.ext <;> simp [p1DualForm, e0, e1, Complex.real_smul] <;> ring

private theorem p1OneForm_fin1_apply (A : (Fin 1 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (u : Fin 1 → ℂ) :
    A (fun _ => u) =
      ((u 0).re : ℂ) * A (fun _ => fun _ => 1) +
      ((u 0).im : ℂ) * A (fun _ => fun _ => Complex.I) := by
  let b0 : Fin 1 → ℂ := fun _ => 1
  let b1 : Fin 1 → ℂ := fun _ => Complex.I
  let w : Fin 1 → (Fin 1 → ℂ) := fun _ => u
  have hw : w = Function.update w 0 ((u 0).re • b0 + (u 0).im • b1) := by
    funext j
    rw [Fin.eq_zero j, Function.update_self]
    funext k
    rw [Fin.eq_zero k]
    apply Complex.ext <;> simp [w, b0, b1]
  change A w = _
  conv_lhs => rw [hw]
  change A.toAlternatingMap (Function.update w 0 ((u 0).re • b0 + (u 0).im • b1)) = _
  rw [A.toAlternatingMap.map_update_add, A.toAlternatingMap.map_update_smul,
    A.toAlternatingMap.map_update_smul]
  have hu0 : Function.update w 0 b0 = fun _ => b0 := funext fun j => by rw [Fin.eq_zero j]; simp
  have hu1 : Function.update w 0 b1 = fun _ => b1 := funext fun j => by rw [Fin.eq_zero j]; simp
  change (u 0).re • A (Function.update w 0 b0) + (u 0).im • A (Function.update w 0 b1) = _
  rw [hu0, hu1, Complex.real_smul, Complex.real_smul]

private theorem integral_deriv_eq_zero_of_eq_zero_outside {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : ∀ u : ℝ, (3 / 4 : ℝ) < |u| → φ u = 0) :
    ∫ u : ℝ, deriv φ u = 0 := by
  have hcompl : ∀ u : ℝ, u ∉ Set.Ioc (-1 : ℝ) 1 → deriv φ u = 0 := by
    intro u hu
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    have habs : (3 / 4 : ℝ) < |u| := by
      rcases hu with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hev : φ =ᶠ[𝓝 u] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds habs] with w hw
      exact hsupp w hw
    rw [hev.deriv_eq]
    simp
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_deriv_of_contDiffOn_Icc (hφ.of_le (by decide)).contDiffOn
      (by norm_num),
    hsupp 1 (by norm_num), hsupp (-1) (by norm_num), sub_self]

/-- **Positive-Dimensional Cohomology Non-Triviality (`p1HodgeClass ≠ 0`)**: the `(1, 1)`-class
`p1HodgeClass ∈ H²_dR(ℙ¹(ℂ), ℂ)` is non-exact (`p1HodgeClass ≠ 0`), proved by pulling back any
hypothetical global `1`-form primitive along `p1Map : ℝ² → ℙ¹(ℂ)` to a compactly supported `1`-form
on `ℝ²` and applying Fubini + 1D FTC (`0 = 1`). -/
theorem p1HodgeClass_ne_zero : p1HodgeClass ≠ 0 := by
  intro hzero
  let _ : AddCommGroup ↥(closedForms (E := Fin 1 → ℂ) (M := ↥p1Set) 2) :=
    Submodule.addCommGroup (R := ℝ) (M := SmoothForm (Fin 1 → ℂ) ↥p1Set 2)
      (closedForms (E := Fin 1 → ℂ) (M := ↥p1Set) 2)
  have hcls : deRhamClass p1ClosedForm =
      deRhamClass (0 : ↥(closedForms (E := Fin 1 → ℂ) (M := ↥p1Set) 2)) := by
    simpa [p1HodgeClass, deRhamClass_zero] using hzero
  obtain ⟨η, hη⟩ := (deRhamClass_eq_iff p1ClosedForm 0).mp hcls
  have hdη : η.exteriorDerivative = p1TwoForm := by
    rw [sub_zero] at hη
    exact congrArg Subtype.val hη
  let ηCoe (x : ↥p1Set) (w : Fin 1 → (Fin 1 → ℂ)) : ℂ :=
    (η.field x : (Fin 1 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) w
  let β : (Fin 2 → ℝ) → (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℂ := fun t =>
    (η.field (p1Map t)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t)
  have hβ_chart : ∀ t : Fin 2 → ℝ,
      ContDiffAt ℝ ∞ β t ∧
      extDeriv β t =
        (η.exteriorDerivative.field (p1Map t)).compContinuousLinearMap
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t) := by
    intro t
    let y : ↥p1Set := p1Map t
    let ψ := chartAt (Fin 1 → ℂ) y
    have hy_src : y ∈ ψ.source := mem_chart_source (Fin 1 → ℂ) y
    have hy_tgt : ψ y ∈ ψ.target := ψ.map_source hy_src
    let g : (Fin 2 → ℝ) → (Fin 1 → ℂ) := ψ ∘ p1Map
    have hψ_at : ContMDiffAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ ψ y :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas y) hy_src
    have hg_at : ContDiffAt ℝ ∞ g t :=
      contMDiffAt_iff_contDiffAt.mp (hψ_at.comp t (contMDiff_p1Map t))
    have hω_at : ContDiffAt ℝ ∞ (chartForm η.field y) (g t) :=
      η.contDiffAt_chartForm y hy_tgt
    have hev : β =ᶠ[𝓝 t]
        (fun s => (chartForm η.field y (g s)).compContinuousLinearMap (fderiv ℝ g s)) := by
      filter_upwards [(contMDiff_p1Map t).continuousAt.eventually
        (ψ.open_source.mem_nhds hy_src)] with s hs_src
      have hψ_s : ContMDiffAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ ψ (p1Map s) :=
        contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas y) hs_src
      have hψ_symm_s : ContMDiffAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞
          (ψ.symm : (Fin 1 → ℂ) → ↥p1Set) (g s) :=
        contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas y) (ψ.map_source hs_src)
      have hev_map : p1Map =ᶠ[𝓝 s] (ψ.symm ∘ g) := by
        filter_upwards [(contMDiff_p1Map s).continuousAt.eventually
          (ψ.open_source.mem_nhds hs_src)] with r hr
        exact (ψ.left_inv hr).symm
      have hmf_s : ∀ u : Fin 2 → ℝ,
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map s u : Fin 1 → ℂ) =
            mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (ψ.symm : (Fin 1 → ℂ) → ↥p1Set) (g s)
              (fderiv ℝ g s u) := by
        intro u
        have h1 := DFunLike.congr_fun
          (hev_map.mfderiv_eq (I := 𝓘(ℝ, Fin 2 → ℝ)) (I' := 𝓘(ℝ, Fin 1 → ℂ))) u
        change (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map s u : Fin 1 → ℂ) =
          mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) (ψ.symm ∘ g) s u at h1
        have h2 := DFunLike.congr_fun
          (mfderiv_comp s (hψ_symm_s.mdifferentiableAt (by simp))
            ((hψ_s.comp s (contMDiff_p1Map s)).mdifferentiableAt (by simp))) u
        have h3 : (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) g s u : Fin 1 → ℂ) = fderiv ℝ g s u :=
          DFunLike.congr_fun (mfderiv_eq_fderiv (f := g) (x := s)) u
        have h23 :
            (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
              (ψ.symm : (Fin 1 → ℂ) → ↥p1Set) (g s) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
              (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) g s u) =
            (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
              (ψ.symm : (Fin 1 → ℂ) → ↥p1Set) (g s) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
              (fderiv ℝ g s u) :=
          congrArg _ h3
        exact h1.trans (h2.trans h23)
      have hpt_s : ψ.symm (g s) = p1Map s := ψ.left_inv hs_src
      ext v
      change ηCoe (p1Map s)
          (fun i => (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map s (v i) : Fin 1 → ℂ)) =
        ηCoe (ψ.symm (g s))
          (fun i => mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
            (ψ.symm : (Fin 1 → ℂ) → ↥p1Set) (g s) (fderiv ℝ g s (v i)))
      rw [hpt_s]
      congr 1
      funext i
      exact hmf_s (v i)
    let locPull : (Fin 2 → ℝ) → (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℂ :=
      fun s => (chartForm η.field y (g s)).compContinuousLinearMap (fderiv ℝ g s)
    have hcomp_eval : ∀ v : Fin 2 → ℝ,
        ContDiffAt ℝ ∞ (fun s => locPull s (fun _ => v)) t := by
      intro v
      let ev1 : ((Fin 1 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousAlternatingMap.apply ℝ (Fin 1 → ℂ) ℂ (fun _ => fun _ => 1)
      let evI : ((Fin 1 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousAlternatingMap.apply ℝ (Fin 1 → ℂ) ℂ (fun _ => fun _ => Complex.I)
      have hfdv : ContDiffAt ℝ ∞ (fun s => fderiv ℝ g s v) t :=
        (hg_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      have hc1 : ContDiffAt ℝ ∞ (fun s => ev1 (chartForm η.field y (g s))) t :=
        ev1.contDiff.contDiffAt.comp t (hω_at.comp t hg_at)
      have hcI : ContDiffAt ℝ ∞ (fun s => evI (chartForm η.field y (g s))) t :=
        evI.contDiff.contDiffAt.comp t (hω_at.comp t hg_at)
      have hfn : (fun s => locPull s (fun _ => v)) =
          fun s =>
            Complex.ofRealCLM (p1ReCLM (fderiv ℝ g s v)) * ev1 (chartForm η.field y (g s)) +
            Complex.ofRealCLM (p1ImCLM (fderiv ℝ g s v)) * evI (chartForm η.field y (g s)) := by
        funext s
        exact p1OneForm_fin1_apply (chartForm η.field y (g s)) (fderiv ℝ g s v)
      rw [hfn]
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp t
          (p1ReCLM.contDiff.contDiffAt.comp t hfdv)).mul hc1).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp t
          (p1ImCLM.contDiff.contDiffAt.comp t hfdv)).mul hcI)
    have hloc_at : ContDiffAt ℝ ∞ locPull t := by
      have hfn : locPull = fun s =>
          (Complex.reCLM (locPull s (fun _ => Pi.single 0 1))) • p1DualForm 0 1 +
          (Complex.imCLM (locPull s (fun _ => Pi.single 0 1))) • p1DualForm 0 Complex.I +
          (Complex.reCLM (locPull s (fun _ => Pi.single 1 1))) • p1DualForm 1 1 +
          (Complex.imCLM (locPull s (fun _ => Pi.single 1 1))) • p1DualForm 1 Complex.I :=
        funext fun s => p1OneForm_fin2_decomp (locPull s)
      rw [hfn]
      have h0 := hcomp_eval (Pi.single 0 1)
      have h1 := hcomp_eval (Pi.single 1 1)
      exact ((((Complex.reCLM.contDiff.contDiffAt.comp t h0).smul contDiffAt_const).add
        ((Complex.imCLM.contDiff.contDiffAt.comp t h0).smul contDiffAt_const)).add
        ((Complex.reCLM.contDiff.contDiffAt.comp t h1).smul contDiffAt_const)).add
        ((Complex.imCLM.contDiff.contDiffAt.comp t h1).smul contDiffAt_const)
    refine ⟨hloc_at.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.extDeriv_eq, extDeriv_pullback (hω_at.differentiableAt (by simp)) hg_at (by simp)]
    have hmf_g : ∀ u : Fin 2 → ℝ,
        fderiv ℝ g t u =
          mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ψ y
            (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t u) := by
      intro u
      have h1 := DFunLike.congr_fun
        (mfderiv_comp t (hψ_at.mdifferentiableAt (by simp))
          ((contMDiff_p1Map t).mdifferentiableAt (by simp))) u
      have h2 := DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := g) (x := t)) u
      exact h2.symm.trans h1
    ext v
    change extDeriv (chartForm η.field y) (ψ y) (fun i => fderiv ℝ g t (v i)) =
      extDeriv (chartForm η.field y) (ψ y)
        (fun i => mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ψ y
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t (v i)))
    congr 1
    funext i
    exact hmf_g (v i)
  have hβ_smooth : ContDiff ℝ ∞ β := contDiff_iff_contDiffAt.mpr fun t => (hβ_chart t).1
  have hβ_zero : ∀ t : Fin 2 → ℝ, (3 / 4 : ℝ) < |t 0| ∨ (3 / 4 : ℝ) < |t 1| → β t = 0 := by
    intro t ht
    have hopen : IsOpen { s : Fin 2 → ℝ | (3 / 4 : ℝ) < |s 0| ∨ (3 / 4 : ℝ) < |s 1| } :=
      (isOpen_lt continuous_const (continuous_abs.comp (continuous_apply 0))).union
        (isOpen_lt continuous_const (continuous_abs.comp (continuous_apply 1)))
    have hev_const : p1Map =ᶠ[𝓝 t] fun _ => (⟨p1PointInf, trivial⟩ : ↥p1Set) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      apply p1Map_eq_inf_of_chi_zero
      apply p1Chi_eq_zero_of_le
      unfold p1RSq
      rcases hs with h0 | h1
      · rcases lt_abs.mp h0 with hp | hn
        · nlinarith [sq_nonneg (s 1 - 1 / 4)]
        · nlinarith [sq_nonneg (s 1 - 1 / 4)]
      · rcases lt_abs.mp h1 with hp | hn
        · nlinarith [sq_nonneg (s 0 - 1 / 4)]
        · nlinarith [sq_nonneg (s 0 - 1 / 4)]
    have hmf0 : ∀ u : Fin 2 → ℝ,
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t u : Fin 1 → ℂ) = 0 := by
      intro u
      have h1 := DFunLike.congr_fun
        (hev_const.mfderiv_eq (I := 𝓘(ℝ, Fin 2 → ℝ)) (I' := 𝓘(ℝ, Fin 1 → ℂ))) u
      change (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t u : Fin 1 → ℂ) =
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ)
          (fun _ : Fin 2 → ℝ => (⟨p1PointInf, trivial⟩ : ↥p1Set)) t u at h1
      rw [h1, mfderiv_const]
      rfl
    let A : (Fin 1 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := η.field (p1Map t)
    ext v
    change A (fun i => (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t (v i) : Fin 1 → ℂ)) = 0
    have harg : (fun i : Fin 1 =>
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 1 → ℂ) p1Map t (v i) : Fin 1 → ℂ)) =
        fun _ => (0 : Fin 1 → ℂ) :=
      funext fun i => hmf0 (v i)
    rw [harg, p1OneForm_fin1_apply A 0]
    simp
  let e0 : Fin 2 → ℝ := Pi.single 0 1
  let e1 : Fin 2 → ℝ := Pi.single 1 1
  let β0 : (Fin 2 → ℝ) → ℂ :=
    (ContinuousAlternatingMap.apply ℝ (Fin 2 → ℝ) ℂ (fun _ : Fin 1 => e0)) ∘ β
  let β1 : (Fin 2 → ℝ) → ℂ :=
    (ContinuousAlternatingMap.apply ℝ (Fin 2 → ℝ) ℂ (fun _ : Fin 1 => e1)) ∘ β
  have hβ0_smooth : ContDiff ℝ ∞ β0 :=
    (ContinuousAlternatingMap.apply ℝ (Fin 2 → ℝ) ℂ (fun _ : Fin 1 => e0)).contDiff.comp hβ_smooth
  have hβ1_smooth : ContDiff ℝ ∞ β1 :=
    (ContinuousAlternatingMap.apply ℝ (Fin 2 → ℝ) ℂ (fun _ : Fin 1 => e1)).contDiff.comp hβ_smooth
  let pairVec : ℝ → ℝ → (Fin 2 → ℝ) := fun x y => ![x, y]
  have hpair_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => pairVec p.1 p.2) := by
    rw [contDiff_pi]
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact contDiff_fst
    · rw [Fin.eq_zero j]; exact contDiff_snd
  have hext_eq : ∀ x y : ℝ,
      fderiv ℝ β1 (pairVec x y) e0 - fderiv ℝ β0 (pairVec x y) e1 =
        ((p1Bump (x - 1 / 4) : ℝ) : ℂ) * ((p1Bump (y - 1 / 4) : ℝ) : ℂ) := by
    intro x y
    let t := pairVec x y
    let stdVec : Fin 2 → (Fin 2 → ℝ) := fun i => Pi.single i (1 : ℝ)
    have hpull : extDeriv β t stdVec = p1BumpProd t := by
      rw [(hβ_chart t).2, hdη]
      exact p1PullbackIntegrand_eq t
    have happly :=
      extDeriv_apply (hβ_smooth.differentiable (by simp) t) (v := stdVec)
    rw [Fin.sum_univ_two] at happly
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul] at happly
    have hr0 : Fin.removeNth (0 : Fin 2) stdVec = fun _ => e1 :=
      funext fun j => by rw [Fin.eq_zero j]; rfl
    have hr1 : Fin.removeNth (1 : Fin 2) stdVec = fun _ => e0 :=
      funext fun j => by rw [Fin.eq_zero j]; rfl
    rw [hr0, hr1] at happly
    have h1 : fderiv ℝ (fun s => β s (fun _ => e1)) t (stdVec 0) -
        fderiv ℝ (fun s => β s (fun _ => e0)) t (stdVec 1) = p1BumpProd t :=
      happly.symm.trans hpull
    have hfn1 : (fun s => β s (fun _ => e1)) = β1 := rfl
    have hfn0 : (fun s => β s (fun _ => e0)) = β0 := rfl
    have hs0 : stdVec 0 = e0 := rfl
    have hs1 : stdVec 1 = e1 := rfl
    rw [hfn1, hfn0, hs0, hs1] at h1
    simpa [p1BumpProd, t, pairVec] using h1
  let D1 : ℝ → ℝ → ℂ := fun x y => fderiv ℝ β1 (pairVec x y) e0
  let D0 : ℝ → ℝ → ℂ := fun x y => fderiv ℝ β0 (pairVec x y) e1
  have hD1_cont : Continuous (Function.uncurry D1) :=
    (((hβ1_smooth.fderiv_right (m := 1) (by simp)).continuous.comp hpair_smooth.continuous).clm_apply
      continuous_const)
  have hD0_cont : Continuous (Function.uncurry D0) :=
    (((hβ0_smooth.fderiv_right (m := 1) (by simp)).continuous.comp hpair_smooth.continuous).clm_apply
      continuous_const)
  have hD1_supp : HasCompactSupport (Function.uncurry D1) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) ?_
    rintro ⟨x, y⟩ hmem
    rw [Function.mem_support] at hmem
    by_contra hnot
    apply hmem
    have hout : (3 / 4 : ℝ) < |x| ∨ (3 / 4 : ℝ) < |y| := by
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc, not_and_or] at hnot
      rcases hnot with hx | hy
      · left
        rw [not_and_or, not_le, not_le] at hx
        rcases hx with hlt | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      · right
        rw [not_and_or, not_le, not_le] at hy
        rcases hy with hlt | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
    have hopen : IsOpen { s : Fin 2 → ℝ | (3 / 4 : ℝ) < |s 0| ∨ (3 / 4 : ℝ) < |s 1| } :=
      (isOpen_lt continuous_const (continuous_abs.comp (continuous_apply 0))).union
        (isOpen_lt continuous_const (continuous_abs.comp (continuous_apply 1)))
    have ht_mem : pairVec x y ∈ { s : Fin 2 → ℝ | (3 / 4 : ℝ) < |s 0| ∨ (3 / 4 : ℝ) < |s 1| } := by
      simpa [pairVec] using hout
    have hev0 : β1 =ᶠ[𝓝 (pairVec x y)] 0 := by
      filter_upwards [hopen.mem_nhds ht_mem] with s hs
      simp [β1, hβ_zero s hs]
    change (fderiv ℝ β1 (pairVec x y)) e0 = 0
    rw [hev0.fderiv_eq]
    simp
  have hD0_int_y : ∀ x : ℝ, Integrable (fun y : ℝ => D0 x y) volume ∧ ∫ y : ℝ, D0 x y = 0 := by
    intro x
    let φ : ℝ → ℂ := fun v => β0 (pairVec x v)
    have hφ_smooth : ContDiff ℝ ∞ φ :=
      hβ0_smooth.comp (hpair_smooth.comp (contDiff_const.prodMk contDiff_id))
    have hderiv_eq : ∀ y : ℝ, D0 x y = deriv φ y := by
      intro y
      let L2 : ℝ →L[ℝ] (Fin 2 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight e1
      have hhd : HasDerivAt (fun v : ℝ => pairVec x v) e1 y := by
        have h1 : HasDerivAt ((fun _ : ℝ => pairVec x 0) + ⇑L2) (L2 1) y := by
          have h := (hasDerivAt_const y (pairVec x 0)).add L2.hasDerivAt
          rw [zero_add] at h
          exact h
        have hfn : ((fun _ : ℝ => pairVec x 0) + ⇑L2) =
            fun v : ℝ => pairVec x v := by
          funext v k
          refine Fin.cases ?_ (fun j => ?_) k
          · simp [pairVec, L2, e1]
          · rw [Fin.eq_zero j]; simp [pairVec, L2, e1]
        have hl1 : L2 1 = e1 := by simp [L2]
        rwa [hfn, hl1] at h1
      have hc :=
        ((hβ0_smooth.differentiable (by simp) (pairVec x y)).hasFDerivAt.comp_hasDerivAt y hhd).deriv
      exact hc.symm
    have hφ_supp : ∀ v : ℝ, (3 / 4 : ℝ) < |v| → φ v = 0 := fun v hv => by
      simp [φ, β0, hβ_zero (pairVec x v) (Or.inr (by simpa [pairVec] using hv))]
    refine ⟨Continuous.integrable_of_hasCompactSupport
      (hD0_cont.comp (continuous_const.prodMk continuous_id)) ?_, ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
      intro y hy
      rw [Function.mem_support, hderiv_eq y] at hy
      by_contra hnot
      apply hy
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have habs : (3 / 4 : ℝ) < |y| := by
        rcases hnot with hlt | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hev : φ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds habs] with w hw
        exact hφ_supp w hw
      rw [hev.deriv_eq]
      simp
    · simp_rw [hderiv_eq]
      exact integral_deriv_eq_zero_of_eq_zero_outside hφ_smooth hφ_supp
  have hD1_int_x : ∀ y : ℝ, ∫ x : ℝ, D1 x y = 0 := by
    intro y
    let φ : ℝ → ℂ := fun u => β1 (pairVec u y)
    have hφ_smooth : ContDiff ℝ ∞ φ :=
      hβ1_smooth.comp (hpair_smooth.comp (contDiff_id.prodMk contDiff_const))
    have hderiv_eq : ∀ x : ℝ, D1 x y = deriv φ x := by
      intro x
      let L1 : ℝ →L[ℝ] (Fin 2 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight e0
      have hhd : HasDerivAt (fun u : ℝ => pairVec u y) e0 x := by
        have h1 : HasDerivAt ((fun _ : ℝ => pairVec 0 y) + ⇑L1) (L1 1) x := by
          have h := (hasDerivAt_const x (pairVec 0 y)).add L1.hasDerivAt
          rw [zero_add] at h
          exact h
        have hfn : ((fun _ : ℝ => pairVec 0 y) + ⇑L1) =
            fun u : ℝ => pairVec u y := by
          funext u k
          refine Fin.cases ?_ (fun j => ?_) k
          · simp [pairVec, L1, e0]
          · rw [Fin.eq_zero j]; simp [pairVec, L1, e0]
        have hl1 : L1 1 = e0 := by simp [L1]
        rwa [hfn, hl1] at h1
      have hc :=
        ((hβ1_smooth.differentiable (by simp) (pairVec x y)).hasFDerivAt.comp_hasDerivAt x hhd).deriv
      exact hc.symm
    have hφ_supp : ∀ u : ℝ, (3 / 4 : ℝ) < |u| → φ u = 0 := fun u hu => by
      simp [φ, β1, hβ_zero (pairVec u y) (Or.inl (by simpa [pairVec] using hu))]
    simp_rw [hderiv_eq]
    exact integral_deriv_eq_zero_of_eq_zero_outside hφ_smooth hφ_supp
  have hD1_int_y : ∀ x : ℝ, Integrable (fun y : ℝ => D1 x y) volume := by
    intro x
    refine Continuous.integrable_of_hasCompactSupport
      (hD1_cont.comp (continuous_const.prodMk continuous_id)) ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hnot
    apply hy
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    have habs : (3 / 4 : ℝ) < |y| := by
      rcases hnot with hlt | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hopen : IsOpen { s : Fin 2 → ℝ | (3 / 4 : ℝ) < |s 1| } :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_apply 1))
    have ht_mem : pairVec x y ∈ { s : Fin 2 → ℝ | (3 / 4 : ℝ) < |s 1| } := by
      simpa [pairVec] using habs
    have hev0 : β1 =ᶠ[𝓝 (pairVec x y)] 0 := by
      filter_upwards [hopen.mem_nhds ht_mem] with s hs
      simp [β1, hβ_zero s (Or.inr hs)]
    change (fderiv ℝ β1 (pairVec x y)) e0 = 0
    rw [hev0.fderiv_eq]
    simp
  have hswap :=
    MeasureTheory.integral_integral_swap_of_hasCompactSupport hD1_cont hD1_supp
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hlhs_zero : ∫ x : ℝ, ∫ y : ℝ, (D1 x y - D0 x y) = 0 := by
    have hinner : ∀ x : ℝ, ∫ y : ℝ, (D1 x y - D0 x y) = ∫ y : ℝ, D1 x y := by
      intro x
      rw [MeasureTheory.integral_sub (hD1_int_y x) (hD0_int_y x).1, (hD0_int_y x).2, sub_zero]
    simp_rw [hinner]
    rw [hswap]
    simp_rw [hD1_int_x, MeasureTheory.integral_zero]
  have hrhs_one :
      ∫ x : ℝ, ∫ y : ℝ,
        (((p1Bump (x - 1 / 4) : ℝ) : ℂ) * ((p1Bump (y - 1 / 4) : ℝ) : ℂ)) = 1 := by
    have hinner : ∀ x : ℝ,
        (∫ y : ℝ, ((p1Bump (x - 1 / 4) : ℝ) : ℂ) * ((p1Bump (y - 1 / 4) : ℝ) : ℂ)) =
          ((p1Bump (x - 1 / 4) : ℝ) : ℂ) := by
      intro x
      have hsmul :
          (fun y : ℝ => ((p1Bump (x - 1 / 4) : ℝ) : ℂ) * ((p1Bump (y - 1 / 4) : ℝ) : ℂ)) =
          fun y : ℝ => (p1Bump (x - 1 / 4)) • ((p1Bump (y - 1 / 4) : ℝ) : ℂ) := by
        funext y
        simp [Complex.real_smul]
      rw [hsmul, MeasureTheory.integral_smul, integral_p1Bump_shift, Complex.real_smul, mul_one]
    have hcongr :
        (∫ x : ℝ, ∫ y : ℝ,
          (((p1Bump (x - 1 / 4) : ℝ) : ℂ) * ((p1Bump (y - 1 / 4) : ℝ) : ℂ))) =
        ∫ x : ℝ, ((p1Bump (x - 1 / 4) : ℝ) : ℂ) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hinner)
    exact hcongr.trans integral_p1Bump_shift
  dsimp only [D1, D0] at hlhs_zero
  simp_rw [hext_eq] at hlhs_zero
  rw [hrhs_one] at hlhs_zero
  exact one_ne_zero hlhs_zero

end ProjectiveLineWitness

end TruthMines.Results.RationalHodgeConjecture
