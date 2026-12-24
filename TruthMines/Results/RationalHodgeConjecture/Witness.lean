/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TruthMines.Core.Geometry.Hodge.ChernWeil.HolomorphicChernTypes
public import TruthMines.Results.RationalHodgeConjecture.Statement

/-!
# Witnesses, Simplicial Chain Sanity & Non-Vacuity Theorems for `RationalHodgeConjecture`

Machine-checked sanity, non-vacuity, and compatibility theorems (`0` incomplete proofs) accompanying
`TruthMines.Results.RationalHodgeConjecture.Statement`:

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
   - `exists_hodge_not_rational_class_p0`: exhibits a Hodge `(0, 0)`-class `γ_I` (`value = i`) on
     `ℙ⁰(ℂ)` failing `IsRationalDeRhamClass` (period rationality non-triviality).
   - `not_hasCodimensionAtLeast_p0_succ`: proves `¬ HasCodimensionAtLeast p0Set p0Set (p + 1)`
     (codimension bound non-triviality).
   - `rationalHodgeConjecture_p0`: proves the conclusion `IsAlgebraicDeRhamClass` of
     `Claim.rationalHodgeConjecture` on `ℙ⁰(ℂ)` across all codimensions `p : ℕ`.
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

/-- Full verification of `Claim.rationalHodgeConjecture` on `X = ℙ⁰(ℂ)` across all codimensions
`p : ℕ`. -/
theorem rationalHodgeConjecture_p0 (p : ℕ)
    (γ : VarietyDeRhamCohomology p0Set 0 (2 * p))
    (_hrat : IsRationalDeRhamClass p0Set 0 p γ)
    (hhodge : IsHodgePPClass p0Set 0 p γ) :
    IsAlgebraicDeRhamClass p0Set 0 p γ := by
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

end TruthMines.Results.RationalHodgeConjecture
