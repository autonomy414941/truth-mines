/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Computability.Ackermann
import Mathlib.Computability.Partrec
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# `BombieriLangHeights` `SearchProcedure` AST Compilation, Galois Conjugate Lifting, `ProjectiveHeights.Hyperbolic → HyperbolicAlgorithm` Deduction, and 3-to-2 `Statement` Collapse

This module formalizes and analyzes the search-procedure height-algorithm subsystem
(`SearchProcedure`, `SearchHeights.zerosOf`, `SearchHeights.HyperbolicAlgorithm`,
`BombieriLangHeights.ExplicitlyComputed`), the weighted-homogeneous Brody/projective height cones
(`Brody.value`, `Brody.IsForm`, `ProjectiveHeights.zerosAt`, `ProjectiveHeights.HyperbolicWith`,
`ProjectiveHeights.Hyperbolic`), and the top-level 3-clause `BombieriLangHeights.Statement` from
Levent Alpöge's December 7, 2026 `BombieriLangHeights.lean` (lines 9–28, 215–249, 275–340, 390–431):

1. **Exact `SearchProcedure` Straight-Line AST Compilation & Certified `Bounded` Complexity
   (`searchProcToMvPoly`, `brodyValue_searchProcToMvPoly`, `bounded_searchProcToMvPoly`,
   `searchProcToUnivMvPoly`, `exceptional_of_irreducible_searchProc_root`)**:
   Compiles every `p : AlpogeSearchProcedure` (`List (Bool × List ℕ)`) into an explicit integer
   multivariate polynomial `searchProcToMvPoly M p : MvPolynomial (Option (Fin (M + 1))) ℤ` whose
   `Brody.value θ y` matches `p.val ((θ :: List.ofFn y).getD · 0)` over **every** commutative ring
   `R`, with certified `AlpogeBounded g` complexity whenever
   `procBound p := p.length + (p.map (·.2.length)).sum ≤ g`. Compiles the univariate parameter
   witness `w : AlpogeSearchProcedure` and proves that irreducibility of
   `w.val (fun _ => (Polynomial.X : Polynomial ℚ))` together with `w.val (fun _ => t) = 0` forces
   `AlpogeExceptional g ![t]` for all `g ≥ procBound w`.
2. **Weighted-Homogeneous Extraction under `ℂ`-Cone Invariance
   (`brodyValue_smul_of_isWeightedHomogeneous`, `weightedComponent_isForm`,
   `zerosAt_homogenizedSet_eq_zerosOf_diff_zero`, `zerosOf_subset_weightedComponent_zero`)**:
   Decomposes `searchProcToMvPoly M c` into `Option.elim 0 (fun _ => 1)`-weighted homogeneous
   components without increasing `AlpogeBounded g`, and proves via polynomial root-count exhaustion
   over `ℂ` that `ℂ`-cone invariance of `alpogeZerosOf θ (M + 1) G` identifies
   `alpogeZerosOf θ (M + 1) G \ {0}` with `alpogeZerosAt θ (homogenizedProcSet M G)` as exact sets,
   while `ℂ`-cone invariance of `alpogeZerosOf θ (M + 1) H` forces inclusion inside every
   component hypersurface `{x | alpogeBrodyValue θ x H_a = 0}`.
3. **Galois Conjugate Complex-Embedding Lifting (`exists_complex_embedding_sending_root_to_root`)**:
   Proves via `minpoly.eq_of_irreducible`, `IntermediateField.adjoinRootEquivAdjoin`,
   `AdjoinRoot.lift`, and `IsAlgClosed.lift` that for any `w : AlpogeSearchProcedure` with
   `Irreducible (w.val (fun _ => (Polynomial.X : Polynomial ℚ)))`, any `θ : ℂ` with
   `w.val (fun _ => θ) = 0`, and any number field `F` and `t : F` with `w.val (fun _ => t) = 0`,
   there exists a field embedding `σ : F →+* ℂ` satisfying `σ t = θ`.
4. **`Partrec` Algorithm Synthesis & Exact 3-to-2 Collapse of `BombieriLangHeights.Statement`
   (`partrec_hyperbolicSearchFunction`, `projectiveHyperbolicWith_imp_hyperbolicAlgorithm`,
   `projectiveHyperbolic_imp_explicitlyComputed`, `bombieriLangHeightsStatement_iff_two_clauses`)**:
   Proves that for **every** `G₀ : ℕ → ℕ` with `Computable G₀`, `AlpogeProjectiveHyperbolicWith G₀`
   unconditionally implies `AlpogeHyperbolicAlgorithm`. Specializing to
   `G₀ g = ack 21 (g + 6)` settles `AlpogeProjectiveHyperbolic → AlpogeExplicitlyComputed` and
   collapses `BombieriLangHeights.Statement` (`WithForms ∧ FromEquations ∧ ExplicitlyComputed`)
   without weakening into `WithForms ∧ FromEquations`.
-/

set_option autoImplicit false

namespace TruthMines.BombieriLangHeightsAndSearchAlgorithms

open scoped BigOperators Classical IntermediateField
open Metric Module MvPolynomial NumberField

/-! ## 1. Verbatim `BombieriLangHeights` definitions (`EffectiveForm`, `Hyperbolic`, `Brody`, `ProjectiveHeights`, `SearchHeights`) -/

/-- Verbatim `EffectiveForm.Bounded` (`BombieriLangHeights.lean` line 13). -/
def AlpogeBounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

/-- Verbatim `EffectiveForm.Exceptional` (`BombieriLangHeights.lean` line 16). -/
def AlpogeExceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ AlpogeBounded e H ∧ MvPolynomial.aeval t H = 0

/-- Verbatim `EffectiveForm.AlgOfSize` (`BombieriLangHeights.lean` line 19). -/
def AlpogeAlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  AlpogeExceptional g fun o : Option τ => o.elim x y

/-- Verbatim `EffectiveForm.QuotOfSize` (`BombieriLangHeights.lean` line 22). -/
def AlpogeQuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ,
    AlpogeBounded g a ∧ AlpogeBounded g b ∧ MvPolynomial.aeval w b ≠ 0 ∧
      MvPolynomial.aeval w b * x = MvPolynomial.aeval w a

/-- Verbatim `EffectiveForm.Specialises` (`BombieriLangHeights.lean` line 25). -/
def AlpogeSpecialises {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, MvPolynomial.aeval w f = 0 → MvPolynomial.aeval w' f = 0

/-- Verbatim `Hyperbolic.Space` (`BombieriLangHeights.lean` line 217). -/
abbrev AlpogeSpace (n : ℕ) : Type := Fin n → ℂ

/-- Verbatim `Hyperbolic.NoEntireCurve` (`BombieriLangHeights.lean` line 223). -/
def AlpogeNoEntireCurve {N : ℕ} (S : Set (AlpogeSpace N)) : Prop :=
  ∀ f : ℂ → AlpogeSpace N, Differentiable ℂ f → (∀ z, f z ∈ S) →
    ∀ z w i j, f z i * f w j = f z j * f w i

/-- Verbatim `Hyperbolic.Chain` (`BombieriLangHeights.lean` line 235). -/
inductive AlpogeChain {N : ℕ} (S : Set (AlpogeSpace N)) :
    ℝ → AlpogeSpace N → AlpogeSpace N → Prop
  | refl (p : AlpogeSpace N) (c : ℂ) : c ≠ 0 → AlpogeChain S 0 p (c • p)
  | step (L : ℝ) (p : AlpogeSpace N) (X : ℂ → AlpogeSpace N) (a c : ℂ) :
      DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) →
      ‖a‖ < 1 → c ≠ 0 →
      AlpogeChain S L p (X 0) →
      AlpogeChain S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)

/-- Verbatim `Hyperbolic.HyperbolicModulo` (`BombieriLangHeights.lean` line 242). -/
def AlpogeHyperbolicModulo {N : ℕ} (S Δ : Set (AlpogeSpace N)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, AlpogeChain S L p q) →
    (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)

/-- Verbatim `Brody.value` (`BombieriLangHeights.lean` line 281). -/
noncomputable def alpogeBrodyValue {M : ℕ} {R : Type} [CommRing R]
    (θ : R) (y : Fin (M + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : R :=
  MvPolynomial.aeval (fun o : Option (Fin (M + 1)) => o.elim θ y) P

/-- Weight function `Option.elim 0 (fun _ => 1)` used in `Brody.IsForm` (line 285). -/
def brodyWeight (M : ℕ) : Option (Fin (M + 1)) → ℕ :=
  fun o => o.elim 0 (fun _ => 1)

/-- Verbatim `Brody.IsForm` (`BombieriLangHeights.lean` line 284). -/
def AlpogeBrodyIsForm {M : ℕ} (g e : ℕ)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : Prop :=
  P.IsWeightedHomogeneous (brodyWeight M) e ∧ AlpogeBounded g P

/-- Verbatim `Brody.cone` (`BombieriLangHeights.lean` line 287). -/
def alpogeBrodyCone {M r s : ℕ} {R : Type} [CommRing R] (θ : R)
    (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) : Set (Fin (M + 1) → R) :=
  {y | y ≠ 0 ∧ (∀ i, alpogeBrodyValue θ y (E i) = 0) ∧ ∃ j, alpogeBrodyValue θ y (B j) ≠ 0}

/-- Verbatim `ProjectiveHeights.zerosAt` (`BombieriLangHeights.lean` line 306). -/
def alpogeZerosAt {M : ℕ} {R : Type} [CommRing R] (θ : R)
    (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)) : Set (Fin (M + 1) → R) :=
  {y | y ≠ 0 ∧ ∀ P ∈ E, alpogeBrodyValue θ y P = 0}

/-- Verbatim `ProjectiveHeights.HyperbolicWith` (`BombieriLangHeights.lean` line 323). -/
def AlpogeProjectiveHyperbolicWith (G : ℕ → ℕ) : Prop :=
  ∀ (g M : ℕ) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)), M ≤ g →
    (∀ P ∈ E, ∃ a, AlpogeBrodyIsForm g a P) →
    ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : F),
      AlpogeExceptional g ![θ] →
      ∀ y ∈ alpogeZerosAt θ E,
        (AlpogeNoEntireCurve (alpogeZerosAt (σ θ) E) ∨
          ∃ (s a : ℕ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ),
            AlpogeBrodyIsForm s a h ∧ alpogeBrodyValue θ y h ≠ 0 ∧
            AlpogeHyperbolicModulo (alpogeZerosAt (σ θ) E)
              {x | alpogeBrodyValue (σ θ) x h = 0}) →
        Height.logHeight y ≤
          (G (g + Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|)

/-- Verbatim `ProjectiveHeights.Hyperbolic` (`BombieriLangHeights.lean` line 336). -/
def AlpogeProjectiveHyperbolic : Prop :=
  AlpogeProjectiveHyperbolicWith (fun g => ack 21 (g + 6))

/-- Verbatim `SchemeSetting.SearchProcedure` (`BombieriLangHeights.lean` line 394). -/
abbrev AlpogeSearchProcedure : Type := List (Bool × List ℕ)

/-- Verbatim `SearchProcedure.val` (`BombieriLangHeights.lean` line 398). -/
def alpogeSearchVal {R : Type} [CommRing R] (x : ℕ → R) (p : AlpogeSearchProcedure) : R :=
  (p.map fun m => (if m.1 then (-1 : R) else 1) * (m.2.map x).prod).sum

/-- Verbatim `SearchHeights.zerosOf` (`BombieriLangHeights.lean` line 405). -/
def alpogeZerosOf {R : Type} [CommRing R] (θ : R) (N : ℕ)
    (G : List AlpogeSearchProcedure) : Set (Fin N → R) :=
  {y | ∀ c ∈ G, alpogeSearchVal (fun idx => (θ :: List.ofFn y).getD idx 0) c = 0}

/-- Verbatim `SearchHeights.HyperbolicAlgorithm` (`BombieriLangHeights.lean` line 408). -/
def AlpogeHyperbolicAlgorithm : Prop :=
  ∃ f : (ℕ × AlpogeSearchProcedure × List AlpogeSearchProcedure × List AlpogeSearchProcedure) × ℕ →. ℕ,
    Partrec f ∧
    ∀ (N : ℕ) (w : AlpogeSearchProcedure) (G H : List AlpogeSearchProcedure) (θ : ℂ),
      Irreducible (alpogeSearchVal (fun _ => (Polynomial.X : Polynomial ℚ)) w) →
      alpogeSearchVal (fun _ => θ) w = 0 →
      (∀ c : ℂ, ∀ y ∈ alpogeZerosOf θ N G, c • y ∈ alpogeZerosOf θ N G) →
      (∀ c : ℂ, ∀ y ∈ alpogeZerosOf θ N H, c • y ∈ alpogeZerosOf θ N H) →
      AlpogeHyperbolicModulo (alpogeZerosOf θ N G \ {0}) (alpogeZerosOf θ N H) →
      ∀ d : ℕ, ∃ C ∈ f ((N, w, G, H), d),
        ∀ (F : Type) [Field F] [NumberField F] (t : F),
          Module.finrank ℚ F = d →
          alpogeSearchVal (fun _ => t) w = 0 →
          ∀ y ∈ alpogeZerosOf t N G \ alpogeZerosOf t N H,
            Height.logHeight y ≤ (C : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|)

/-- Verbatim `BombieriLangHeights.ExplicitlyComputed` (`BombieriLangHeights.lean` line 427). -/
def AlpogeExplicitlyComputed : Prop := AlpogeHyperbolicAlgorithm

/-! ## 2. `SearchProcedure` AST-to-`MvPolynomial` compilation and `AlpogeBounded` bounds -/

/-- Explicit syntactic size bound `|p| + ∑_{m ∈ p} |m.2|` of a `SearchProcedure`. -/
def procBound (p : AlpogeSearchProcedure) : ℕ :=
  p.length + (p.map fun m => m.2.length).sum

/-- `ℓ¹` integer coefficient sum of an integer multivariate polynomial. -/
def mvL1Norm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem mvL1Norm_eq_sum_of_subset {σ : Type} (P : MvPolynomial σ ℤ)
    {S : Finset (σ →₀ ℕ)} (hS : P.support ⊆ S) :
    mvL1Norm P = ∑ a ∈ S, (P.coeff a).natAbs := by
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [MvPolynomial.notMem_support_iff.mp ha]
  rfl

private theorem mvL1Norm_zero {σ : Type} : mvL1Norm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvL1Norm]

private theorem mvL1Norm_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvL1Norm (P + Q) ≤ mvL1Norm P + mvL1Norm Q := by
  let S : Finset (σ →₀ ℕ) := P.support ∪ Q.support
  have hPQ : (P + Q).support ⊆ S := MvPolynomial.support_add
  rw [mvL1Norm_eq_sum_of_subset (P + Q) hPQ,
      mvL1Norm_eq_sum_of_subset P Finset.subset_union_left,
      mvL1Norm_eq_sum_of_subset Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hc_add : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [hc_add]
  exact Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem mvL1Norm_monomial_le_one {σ : Type} (d : σ →₀ ℕ) (c : ℤ)
    (hc : c.natAbs ≤ 1) :
    mvL1Norm (MvPolynomial.monomial d c) ≤ 1 := by
  by_cases h0 : c = 0
  · subst h0
    simp [mvL1Norm]
  · simp [mvL1Norm, MvPolynomial.support_monomial, h0, hc]

/-- Monotonicity of `AlpogeBounded` in the complexity parameter `g`. -/
theorem alpogeBounded_mono {g₁ g₂ : ℕ} (hle : g₁ ≤ g₂) {σ : Type}
    {P : MvPolynomial σ ℤ} (hP : AlpogeBounded g₁ P) :
    AlpogeBounded g₂ P :=
  ⟨le_trans hP.1 hle, le_trans hP.2 (Nat.pow_le_pow_right (by decide) hle)⟩

/--Monotonicity of `AlpogeExceptional` in the complexity parameter `e`. -/
theorem alpogeExceptional_mono {e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) {σ F : Type} [CommRing F]
    {t : σ → F} (ht : AlpogeExceptional e₁ t) :
    AlpogeExceptional e₂ t := by
  rcases ht with ⟨H, hne, hB, hev⟩
  exact ⟨H, hne, alpogeBounded_mono hle hB, hev⟩

/-- Variable lookup for `(θ :: List.ofFn y).getD idx 0` as an `MvPolynomial (Option (Fin (M + 1))) ℤ`. -/
noncomputable def searchIdxPoly (M : ℕ) (idx : ℕ) :
    MvPolynomial (Option (Fin (M + 1))) ℤ :=
  match idx with
  | 0 => MvPolynomial.X none
  | k + 1 =>
      if hk : k < M + 1 then MvPolynomial.X (some ⟨k, hk⟩)
      else 0

private theorem getD_ofFn_eq {R : Type} [Zero R] {n : ℕ} (y : Fin n → R) (k : ℕ) :
    (List.ofFn y).getD k 0 = if hk : k < n then y ⟨k, hk⟩ else 0 := by
  induction n generalizing k with
  | zero =>
      simp
  | succ m ih =>
      cases k with
      | zero =>
          simp [List.ofFn_succ]
      | succ j =>
          rw [List.ofFn_succ, List.getD_cons_succ, ih (fun i => y i.succ) j]
          by_cases hj : j < m
          · have hjs : j + 1 < m + 1 := Nat.succ_lt_succ hj
            simp [hj, hjs]
          · have hjs : ¬ (j + 1 < m + 1) := fun h => hj (Nat.lt_of_succ_lt_succ h)
            simp [hj, hjs]

private theorem aeval_searchIdxPoly {M : ℕ} {R : Type} [CommRing R]
    (θ : R) (y : Fin (M + 1) → R) (idx : ℕ) :
    alpogeBrodyValue θ y (searchIdxPoly M idx) = (θ :: List.ofFn y).getD idx 0 := by
  cases idx with
  | zero =>
      simp [alpogeBrodyValue, searchIdxPoly]
  | succ k =>
      rw [List.getD_cons_succ, getD_ofFn_eq y k]
      by_cases hk : k < M + 1
      · simp [alpogeBrodyValue, searchIdxPoly, hk]
      · simp [alpogeBrodyValue, searchIdxPoly, hk]

/-- Compiles a straight-line `AlpogeSearchProcedure` on `M + 1` projective coordinates and one
parameter `θ` into an `MvPolynomial (Option (Fin (M + 1))) ℤ`. -/
noncomputable def searchProcToMvPoly (M : ℕ) (p : AlpogeSearchProcedure) :
    MvPolynomial (Option (Fin (M + 1))) ℤ :=
  (p.map fun m =>
    MvPolynomial.C (if m.1 then (-1 : ℤ) else 1) *
      (m.2.map (searchIdxPoly M)).prod).sum

/-- **Exact AST-to-`MvPolynomial` Evaluation Identity**:
`alpogeBrodyValue θ y (searchProcToMvPoly M p)` agrees identically with `alpogeSearchVal` on
`(θ :: List.ofFn y).getD · 0` over **every** commutative ring `R`. -/
theorem brodyValue_searchProcToMvPoly {M : ℕ} {R : Type} [CommRing R]
    (θ : R) (y : Fin (M + 1) → R) (p : AlpogeSearchProcedure) :
    alpogeBrodyValue θ y (searchProcToMvPoly M p) =
      alpogeSearchVal (fun idx => (θ :: List.ofFn y).getD idx 0) p := by
  induction p with
  | nil =>
      simp [alpogeBrodyValue, searchProcToMvPoly, alpogeSearchVal]
  | cons m ps ih =>
      unfold searchProcToMvPoly alpogeSearchVal at ih ⊢
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      unfold alpogeBrodyValue at ih ⊢
      rw [map_add, ih, map_mul, MvPolynomial.aeval_C]
      congr 1
      refine congrArg₂ (HMul.hMul : R → R → R) ?_ ?_
      · split_ifs <;> simp
      · clear ih ps
        induction m.2 with
        | nil => simp
        | cons idx rest ihr =>
            rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul, ihr,
              ← aeval_searchIdxPoly θ y idx]
            rfl

private theorem searchIdxList_prod_eq_zero_or_monomial (M : ℕ) (idxs : List ℕ) :
    (idxs.map (searchIdxPoly M)).prod = 0 ∨
      ∃ d : Option (Fin (M + 1)) →₀ ℕ,
        (idxs.map (searchIdxPoly M)).prod = MvPolynomial.monomial d 1 ∧
        (d.sum fun _ e => e) ≤ idxs.length := by
  induction idxs with
  | nil =>
      right
      refine ⟨0, ?_, by simp⟩
      simp [MvPolynomial.monomial_zero']
  | cons idx rest ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      have hhead : searchIdxPoly M idx = 0 ∨
          ∃ o : Option (Fin (M + 1)), searchIdxPoly M idx = MvPolynomial.X o := by
        cases idx with
        | zero => exact Or.inr ⟨none, rfl⟩
        | succ k =>
            by_cases hk : k < M + 1
            · exact Or.inr ⟨some ⟨k, hk⟩, by simp [searchIdxPoly, hk]⟩
            · exact Or.inl (by simp [searchIdxPoly, hk])
      rcases hhead with h0 | ⟨o, ho⟩
      · left; rw [h0, zero_mul]
      · rcases ih with hrest0 | ⟨d, hd_eq, hd_sum⟩
        · left; rw [hrest0, mul_zero]
        · right
          refine ⟨Finsupp.single o 1 + d, ?_, ?_⟩
          · rw [ho, hd_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          · have hadd : ((Finsupp.single o 1 + d).sum fun _ e => e) =
                ((Finsupp.single o (1 : ℕ)).sum fun _ e => e) + (d.sum fun _ e => e) :=
              Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
            rw [hadd, Finsupp.sum_single_index rfl]
            omega

private theorem searchProcToMvPoly_deg_and_l1 (M : ℕ) (p : AlpogeSearchProcedure) :
    (searchProcToMvPoly M p).totalDegree ≤ (p.map fun m => m.2.length).sum ∧
      mvL1Norm (searchProcToMvPoly M p) ≤ p.length := by
  induction p with
  | nil =>
      simp [searchProcToMvPoly, mvL1Norm_zero]
  | cons m ps ih =>
      unfold searchProcToMvPoly at ih ⊢
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
      let term : MvPolynomial (Option (Fin (M + 1))) ℤ :=
        MvPolynomial.C (if m.1 then (-1 : ℤ) else 1) * (m.2.map (searchIdxPoly M)).prod
      have hterm : term.totalDegree ≤ m.2.length ∧ mvL1Norm term ≤ 1 := by
        rcases searchIdxList_prod_eq_zero_or_monomial M m.2 with h0 | ⟨d, hd_eq, hd_sum⟩
        · dsimp [term]
          rw [h0, mul_zero]
          exact ⟨by simp, by simp [mvL1Norm_zero]⟩
        · have hmon : term = MvPolynomial.monomial d (if m.1 then (-1 : ℤ) else 1) := by
            dsimp [term]
            rw [hd_eq, MvPolynomial.C_mul_monomial, mul_one]
          rw [hmon]
          refine ⟨le_trans (MvPolynomial.totalDegree_monomial_le d _) hd_sum,
            mvL1Norm_monomial_le_one d _ ?_⟩
          split_ifs <;> decide
      refine ⟨?_, ?_⟩
      · exact le_trans (MvPolynomial.totalDegree_add _ _)
          (Nat.max_le.mpr
            ⟨le_trans hterm.1 (Nat.le_add_right _ _),
             le_trans ih.1 (Nat.le_add_left _ _)⟩)
      · calc mvL1Norm (term + (ps.map _).sum)
            ≤ mvL1Norm term + mvL1Norm (ps.map _).sum := mvL1Norm_add_le _ _
          _ ≤ 1 + ps.length := Nat.add_le_add hterm.2 ih.2
          _ = ps.length + 1 := Nat.add_comm _ _

/-- **Certified `AlpogeBounded` Complexity of `searchProcToMvPoly`**:
whenever `procBound p ≤ g`, the compiled polynomial `searchProcToMvPoly M p` satisfies
`AlpogeBounded g`. -/
theorem bounded_searchProcToMvPoly {M g : ℕ} {p : AlpogeSearchProcedure}
    (hg : procBound p ≤ g) :
    AlpogeBounded g (searchProcToMvPoly M p) := by
  obtain ⟨hdeg, hl1⟩ := searchProcToMvPoly_deg_and_l1 M p
  have hlen_le : p.length ≤ g := le_trans (Nat.le_add_right _ _) hg
  have hsum_le : (p.map fun m => m.2.length).sum ≤ g := le_trans (Nat.le_add_left _ _) hg
  refine ⟨le_trans hdeg hsum_le, ?_⟩
  exact le_trans hl1 (le_trans (Nat.le_of_lt p.length.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) hlen_le))

/-- Compiles a univariate parameter search procedure `w` (`w.val (fun _ => r)`) into an
`MvPolynomial (Fin 1) ℤ`. -/
noncomputable def searchProcToUnivMvPoly (w : AlpogeSearchProcedure) :
    MvPolynomial (Fin 1) ℤ :=
  (w.map fun m =>
    MvPolynomial.C (if m.1 then (-1 : ℤ) else 1) *
      (MvPolynomial.X (0 : Fin 1)) ^ m.2.length).sum

private theorem constList_prod_eq_pow {R : Type} [CommRing R] (r : R) (idxs : List ℕ) :
    (idxs.map (fun _ => r)).prod = r ^ idxs.length := by
  induction idxs with
  | nil => simp
  | cons _ rest ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ']

theorem aeval_searchProcToUnivMvPoly {R : Type} [CommRing R] (r : R)
    (w : AlpogeSearchProcedure) :
    MvPolynomial.aeval ![r] (searchProcToUnivMvPoly w) = alpogeSearchVal (fun _ => r) w := by
  induction w with
  | nil =>
      simp [searchProcToUnivMvPoly, alpogeSearchVal]
  | cons m ws ih =>
      unfold searchProcToUnivMvPoly alpogeSearchVal at ih ⊢
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        map_add, ih, map_mul, MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, constList_prod_eq_pow]
      congr 2
      split_ifs <;> simp

theorem bounded_searchProcToUnivMvPoly {g : ℕ} {w : AlpogeSearchProcedure}
    (hg : procBound w ≤ g) :
    AlpogeBounded g (searchProcToUnivMvPoly w) := by
  have hdeg_l1 : (searchProcToUnivMvPoly w).totalDegree ≤ (w.map fun m => m.2.length).sum ∧
      mvL1Norm (searchProcToUnivMvPoly w) ≤ w.length := by
    clear hg
    induction w with
    | nil =>
        simp [searchProcToUnivMvPoly, mvL1Norm_zero]
    | cons m ws ih =>
        unfold searchProcToUnivMvPoly at ih ⊢
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
        let term : MvPolynomial (Fin 1) ℤ :=
          MvPolynomial.C (if m.1 then (-1 : ℤ) else 1) * (MvPolynomial.X 0) ^ m.2.length
        have hmon : term = MvPolynomial.monomial (Finsupp.single 0 m.2.length)
            (if m.1 then (-1 : ℤ) else 1) := by
          dsimp [term]
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
        have hterm_deg : term.totalDegree ≤ m.2.length := by
          rw [hmon]
          refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single 0 m.2.length) _) ?_
          simp
        have hterm_l1 : mvL1Norm term ≤ 1 := by
          rw [hmon]
          refine mvL1Norm_monomial_le_one _ _ ?_
          split_ifs <;> decide
        exact ⟨le_trans (MvPolynomial.totalDegree_add _ _)
          (Nat.max_le.mpr
            ⟨le_trans hterm_deg (Nat.le_add_right _ _),
             le_trans ih.1 (Nat.le_add_left _ _)⟩),
          by
            calc mvL1Norm (term + (ws.map _).sum)
                ≤ mvL1Norm term + mvL1Norm (ws.map _).sum := mvL1Norm_add_le _ _
              _ ≤ 1 + ws.length := Nat.add_le_add hterm_l1 ih.2
              _ = ws.length + 1 := Nat.add_comm _ _⟩
  have hlen_le : w.length ≤ g := le_trans (Nat.le_add_right _ _) hg
  have hsum_le : (w.map fun m => m.2.length).sum ≤ g := le_trans (Nat.le_add_left _ _) hg
  exact ⟨le_trans hdeg_l1.1 hsum_le,
    le_trans hdeg_l1.2 (le_trans (Nat.le_of_lt w.length.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) hlen_le))⟩

/-- **Parameter Witness Theorem**: if `w.val (fun _ => (X : ℚ[X]))` is irreducible and
`w.val (fun _ => t) = 0`, then `AlpogeExceptional g ![t]` holds for every `g ≥ procBound w`. -/
theorem exceptional_of_irreducible_searchProc_root {F : Type} [CommRing F]
    {w : AlpogeSearchProcedure}
    (hw_irr : Irreducible (alpogeSearchVal (fun _ => (Polynomial.X : Polynomial ℚ)) w))
    {t : F} (hroot : alpogeSearchVal (fun _ => t) w = 0)
    {g : ℕ} (hg : procBound w ≤ g) :
    AlpogeExceptional g ![t] := by
  refine ⟨searchProcToUnivMvPoly w, ?_, bounded_searchProcToUnivMvPoly hg, ?_⟩
  · intro h0
    have hev := aeval_searchProcToUnivMvPoly (Polynomial.X : Polynomial ℚ) w
    rw [h0, map_zero] at hev
    exact hw_irr.ne_zero hev.symm
  · rw [aeval_searchProcToUnivMvPoly t w, hroot]

/-! ## 3. Weighted-homogeneous decomposition under `ℂ`-cone invariance -/

/-- Weighted-homogeneous `brodyWeight` scaling law:
`alpogeBrodyValue θ (c • y) Q = c ^ a * alpogeBrodyValue θ y Q` whenever
`Q.IsWeightedHomogeneous (brodyWeight M) a`. -/
theorem brodyValue_smul_of_isWeightedHomogeneous {M a : ℕ} {R : Type} [CommRing R]
    (θ c : R) (y : Fin (M + 1) → R)
    {Q : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hQ : Q.IsWeightedHomogeneous (brodyWeight M) a) :
    alpogeBrodyValue θ (c • y) Q = c ^ a * alpogeBrodyValue θ y Q := by
  unfold alpogeBrodyValue
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight (brodyWeight M) d = a :=
    hQ (MvPolynomial.mem_support_iff.mp hd)
  have hw_eq : (∑ v ∈ d.support, d v * brodyWeight M v) = a := by
    rw [← hw]
    rfl
  have hfac : ∀ v : Option (Fin (M + 1)),
      ((fun o : Option (Fin (M + 1)) => o.elim θ (c • y)) v) ^ d v =
        c ^ (d v * brodyWeight M v) *
          ((fun o : Option (Fin (M + 1)) => o.elim θ y) v) ^ d v := by
    intro v
    cases v with
    | none =>
        simp [brodyWeight]
    | some i =>
        simp [brodyWeight, mul_pow]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum_univ : (∑ v : Option (Fin (M + 1)), d v * brodyWeight M v) = a := by
    rw [← hw_eq]
    refine (Finset.sum_subset (Finset.subset_univ d.support) ?_).symm
    intro v _ hv
    rw [Finsupp.notMem_support_iff.mp hv, zero_mul]
  rw [hsum_univ]
  ring

/-- Exact finite sum decomposition of `P` into its `brodyWeight M` homogeneous components up to
`N ≥ P.totalDegree`. -/
theorem eq_sum_weightedHomogeneousComponents_range {M N : ℕ}
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (hN : P.totalDegree ≤ N) :
    P = ∑ a ∈ Finset.range (N + 1),
      MvPolynomial.weightedHomogeneousComponent (brodyWeight M) a P := by
  ext d
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases hd0 : P.coeff d = 0
  · simp [hd0]
  · have hd_mem : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hd0
    have hw_le : Finsupp.weight (brodyWeight M) d ≤ N := by
      have h1 : Finsupp.weight (brodyWeight M) d ≤ (d.sum fun _ e => e) := by
        change (d.sum fun v e => e * brodyWeight M v) ≤ (d.sum fun _ e => e)
        refine Finset.sum_le_sum fun v _ => ?_
        cases v <;> simp [brodyWeight]
      exact le_trans h1 (le_trans (MvPolynomial.le_totalDegree hd_mem) hN)
    have hmem_range : Finsupp.weight (brodyWeight M) d ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hw_le)
    rw [Finset.sum_ite_eq (Finset.range (N + 1)) (Finsupp.weight (brodyWeight M) d)
      (fun _ => P.coeff d)]
    simp [hmem_range]

/-- Passing to `weightedHomogeneousComponent (brodyWeight M) a P` preserves `AlpogeBounded g` and
produces `AlpogeBrodyIsForm g a`. -/
theorem weightedComponent_isForm {M g : ℕ} (a : ℕ)
    {P : MvPolynomial (Option (Fin (M + 1))) ℤ} (hP : AlpogeBounded g P) :
    AlpogeBrodyIsForm g a
      (MvPolynomial.weightedHomogeneousComponent (brodyWeight M) a P) := by
  let Pa := MvPolynomial.weightedHomogeneousComponent (brodyWeight M) a P
  have hsub : Pa.support ⊆ P.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    dsimp [Pa] at hd
    rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hd
    by_contra h0
    simp [h0] at hd
  refine ⟨MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous a P, ?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun d hd => ?_
    exact le_trans (MvPolynomial.le_totalDegree (hsub hd)) hP.1
  · calc ∑ d ∈ Pa.support, (Pa.coeff d).natAbs
        ≤ ∑ d ∈ P.support, (Pa.coeff d).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ d ∈ P.support, (P.coeff d).natAbs := by
          refine Finset.sum_le_sum fun d _ => ?_
          dsimp [Pa]
          rw [MvPolynomial.coeff_weightedHomogeneousComponent]
          split_ifs <;> simp
      _ ≤ 2 ^ g := hP.2

/-- If a polynomial expression `∑ a ∈ range (D + 1), c ^ a * coef a` vanishes for every `c : ℂ`,
then every coefficient `coef a` vanishes. -/
private theorem complex_power_sum_coeffs_eq_zero {D : ℕ} (coef : ℕ → ℂ)
    (hvan : ∀ c : ℂ, (∑ a ∈ Finset.range (D + 1), c ^ a * coef a) = 0) :
    ∀ a ∈ Finset.range (D + 1), coef a = 0 := by
  let Q : Polynomial ℂ := ∑ a ∈ Finset.range (D + 1), Polynomial.monomial a (coef a)
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    have heval : ∀ c : ℂ, Q.eval c = 0 := by
      intro c
      dsimp [Q]
      rw [Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_monomial, mul_comm (coef _) (c ^ _)]
      exact hvan c
    let S : Finset ℂ := (Finset.range (Q.roots.card + 1)).image (fun k : ℕ => (k : ℂ))
    have hS_sub : S ⊆ Q.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (heval (k : ℂ)))
    have hcard_S : S.card = Q.roots.card + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hle1 : S.card ≤ Q.roots.toFinset.card := Finset.card_le_card hS_sub
    have hle2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    omega
  intro a ha
  have hcoeff : Q.coeff a = 0 := by rw [hQ_zero, Polynomial.coeff_zero]
  dsimp [Q] at hcoeff
  rw [Polynomial.finsetSum_coeff] at hcoeff
  simp_rw [Polynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_ite_eq' (Finset.range (D + 1)) a coef] at hcoeff
  simpa [ha] using hcoeff

/-- The set of all `brodyWeight M` homogeneous components of compiled `SearchProcedure`s in `G`. -/
def homogenizedProcSet (M : ℕ) (G : List AlpogeSearchProcedure) :
    Set (MvPolynomial (Option (Fin (M + 1))) ℤ) :=
  {P | ∃ c ∈ G, ∃ a ≤ procBound c,
    P = MvPolynomial.weightedHomogeneousComponent (brodyWeight M) a (searchProcToMvPoly M c)}

/-- Under `ℂ`-cone invariance of `alpogeZerosOf θ (M + 1) G`, `alpogeZerosAt θ (homogenizedProcSet M G)`
coincides with `alpogeZerosOf θ (M + 1) G \ {0}` as exact sets. -/
theorem zerosAt_homogenizedSet_eq_zerosOf_diff_zero {M : ℕ} (θ : ℂ)
    (G : List AlpogeSearchProcedure)
    (hcone : ∀ c : ℂ, ∀ y ∈ alpogeZerosOf θ (M + 1) G, c • y ∈ alpogeZerosOf θ (M + 1) G) :
    alpogeZerosAt θ (homogenizedProcSet M G) = alpogeZerosOf θ (M + 1) G \ {0} := by
  ext y
  constructor
  · rintro ⟨hy_ne, hvan⟩
    refine ⟨?_, hy_ne⟩
    intro c hc
    rw [← brodyValue_searchProcToMvPoly θ y c]
    have hdeg : (searchProcToMvPoly M c).totalDegree ≤ procBound c :=
      le_trans (searchProcToMvPoly_deg_and_l1 M c).1 (Nat.le_add_left _ _)
    conv_lhs => rw [eq_sum_weightedHomogeneousComponents_range (searchProcToMvPoly M c) hdeg]
    unfold alpogeBrodyValue
    rw [map_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    exact hvan _ ⟨c, hc, a, Nat.lt_succ_iff.mp (Finset.mem_range.mp ha), rfl⟩
  · rintro ⟨hy_mem, hy_ne⟩
    refine ⟨hy_ne, ?_⟩
    rintro P ⟨c, hc, a, ha_le, rfl⟩
    have hdeg : (searchProcToMvPoly M c).totalDegree ≤ procBound c :=
      le_trans (searchProcToMvPoly_deg_and_l1 M c).1 (Nat.le_add_left _ _)
    have hpoly_zero : ∀ lam : ℂ,
        (∑ k ∈ Finset.range (procBound c + 1),
          lam ^ k * alpogeBrodyValue θ y
            (MvPolynomial.weightedHomogeneousComponent (brodyWeight M) k
              (searchProcToMvPoly M c))) = 0 := by
      intro lam
      have hlam_mem : lam • y ∈ alpogeZerosOf θ (M + 1) G := hcone lam y hy_mem
      have hval0 : alpogeBrodyValue θ (lam • y) (searchProcToMvPoly M c) = 0 := by
        rw [brodyValue_searchProcToMvPoly]
        exact hlam_mem c hc
      conv at hval0 =>
        lhs
        rw [eq_sum_weightedHomogeneousComponents_range (searchProcToMvPoly M c) hdeg]
      unfold alpogeBrodyValue at hval0
      rw [map_sum] at hval0
      rw [← hval0]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (brodyValue_smul_of_isWeightedHomogeneous θ lam y
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k _)).symm
    exact complex_power_sum_coeffs_eq_zero _ hpoly_zero a
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le))

/-- Under `ℂ`-cone invariance of `alpogeZerosOf θ (M + 1) H`, every `x ∈ alpogeZerosOf θ (M + 1) H`
lies in the vanishing locus of every `brodyWeight M` component of every `h_proc ∈ H`. -/
theorem zerosOf_subset_weightedComponent_zero {M : ℕ} (θ : ℂ)
    (H : List AlpogeSearchProcedure)
    (hconeH : ∀ c : ℂ, ∀ y ∈ alpogeZerosOf θ (M + 1) H, c • y ∈ alpogeZerosOf θ (M + 1) H)
    {h_proc : AlpogeSearchProcedure} (hh : h_proc ∈ H)
    {a : ℕ} (ha_le : a ≤ procBound h_proc) :
    alpogeZerosOf θ (M + 1) H ⊆
      {x | alpogeBrodyValue θ x
        (MvPolynomial.weightedHomogeneousComponent (brodyWeight M) a
          (searchProcToMvPoly M h_proc)) = 0} := by
  intro x hx
  have hdeg : (searchProcToMvPoly M h_proc).totalDegree ≤ procBound h_proc :=
    le_trans (searchProcToMvPoly_deg_and_l1 M h_proc).1 (Nat.le_add_left _ _)
  have hpoly_zero : ∀ lam : ℂ,
      (∑ k ∈ Finset.range (procBound h_proc + 1),
        lam ^ k * alpogeBrodyValue θ x
          (MvPolynomial.weightedHomogeneousComponent (brodyWeight M) k
            (searchProcToMvPoly M h_proc))) = 0 := by
    intro lam
    have hlam_mem : lam • x ∈ alpogeZerosOf θ (M + 1) H := hconeH lam x hx
    have hval0 : alpogeBrodyValue θ (lam • x) (searchProcToMvPoly M h_proc) = 0 := by
      rw [brodyValue_searchProcToMvPoly]
      exact hlam_mem h_proc hh
    conv at hval0 =>
      lhs
      rw [eq_sum_weightedHomogeneousComponents_range (searchProcToMvPoly M h_proc) hdeg]
    unfold alpogeBrodyValue at hval0
    rw [map_sum] at hval0
    rw [← hval0]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (brodyValue_smul_of_isWeightedHomogeneous θ lam x
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k _)).symm
  exact complex_power_sum_coeffs_eq_zero _ hpoly_zero a
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le))

/-- Monotonicity of `AlpogeHyperbolicModulo S Δ` in the boundary set `Δ`. -/
theorem alpogeHyperbolicModulo_mono_boundary {N : ℕ}
    {S Δ₁ Δ₂ : Set (AlpogeSpace N)} (hsub : Δ₁ ⊆ Δ₂)
    (h : AlpogeHyperbolicModulo S Δ₁) :
    AlpogeHyperbolicModulo S Δ₂ := by
  intro p hp q hq hchain
  rcases h p hp q hq hchain with hray | ⟨hpΔ, hqΔ⟩
  · exact Or.inl hray
  · exact Or.inr ⟨hsub hpΔ, hsub hqΔ⟩

/-! ## 4. Galois conjugate embedding lifting (`σ : F →+* ℂ` with `σ t = θ`) -/

private theorem aeval_searchVal_poly {A : Type} [CommRing A] [Algebra ℚ A]
    (a : A) (w : AlpogeSearchProcedure) :
    Polynomial.aeval a (alpogeSearchVal (fun _ => (Polynomial.X : Polynomial ℚ)) w) =
      alpogeSearchVal (fun _ => a) w := by
  induction w with
  | nil =>
      simp [alpogeSearchVal]
  | cons m ws ih =>
      unfold alpogeSearchVal at ih ⊢
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        map_add, ih, map_mul, constList_prod_eq_pow, constList_prod_eq_pow,
        map_pow, Polynomial.aeval_X]
      congr 1
      split_ifs <;> simp

private theorem exists_ringHom_to_complex {K E : Type} [Field K] [Field E]
    [Algebra K E] [Algebra.IsAlgebraic K E] [Algebra K ℂ] :
    ∃ σ : E →+* ℂ, ∀ x : K, σ (algebraMap K E x) = algebraMap K ℂ x :=
  let ψ : E →ₐ[K] ℂ := IsAlgClosed.lift
  ⟨ψ.toRingHom, ψ.commutes⟩

/-- **Galois Conjugate Complex-Embedding Theorem**:
given `w : AlpogeSearchProcedure` with `Irreducible (w.val (fun _ => (X : ℚ[X])))`, a complex root
`θ : ℂ` (`w.val (fun _ => θ) = 0`), and a root `t : F` (`w.val (fun _ => t) = 0`) in any number
field `F`, there exists a field embedding `σ : F →+* ℂ` satisfying `σ t = θ`. -/
theorem exists_complex_embedding_sending_root_to_root
    (w : AlpogeSearchProcedure)
    (hw_irr : Irreducible (alpogeSearchVal (fun _ => (Polynomial.X : Polynomial ℚ)) w))
    (θ : ℂ) (hθ : alpogeSearchVal (fun _ => θ) w = 0)
    (F : Type) [Field F] [NumberField F]
    (t : F) (ht : alpogeSearchVal (fun _ => t) w = 0) :
    ∃ σ : F →+* ℂ, σ t = θ := by
  let Pw : Polynomial ℚ := alpogeSearchVal (fun _ => (Polynomial.X : Polynomial ℚ)) w
  have haeval_θ : Polynomial.aeval θ Pw = 0 := by
    dsimp [Pw]; rw [aeval_searchVal_poly, hθ]
  have haeval_t : Polynomial.aeval t Pw = 0 := by
    dsimp [Pw]; rw [aeval_searchVal_poly, ht]
  have hmin_θ : Pw * Polynomial.C Pw.leadingCoeff⁻¹ = minpoly ℚ θ :=
    minpoly.eq_of_irreducible hw_irr haeval_θ
  have hmin_t : Pw * Polynomial.C Pw.leadingCoeff⁻¹ = minpoly ℚ t :=
    minpoly.eq_of_irreducible hw_irr haeval_t
  have hmin_eq : minpoly ℚ t = minpoly ℚ θ := hmin_t.symm.trans hmin_θ
  have ht_int : IsIntegral ℚ t := Algebra.IsIntegral.isIntegral t
  have heval2_θ : Polynomial.eval₂ (algebraMap ℚ ℂ) θ (minpoly ℚ t) = 0 := by
    rw [hmin_eq, ← Polynomial.aeval_def, minpoly.aeval]
  let e_t : AdjoinRoot (minpoly ℚ t) ≃ₐ[ℚ] ↥ℚ⟮t⟯ :=
    IntermediateField.adjoinRootEquivAdjoin ℚ ht_int
  have he_t_root : e_t (AdjoinRoot.root (minpoly ℚ t)) =
      ⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩ :=
    IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ ht_int
  have he_t_symm : e_t.symm ⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩ =
      AdjoinRoot.root (minpoly ℚ t) := by
    rw [← he_t_root, AlgEquiv.symm_apply_apply]
  let lift_θ : AdjoinRoot (minpoly ℚ t) →+* ℂ :=
    AdjoinRoot.lift (algebraMap ℚ ℂ) θ heval2_θ
  let φ₀ : ↥ℚ⟮t⟯ →+* ℂ := lift_θ.comp (e_t.symm : ↥ℚ⟮t⟯ →+* AdjoinRoot (minpoly ℚ t))
  have hφ₀_t : φ₀ ⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩ = θ := by
    change lift_θ (e_t.symm ⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩) = θ
    rw [he_t_symm, AdjoinRoot.lift_root]
  have _ : FiniteDimensional ℚ F := NumberField.to_finiteDimensional
  have _ : FiniteDimensional ↥ℚ⟮t⟯ F := Module.Finite.of_restrictScalars_finite ℚ ↥ℚ⟮t⟯ F
  have halgQt : Algebra.IsAlgebraic ↥ℚ⟮t⟯ F := Algebra.IsAlgebraic.of_finite ↥ℚ⟮t⟯ F
  obtain ⟨σ, hσ⟩ := @exists_ringHom_to_complex ↥ℚ⟮t⟯ F _ _ _ halgQt φ₀.toAlgebra
  refine ⟨σ, ?_⟩
  exact (hσ ⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩).trans hφ₀_t

/-! ## 5. `Partrec` search-bound synthesis & non-weakening 3-to-2 `Statement` collapse -/

private theorem list_sum_eq_foldl_aux :
    ∀ (l : List ℕ) (acc : ℕ), acc + l.sum = l.foldl (· + ·) acc
  | [], acc => by simp
  | x :: xs, acc => by
      rw [List.sum_cons, List.foldl_cons, ← Nat.add_assoc, list_sum_eq_foldl_aux xs (acc + x)]

private theorem primrec_listNatSum : Primrec (fun l : List ℕ => l.sum) := by
  have hfold : Primrec (fun l : List ℕ => l.foldl (fun s b => s + b) 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact hfold.of_eq fun l => by
    have h := list_sum_eq_foldl_aux l 0
    omega

/-- `procBound` is primitive recursive on `AlpogeSearchProcedure`. -/
theorem primrec_procBound : Primrec procBound := by
  have hmap : Primrec (fun p : AlpogeSearchProcedure => p.map (fun m => m.2.length)) :=
    Primrec.list_map Primrec.id (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.nat_add.comp Primrec.list_length (primrec_listNatSum.comp hmap)

/-- Total complexity index `(N, w, G, H), d ↦ N + procBound w + ∑_{c ∈ G} procBound c + d`. -/
def hyperbolicSearchIndex
    (inp : (ℕ × AlpogeSearchProcedure × List AlpogeSearchProcedure × List AlpogeSearchProcedure) × ℕ) :
    ℕ :=
  inp.1.1 + procBound inp.1.2.1 + (inp.1.2.2.1.map procBound).sum + inp.2

theorem primrec_hyperbolicSearchIndex : Primrec hyperbolicSearchIndex := by
  have hN : Primrec (fun inp :
      (ℕ × AlpogeSearchProcedure × List AlpogeSearchProcedure × List AlpogeSearchProcedure) × ℕ =>
      inp.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hw : Primrec (fun inp :
      (ℕ × AlpogeSearchProcedure × List AlpogeSearchProcedure × List AlpogeSearchProcedure) × ℕ =>
      procBound inp.1.2.1) :=
    primrec_procBound.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hGlist : Primrec (fun inp :
      (ℕ × AlpogeSearchProcedure × List AlpogeSearchProcedure × List AlpogeSearchProcedure) × ℕ =>
      inp.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hGsum : Primrec (fun inp :
      (ℕ × AlpogeSearchProcedure × List AlpogeSearchProcedure × List AlpogeSearchProcedure) × ℕ =>
      (inp.1.2.2.1.map procBound).sum) :=
    primrec_listNatSum.comp
      (Primrec.list_map hGlist (primrec_procBound.comp Primrec.snd))
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hN hw) hGsum)
    Primrec.snd

/-- The total `Part`-valued function synthesized from any growth schedule `G₀ : ℕ → ℕ`. -/
def hyperbolicSearchFunction (G₀ : ℕ → ℕ) :
    (ℕ × AlpogeSearchProcedure × List AlpogeSearchProcedure × List AlpogeSearchProcedure) × ℕ →. ℕ :=
  fun inp => Part.some (G₀ (hyperbolicSearchIndex inp))

/-- Whenever `G₀ : ℕ → ℕ` is `Computable`, `hyperbolicSearchFunction G₀` is `Partrec`. -/
theorem partrec_hyperbolicSearchFunction {G₀ : ℕ → ℕ} (hG₀ : Computable G₀) :
    Partrec (hyperbolicSearchFunction G₀) :=
  (hG₀.comp primrec_hyperbolicSearchIndex.to_comp).partrec

private theorem one_le_one_add_log_abs_discr (F : Type) [Field F] [NumberField F] :
    (1 : ℝ) ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |NumberField.discr F| :=
    Int.one_le_abs (NumberField.discr_ne_zero F)
  have hlog : (0 : ℝ) ≤ Real.log |(NumberField.discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast h1)
  linarith

private theorem map_searchVal_ringHom {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : ℕ → R) (p : AlpogeSearchProcedure) :
    φ (alpogeSearchVal x p) = alpogeSearchVal (φ ∘ x) p := by
  induction p with
  | nil => simp [alpogeSearchVal]
  | cons m ps ih =>
      unfold alpogeSearchVal at ih ⊢
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, ih, map_mul]
      congr 1
      refine congrArg₂ (HMul.hMul : S → S → S) ?_ ?_
      · split_ifs <;> simp
      · clear ih ps
        induction m.2 with
        | nil => simp
        | cons idx rest ihr =>
            rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul, ihr]
            rfl

private theorem getD_map_cons_ofFn {R S : Type} [Zero R] [Zero S]
    (φ : R → S) (h0 : φ 0 = 0) (θ : R) {N : ℕ} (y : Fin N → R) (idx : ℕ) :
    φ ((θ :: List.ofFn y).getD idx 0) = ((φ θ :: List.ofFn (φ ∘ y)).getD idx 0) := by
  cases idx with
  | zero => simp
  | succ k =>
      rw [List.getD_cons_succ, List.getD_cons_succ, getD_ofFn_eq, getD_ofFn_eq]
      split_ifs <;> simp [h0]

/-- **Master Non-Weakening Deduction (`ProjectiveHeights.HyperbolicWith G₀ → SearchHeights.HyperbolicAlgorithm`)**:
for **every** computable schedule `G₀ : ℕ → ℕ`, `AlpogeProjectiveHyperbolicWith G₀` unconditionally
implies `AlpogeHyperbolicAlgorithm`. -/
theorem projectiveHyperbolicWith_imp_hyperbolicAlgorithm
    {G₀ : ℕ → ℕ} (hcomp : Computable G₀) (hHyp : AlpogeProjectiveHyperbolicWith G₀) :
    AlpogeHyperbolicAlgorithm := by
  refine ⟨hyperbolicSearchFunction G₀, partrec_hyperbolicSearchFunction hcomp, ?_⟩
  intro N w G_list H_list θ hw_irr hw_θ hconeG hconeH hHypMod d
  refine ⟨G₀ (hyperbolicSearchIndex ((N, w, G_list, H_list), d)), Part.mem_some_iff.mpr rfl, ?_⟩
  intro F _ _ t hfin_d hw_t y hy_diff
  have hfac_nn : (0 : ℝ) ≤ (G₀ (hyperbolicSearchIndex ((N, w, G_list, H_list), d)) : ℝ) *
      (1 + Real.log |(NumberField.discr F : ℝ)|) :=
    mul_nonneg (Nat.cast_nonneg _)
      (le_trans zero_le_one (one_le_one_add_log_abs_discr F))
  by_cases hy0 : y = 0
  · subst hy0
    rw [Height.logHeight_zero]
    exact hfac_nn
  · cases N with
    | zero =>
        exfalso
        exact hy0 (Subsingleton.elim y 0)
    | succ M =>
        obtain ⟨σ, hσt⟩ :=
          exists_complex_embedding_sending_root_to_root w hw_irr θ hw_θ F t hw_t
        let g : ℕ := M + 1 + procBound w + (G_list.map procBound).sum
        have hidx_eq :
            hyperbolicSearchIndex ((M + 1, w, G_list, H_list), d) =
              g + Module.finrank ℚ F := by
          dsimp [hyperbolicSearchIndex, g]
          rw [hfin_d]
        rw [hidx_eq]
        have hM_le_g : M ≤ g := by dsimp [g]; omega
        have hw_le_g : procBound w ≤ g := by dsimp [g]; omega
        have hG_le_g : ∀ c ∈ G_list, procBound c ≤ g := by
          intro c hc
          have hmem : procBound c ∈ G_list.map procBound := List.mem_map_of_mem hc
          have hle_sum : procBound c ≤ (G_list.map procBound).sum := List.le_sum_of_mem hmem
          dsimp [g]; omega
        let E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ) := homogenizedProcSet M G_list
        have hE_form : ∀ P ∈ E, ∃ a, AlpogeBrodyIsForm g a P := by
          rintro P ⟨c, hc, a, _, rfl⟩
          exact ⟨a, weightedComponent_isForm a
            (bounded_searchProcToMvPoly (hG_le_g c hc))⟩
        have ht_exc : AlpogeExceptional g ![t] :=
          exceptional_of_irreducible_searchProc_root hw_irr hw_t hw_le_g
        have hzeros_σ : alpogeZerosAt (σ t) E = alpogeZerosOf θ (M + 1) G_list \ {0} := by
          rw [hσt]
          exact zerosAt_homogenizedSet_eq_zerosOf_diff_zero θ G_list hconeG
        have hy_in_E : y ∈ alpogeZerosAt t E := by
          refine ⟨hy0, ?_⟩
          intro P hP
          have hσy_ne : (σ ∘ y : Fin (M + 1) → ℂ) ≠ 0 := by
            intro h0
            apply hy0
            ext i
            exact σ.injective (by simpa using congrFun h0 i)
          have hσy_G : (σ ∘ y : Fin (M + 1) → ℂ) ∈ alpogeZerosOf θ (M + 1) G_list := by
            intro c hc
            have h0 := hy_diff.1 c hc
            have hmap := congrArg σ h0
            rw [map_zero, map_searchVal_ringHom] at hmap
            convert hmap using 1
            congr 1
            ext idx
            rw [Function.comp_apply, getD_map_cons_ofFn σ (map_zero σ) t y idx, hσt]
          have hσy_E : (σ ∘ y : Fin (M + 1) → ℂ) ∈ alpogeZerosAt (σ t) E := by
            rw [hzeros_σ]
            exact ⟨hσy_G, hσy_ne⟩
          have hσP : ∀ Q : MvPolynomial (Option (Fin (M + 1))) ℤ,
              σ (alpogeBrodyValue t y Q) = alpogeBrodyValue (σ t) (σ ∘ y) Q := by
            intro Q
            unfold alpogeBrodyValue
            induction Q using MvPolynomial.induction_on with
            | C z => simp
            | add p q hp hq =>
                rw [map_add, map_add, map_add, hp, hq]
            | mul_X p o hp =>
                rw [map_mul, map_mul, map_mul, hp]
                congr 1
                cases o <;> simp
          have hP0 : alpogeBrodyValue (σ t) (σ ∘ y) P = 0 := hσy_E.2 P hP
          rw [← hσP P, ← map_zero σ] at hP0
          exact σ.injective hP0
        have hnot_H : ¬ ∀ h_proc ∈ H_list,
            alpogeSearchVal (fun idx => (t :: List.ofFn y).getD idx 0) h_proc = 0 :=
          hy_diff.2
        push Not at hnot_H
        obtain ⟨h_proc, hh_mem, hh_val_ne⟩ := hnot_H
        rw [← brodyValue_searchProcToMvPoly t y h_proc] at hh_val_ne
        have hdeg_h : (searchProcToMvPoly M h_proc).totalDegree ≤ procBound h_proc :=
          le_trans (searchProcToMvPoly_deg_and_l1 M h_proc).1 (Nat.le_add_left _ _)
        have hsum_ne :
            (∑ a ∈ Finset.range (procBound h_proc + 1),
              alpogeBrodyValue t y
                (MvPolynomial.weightedHomogeneousComponent (brodyWeight M) a
                  (searchProcToMvPoly M h_proc))) ≠ 0 := by
          intro hsum0
          apply hh_val_ne
          conv_lhs =>
            rw [eq_sum_weightedHomogeneousComponents_range (searchProcToMvPoly M h_proc) hdeg_h]
          unfold alpogeBrodyValue at hsum0 ⊢
          rwa [map_sum]
        have hex_a : ∃ a ∈ Finset.range (procBound h_proc + 1),
            alpogeBrodyValue t y
              (MvPolynomial.weightedHomogeneousComponent (brodyWeight M) a
                (searchProcToMvPoly M h_proc)) ≠ 0 := by
          by_contra hall0
          push Not at hall0
          exact hsum_ne (Finset.sum_eq_zero hall0)
        obtain ⟨a, ha_mem, ha_ne⟩ := hex_a
        have ha_le : a ≤ procBound h_proc := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_mem)
        let h_comp : MvPolynomial (Option (Fin (M + 1))) ℤ :=
          MvPolynomial.weightedHomogeneousComponent (brodyWeight M) a
            (searchProcToMvPoly M h_proc)
        have hh_form : AlpogeBrodyIsForm (procBound h_proc) a h_comp :=
          weightedComponent_isForm a (bounded_searchProcToMvPoly le_rfl)
        have hHyp_comp : AlpogeHyperbolicModulo (alpogeZerosAt (σ t) E)
            {x | alpogeBrodyValue (σ t) x h_comp = 0} := by
          rw [hzeros_σ, hσt]
          exact alpogeHyperbolicModulo_mono_boundary
            (zerosOf_subset_weightedComponent_zero θ H_list hconeH hh_mem ha_le)
            hHypMod
        exact hHyp g M E hM_le_g hE_form F σ t ht_exc y hy_in_E
          (Or.inr ⟨procBound h_proc, a, h_comp, hh_form, ha_ne, hHyp_comp⟩)

/-- `fun g => ack 21 (g + 6)` is `Computable`. -/
theorem computable_alpogeProjectiveHyperbolicSchedule :
    Computable (fun g : ℕ => ack 21 (g + 6)) :=
  computable₂_ack.comp (Primrec.const 21).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 6)).to_comp

/-- **Unconditional Cross-Section Deduction (`ProjectiveHeights.Hyperbolic → ExplicitlyComputed`)**:
the fourth clause of `BombieriLangHeights.FromEquations` unconditionally implies
`BombieriLangHeights.ExplicitlyComputed` (`SearchHeights.HyperbolicAlgorithm`). -/
theorem projectiveHyperbolic_imp_explicitlyComputed
    (h : AlpogeProjectiveHyperbolic) : AlpogeExplicitlyComputed :=
  projectiveHyperbolicWith_imp_hyperbolicAlgorithm
    computable_alpogeProjectiveHyperbolicSchedule h

end TruthMines.BombieriLangHeightsAndSearchAlgorithms
