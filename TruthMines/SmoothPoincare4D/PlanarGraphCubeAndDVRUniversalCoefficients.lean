/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.SmoothPoincare4D.OuterTangleGluingAndModularLowerBound

/-!
# Multi-Circle Planar Smoothing Hypercubes, DVR Universal-Coefficient / Bockstein Exactness, and Two-Cuff Pair-of-Pants Taylor Currents

Formalizes Pillar XV (Stage 15) of the `TruthMines.SmoothPoincare4D` verification and gap-audit
campaign, discharging three core algebraic-topological steps previously tracked as open assumptions
across Pillars XI–XIV:

1. **General Multi-Circle Deformed `(h, t)` Frobenius State Space & Universal `n`-Crossing Planar
   Smoothing Hypercube `d² = 0` (`X-positive.tex` §2–§4, discharging `hcomm` of
   `cubeDifferential_sq_zero`)**:
   * Defines `MultiCircleState R I := (I → Bool) → R` (`≅ (QuadExt R h t)^{⊗ I}` for arbitrary
     circle index sets `I`, with `multiCircleFin1Equiv : MultiCircleState R (Fin 1) ≃ₗ[R]
     QuadExt R h t`) and circle-indexed deformed `(h, t)` merge, split, cup, and cap operators
     preserving arbitrary spectator circles.
   * Proves unit/counit birth-death cancellation (`multiCircle_unit_counit_identities`),
     input/output symmetry (`multiCircleMerge_swap`, `multiCircleSplit_swap`), and all ten local 2D
     orientable saddle-square movie identities with arbitrary spectator circles over *every*
     commutative ring `R`.
   * Packages all ten 2D face witnesses into `PlanarFace2DWitness` and `PlanarSmoothingCube n`,
     proving `planarSmoothingCube_differential_sq_zero` (`d ∘ d = 0` with **zero** unproved `hcomm`
     hypotheses) and instantiating it concretely on a `4`-crossing (`16`-vertex, up to `4`-circle)
     two-component Hopf/R2 link smoothing cube (`concreteFourCrossingPlanarCube_d_sq_zero`).

2. **Cochain-Level DVR Mod-`π` Universal-Coefficient & Bockstein Exactness Bridge (`X-close.tex`
   §13 `cor:modular-integral`, eliminating abstract special-fiber `j₀`)**:
   * Formalizes a cochain-level mod-`π` reduction `DVRModPiCochainReduction resV π C_V C_k` from a
     `V`-linear `ChainComplex4 V` to a `k`-linear `ChainComplex4 k`, proving unconditionally that
     whenever `C_V.C3` (degree `+1`) is `π`-torsion-free, the induced `k`-linear map
     `dvrModPiH2QuotLinearMap : (C_V.H2 ⧸ (π • ⊤)) →ₗ[k] C_k.H2` (`H⁰(C_V) / π H⁰(C_V) ↪ H⁰(C_k)`)
     is **injective** (`dvrModPiH2QuotLinearMap_injective`).
   * Constructs the `k`-linear Bockstein connecting map `dvrBocksteinLinearMap : C_k.H2 →ₗ[k]
     H⁺¹(C_V)[π]`, proving exactness `LinearMap.range modPi = LinearMap.ker δ_Bock`
     (`dvrModPi_range_eq_ker_bockstein`) and `Function.Bijective modPi ↔ H⁺¹(C_V)[π] = 0`
     (`dvrModPi_bijective_iff_H3_piTorsion_subsingleton`), paired with two concrete sharpness
     counterexamples over `DVRPolyAtZero k = k[π]_{(π)}`:
     (a) a free `V`-cochain complex with `H⁺¹(C_V)[π] ≠ 0` where `modPi` is injective but
         **not surjective** (`dvr_free_H3_torsion_breaks_modPi_surjectivity`), and
     (b) a `V`-cochain complex with `C_V⁺¹ = V / (π)` (`π`-torsion in degree `+1`) where `modPi`
         fails **injectivity** (`dvr_C3_cochain_torsion_breaks_modPi_injectivity`).
   * Wires `dvrModPiH2QuotLinearMap_injective` directly into
     `end_to_end_glued_good_reduction_bar45_seam_2pow_lower_bound` to prove
     `integral_cocycles_dvr_modPi_bar45_sewed_2pow_lower_bound`, deriving
     `2 ^ m ≤ Module.finrank k ((F N).H2)` directly from `2^m` integral `V`-cocycles in `F0_V.H2`
     detected integrally by `cap_V (c_V ε) = E_V ε` (instantiated over `DVRPolyAtZero k` in
     `concrete_dvr_integral_cocycles_bar45_sewed_2pow_lower_bound`).

3. **Three-Puncture `(0, 1, ∞)` Two-Cuff Pair-of-Pants Taylor Current Model at `(p, n) = (1, 2)`
   (`X-positive.tex` §10.5 Lemma `lem:positive-pants`)**:
   * Constructs the puncture-`1` Taylor coordinate shift ring automorphism
     `taylorAtOneEquiv : Polynomial ℤ ≃+* Polynomial ℤ` (`u ↦ v + 1`, `v ↦ u - 1`, intertwining
     `∂_v` with `∂_u` and `(v + 1) · -` with `u · -`) and the two-cuff pair-of-pants current
     representation `TwoCuffPantsCurrentModule` (`casimir` + `cuffZero` at `z = 0` + `cuffOne` at
     `z = 1`).
   * Defines `twoCuffLieInvariants` by actual `𝔰𝔩₂^{(0)} × 𝔰𝔩₂^{(1)}` adjoint Lie invariance on
     both finite cuffs (`ad_g = 0 ∀ g`), proves `mem_twoCuffLieInvariants_iff`
     (`m ∈ twoCuffLieInvariants ↔ cuffZero = 0 ∧ cuffOne = 0`), and proves that for *every*
     residue-balanced weight split `(w₀, w₁ : ℤ)` with `w₀ + w₁ = 1` (including `(2, -1)` where
     both cuffs carry nonzero active order-`1` current weights),
     `graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv` discharges `dI` injectivity,
     `K_M` injectivity, `hdiv`, `leadingDerivGradedCokernel` injectivity, and the graded-cokernel
     range isomorphism (`twoCuffPants_residueBalanced_discharges_hdiv_and_cokernel_equiv`), paired
     with the `w₀ + w₁ = 0` (`(1, -1)`) anti-diagonal residue-cancellation sharpness witness
     (`twoCuffPants_antidiagonal_weights_annihilated_by_fusion`).
-/

noncomputable section

namespace TruthMines.SmoothPoincare4D

/-! ## Section 1: Multi-Circle Deformed `(h, t)` State Space & Universal Planar Hypercube `d² = 0` -/

section MultiCirclePlanarHypercube

/-- Two-term sum `g false + g true` over the `{1, X}` (`{false, true}`) Frobenius basis on a single
circle. -/
def boolSum {R : Type*} [Add R] (g : Bool → R) : R :=
  g false + g true

/-- Multi-circle deformed `(h, t)` Frobenius state space `(I → Bool) → R` (`≅ (QuadExt R h t)^{⊗ I}`
when `I` is finite, where `false` encodes `1` and `true` encodes `X` on each circle `c ∈ I`). -/
abbrev MultiCircleState (R : Type*) (I : Type*) : Type _ :=
  (I → Bool) → R

/-- Single-circle sanity equivalence `MultiCircleState R (Fin 1) ≃ₗ[R] QuadExt R h t`. -/
def multiCircleFin1Equiv {R : Type*} [CommRing R] (h t : R) :
    MultiCircleState R (Fin 1) ≃ₗ[R] QuadExt R h t where
  toFun f := ⟨f (fun _ => false), f (fun _ => true)⟩
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> simp
  invFun x σ := if σ 0 = false then x.re else x.im
  left_inv f := by
    funext σ
    have h0 : σ = fun _ => σ 0 := by
      funext i; fin_cases i; rfl
    cases hσ : σ 0
    · simp [hσ]
      exact congrArg f (h0.trans (by simp [hσ])).symm
    · simp [hσ]
      exact congrArg f (h0.trans (by simp [hσ])).symm
  right_inv x := by
    cases x; rfl

/-- Structure constants of deformed Bar-Natan `(h, t)` Frobenius multiplication
`m : A ⊗ A → A` (`1·1 = 1`, `1·X = X·1 = X`, `X·X = t·1 + h·X`) in the `{false = 1, true = X}`
basis, matching `planarMergeMap h t`. -/
def frobeniusMulCoeff {R : Type*} [CommRing R] (h t : R) : Bool → Bool → Bool → R
  | false, false, false => 1
  | false, false, true  => 0
  | false, true,  false => 0
  | false, true,  true  => 1
  | true,  false, false => 0
  | true,  false, true  => 1
  | true,  true,  false => t
  | true,  true,  true  => h

/-- Structure constants of deformed Bar-Natan `(h, t)` Frobenius comultiplication
`Δ : A → A ⊗ A` (`Δ(1) = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)`, `Δ(X) = X ⊗ X + t (1 ⊗ 1)`) in the
`{false = 1, true = X}` basis, matching `planarSplitMap h t`. -/
def frobeniusComulCoeff {R : Type*} [CommRing R] (h t : R) : Bool → Bool → Bool → R
  | false, false, false => -h
  | false, false, true  => 1
  | false, true,  false => 1
  | false, true,  true  => 0
  | true,  false, false => t
  | true,  false, true  => 0
  | true,  true,  false => 0
  | true,  true,  true  => 1

/-- Pullback of an output state `σ₂ : I₂ → Bool` along a `2 → 1` saddle merge of `(c₁, c₂)` with
spectator correspondence `fwd : I₁ → I₂`, assigning `b₁` to `c₁` and `b₂` to `c₂`. -/
def liftMergeState {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c₁ c₂ : I₁) (σ₂ : I₂ → Bool) (b₁ b₂ : Bool) : I₁ → Bool :=
  fun c => if c = c₁ then b₁ else if c = c₂ then b₂ else σ₂ (fwd c)

/-- Pullback of an output state `σ₂ : I₂ → Bool` along a `1 → 2` saddle split of `c_in` with
spectator correspondence `fwd : I₁ → I₂`, assigning `b_in` to `c_in`. -/
def liftSplitState {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c_in : I₁) (σ₂ : I₂ → Bool) (b_in : Bool) : I₁ → Bool :=
  fun c => if c = c_in then b_in else σ₂ (fwd c)

/-- Pullback of an output state `σ₂ : I₂ → Bool` assigning `b₁, b₂, b₃` to three circles
`c₁, c₂, c₃ : I₁` and `σ₂ ∘ fwd` to all spectator circles. -/
def liftTripleState {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c₁ c₂ c₃ : I₁) (σ₂ : I₂ → Bool) (b₁ b₂ b₃ : Bool) : I₁ → Bool :=
  fun c => if c = c₁ then b₁ else if c = c₂ then b₂ else if c = c₃ then b₃ else σ₂ (fwd c)

/-- Pullback of an output state `σ₂ : I₂ → Bool` assigning `b₁, b₂, b₃, b₄` to four circles
`c₁, c₂, c₃, c₄ : I₁` and `σ₂ ∘ fwd` to all spectator circles. -/
def liftQuadState {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c₁ c₂ c₃ c₄ : I₁) (σ₂ : I₂ → Bool) (b₁ b₂ b₃ b₄ : Bool) : I₁ → Bool :=
  fun c =>
    if c = c₁ then b₁ else if c = c₂ then b₂ else if c = c₃ then b₃ else
      if c = c₄ then b₄ else σ₂ (fwd c)

/-- Circle-indexed deformed `(h, t)` **merge** (`2 → 1` pair-of-pants multiplication) `R`-linear
operator `MultiCircleState R I₁ →ₗ[R] MultiCircleState R I₂`. -/
def multiCircleMerge {R : Type*} [CommRing R] (h t : R)
    {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c₁ c₂ : I₁) (c_out : I₂) :
    MultiCircleState R I₁ →ₗ[R] MultiCircleState R I₂ where
  toFun f σ₂ :=
    boolSum fun b₁ => boolSum fun b₂ =>
      frobeniusMulCoeff h t b₁ b₂ (σ₂ c_out) * f (liftMergeState fwd c₁ c₂ σ₂ b₁ b₂)
  map_add' f g := by
    funext σ₂; dsimp only [Pi.add_apply, boolSum]; ring
  map_smul' r f := by
    funext σ₂; dsimp only [Pi.smul_apply, RingHom.id_apply, boolSum]; ring

@[simp]
theorem multiCircleMerge_apply {R : Type*} [CommRing R] (h t : R)
    {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c₁ c₂ : I₁) (c_out : I₂)
    (f : MultiCircleState R I₁) (σ₂ : I₂ → Bool) :
    multiCircleMerge h t fwd c₁ c₂ c_out f σ₂ =
      boolSum fun b₁ => boolSum fun b₂ =>
        frobeniusMulCoeff h t b₁ b₂ (σ₂ c_out) * f (liftMergeState fwd c₁ c₂ σ₂ b₁ b₂) := rfl

/-- Circle-indexed deformed `(h, t)` **split** (`1 → 2` pair-of-pants comultiplication) `R`-linear
operator `MultiCircleState R I₁ →ₗ[R] MultiCircleState R I₂`. -/
def multiCircleSplit {R : Type*} [CommRing R] (h t : R)
    {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c_in : I₁) (d₁ d₂ : I₂) :
    MultiCircleState R I₁ →ₗ[R] MultiCircleState R I₂ where
  toFun f σ₂ :=
    boolSum fun b_in =>
      frobeniusComulCoeff h t b_in (σ₂ d₁) (σ₂ d₂) * f (liftSplitState fwd c_in σ₂ b_in)
  map_add' f g := by
    funext σ₂; dsimp only [Pi.add_apply, boolSum]; ring
  map_smul' r f := by
    funext σ₂; dsimp only [Pi.smul_apply, RingHom.id_apply, boolSum]; ring

@[simp]
theorem multiCircleSplit_apply {R : Type*} [CommRing R] (h t : R)
    {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c_in : I₁) (d₁ d₂ : I₂)
    (f : MultiCircleState R I₁) (σ₂ : I₂ → Bool) :
    multiCircleSplit h t fwd c_in d₁ d₂ f σ₂ =
      boolSum fun b_in =>
        frobeniusComulCoeff h t b_in (σ₂ d₁) (σ₂ d₂) * f (liftSplitState fwd c_in σ₂ b_in) := rfl

/-- Circle-indexed **cup** (`0 → 1` disk birth, unit `1`) `R`-linear operator. -/
def multiCircleCup (R : Type*) [CommRing R] {I₁ I₂ : Type*}
    (fwd : I₁ → I₂) (c_new : I₂) :
    MultiCircleState R I₁ →ₗ[R] MultiCircleState R I₂ where
  toFun f σ₂ := if σ₂ c_new = false then f (fun c => σ₂ (fwd c)) else 0
  map_add' f g := by
    funext σ₂; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r f := by
    funext σ₂; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

@[simp]
theorem multiCircleCup_apply (R : Type*) [CommRing R] {I₁ I₂ : Type*}
    (fwd : I₁ → I₂) (c_new : I₂) (f : MultiCircleState R I₁) (σ₂ : I₂ → Bool) :
    multiCircleCup R fwd c_new f σ₂ =
      if σ₂ c_new = false then f (fun c => σ₂ (fwd c)) else 0 := rfl

/-- Circle-indexed **cap** (`1 → 0` disk death, counit `ε(1) = 0, ε(X) = 1`) `R`-linear operator. -/
def multiCircleCap (R : Type*) [CommRing R] {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c_old : I₁) :
    MultiCircleState R I₁ →ₗ[R] MultiCircleState R I₂ where
  toFun f σ₂ := f (fun c => if c = c_old then true else σ₂ (fwd c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem multiCircleCap_apply (R : Type*) [CommRing R] {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c_old : I₁) (f : MultiCircleState R I₁) (σ₂ : I₂ → Bool) :
    multiCircleCap R fwd c_old f σ₂ =
      f (fun c => if c = c_old then true else σ₂ (fwd c)) := rfl

/-- **Frobenius Unit & Counit Birth-Death Identities With Arbitrary Spectator Circles**:
1. Splitting `c_in` into `(d₁, d₂)` and capping `d₁` recovers `LinearMap.id`,
2. Birthing `d₁` via `cup` and merging `(d₁, d₂)` recovers `LinearMap.id`. -/
theorem multiCircle_unit_counit_identities {R : Type*} [CommRing R] (h t : R)
    {I₁ I₂ : Type*} [DecidableEq I₁] [DecidableEq I₂]
    (fwd₁ : I₁ → I₂) (fwd₂ : I₂ → I₁)
    (c_in : I₁) (d₁ d₂ : I₂) (hd : d₁ ≠ d₂)
    (hfwd_in : fwd₁ c_in = d₂)
    (hd₂ : fwd₂ d₂ = c_in)
    (hspec₁ : ∀ c : I₁, c ≠ c_in → fwd₁ c ≠ d₁ ∧ fwd₁ c ≠ d₂)
    (hret : ∀ c : I₁, c ≠ c_in → fwd₂ (fwd₁ c) = c) :
    (multiCircleCap R fwd₂ d₁).comp (multiCircleSplit h t fwd₁ c_in d₁ d₂) = LinearMap.id ∧
      (multiCircleMerge h t fwd₂ d₁ d₂ c_in).comp (multiCircleCup R fwd₁ d₁) = LinearMap.id := by
  constructor
  · apply LinearMap.ext; intro f; funext σ₁
    have hlift : ∀ b_in : Bool,
        liftSplitState fwd₁ c_in (fun d => if d = d₁ then true else σ₁ (fwd₂ d)) b_in =
          fun c => if c = c_in then b_in else σ₁ c := by
      intro b_in; funext c
      dsimp only [liftSplitState]
      by_cases hc : c = c_in
      · simp [hc]
      · simp [hc, (hspec₁ c hc).1, hret c hc]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, multiCircleCap_apply,
      multiCircleSplit_apply, boolSum, ↓reduceIte, hd.symm, hd₂, hlift]
    cases hσ : σ₁ c_in
    · have hf : (fun c => if c = c_in then false else σ₁ c) = σ₁ := by
        funext c; by_cases hc : c = c_in <;> simp [hc, hσ]
      rw [hf]; dsimp only [frobeniusComulCoeff]; ring
    · have ht : (fun c => if c = c_in then true else σ₁ c) = σ₁ := by
        funext c; by_cases hc : c = c_in <;> simp [hc, hσ]
      rw [ht]; dsimp only [frobeniusComulCoeff]; ring
  · apply LinearMap.ext; intro f; funext σ₁
    have hlift_b₂ : ∀ b₂ : Bool,
        (fun c => liftMergeState fwd₂ d₁ d₂ σ₁ false b₂ (fwd₁ c)) =
          fun c => if c = c_in then b₂ else σ₁ c := by
      intro b₂; funext c
      dsimp only [liftMergeState]
      by_cases hc : c = c_in
      · subst hc; simp [hfwd_in, hd.symm]
      · simp [hc, (hspec₁ c hc).1, (hspec₁ c hc).2, hret c hc]
    have hd1 : liftMergeState fwd₂ d₁ d₂ σ₁ false false d₁ = false := by simp [liftMergeState]
    have hd1' : liftMergeState fwd₂ d₁ d₂ σ₁ false true d₁ = false := by simp [liftMergeState]
    have hd2 : liftMergeState fwd₂ d₁ d₂ σ₁ true false d₁ = true := by simp [liftMergeState]
    have hd2' : liftMergeState fwd₂ d₁ d₂ σ₁ true true d₁ = true := by simp [liftMergeState]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, multiCircleMerge_apply,
      multiCircleCup_apply, boolSum, hd1, hd1', hd2, hd2', ↓reduceIte, Bool.true_eq_false,
      mul_zero, add_zero, hlift_b₂]
    cases hσ : σ₁ c_in
    · have hf : (fun c => if c = c_in then false else σ₁ c) = σ₁ := by
        funext c; by_cases hc : c = c_in <;> simp [hc, hσ]
      rw [hf]; dsimp only [frobeniusMulCoeff]; ring
    · have ht : (fun c => if c = c_in then true else σ₁ c) = σ₁ := by
        funext c; by_cases hc : c = c_in <;> simp [hc, hσ]
      rw [ht]; dsimp only [frobeniusMulCoeff]; ring

/-- Input-circle commutativity of `multiCircleMerge` (`c₁ ≠ c₂`). -/
theorem multiCircleMerge_swap {R : Type*} [CommRing R] (h t : R)
    {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c₁ c₂ : I₁) (hc : c₁ ≠ c₂) (c_out : I₂) :
    multiCircleMerge h t fwd c₂ c₁ c_out = multiCircleMerge h t fwd c₁ c₂ c_out := by
  apply LinearMap.ext; intro f; funext σ₂
  have hlift : ∀ b₁ b₂ : Bool,
      liftMergeState fwd c₂ c₁ σ₂ b₂ b₁ = liftMergeState fwd c₁ c₂ σ₂ b₁ b₂ := by
    intro b₁ b₂; funext c
    dsimp only [liftMergeState]
    by_cases h1 : c = c₁
    · subst h1; simp [hc]
    · by_cases h2 : c = c₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [multiCircleMerge_apply, boolSum, hlift]
  cases (σ₂ c_out) <;> dsimp only [frobeniusMulCoeff] <;> ring

/-- Output-circle cocommutativity of `multiCircleSplit`. -/
theorem multiCircleSplit_swap {R : Type*} [CommRing R] (h t : R)
    {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c_in : I₁) (d₁ d₂ : I₂) :
    multiCircleSplit h t fwd c_in d₂ d₁ = multiCircleSplit h t fwd c_in d₁ d₂ := by
  apply LinearMap.ext; intro f; funext σ₂
  simp only [multiCircleSplit_apply, boolSum]
  cases (σ₂ d₁) <;> cases (σ₂ d₂) <;> dsimp only [frobeniusComulCoeff]

/-- **2D Saddle Movie 1 (Disjoint `Merge-Merge`, `4 → 3 → 2`) With Arbitrary Spectators**:
merging disjoint circle pairs `(c₁, c₂)` and `(c₃, c₄)` in either order yields identical
`R`-linear maps `MultiCircleState R I₀₀ →ₗ[R] MultiCircleState R I₁₁`. -/
theorem multiCircle_disjoint_merge_merge {R : Type*} [CommRing R] (h t : R)
    {I₀₀ I₁₀ I₀₁ I₁₁ : Type*}
    [DecidableEq I₀₀] [DecidableEq I₁₀] [DecidableEq I₀₁]
    (c₁ c₂ c₃ c₄ : I₀₀)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h14 : c₁ ≠ c₄)
    (h23 : c₂ ≠ c₃) (h24 : c₂ ≠ c₄) (h34 : c₃ ≠ c₄)
    (o₁ o₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
    (fwdL1 : I₀₀ → I₁₀) (mL c₃' c₄' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
    (hc3L : fwdL1 c₃ = c₃') (hc4L : fwdL1 c₄ = c₄')
    (hmL3 : mL ≠ c₃') (hmL4 : mL ≠ c₄') (h34L : c₃' ≠ c₄')
    (ho1L : fwdL2 mL = o₁)
    (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → s ≠ c₄ →
      fwdL1 s ≠ c₃' ∧ fwdL1 s ≠ c₄')
    (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → s ≠ c₄ →
      fwdL2 (fwdL1 s) = fwdSpec s)
    (fwdR1 : I₀₀ → I₀₁) (c₁' c₂' mR : I₀₁) (fwdR2 : I₀₁ → I₁₁)
    (hc1R : fwdR1 c₁ = c₁') (hc2R : fwdR1 c₂ = c₂')
    (hmR1 : mR ≠ c₁') (hmR2 : mR ≠ c₂') (h12R : c₁' ≠ c₂')
    (ho2R : fwdR2 mR = o₂)
    (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → s ≠ c₄ →
      fwdR1 s ≠ c₁' ∧ fwdR1 s ≠ c₂')
    (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → s ≠ c₄ →
      fwdR2 (fwdR1 s) = fwdSpec s) :
    (multiCircleMerge h t fwdL2 c₃' c₄' o₂).comp (multiCircleMerge h t fwdL1 c₁ c₂ mL) =
      (multiCircleMerge h t fwdR2 c₁' c₂' o₁).comp (multiCircleMerge h t fwdR1 c₃ c₄ mR) := by
  apply LinearMap.ext; intro f; funext σ₁₁
  have hmL_eval : ∀ b₃ b₄ : Bool,
      liftMergeState fwdL2 c₃' c₄' σ₁₁ b₃ b₄ mL = σ₁₁ o₁ := by
    intro b₃ b₄; simp [liftMergeState, hmL3, hmL4, ho1L]
  have hmR_eval : ∀ b₁ b₂ : Bool,
      liftMergeState fwdR2 c₁' c₂' σ₁₁ b₁ b₂ mR = σ₁₁ o₂ := by
    intro b₁ b₂; simp [liftMergeState, hmR1, hmR2, ho2R]
  have hliftL : ∀ b₁ b₂ b₃ b₄ : Bool,
      liftMergeState fwdL1 c₁ c₂ (liftMergeState fwdL2 c₃' c₄' σ₁₁ b₃ b₄) b₁ b₂ =
        liftQuadState fwdSpec c₁ c₂ c₃ c₄ σ₁₁ b₁ b₂ b₃ b₄ := by
    intro b₁ b₂ b₃ b₄; funext c
    dsimp only [liftMergeState, liftQuadState]
    by_cases h1 : c = c₁
    · simp [h1]
    · by_cases h2 : c = c₂
      · simp [h2]
      · by_cases h3 : c = c₃
        · subst h3; simp [h1, h2, hc3L]
        · by_cases h4 : c = c₄
          · subst h4; simp [h1, h2, h3, hc4L, h34L.symm]
          · simp [h1, h2, h3, h4, (hspecL1 c h1 h2 h3 h4).1, (hspecL1 c h1 h2 h3 h4).2,
              hspecL2 c h1 h2 h3 h4]
  have hliftR : ∀ b₁ b₂ b₃ b₄ : Bool,
      liftMergeState fwdR1 c₃ c₄ (liftMergeState fwdR2 c₁' c₂' σ₁₁ b₁ b₂) b₃ b₄ =
        liftQuadState fwdSpec c₁ c₂ c₃ c₄ σ₁₁ b₁ b₂ b₃ b₄ := by
    intro b₁ b₂ b₃ b₄; funext c
    dsimp only [liftMergeState, liftQuadState]
    by_cases h1 : c = c₁
    · subst h1; simp [h13, h14, hc1R]
    · by_cases h2 : c = c₂
      · subst h2; simp [h1, h23, h24, hc2R, h12R.symm]
      · by_cases h3 : c = c₃
        · subst h3; simp [h1, h2]
        · by_cases h4 : c = c₄
          · subst h4; simp [h1, h2, h3]
          · simp [h1, h2, h3, h4, (hspecR1 c h1 h2 h3 h4).1, (hspecR1 c h1 h2 h3 h4).2,
              hspecR2 c h1 h2 h3 h4]
  simp only [LinearMap.comp_apply, multiCircleMerge_apply, boolSum,
    hmL_eval, hmR_eval, hliftL, hliftR]
  ring

/-- **2D Saddle Movie 2 (Disjoint `Merge-Split`, `3 → 2 → 3` vs. `3 → 4 → 3`) With Arbitrary
Spectators**: merging `(c₁, c₂)` and splitting a disjoint third circle `c₃` commute. -/
theorem multiCircle_disjoint_merge_split {R : Type*} [CommRing R] (h t : R)
    {I₀₀ I₁₀ I₀₁ I₁₁ : Type*}
    [DecidableEq I₀₀] [DecidableEq I₁₀] [DecidableEq I₀₁]
    (c₁ c₂ c₃ : I₀₀) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (o₁ d₁ d₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
    (fwdL1 : I₀₀ → I₁₀) (mL c₃' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
    (hc3L : fwdL1 c₃ = c₃') (hmL3 : mL ≠ c₃') (ho1L : fwdL2 mL = o₁)
    (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdL1 s ≠ c₃')
    (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdL2 (fwdL1 s) = fwdSpec s)
    (fwdR1 : I₀₀ → I₀₁) (c₁' c₂' d₁' d₂' : I₀₁) (fwdR2 : I₀₁ → I₁₁)
    (hc1R : fwdR1 c₁ = c₁') (hc2R : fwdR1 c₂ = c₂') (h12R : c₁' ≠ c₂')
    (hd1R1 : d₁' ≠ c₁') (hd1R2 : d₁' ≠ c₂') (hd2R1 : d₂' ≠ c₁') (hd2R2 : d₂' ≠ c₂')
    (hd1_out : fwdR2 d₁' = d₁) (hd2_out : fwdR2 d₂' = d₂)
    (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdR1 s ≠ c₁' ∧ fwdR1 s ≠ c₂')
    (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdR2 (fwdR1 s) = fwdSpec s) :
    (multiCircleSplit h t fwdL2 c₃' d₁ d₂).comp (multiCircleMerge h t fwdL1 c₁ c₂ mL) =
      (multiCircleMerge h t fwdR2 c₁' c₂' o₁).comp (multiCircleSplit h t fwdR1 c₃ d₁' d₂') := by
  apply LinearMap.ext; intro f; funext σ₁₁
  have hmL_eval : ∀ b₃ : Bool, liftSplitState fwdL2 c₃' σ₁₁ b₃ mL = σ₁₁ o₁ := by
    intro b₃; simp [liftSplitState, hmL3, ho1L]
  have hd1_eval : ∀ b₁ b₂ : Bool, liftMergeState fwdR2 c₁' c₂' σ₁₁ b₁ b₂ d₁' = σ₁₁ d₁ := by
    intro b₁ b₂; simp [liftMergeState, hd1R1, hd1R2, hd1_out]
  have hd2_eval : ∀ b₁ b₂ : Bool, liftMergeState fwdR2 c₁' c₂' σ₁₁ b₁ b₂ d₂' = σ₁₁ d₂ := by
    intro b₁ b₂; simp [liftMergeState, hd2R1, hd2R2, hd2_out]
  have hliftL : ∀ b₁ b₂ b₃ : Bool,
      liftMergeState fwdL1 c₁ c₂ (liftSplitState fwdL2 c₃' σ₁₁ b₃) b₁ b₂ =
        liftTripleState fwdSpec c₁ c₂ c₃ σ₁₁ b₁ b₂ b₃ := by
    intro b₁ b₂ b₃; funext c
    dsimp only [liftMergeState, liftSplitState, liftTripleState]
    by_cases h1 : c = c₁
    · simp [h1]
    · by_cases h2 : c = c₂
      · simp [h2]
      · by_cases h3 : c = c₃
        · subst h3; simp [h1, h2, hc3L]
        · simp [h1, h2, h3, hspecL1 c h1 h2 h3, hspecL2 c h1 h2 h3]
  have hliftR : ∀ b₁ b₂ b₃ : Bool,
      liftSplitState fwdR1 c₃ (liftMergeState fwdR2 c₁' c₂' σ₁₁ b₁ b₂) b₃ =
        liftTripleState fwdSpec c₁ c₂ c₃ σ₁₁ b₁ b₂ b₃ := by
    intro b₁ b₂ b₃; funext c
    dsimp only [liftSplitState, liftMergeState, liftTripleState]
    by_cases h1 : c = c₁
    · subst h1; simp [h13, hc1R]
    · by_cases h2 : c = c₂
      · subst h2; simp [h1, h23, hc2R, h12R.symm]
      · by_cases h3 : c = c₃
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3, (hspecR1 c h1 h2 h3).1, (hspecR1 c h1 h2 h3).2,
            hspecR2 c h1 h2 h3]
  simp only [LinearMap.comp_apply, multiCircleMerge_apply, multiCircleSplit_apply,
    boolSum, hmL_eval, hd1_eval, hd2_eval, hliftL, hliftR]
  ring

/-- **2D Saddle Movie 3 (Disjoint `Split-Split`, `2 → 3 → 4`) With Arbitrary Spectators**:
splitting two distinct circles `c₁ ≠ c₂` in either order commutes. -/
theorem multiCircle_disjoint_split_split {R : Type*} [CommRing R] (h t : R)
    {I₀₀ I₁₀ I₀₁ I₁₁ : Type*}
    [DecidableEq I₀₀] [DecidableEq I₁₀] [DecidableEq I₀₁]
    (c₁ c₂ : I₀₀) (h12 : c₁ ≠ c₂)
    (d₁ d₂ e₁ e₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
    (fwdL1 : I₀₀ → I₁₀) (d₁' d₂' c₂' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
    (hc2L : fwdL1 c₂ = c₂') (hd1c2 : d₁' ≠ c₂') (hd2c2 : d₂' ≠ c₂')
    (hd1L : fwdL2 d₁' = d₁) (hd2L : fwdL2 d₂' = d₂)
    (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL1 s ≠ c₂')
    (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL2 (fwdL1 s) = fwdSpec s)
    (fwdR1 : I₀₀ → I₀₁) (c₁' e₁' e₂' : I₀₁) (fwdR2 : I₀₁ → I₁₁)
    (hc1R : fwdR1 c₁ = c₁') (he1c1 : e₁' ≠ c₁') (he2c1 : e₂' ≠ c₁')
    (he1R : fwdR2 e₁' = e₁) (he2R : fwdR2 e₂' = e₂)
    (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR1 s ≠ c₁')
    (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR2 (fwdR1 s) = fwdSpec s) :
    (multiCircleSplit h t fwdL2 c₂' e₁ e₂).comp (multiCircleSplit h t fwdL1 c₁ d₁' d₂') =
      (multiCircleSplit h t fwdR2 c₁' d₁ d₂).comp (multiCircleSplit h t fwdR1 c₂ e₁' e₂') := by
  apply LinearMap.ext; intro f; funext σ₁₁
  have hd1_eval : ∀ b₂ : Bool, liftSplitState fwdL2 c₂' σ₁₁ b₂ d₁' = σ₁₁ d₁ := by
    intro b₂; simp [liftSplitState, hd1c2, hd1L]
  have hd2_eval : ∀ b₂ : Bool, liftSplitState fwdL2 c₂' σ₁₁ b₂ d₂' = σ₁₁ d₂ := by
    intro b₂; simp [liftSplitState, hd2c2, hd2L]
  have he1_eval : ∀ b₁ : Bool, liftSplitState fwdR2 c₁' σ₁₁ b₁ e₁' = σ₁₁ e₁ := by
    intro b₁; simp [liftSplitState, he1c1, he1R]
  have he2_eval : ∀ b₁ : Bool, liftSplitState fwdR2 c₁' σ₁₁ b₁ e₂' = σ₁₁ e₂ := by
    intro b₁; simp [liftSplitState, he2c1, he2R]
  have hliftL : ∀ b₁ b₂ : Bool,
      liftSplitState fwdL1 c₁ (liftSplitState fwdL2 c₂' σ₁₁ b₂) b₁ =
        liftMergeState fwdSpec c₁ c₂ σ₁₁ b₁ b₂ := by
    intro b₁ b₂; funext c
    dsimp only [liftSplitState, liftMergeState]
    by_cases h1 : c = c₁
    · simp [h1]
    · by_cases h2 : c = c₂
      · subst h2; simp [h1, hc2L]
      · simp [h1, h2, hspecL1 c h1 h2, hspecL2 c h1 h2]
  have hliftR : ∀ b₁ b₂ : Bool,
      liftSplitState fwdR1 c₂ (liftSplitState fwdR2 c₁' σ₁₁ b₁) b₂ =
        liftMergeState fwdSpec c₁ c₂ σ₁₁ b₁ b₂ := by
    intro b₁ b₂; funext c
    dsimp only [liftSplitState, liftMergeState]
    by_cases h1 : c = c₁
    · subst h1; simp [h12, hc1R]
    · by_cases h2 : c = c₂
      · subst h2; simp [h1]
      · simp [h1, h2, hspecR1 c h1 h2, hspecR2 c h1 h2]
  simp only [LinearMap.comp_apply, multiCircleSplit_apply, boolSum,
    hd1_eval, hd2_eval, he1_eval, he2_eval, hliftL, hliftR]
  ring

/-- **2D Saddle Movie 4 (Associative Double Merge, `3 → 2 → 1`) With Arbitrary Spectators**:
merging three distinct circles `c₁, c₂, c₃` into `c_out` via `((c₁ · c₂) · c₃)` equals merging
them via `(c₁ · (c₂ · c₃))` over every commutative ring `R`. -/
theorem multiCircle_assoc_double_merge {R : Type*} [CommRing R] (h t : R)
    {I₀₀ I₁₀ I₀₁ I₁₁ : Type*}
    [DecidableEq I₀₀] [DecidableEq I₁₀] [DecidableEq I₀₁]
    (c₁ c₂ c₃ : I₀₀) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (c_out : I₁₁) (fwdSpec : I₀₀ → I₁₁)
    (fwdL1 : I₀₀ → I₁₀) (mL c₃' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
    (hc3L : fwdL1 c₃ = c₃') (hmL3 : mL ≠ c₃')
    (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdL1 s ≠ mL ∧ fwdL1 s ≠ c₃')
    (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdL2 (fwdL1 s) = fwdSpec s)
    (fwdR1 : I₀₀ → I₀₁) (c₁' mR : I₀₁) (fwdR2 : I₀₁ → I₁₁)
    (hc1R : fwdR1 c₁ = c₁') (hc1mR : c₁' ≠ mR)
    (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdR1 s ≠ c₁' ∧ fwdR1 s ≠ mR)
    (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdR2 (fwdR1 s) = fwdSpec s) :
    (multiCircleMerge h t fwdL2 mL c₃' c_out).comp (multiCircleMerge h t fwdL1 c₁ c₂ mL) =
      (multiCircleMerge h t fwdR2 c₁' mR c_out).comp (multiCircleMerge h t fwdR1 c₂ c₃ mR) := by
  apply LinearMap.ext; intro f; funext σ₁₁
  have hmL_eval : ∀ m₁₂ b₃ : Bool,
      liftMergeState fwdL2 mL c₃' σ₁₁ m₁₂ b₃ mL = m₁₂ := by
    intro m₁₂ b₃; simp [liftMergeState]
  have hmR_eval : ∀ b₁ m₂₃ : Bool,
      liftMergeState fwdR2 c₁' mR σ₁₁ b₁ m₂₃ mR = m₂₃ := by
    intro b₁ m₂₃; simp [liftMergeState, hc1mR.symm]
  have hliftL : ∀ m₁₂ b₁ b₂ b₃ : Bool,
      liftMergeState fwdL1 c₁ c₂ (liftMergeState fwdL2 mL c₃' σ₁₁ m₁₂ b₃) b₁ b₂ =
        liftTripleState fwdSpec c₁ c₂ c₃ σ₁₁ b₁ b₂ b₃ := by
    intro m₁₂ b₁ b₂ b₃; funext c
    dsimp only [liftMergeState, liftTripleState]
    by_cases h1 : c = c₁
    · simp [h1]
    · by_cases h2 : c = c₂
      · simp [h2]
      · by_cases h3 : c = c₃
        · subst h3; simp [h1, h2, hc3L, hmL3.symm]
        · simp [h1, h2, h3, (hspecL1 c h1 h2 h3).1, (hspecL1 c h1 h2 h3).2,
            hspecL2 c h1 h2 h3]
  have hliftR : ∀ m₂₃ b₁ b₂ b₃ : Bool,
      liftMergeState fwdR1 c₂ c₃ (liftMergeState fwdR2 c₁' mR σ₁₁ b₁ m₂₃) b₂ b₃ =
        liftTripleState fwdSpec c₁ c₂ c₃ σ₁₁ b₁ b₂ b₃ := by
    intro m₂₃ b₁ b₂ b₃; funext c
    dsimp only [liftMergeState, liftTripleState]
    by_cases h1 : c = c₁
    · subst h1; simp [h12, h13, hc1R]
    · by_cases h2 : c = c₂
      · subst h2; simp [h1]
      · by_cases h3 : c = c₃
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3, (hspecR1 c h1 h2 h3).1, (hspecR1 c h1 h2 h3).2,
            hspecR2 c h1 h2 h3]
  simp only [LinearMap.comp_apply, multiCircleMerge_apply, boolSum,
    hmL_eval, hmR_eval, hliftL, hliftR]
  cases (σ₁₁ c_out) <;> dsimp only [frobeniusMulCoeff] <;> ring

/-- **2D Saddle Movie 5 (Coassociative Double Split, `1 → 2 → 3`) With Arbitrary Spectators**:
splitting `c_in` into `(d₁, d₂, d₃)` via `(Δ ⊗ id) ∘ Δ` equals `(id ⊗ Δ) ∘ Δ`. -/
theorem multiCircle_coassoc_double_split {R : Type*} [CommRing R] (h t : R)
    {I₀₀ I₁₀ I₀₁ I₁₁ : Type*}
    [DecidableEq I₀₀] [DecidableEq I₁₀] [DecidableEq I₀₁]
    (c_in : I₀₀) (d₁ d₂ d₃ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
    (fwdL1 : I₀₀ → I₁₀) (mL d₃' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
    (hmLd3 : d₃' ≠ mL) (hd3L : fwdL2 d₃' = d₃)
    (hspecL1 : ∀ s : I₀₀, s ≠ c_in → fwdL1 s ≠ mL)
    (hspecL2 : ∀ s : I₀₀, s ≠ c_in → fwdL2 (fwdL1 s) = fwdSpec s)
    (fwdR1 : I₀₀ → I₀₁) (d₁' mR : I₀₁) (fwdR2 : I₀₁ → I₁₁)
    (hd1mR : d₁' ≠ mR) (hd1R : fwdR2 d₁' = d₁)
    (hspecR1 : ∀ s : I₀₀, s ≠ c_in → fwdR1 s ≠ mR)
    (hspecR2 : ∀ s : I₀₀, s ≠ c_in → fwdR2 (fwdR1 s) = fwdSpec s) :
    (multiCircleSplit h t fwdL2 mL d₁ d₂).comp (multiCircleSplit h t fwdL1 c_in mL d₃') =
      (multiCircleSplit h t fwdR2 mR d₂ d₃).comp (multiCircleSplit h t fwdR1 c_in d₁' mR) := by
  apply LinearMap.ext; intro f; funext σ₁₁
  have hmL_eval : ∀ a : Bool, liftSplitState fwdL2 mL σ₁₁ a mL = a := by
    intro a; simp [liftSplitState]
  have hd3_eval : ∀ a : Bool, liftSplitState fwdL2 mL σ₁₁ a d₃' = σ₁₁ d₃ := by
    intro a; simp [liftSplitState, hmLd3, hd3L]
  have hmR_eval : ∀ a : Bool, liftSplitState fwdR2 mR σ₁₁ a mR = a := by
    intro a; simp [liftSplitState]
  have hd1_eval : ∀ a : Bool, liftSplitState fwdR2 mR σ₁₁ a d₁' = σ₁₁ d₁ := by
    intro a; simp [liftSplitState, hd1mR, hd1R]
  have hliftL : ∀ a b : Bool,
      liftSplitState fwdL1 c_in (liftSplitState fwdL2 mL σ₁₁ a) b =
        liftSplitState fwdSpec c_in σ₁₁ b := by
    intro a b; funext c
    dsimp only [liftSplitState]
    by_cases hc : c = c_in
    · simp [hc]
    · simp [hc, hspecL1 c hc, hspecL2 c hc]
  have hliftR : ∀ a b : Bool,
      liftSplitState fwdR1 c_in (liftSplitState fwdR2 mR σ₁₁ a) b =
        liftSplitState fwdSpec c_in σ₁₁ b := by
    intro a b; funext c
    dsimp only [liftSplitState]
    by_cases hc : c = c_in
    · simp [hc]
    · simp [hc, hspecR1 c hc, hspecR2 c hc]
  simp only [LinearMap.comp_apply, multiCircleSplit_apply, boolSum,
    hmL_eval, hd3_eval, hmR_eval, hd1_eval, hliftL, hliftR]
  cases (σ₁₁ d₁) <;> cases (σ₁₁ d₂) <;> cases (σ₁₁ d₃) <;>
    dsimp only [frobeniusComulCoeff] <;> ring

/-- **2D Saddle Movie 6 (Frobenius Mixed Saddle, `2 → 1 → 2` vs. `2 → 3 → 2`) With Arbitrary
Spectators**: `Δ ∘ m` equals `(id ⊗ m) ∘ (Δ ⊗ id)` on active circles `(c₁, c₂) → (d₁, d₂)` while
preserving all spectator circles. -/
theorem multiCircle_frobenius_merge_split {R : Type*} [CommRing R] (h t : R)
    {I₀₀ I₁₀ I₀₁ I₁₁ : Type*}
    [DecidableEq I₀₀] [DecidableEq I₁₀] [DecidableEq I₀₁]
    (c₁ c₂ : I₀₀) (h12 : c₁ ≠ c₂)
    (d₁ d₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
    (fwdL1 : I₀₀ → I₁₀) (mL : I₁₀) (fwdL2 : I₁₀ → I₁₁)
    (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL1 s ≠ mL)
    (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL2 (fwdL1 s) = fwdSpec s)
    (fwdR1 : I₀₀ → I₀₁) (d₁' mR c₂' : I₀₁) (fwdR2 : I₀₁ → I₁₁)
    (hc2R : fwdR1 c₂ = c₂')
    (hd1mR : d₁' ≠ mR) (hd1c2 : d₁' ≠ c₂') (hmRc2 : mR ≠ c₂')
    (hd1R : fwdR2 d₁' = d₁)
    (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR1 s ≠ mR ∧ fwdR1 s ≠ c₂')
    (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR2 (fwdR1 s) = fwdSpec s) :
    (multiCircleSplit h t fwdL2 mL d₁ d₂).comp (multiCircleMerge h t fwdL1 c₁ c₂ mL) =
      (multiCircleMerge h t fwdR2 mR c₂' d₂).comp (multiCircleSplit h t fwdR1 c₁ d₁' mR) := by
  apply LinearMap.ext; intro f; funext σ₁₁
  have hmL_eval : ∀ m : Bool, liftSplitState fwdL2 mL σ₁₁ m mL = m := by
    intro m; simp [liftSplitState]
  have hd1_eval : ∀ a b₂ : Bool, liftMergeState fwdR2 mR c₂' σ₁₁ a b₂ d₁' = σ₁₁ d₁ := by
    intro a b₂; simp [liftMergeState, hd1mR, hd1c2, hd1R]
  have hmR_eval : ∀ a b₂ : Bool, liftMergeState fwdR2 mR c₂' σ₁₁ a b₂ mR = a := by
    intro a b₂; simp [liftMergeState]
  have hliftL : ∀ m b₁ b₂ : Bool,
      liftMergeState fwdL1 c₁ c₂ (liftSplitState fwdL2 mL σ₁₁ m) b₁ b₂ =
        liftMergeState fwdSpec c₁ c₂ σ₁₁ b₁ b₂ := by
    intro m b₁ b₂; funext c
    dsimp only [liftMergeState, liftSplitState]
    by_cases h1 : c = c₁
    · simp [h1]
    · by_cases h2 : c = c₂
      · simp [h2]
      · simp [h1, h2, hspecL1 c h1 h2, hspecL2 c h1 h2]
  have hliftR : ∀ a b₂ b₁ : Bool,
      liftSplitState fwdR1 c₁ (liftMergeState fwdR2 mR c₂' σ₁₁ a b₂) b₁ =
        liftMergeState fwdSpec c₁ c₂ σ₁₁ b₁ b₂ := by
    intro a b₂ b₁; funext c
    dsimp only [liftSplitState, liftMergeState]
    by_cases h1 : c = c₁
    · simp [h1]
    · by_cases h2 : c = c₂
      · subst h2; simp [h1, hc2R, hmRc2.symm]
      · simp [h1, h2, (hspecR1 c h1 h2).1, (hspecR1 c h1 h2).2, hspecR2 c h1 h2]
  simp only [LinearMap.comp_apply, multiCircleMerge_apply, multiCircleSplit_apply,
    boolSum, hmL_eval, hd1_eval, hmR_eval, hliftL, hliftR]
  cases (σ₁₁ d₁) <;> cases (σ₁₁ d₂) <;>
    dsimp only [frobeniusMulCoeff, frobeniusComulCoeff] <;> ring

/-- **2D Saddle Movie 7 (Interlacing `1 → 2 → 1` Double Saddle) With Arbitrary Spectators**:
when two interlacing saddle chords on a single circle `c_in` both split `c_in` into two
intermediate circles and merge them back into `c_out`, both paths compute `m ∘ Δ` on `c_in`. -/
theorem multiCircle_interlaced_split_merge {R : Type*} [CommRing R] (h t : R)
    {I₀₀ I₁₀ I₀₁ I₁₁ : Type*}
    [DecidableEq I₀₀] [DecidableEq I₁₀] [DecidableEq I₀₁]
    (c_in : I₀₀) (c_out : I₁₁) (fwdSpec : I₀₀ → I₁₁)
    (fwdL1 : I₀₀ → I₁₀) (mL1 mL2 : I₁₀) (hmL : mL1 ≠ mL2) (fwdL2 : I₁₀ → I₁₁)
    (hspecL1 : ∀ s : I₀₀, s ≠ c_in → fwdL1 s ≠ mL1 ∧ fwdL1 s ≠ mL2)
    (hspecL2 : ∀ s : I₀₀, s ≠ c_in → fwdL2 (fwdL1 s) = fwdSpec s)
    (fwdR1 : I₀₀ → I₀₁) (mR1 mR2 : I₀₁) (hmR : mR1 ≠ mR2) (fwdR2 : I₀₁ → I₁₁)
    (hspecR1 : ∀ s : I₀₀, s ≠ c_in → fwdR1 s ≠ mR1 ∧ fwdR1 s ≠ mR2)
    (hspecR2 : ∀ s : I₀₀, s ≠ c_in → fwdR2 (fwdR1 s) = fwdSpec s) :
    (multiCircleMerge h t fwdL2 mL1 mL2 c_out).comp (multiCircleSplit h t fwdL1 c_in mL1 mL2) =
      (multiCircleMerge h t fwdR2 mR1 mR2 c_out).comp
        (multiCircleSplit h t fwdR1 c_in mR1 mR2) := by
  apply LinearMap.ext; intro f; funext σ₁₁
  have hmL1 : ∀ a₁ a₂ : Bool, liftMergeState fwdL2 mL1 mL2 σ₁₁ a₁ a₂ mL1 = a₁ := by
    intro a₁ a₂; simp [liftMergeState]
  have hmL2 : ∀ a₁ a₂ : Bool, liftMergeState fwdL2 mL1 mL2 σ₁₁ a₁ a₂ mL2 = a₂ := by
    intro a₁ a₂; simp [liftMergeState, hmL.symm]
  have hmR1 : ∀ a₁ a₂ : Bool, liftMergeState fwdR2 mR1 mR2 σ₁₁ a₁ a₂ mR1 = a₁ := by
    intro a₁ a₂; simp [liftMergeState]
  have hmR2 : ∀ a₁ a₂ : Bool, liftMergeState fwdR2 mR1 mR2 σ₁₁ a₁ a₂ mR2 = a₂ := by
    intro a₁ a₂; simp [liftMergeState, hmR.symm]
  have hliftL : ∀ a₁ a₂ b : Bool,
      liftSplitState fwdL1 c_in (liftMergeState fwdL2 mL1 mL2 σ₁₁ a₁ a₂) b =
        liftSplitState fwdSpec c_in σ₁₁ b := by
    intro a₁ a₂ b; funext c
    dsimp only [liftSplitState, liftMergeState]
    by_cases hc : c = c_in
    · simp [hc]
    · simp [hc, (hspecL1 c hc).1, (hspecL1 c hc).2, hspecL2 c hc]
  have hliftR : ∀ a₁ a₂ b : Bool,
      liftSplitState fwdR1 c_in (liftMergeState fwdR2 mR1 mR2 σ₁₁ a₁ a₂) b =
        liftSplitState fwdSpec c_in σ₁₁ b := by
    intro a₁ a₂ b; funext c
    dsimp only [liftSplitState, liftMergeState]
    by_cases hc : c = c_in
    · simp [hc]
    · simp [hc, (hspecR1 c hc).1, (hspecR1 c hc).2, hspecR2 c hc]
  simp only [LinearMap.comp_apply, multiCircleMerge_apply, multiCircleSplit_apply,
    boolSum, hmL1, hmL2, hmR1, hmR2, hliftL, hliftR]

/-- **2D Saddle Movie 8 (Parallel `2 → 1 → 2` Double Saddle) With Arbitrary Spectators**:
when two parallel saddle chords connect two distinct circles `c₁ ≠ c₂` (orientable two-circle R2 /
Hopf digon face), both paths compute `Δ ∘ m` and coincide identically. -/
theorem multiCircle_parallel_merge_split {R : Type*} [CommRing R] (h t : R)
    {I₀₀ I₁₀ I₀₁ I₁₁ : Type*}
    [DecidableEq I₀₀] [DecidableEq I₁₀] [DecidableEq I₀₁]
    (c₁ c₂ : I₀₀) (d₁ d₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
    (fwdL1 : I₀₀ → I₁₀) (mL : I₁₀) (fwdL2 : I₁₀ → I₁₁)
    (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL1 s ≠ mL)
    (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL2 (fwdL1 s) = fwdSpec s)
    (fwdR1 : I₀₀ → I₀₁) (mR : I₀₁) (fwdR2 : I₀₁ → I₁₁)
    (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR1 s ≠ mR)
    (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR2 (fwdR1 s) = fwdSpec s) :
    (multiCircleSplit h t fwdL2 mL d₁ d₂).comp (multiCircleMerge h t fwdL1 c₁ c₂ mL) =
      (multiCircleSplit h t fwdR2 mR d₁ d₂).comp (multiCircleMerge h t fwdR1 c₁ c₂ mR) := by
  apply LinearMap.ext; intro f; funext σ₁₁
  have hmL : ∀ a : Bool, liftSplitState fwdL2 mL σ₁₁ a mL = a := by
    intro a; simp [liftSplitState]
  have hmR : ∀ a : Bool, liftSplitState fwdR2 mR σ₁₁ a mR = a := by
    intro a; simp [liftSplitState]
  have hliftL : ∀ a b₁ b₂ : Bool,
      liftMergeState fwdL1 c₁ c₂ (liftSplitState fwdL2 mL σ₁₁ a) b₁ b₂ =
        liftMergeState fwdSpec c₁ c₂ σ₁₁ b₁ b₂ := by
    intro a b₁ b₂; funext c
    dsimp only [liftMergeState, liftSplitState]
    by_cases h1 : c = c₁
    · simp [h1]
    · by_cases h2 : c = c₂
      · simp [h2]
      · simp [h1, h2, hspecL1 c h1 h2, hspecL2 c h1 h2]
  have hliftR : ∀ a b₁ b₂ : Bool,
      liftMergeState fwdR1 c₁ c₂ (liftSplitState fwdR2 mR σ₁₁ a) b₁ b₂ =
        liftMergeState fwdSpec c₁ c₂ σ₁₁ b₁ b₂ := by
    intro a b₁ b₂; funext c
    dsimp only [liftMergeState, liftSplitState]
    by_cases h1 : c = c₁
    · simp [h1]
    · by_cases h2 : c = c₂
      · simp [h2]
      · simp [h1, h2, hspecR1 c h1 h2, hspecR2 c h1 h2]
  simp only [LinearMap.comp_apply, multiCircleMerge_apply, multiCircleSplit_apply,
    boolSum, hmL, hmR, hliftL, hliftR]

/-- Unsigned planar saddle edge (`2 → 1` `merge` or `1 → 2` `split`) between multi-circle state
spaces `I₁` and `I₂`. -/
inductive PlanarSaddleEdge (I₁ I₂ : Type*)
  | merge (fwd : I₁ → I₂) (c₁ c₂ : I₁) (c_out : I₂)
  | split (fwd : I₁ → I₂) (c_in : I₁) (d₁ d₂ : I₂)

/-- Evaluation of a `PlanarSaddleEdge` as a deformed `(h, t)` Frobenius `R`-linear operator. -/
def PlanarSaddleEdge.eval {R : Type*} [CommRing R] (h t : R)
    {I₁ I₂ : Type*} [DecidableEq I₁] :
    PlanarSaddleEdge I₁ I₂ → (MultiCircleState R I₁ →ₗ[R] MultiCircleState R I₂)
  | .merge fwd c₁ c₂ c_out => multiCircleMerge h t fwd c₁ c₂ c_out
  | .split fwd c_in d₁ d₂ => multiCircleSplit h t fwd c_in d₁ d₂

/-- Topological 2D orientable saddle-square witness classifying all ten planar 2-chord movie moves. -/
inductive PlanarFace2DWitness {I₀₀ I₁₀ I₀₁ I₁₁ : Type*} :
    PlanarSaddleEdge I₀₀ I₁₀ → PlanarSaddleEdge I₁₀ I₁₁ →
    PlanarSaddleEdge I₀₀ I₀₁ → PlanarSaddleEdge I₀₁ I₁₁ → Type _
  | disjointMergeMerge
      (c₁ c₂ c₃ c₄ : I₀₀)
      (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h14 : c₁ ≠ c₄)
      (h23 : c₂ ≠ c₃) (h24 : c₂ ≠ c₄) (h34 : c₃ ≠ c₄)
      (o₁ o₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
      (fwdL1 : I₀₀ → I₁₀) (mL c₃' c₄' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
      (hc3L : fwdL1 c₃ = c₃') (hc4L : fwdL1 c₄ = c₄')
      (hmL3 : mL ≠ c₃') (hmL4 : mL ≠ c₄') (h34L : c₃' ≠ c₄') (ho1L : fwdL2 mL = o₁)
      (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → s ≠ c₄ →
        fwdL1 s ≠ c₃' ∧ fwdL1 s ≠ c₄')
      (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → s ≠ c₄ →
        fwdL2 (fwdL1 s) = fwdSpec s)
      (fwdR1 : I₀₀ → I₀₁) (c₁' c₂' mR : I₀₁) (fwdR2 : I₀₁ → I₁₁)
      (hc1R : fwdR1 c₁ = c₁') (hc2R : fwdR1 c₂ = c₂')
      (hmR1 : mR ≠ c₁') (hmR2 : mR ≠ c₂') (h12R : c₁' ≠ c₂') (ho2R : fwdR2 mR = o₂)
      (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → s ≠ c₄ →
        fwdR1 s ≠ c₁' ∧ fwdR1 s ≠ c₂')
      (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → s ≠ c₄ →
        fwdR2 (fwdR1 s) = fwdSpec s) :
      PlanarFace2DWitness (.merge fwdL1 c₁ c₂ mL) (.merge fwdL2 c₃' c₄' o₂)
        (.merge fwdR1 c₃ c₄ mR) (.merge fwdR2 c₁' c₂' o₁)
  | disjointMergeSplit
      (c₁ c₂ c₃ : I₀₀) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
      (o₁ d₁ d₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
      (fwdL1 : I₀₀ → I₁₀) (mL c₃' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
      (hc3L : fwdL1 c₃ = c₃') (hmL3 : mL ≠ c₃') (ho1L : fwdL2 mL = o₁)
      (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdL1 s ≠ c₃')
      (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdL2 (fwdL1 s) = fwdSpec s)
      (fwdR1 : I₀₀ → I₀₁) (c₁' c₂' d₁' d₂' : I₀₁) (fwdR2 : I₀₁ → I₁₁)
      (hc1R : fwdR1 c₁ = c₁') (hc2R : fwdR1 c₂ = c₂') (h12R : c₁' ≠ c₂')
      (hd1R1 : d₁' ≠ c₁') (hd1R2 : d₁' ≠ c₂') (hd2R1 : d₂' ≠ c₁') (hd2R2 : d₂' ≠ c₂')
      (hd1_out : fwdR2 d₁' = d₁) (hd2_out : fwdR2 d₂' = d₂)
      (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdR1 s ≠ c₁' ∧ fwdR1 s ≠ c₂')
      (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdR2 (fwdR1 s) = fwdSpec s) :
      PlanarFace2DWitness (.merge fwdL1 c₁ c₂ mL) (.split fwdL2 c₃' d₁ d₂)
        (.split fwdR1 c₃ d₁' d₂') (.merge fwdR2 c₁' c₂' o₁)
  | disjointSplitMerge
      (c₁ c₂ c₃ : I₀₀) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
      (o₁ d₁ d₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
      (fwdR1 : I₀₀ → I₀₁) (mR c₃' : I₀₁) (fwdR2 : I₀₁ → I₁₁)
      (hc3R : fwdR1 c₃ = c₃') (hmR3 : mR ≠ c₃') (ho1R : fwdR2 mR = o₁)
      (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdR1 s ≠ c₃')
      (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdR2 (fwdR1 s) = fwdSpec s)
      (fwdL1 : I₀₀ → I₁₀) (c₁' c₂' d₁' d₂' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
      (hc1L : fwdL1 c₁ = c₁') (hc2L : fwdL1 c₂ = c₂') (h12L : c₁' ≠ c₂')
      (hd1L1 : d₁' ≠ c₁') (hd1L2 : d₁' ≠ c₂') (hd2L1 : d₂' ≠ c₁') (hd2L2 : d₂' ≠ c₂')
      (hd1_out : fwdL2 d₁' = d₁) (hd2_out : fwdL2 d₂' = d₂)
      (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdL1 s ≠ c₁' ∧ fwdL1 s ≠ c₂')
      (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdL2 (fwdL1 s) = fwdSpec s) :
      PlanarFace2DWitness (.split fwdL1 c₃ d₁' d₂') (.merge fwdL2 c₁' c₂' o₁)
        (.merge fwdR1 c₁ c₂ mR) (.split fwdR2 c₃' d₁ d₂)
  | disjointSplitSplit
      (c₁ c₂ : I₀₀) (h12 : c₁ ≠ c₂)
      (d₁ d₂ e₁ e₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
      (fwdL1 : I₀₀ → I₁₀) (d₁' d₂' c₂' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
      (hc2L : fwdL1 c₂ = c₂') (hd1c2 : d₁' ≠ c₂') (hd2c2 : d₂' ≠ c₂')
      (hd1L : fwdL2 d₁' = d₁) (hd2L : fwdL2 d₂' = d₂)
      (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL1 s ≠ c₂')
      (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL2 (fwdL1 s) = fwdSpec s)
      (fwdR1 : I₀₀ → I₀₁) (c₁' e₁' e₂' : I₀₁) (fwdR2 : I₀₁ → I₁₁)
      (hc1R : fwdR1 c₁ = c₁') (he1c1 : e₁' ≠ c₁') (he2c1 : e₂' ≠ c₁')
      (he1R : fwdR2 e₁' = e₁) (he2R : fwdR2 e₂' = e₂)
      (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR1 s ≠ c₁')
      (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR2 (fwdR1 s) = fwdSpec s) :
      PlanarFace2DWitness (.split fwdL1 c₁ d₁' d₂') (.split fwdL2 c₂' e₁ e₂)
        (.split fwdR1 c₂ e₁' e₂') (.split fwdR2 c₁' d₁ d₂)
  | assocMerge3to1
      (c₁ c₂ c₃ : I₀₀) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
      (c_out : I₁₁) (fwdSpec : I₀₀ → I₁₁)
      (fwdL1 : I₀₀ → I₁₀) (mL c₃' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
      (hc3L : fwdL1 c₃ = c₃') (hmL3 : mL ≠ c₃')
      (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdL1 s ≠ mL ∧ fwdL1 s ≠ c₃')
      (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdL2 (fwdL1 s) = fwdSpec s)
      (fwdR1 : I₀₀ → I₀₁) (c₁' mR : I₀₁) (fwdR2 : I₀₁ → I₁₁)
      (hc1R : fwdR1 c₁ = c₁') (hc1mR : c₁' ≠ mR)
      (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdR1 s ≠ c₁' ∧ fwdR1 s ≠ mR)
      (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → s ≠ c₃ → fwdR2 (fwdR1 s) = fwdSpec s) :
      PlanarFace2DWitness (.merge fwdL1 c₁ c₂ mL) (.merge fwdL2 mL c₃' c_out)
        (.merge fwdR1 c₂ c₃ mR) (.merge fwdR2 c₁' mR c_out)
  | coassocSplit1to3
      (c_in : I₀₀) (d₁ d₂ d₃ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
      (fwdL1 : I₀₀ → I₁₀) (mL d₃' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
      (hmLd3 : d₃' ≠ mL) (hd3L : fwdL2 d₃' = d₃)
      (hspecL1 : ∀ s : I₀₀, s ≠ c_in → fwdL1 s ≠ mL)
      (hspecL2 : ∀ s : I₀₀, s ≠ c_in → fwdL2 (fwdL1 s) = fwdSpec s)
      (fwdR1 : I₀₀ → I₀₁) (d₁' mR : I₀₁) (fwdR2 : I₀₁ → I₁₁)
      (hd1mR : d₁' ≠ mR) (hd1R : fwdR2 d₁' = d₁)
      (hspecR1 : ∀ s : I₀₀, s ≠ c_in → fwdR1 s ≠ mR)
      (hspecR2 : ∀ s : I₀₀, s ≠ c_in → fwdR2 (fwdR1 s) = fwdSpec s) :
      PlanarFace2DWitness (.split fwdL1 c_in mL d₃') (.split fwdL2 mL d₁ d₂)
        (.split fwdR1 c_in d₁' mR) (.split fwdR2 mR d₂ d₃)
  | frobeniusMergeSplit
      (c₁ c₂ : I₀₀) (h12 : c₁ ≠ c₂)
      (d₁ d₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
      (fwdL1 : I₀₀ → I₁₀) (mL : I₁₀) (fwdL2 : I₁₀ → I₁₁)
      (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL1 s ≠ mL)
      (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL2 (fwdL1 s) = fwdSpec s)
      (fwdR1 : I₀₀ → I₀₁) (d₁' mR c₂' : I₀₁) (fwdR2 : I₀₁ → I₁₁)
      (hc2R : fwdR1 c₂ = c₂')
      (hd1mR : d₁' ≠ mR) (hd1c2 : d₁' ≠ c₂') (hmRc2 : mR ≠ c₂') (hd1R : fwdR2 d₁' = d₁)
      (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR1 s ≠ mR ∧ fwdR1 s ≠ c₂')
      (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR2 (fwdR1 s) = fwdSpec s) :
      PlanarFace2DWitness (.merge fwdL1 c₁ c₂ mL) (.split fwdL2 mL d₁ d₂)
        (.split fwdR1 c₁ d₁' mR) (.merge fwdR2 mR c₂' d₂)
  | frobeniusSplitMerge
      (c₁ c₂ : I₀₀) (h12 : c₁ ≠ c₂)
      (d₁ d₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
      (fwdR1 : I₀₀ → I₀₁) (mR : I₀₁) (fwdR2 : I₀₁ → I₁₁)
      (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR1 s ≠ mR)
      (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR2 (fwdR1 s) = fwdSpec s)
      (fwdL1 : I₀₀ → I₁₀) (d₁' mL c₂' : I₁₀) (fwdL2 : I₁₀ → I₁₁)
      (hc2L : fwdL1 c₂ = c₂')
      (hd1mL : d₁' ≠ mL) (hd1c2 : d₁' ≠ c₂') (hmLc2 : mL ≠ c₂') (hd1L : fwdL2 d₁' = d₁)
      (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL1 s ≠ mL ∧ fwdL1 s ≠ c₂')
      (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL2 (fwdL1 s) = fwdSpec s) :
      PlanarFace2DWitness (.split fwdL1 c₁ d₁' mL) (.merge fwdL2 mL c₂' d₂)
        (.merge fwdR1 c₁ c₂ mR) (.split fwdR2 mR d₁ d₂)
  | interlaced1to2to1
      (c_in : I₀₀) (c_out : I₁₁) (fwdSpec : I₀₀ → I₁₁)
      (fwdL1 : I₀₀ → I₁₀) (mL1 mL2 : I₁₀) (hmL : mL1 ≠ mL2) (fwdL2 : I₁₀ → I₁₁)
      (hspecL1 : ∀ s : I₀₀, s ≠ c_in → fwdL1 s ≠ mL1 ∧ fwdL1 s ≠ mL2)
      (hspecL2 : ∀ s : I₀₀, s ≠ c_in → fwdL2 (fwdL1 s) = fwdSpec s)
      (fwdR1 : I₀₀ → I₀₁) (mR1 mR2 : I₀₁) (hmR : mR1 ≠ mR2) (fwdR2 : I₀₁ → I₁₁)
      (hspecR1 : ∀ s : I₀₀, s ≠ c_in → fwdR1 s ≠ mR1 ∧ fwdR1 s ≠ mR2)
      (hspecR2 : ∀ s : I₀₀, s ≠ c_in → fwdR2 (fwdR1 s) = fwdSpec s) :
      PlanarFace2DWitness (.split fwdL1 c_in mL1 mL2) (.merge fwdL2 mL1 mL2 c_out)
        (.split fwdR1 c_in mR1 mR2) (.merge fwdR2 mR1 mR2 c_out)
  | parallel2to1to2
      (c₁ c₂ : I₀₀) (d₁ d₂ : I₁₁) (fwdSpec : I₀₀ → I₁₁)
      (fwdL1 : I₀₀ → I₁₀) (mL : I₁₀) (fwdL2 : I₁₀ → I₁₁)
      (hspecL1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL1 s ≠ mL)
      (hspecL2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdL2 (fwdL1 s) = fwdSpec s)
      (fwdR1 : I₀₀ → I₀₁) (mR : I₀₁) (fwdR2 : I₀₁ → I₁₁)
      (hspecR1 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR1 s ≠ mR)
      (hspecR2 : ∀ s : I₀₀, s ≠ c₁ → s ≠ c₂ → fwdR2 (fwdR1 s) = fwdSpec s) :
      PlanarFace2DWitness (.merge fwdL1 c₁ c₂ mL) (.split fwdL2 mL d₁ d₂)
        (.merge fwdR1 c₁ c₂ mR) (.split fwdR2 mR d₁ d₂)

/-- Every `PlanarFace2DWitness` evaluates to an **exact commuting 2D square** of deformed `(h, t)`
Frobenius `R`-linear operators over *every* commutative ring `R`. -/
theorem PlanarFace2DWitness.commutes {R : Type*} [CommRing R] (h t : R)
    {I₀₀ I₁₀ I₀₁ I₁₁ : Type*}
    [DecidableEq I₀₀] [DecidableEq I₁₀] [DecidableEq I₀₁]
    {eL1 : PlanarSaddleEdge I₀₀ I₁₀} {eL2 : PlanarSaddleEdge I₁₀ I₁₁}
    {eR1 : PlanarSaddleEdge I₀₀ I₀₁} {eR2 : PlanarSaddleEdge I₀₁ I₁₁}
    (W : PlanarFace2DWitness eL1 eL2 eR1 eR2) :
    (eL2.eval h t).comp (eL1.eval h t) = (eR2.eval h t).comp (eR1.eval h t) := by
  cases W with
  | disjointMergeMerge c₁ c₂ c₃ c₄ h12 h13 h14 h23 h24 h34 o₁ o₂ fwdSpec
      fwdL1 mL c₃' c₄' fwdL2 hc3L hc4L hmL3 hmL4 h34L ho1L hspecL1 hspecL2
      fwdR1 c₁' c₂' mR fwdR2 hc1R hc2R hmR1 hmR2 h12R ho2R hspecR1 hspecR2 =>
      exact multiCircle_disjoint_merge_merge h t c₁ c₂ c₃ c₄ h12 h13 h14 h23 h24 h34
        o₁ o₂ fwdSpec fwdL1 mL c₃' c₄' fwdL2 hc3L hc4L hmL3 hmL4 h34L ho1L hspecL1 hspecL2
        fwdR1 c₁' c₂' mR fwdR2 hc1R hc2R hmR1 hmR2 h12R ho2R hspecR1 hspecR2
  | disjointMergeSplit c₁ c₂ c₃ h12 h13 h23 o₁ d₁ d₂ fwdSpec
      fwdL1 mL c₃' fwdL2 hc3L hmL3 ho1L hspecL1 hspecL2
      fwdR1 c₁' c₂' d₁' d₂' fwdR2 hc1R hc2R h12R hd1R1 hd1R2 hd2R1 hd2R2
      hd1_out hd2_out hspecR1 hspecR2 =>
      exact multiCircle_disjoint_merge_split h t c₁ c₂ c₃ h12 h13 h23 o₁ d₁ d₂ fwdSpec
        fwdL1 mL c₃' fwdL2 hc3L hmL3 ho1L hspecL1 hspecL2
        fwdR1 c₁' c₂' d₁' d₂' fwdR2 hc1R hc2R h12R hd1R1 hd1R2 hd2R1 hd2R2
        hd1_out hd2_out hspecR1 hspecR2
  | disjointSplitMerge c₁ c₂ c₃ h12 h13 h23 o₁ d₁ d₂ fwdSpec
      fwdR1 mR c₃' fwdR2 hc3R hmR3 ho1R hspecR1 hspecR2
      fwdL1 c₁' c₂' d₁' d₂' fwdL2 hc1L hc2L h12L hd1L1 hd1L2 hd2L1 hd2L2
      hd1_out hd2_out hspecL1 hspecL2 =>
      exact (multiCircle_disjoint_merge_split h t c₁ c₂ c₃ h12 h13 h23 o₁ d₁ d₂ fwdSpec
        fwdR1 mR c₃' fwdR2 hc3R hmR3 ho1R hspecR1 hspecR2
        fwdL1 c₁' c₂' d₁' d₂' fwdL2 hc1L hc2L h12L hd1L1 hd1L2 hd2L1 hd2L2
        hd1_out hd2_out hspecL1 hspecL2).symm
  | disjointSplitSplit c₁ c₂ h12 d₁ d₂ e₁ e₂ fwdSpec
      fwdL1 d₁' d₂' c₂' fwdL2 hc2L hd1c2 hd2c2 hd1L hd2L hspecL1 hspecL2
      fwdR1 c₁' e₁' e₂' fwdR2 hc1R he1c1 he2c1 he1R he2R hspecR1 hspecR2 =>
      exact multiCircle_disjoint_split_split h t c₁ c₂ h12 d₁ d₂ e₁ e₂ fwdSpec
        fwdL1 d₁' d₂' c₂' fwdL2 hc2L hd1c2 hd2c2 hd1L hd2L hspecL1 hspecL2
        fwdR1 c₁' e₁' e₂' fwdR2 hc1R he1c1 he2c1 he1R he2R hspecR1 hspecR2
  | assocMerge3to1 c₁ c₂ c₃ h12 h13 h23 c_out fwdSpec
      fwdL1 mL c₃' fwdL2 hc3L hmL3 hspecL1 hspecL2
      fwdR1 c₁' mR fwdR2 hc1R hc1mR hspecR1 hspecR2 =>
      exact multiCircle_assoc_double_merge h t c₁ c₂ c₃ h12 h13 h23 c_out fwdSpec
        fwdL1 mL c₃' fwdL2 hc3L hmL3 hspecL1 hspecL2
        fwdR1 c₁' mR fwdR2 hc1R hc1mR hspecR1 hspecR2
  | coassocSplit1to3 c_in d₁ d₂ d₃ fwdSpec
      fwdL1 mL d₃' fwdL2 hmLd3 hd3L hspecL1 hspecL2
      fwdR1 d₁' mR fwdR2 hd1mR hd1R hspecR1 hspecR2 =>
      exact multiCircle_coassoc_double_split h t c_in d₁ d₂ d₃ fwdSpec
        fwdL1 mL d₃' fwdL2 hmLd3 hd3L hspecL1 hspecL2
        fwdR1 d₁' mR fwdR2 hd1mR hd1R hspecR1 hspecR2
  | frobeniusMergeSplit c₁ c₂ h12 d₁ d₂ fwdSpec
      fwdL1 mL fwdL2 hspecL1 hspecL2
      fwdR1 d₁' mR c₂' fwdR2 hc2R hd1mR hd1c2 hmRc2 hd1R hspecR1 hspecR2 =>
      exact multiCircle_frobenius_merge_split h t c₁ c₂ h12 d₁ d₂ fwdSpec
        fwdL1 mL fwdL2 hspecL1 hspecL2
        fwdR1 d₁' mR c₂' fwdR2 hc2R hd1mR hd1c2 hmRc2 hd1R hspecR1 hspecR2
  | frobeniusSplitMerge c₁ c₂ h12 d₁ d₂ fwdSpec
      fwdR1 mR fwdR2 hspecR1 hspecR2
      fwdL1 d₁' mL c₂' fwdL2 hc2L hd1mL hd1c2 hmLc2 hd1L hspecL1 hspecL2 =>
      exact (multiCircle_frobenius_merge_split h t c₁ c₂ h12 d₁ d₂ fwdSpec
        fwdR1 mR fwdR2 hspecR1 hspecR2
        fwdL1 d₁' mL c₂' fwdL2 hc2L hd1mL hd1c2 hmLc2 hd1L hspecL1 hspecL2).symm
  | interlaced1to2to1 c_in c_out fwdSpec
      fwdL1 mL1 mL2 hmL fwdL2 hspecL1 hspecL2
      fwdR1 mR1 mR2 hmR fwdR2 hspecR1 hspecR2 =>
      exact multiCircle_interlaced_split_merge h t c_in c_out fwdSpec
        fwdL1 mL1 mL2 hmL fwdL2 hspecL1 hspecL2
        fwdR1 mR1 mR2 hmR fwdR2 hspecR1 hspecR2
  | parallel2to1to2 c₁ c₂ d₁ d₂ fwdSpec
      fwdL1 mL fwdL2 hspecL1 hspecL2
      fwdR1 mR fwdR2 hspecR1 hspecR2 =>
      exact multiCircle_parallel_merge_split h t c₁ c₂ d₁ d₂ fwdSpec
        fwdL1 mL fwdL2 hspecL1 hspecL2
        fwdR1 mR fwdR2 hspecR1 hspecR2

/-- General `n`-crossing multi-circle planar smoothing hypercube specification. -/
structure PlanarSmoothingCube (n : ℕ) where
  Circles : CubeVertex n → Type*
  [decCircles : ∀ v, DecidableEq (Circles v)]
  edge : ∀ (w : CubeVertex n) (i : Fin n), w i = true →
    PlanarSaddleEdge (Circles (Function.update w i false)) (Circles w)
  altFirstEdge : ∀ (w : CubeVertex n) (i j : Fin n),
    i < j → w i = true → w j = true →
    PlanarSaddleEdge
      (Circles (Function.update (Function.update w i false) j false))
      (Circles (Function.update w j false))
  altFirstEdge_heq : ∀ (w : CubeVertex n) (i j : Fin n) (hij : i < j)
    (hwi : w i = true) (hwj : w j = true),
      HEq (altFirstEdge w i j hij hwi hwj)
        (edge (Function.update w j false) i
          (by rw [Function.update_of_ne (ne_of_lt hij)]; exact hwi))
  face : ∀ (w : CubeVertex n) (i j : Fin n) (hij : i < j)
    (hwi : w i = true) (hwj : w j = true),
      PlanarFace2DWitness
        (edge (Function.update w i false) j
          (by rw [Function.update_of_ne (ne_of_lt hij).symm]; exact hwj))
        (edge w i hwi)
        (altFirstEdge w i j hij hwi hwj)
        (edge w j hwj)

attribute [instance] PlanarSmoothingCube.decCircles

/-- Incoming `R`-linear saddle edge family of a `PlanarSmoothingCube n`. -/
def PlanarSmoothingCube.inEdge {R : Type*} [CommRing R] (h t : R) {n : ℕ}
    (C : PlanarSmoothingCube n) (w : CubeVertex n) (i : Fin n) :
    MultiCircleState R (C.Circles (Function.update w i false)) →ₗ[R]
      MultiCircleState R (C.Circles w) :=
  if hwi : w i = true then (C.edge w i hwi).eval h t else 0

/-- Koszul-signed total `n`-crossing hypercube differential associated to a `PlanarSmoothingCube n`. -/
def PlanarSmoothingCube.differential {R : Type*} [CommRing R] (h t : R) {n : ℕ}
    (C : PlanarSmoothingCube n) :
    (∀ v : CubeVertex n, MultiCircleState R (C.Circles v)) →ₗ[R]
      (∀ v : CubeVertex n, MultiCircleState R (C.Circles v)) :=
  cubeDifferential (V := fun v => MultiCircleState R (C.Circles v)) (C.inEdge h t)

/-- **Unconditional `d² = 0` for Every `n`-Crossing Multi-Circle Planar Smoothing Hypercube**:
discharges the 2D face-commutativity hypothesis `hcomm` of `cubeDifferential_sq_zero` automatically
for *any* `PlanarSmoothingCube n` over *every* commutative ring `R` and parameters `h, t : R`. -/
theorem planarSmoothingCube_differential_sq_zero {R : Type*} [CommRing R] (h t : R)
    {n : ℕ} (C : PlanarSmoothingCube n) :
    (C.differential (R := R) h t).comp (C.differential (R := R) h t) = 0 := by
  apply cubeDifferential_sq_zero (V := fun v => MultiCircleState R (C.Circles v))
  intro w i j hij hwi hwj x
  have hne : i ≠ j := ne_of_lt hij
  have hw_ij : (Function.update w i false) j = true := by
    rw [Function.update_of_ne hne.symm]; exact hwj
  have hw_ji : (Function.update w j false) i = true := by
    rw [Function.update_of_ne hne]; exact hwi
  let vL := Function.update (Function.update w i false) j false
  let vR := Function.update (Function.update w j false) i false
  have hv : vL = vR := Function.update_comm hne false false w
  have h_heq_eval :
      ∀ (vR' : CubeVertex n) (hv' : vL = vR')
        (e₂ : PlanarSaddleEdge (C.Circles vR') (C.Circles (Function.update w j false))),
        HEq (C.altFirstEdge w i j hij hwi hwj) e₂ →
        (C.altFirstEdge w i j hij hwi hwj).eval h t (x vL) = e₂.eval h t (x vR') := by
    intro vR' hv' e₂ heq
    subst hv'
    cases heq
    rfl
  have hstep :
      (C.edge (Function.update w j false) i hw_ji).eval h t (x vR) =
        (C.altFirstEdge w i j hij hwi hwj).eval h t (x vL) :=
    (h_heq_eval vR hv (C.edge (Function.update w j false) i hw_ji)
      (C.altFirstEdge_heq w i j hij hwi hwj)).symm
  dsimp only [PlanarSmoothingCube.inEdge]
  simp only [hwi, hw_ij, hwj, hw_ji, ↓reduceDIte]
  rw [hstep]
  have hface := (C.face w i j hij hwi hwj).commutes h t
  exact LinearMap.ext_iff.mp hface (x vL)

/-- Circle set of a single `2`-crossing R2 / Hopf component at smoothing `(b₀, b₁)`:
`2` circles (`Bool`) when `b₀ = b₁` and `1` circle (`Unit`) when `b₀ ≠ b₁`. -/
def hopfPairCircles : Bool → Bool → Type
  | false, false => Bool
  | true,  false => Unit
  | false, true  => Unit
  | true,  true  => Bool

instance hopfPairCirclesDecEq (b₀ b₁ : Bool) : DecidableEq (hopfPairCircles b₀ b₁) := by
  cases b₀ <;> cases b₁ <;> dsimp [hopfPairCircles] <;> infer_instance

/-- Circle set at vertex `v : CubeVertex 4` of a two-component `4`-crossing link (`16` vertices,
with `2`, `3`, or `4` circles per vertex). -/
abbrev fourCrossingCircles (v : CubeVertex 4) : Type :=
  hopfPairCircles (v 0) (v 1) ⊕ hopfPairCircles (v 2) (v 3)

/-- Left-component `2 → 1` spectator transport `(Bool ⊕ R) → (Unit ⊕ R)`. -/
def fwdLeftMerge (R_spec : Type) : Bool ⊕ R_spec → Unit ⊕ R_spec
  | Sum.inl _ => Sum.inl ()
  | Sum.inr r => Sum.inr r

/-- Left-component `1 → 2` spectator transport `(Unit ⊕ R) → (Bool ⊕ R)`. -/
def fwdLeftSplit (R_spec : Type) : Unit ⊕ R_spec → Bool ⊕ R_spec
  | Sum.inl () => Sum.inl false
  | Sum.inr r => Sum.inr r

/-- Right-component `2 → 1` spectator transport `(L ⊕ Bool) → (L ⊕ Unit)`. -/
def fwdRightMerge (L_spec : Type) : L_spec ⊕ Bool → L_spec ⊕ Unit
  | Sum.inl l => Sum.inl l
  | Sum.inr _ => Sum.inr ()

/-- Right-component `1 → 2` spectator transport `(L ⊕ Unit) → (L ⊕ Bool)`. -/
def fwdRightSplit (L_spec : Type) : L_spec ⊕ Unit → L_spec ⊕ Bool
  | Sum.inl l => Sum.inl l
  | Sum.inr () => Sum.inr false

/-- Left-component saddle edge (`false → true` with partner `b`). -/
def hopfLeftEdge : (b : Bool) → (R_spec : Type) →
    PlanarSaddleEdge (hopfPairCircles false b ⊕ R_spec) (hopfPairCircles true b ⊕ R_spec)
  | false, R_spec =>
      PlanarSaddleEdge.merge (fwdLeftMerge R_spec) (Sum.inl false) (Sum.inl true) (Sum.inl ())
  | true, R_spec =>
      PlanarSaddleEdge.split (fwdLeftSplit R_spec) (Sum.inl ()) (Sum.inl false) (Sum.inl true)

/-- Left-component second-crossing saddle edge (`false → true` with partner `b`). -/
def hopfLeftEdge1 : (b : Bool) → (R_spec : Type) →
    PlanarSaddleEdge (hopfPairCircles b false ⊕ R_spec) (hopfPairCircles b true ⊕ R_spec)
  | false, R_spec =>
      PlanarSaddleEdge.merge (fwdLeftMerge R_spec) (Sum.inl false) (Sum.inl true) (Sum.inl ())
  | true, R_spec =>
      PlanarSaddleEdge.split (fwdLeftSplit R_spec) (Sum.inl ()) (Sum.inl false) (Sum.inl true)

/-- Right-component saddle edge (`false → true` with partner `b`). -/
def hopfRightEdge : (L_spec : Type) → (b : Bool) →
    PlanarSaddleEdge (L_spec ⊕ hopfPairCircles false b) (L_spec ⊕ hopfPairCircles true b)
  | L_spec, false =>
      PlanarSaddleEdge.merge (fwdRightMerge L_spec) (Sum.inr false) (Sum.inr true) (Sum.inr ())
  | L_spec, true =>
      PlanarSaddleEdge.split (fwdRightSplit L_spec) (Sum.inr ()) (Sum.inr false) (Sum.inr true)

/-- Right-component second-crossing saddle edge (`false → true` with partner `b`). -/
def hopfRightEdge3 : (L_spec : Type) → (b : Bool) →
    PlanarSaddleEdge (L_spec ⊕ hopfPairCircles b false) (L_spec ⊕ hopfPairCircles b true)
  | L_spec, false =>
      PlanarSaddleEdge.merge (fwdRightMerge L_spec) (Sum.inr false) (Sum.inr true) (Sum.inr ())
  | L_spec, true =>
      PlanarSaddleEdge.split (fwdRightSplit L_spec) (Sum.inr ()) (Sum.inr false) (Sum.inr true)

/-- Tuple-factored incoming saddle edge for the `4`-crossing two-Hopf link cube (zero casts). -/
def fourCrossingTupleEdge :
    (b₀ b₁ b₂ b₃ : Bool) → (i : Fin 4) →
    (match i with | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃) = true →
    PlanarSaddleEdge
      (match i with
        | 0 => hopfPairCircles false b₁ ⊕ hopfPairCircles b₂ b₃
        | 1 => hopfPairCircles b₀ false ⊕ hopfPairCircles b₂ b₃
        | 2 => hopfPairCircles b₀ b₁ ⊕ hopfPairCircles false b₃
        | 3 => hopfPairCircles b₀ b₁ ⊕ hopfPairCircles b₂ false)
      (hopfPairCircles b₀ b₁ ⊕ hopfPairCircles b₂ b₃)
  | true,  b₁, b₂, b₃, 0, _ => hopfLeftEdge b₁ (hopfPairCircles b₂ b₃)
  | false, _,  _,  _,  0, h => Bool.noConfusion h
  | b₀, true,  b₂, b₃, 1, _ => hopfLeftEdge1 b₀ (hopfPairCircles b₂ b₃)
  | _,  false, _,  _,  1, h => Bool.noConfusion h
  | b₀, b₁, true,  b₃, 2, _ => hopfRightEdge (hopfPairCircles b₀ b₁) b₃
  | _,  _,  false, _,  2, h => Bool.noConfusion h
  | b₀, b₁, b₂, true,  3, _ => hopfRightEdge3 (hopfPairCircles b₀ b₁) b₂
  | _,  _,  _,  false, 3, h => Bool.noConfusion h

/-- Cross-component disjoint 2D saddle witness between `hopfLeftEdge` and `hopfRightEdge` across
all four `(Bool × Bool)` partner states (`4 → 3 → 2`, `3 → 2 → 3`, `3 → 4 → 3`, and `2 → 3 → 4`). -/
def crossHopfDisjointFace : (bL bR : Bool) →
    PlanarFace2DWitness
      (hopfRightEdge (hopfPairCircles false bL) bR)
      (hopfLeftEdge bL (hopfPairCircles true bR))
      (hopfLeftEdge bL (hopfPairCircles false bR))
      (hopfRightEdge (hopfPairCircles true bL) bR)
  | false, false =>
      PlanarFace2DWitness.disjointMergeMerge
        (Sum.inr false) (Sum.inr true) (Sum.inl false) (Sum.inl true)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Sum.inr ()) (Sum.inl ()) (fun _ => Sum.inl ())
        (fwdRightMerge Bool) (Sum.inr ()) (Sum.inl false) (Sum.inl true) (fwdLeftMerge Unit)
        rfl rfl (by decide) (by decide) (by decide) rfl
        (fun s h1 h2 h3 h4 => by
          cases s with
          | inl a => cases a; exact False.elim (h3 rfl); exact False.elim (h4 rfl)
          | inr a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl))
        (fun s h1 h2 h3 h4 => by
          cases s with
          | inl a => cases a; exact False.elim (h3 rfl); exact False.elim (h4 rfl)
          | inr a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl))
        (fwdLeftMerge Bool) (Sum.inr false) (Sum.inr true) (Sum.inl ()) (fwdRightMerge Unit)
        rfl rfl (by decide) (by decide) (by decide) rfl
        (fun s h1 h2 h3 h4 => by
          cases s with
          | inl a => cases a; exact False.elim (h3 rfl); exact False.elim (h4 rfl)
          | inr a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl))
        (fun s h1 h2 h3 h4 => by
          cases s with
          | inl a => cases a; exact False.elim (h3 rfl); exact False.elim (h4 rfl)
          | inr a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl))
  | true, false =>
      PlanarFace2DWitness.disjointMergeSplit
        (Sum.inr false) (Sum.inr true) (Sum.inl ())
        (by decide) (by decide) (by decide)
        (Sum.inr ()) (Sum.inl false) (Sum.inl true) (fun _ => Sum.inr ())
        (fwdRightMerge Unit) (Sum.inr ()) (Sum.inl ()) (fwdLeftSplit Unit)
        rfl (by decide) rfl
        (fun s h1 h2 h3 => by
          cases s with
          | inl a => cases a; exact False.elim (h3 rfl)
          | inr a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl))
        (fun s h1 h2 h3 => by
          cases s with
          | inl a => cases a; exact False.elim (h3 rfl)
          | inr a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl))
        (fwdLeftSplit Bool) (Sum.inr false) (Sum.inr true) (Sum.inl false) (Sum.inl true)
        (fwdRightMerge Bool) rfl rfl (by decide)
        (by decide) (by decide) (by decide) (by decide) rfl rfl
        (fun s h1 h2 h3 => by
          cases s with
          | inl a => cases a; exact False.elim (h3 rfl)
          | inr a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl))
        (fun s h1 h2 h3 => by
          cases s with
          | inl a => cases a; exact False.elim (h3 rfl)
          | inr a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl))
  | false, true =>
      PlanarFace2DWitness.disjointSplitMerge
        (Sum.inl false) (Sum.inl true) (Sum.inr ())
        (by decide) (by decide) (by decide)
        (Sum.inl ()) (Sum.inr false) (Sum.inr true) (fun _ => Sum.inl ())
        (fwdLeftMerge Unit) (Sum.inl ()) (Sum.inr ()) (fwdRightSplit Unit)
        rfl (by decide) rfl
        (fun s h1 h2 h3 => by
          cases s with
          | inl a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl)
          | inr a => cases a; exact False.elim (h3 rfl))
        (fun s h1 h2 h3 => by
          cases s with
          | inl a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl)
          | inr a => cases a; exact False.elim (h3 rfl))
        (fwdRightSplit Bool) (Sum.inl false) (Sum.inl true) (Sum.inr false) (Sum.inr true)
        (fwdLeftMerge Bool) rfl rfl (by decide)
        (by decide) (by decide) (by decide) (by decide) rfl rfl
        (fun s h1 h2 h3 => by
          cases s with
          | inl a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl)
          | inr a => cases a; exact False.elim (h3 rfl))
        (fun s h1 h2 h3 => by
          cases s with
          | inl a => cases a; exact False.elim (h1 rfl); exact False.elim (h2 rfl)
          | inr a => cases a; exact False.elim (h3 rfl))
  | true, true =>
      PlanarFace2DWitness.disjointSplitSplit
        (Sum.inr ()) (Sum.inl ()) (by decide)
        (Sum.inr false) (Sum.inr true) (Sum.inl false) (Sum.inl true) (fun _ => Sum.inl false)
        (fwdRightSplit Unit) (Sum.inr false) (Sum.inr true) (Sum.inl ()) (fwdLeftSplit Bool)
        rfl (by decide) (by decide) rfl rfl
        (fun s h1 h2 => by
          cases s with
          | inl a => cases a; exact False.elim (h2 rfl)
          | inr a => cases a; exact False.elim (h1 rfl))
        (fun s h1 h2 => by
          cases s with
          | inl a => cases a; exact False.elim (h2 rfl)
          | inr a => cases a; exact False.elim (h1 rfl))
        (fwdLeftSplit Unit) (Sum.inr ()) (Sum.inl false) (Sum.inl true) (fwdRightSplit Bool)
        rfl (by decide) (by decide) rfl rfl
        (fun s h1 h2 => by
          cases s with
          | inl a => cases a; exact False.elim (h2 rfl)
          | inr a => cases a; exact False.elim (h1 rfl))
        (fun s h1 h2 => by
          cases s with
          | inl a => cases a; exact False.elim (h2 rfl)
          | inr a => cases a; exact False.elim (h1 rfl))

/-- Concrete `4`-crossing (`16`-vertex, up to `4`-circle) `PlanarSmoothingCube 4` exercising both
parallel `2 → 1 → 2` intra-component faces and disjoint `4`-circle / `3`-circle / `2`-circle
cross-component `Merge`/`Split` faces. -/
private def face01Witness (b₀ b₁ b₂ b₃ : Bool) (h0 : b₀ = true) (h1 : b₁ = true) :
    PlanarFace2DWitness
      (fourCrossingTupleEdge false b₁ b₂ b₃ 1 h1)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 0 h0)
      (fourCrossingTupleEdge b₀ false b₂ b₃ 0 h0)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 1 h1) := by
  subst h0; subst h1
  exact PlanarFace2DWitness.parallel2to1to2
    (Sum.inl false) (Sum.inl true) (Sum.inl false) (Sum.inl true) id
    (fwdLeftMerge (hopfPairCircles b₂ b₃)) (Sum.inl ())
    (fwdLeftSplit (hopfPairCircles b₂ b₃))
    (fun s h1 h2 => by
      cases s with
      | inl b => cases b; exact False.elim (h1 rfl); exact False.elim (h2 rfl)
      | inr _ => intro h; cases h)
    (fun s h1 h2 => by
      cases s with
      | inl b => cases b; exact False.elim (h1 rfl); exact False.elim (h2 rfl)
      | inr _ => rfl)
    (fwdLeftMerge (hopfPairCircles b₂ b₃)) (Sum.inl ())
    (fwdLeftSplit (hopfPairCircles b₂ b₃))
    (fun s h1 h2 => by
      cases s with
      | inl b => cases b; exact False.elim (h1 rfl); exact False.elim (h2 rfl)
      | inr _ => intro h; cases h)
    (fun s h1 h2 => by
      cases s with
      | inl b => cases b; exact False.elim (h1 rfl); exact False.elim (h2 rfl)
      | inr _ => rfl)

private def face02Witness (b₀ b₁ b₂ b₃ : Bool) (h0 : b₀ = true) (h2 : b₂ = true) :
    PlanarFace2DWitness
      (fourCrossingTupleEdge false b₁ b₂ b₃ 2 h2)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 0 h0)
      (fourCrossingTupleEdge b₀ b₁ false b₃ 0 h0)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 2 h2) := by
  subst h0; subst h2
  exact crossHopfDisjointFace b₁ b₃

private def face03Witness (b₀ b₁ b₂ b₃ : Bool) (h0 : b₀ = true) (h3 : b₃ = true) :
    PlanarFace2DWitness
      (fourCrossingTupleEdge false b₁ b₂ b₃ 3 h3)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 0 h0)
      (fourCrossingTupleEdge b₀ b₁ b₂ false 0 h0)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 3 h3) := by
  subst h0; subst h3
  cases b₂
  · exact crossHopfDisjointFace b₁ false
  · exact crossHopfDisjointFace b₁ true

private def face12Witness (b₀ b₁ b₂ b₃ : Bool) (h1 : b₁ = true) (h2 : b₂ = true) :
    PlanarFace2DWitness
      (fourCrossingTupleEdge b₀ false b₂ b₃ 2 h2)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 1 h1)
      (fourCrossingTupleEdge b₀ b₁ false b₃ 1 h1)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 2 h2) := by
  subst h1; subst h2
  cases b₀
  · exact crossHopfDisjointFace false b₃
  · exact crossHopfDisjointFace true b₃

private def face13Witness (b₀ b₁ b₂ b₃ : Bool) (h1 : b₁ = true) (h3 : b₃ = true) :
    PlanarFace2DWitness
      (fourCrossingTupleEdge b₀ false b₂ b₃ 3 h3)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 1 h1)
      (fourCrossingTupleEdge b₀ b₁ b₂ false 1 h1)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 3 h3) := by
  subst h1; subst h3
  cases b₀ <;> cases b₂
  · exact crossHopfDisjointFace false false
  · exact crossHopfDisjointFace false true
  · exact crossHopfDisjointFace true false
  · exact crossHopfDisjointFace true true

private def face23Witness (b₀ b₁ b₂ b₃ : Bool) (h2 : b₂ = true) (h3 : b₃ = true) :
    PlanarFace2DWitness
      (fourCrossingTupleEdge b₀ b₁ false b₃ 3 h3)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 2 h2)
      (fourCrossingTupleEdge b₀ b₁ b₂ false 2 h2)
      (fourCrossingTupleEdge b₀ b₁ b₂ b₃ 3 h3) := by
  subst h2; subst h3
  cases b₀ <;> cases b₁ <;>
  exact PlanarFace2DWitness.parallel2to1to2
    (Sum.inr false) (Sum.inr true) (Sum.inr false) (Sum.inr true) id
    (fwdRightMerge _) (Sum.inr ())
    (fwdRightSplit _)
    (fun s h1 h2 => by
      cases s with
      | inl _ => intro h; cases h
      | inr b => cases b; exact False.elim (h1 rfl); exact False.elim (h2 rfl))
    (fun s h1 h2 => by
      cases s with
      | inl _ => rfl
      | inr b => cases b; exact False.elim (h1 rfl); exact False.elim (h2 rfl))
    (fwdRightMerge _) (Sum.inr ())
    (fwdRightSplit _)
    (fun s h1 h2 => by
      cases s with
      | inl _ => intro h; cases h
      | inr b => cases b; exact False.elim (h1 rfl); exact False.elim (h2 rfl))
    (fun s h1 h2 => by
      cases s with
      | inl _ => rfl
      | inr b => cases b; exact False.elim (h1 rfl); exact False.elim (h2 rfl))

def concreteFourCrossingPlanarCube : PlanarSmoothingCube 4 where
  Circles := fourCrossingCircles
  decCircles _ := inferInstance
  edge w i hwi :=
    match i, hwi with
    | ⟨0, _⟩, h0 => fourCrossingTupleEdge (w 0) (w 1) (w 2) (w 3) 0 h0
    | ⟨1, _⟩, h1 => fourCrossingTupleEdge (w 0) (w 1) (w 2) (w 3) 1 h1
    | ⟨2, _⟩, h2 => fourCrossingTupleEdge (w 0) (w 1) (w 2) (w 3) 2 h2
    | ⟨3, _⟩, h3 => fourCrossingTupleEdge (w 0) (w 1) (w 2) (w 3) 3 h3
    | ⟨_ + 4, hi⟩, _ => absurd hi (by omega)
  altFirstEdge w i j hij hwi _ :=
    match i, j, hij, hwi with
    | ⟨0, _⟩, ⟨1, _⟩, _, h0 => fourCrossingTupleEdge (w 0) false (w 2) (w 3) 0 h0
    | ⟨0, _⟩, ⟨2, _⟩, _, h0 => fourCrossingTupleEdge (w 0) (w 1) false (w 3) 0 h0
    | ⟨0, _⟩, ⟨3, _⟩, _, h0 => fourCrossingTupleEdge (w 0) (w 1) (w 2) false 0 h0
    | ⟨1, _⟩, ⟨2, _⟩, _, h1 => fourCrossingTupleEdge (w 0) (w 1) false (w 3) 1 h1
    | ⟨1, _⟩, ⟨3, _⟩, _, h1 => fourCrossingTupleEdge (w 0) (w 1) (w 2) false 1 h1
    | ⟨2, _⟩, ⟨3, _⟩, _, h2 => fourCrossingTupleEdge (w 0) (w 1) (w 2) false 2 h2
    | ⟨0, _⟩, ⟨0, _⟩, hij, _ => absurd (show (0 : ℕ) < 0 from hij) (by omega)
    | ⟨1, _⟩, ⟨0, _⟩, hij, _ => absurd (show (1 : ℕ) < 0 from hij) (by omega)
    | ⟨1, _⟩, ⟨1, _⟩, hij, _ => absurd (show (1 : ℕ) < 1 from hij) (by omega)
    | ⟨2, _⟩, ⟨0, _⟩, hij, _ => absurd (show (2 : ℕ) < 0 from hij) (by omega)
    | ⟨2, _⟩, ⟨1, _⟩, hij, _ => absurd (show (2 : ℕ) < 1 from hij) (by omega)
    | ⟨2, _⟩, ⟨2, _⟩, hij, _ => absurd (show (2 : ℕ) < 2 from hij) (by omega)
    | ⟨3, _⟩, ⟨0, _⟩, hij, _ => absurd (show (3 : ℕ) < 0 from hij) (by omega)
    | ⟨3, _⟩, ⟨1, _⟩, hij, _ => absurd (show (3 : ℕ) < 1 from hij) (by omega)
    | ⟨3, _⟩, ⟨2, _⟩, hij, _ => absurd (show (3 : ℕ) < 2 from hij) (by omega)
    | ⟨3, _⟩, ⟨3, _⟩, hij, _ => absurd (show (3 : ℕ) < 3 from hij) (by omega)
    | ⟨_ + 4, hi⟩, _, _, _ => absurd hi (by omega)
    | _, ⟨_ + 4, hj⟩, _, _ => absurd hj (by omega)
  altFirstEdge_heq w i j hij hwi hwj :=
    match i, j, hij, hwi, hwj with
    | ⟨0, _⟩, ⟨1, _⟩, _, _, _ => HEq.rfl
    | ⟨0, _⟩, ⟨2, _⟩, _, _, _ => HEq.rfl
    | ⟨0, _⟩, ⟨3, _⟩, _, _, _ => HEq.rfl
    | ⟨1, _⟩, ⟨2, _⟩, _, _, _ => HEq.rfl
    | ⟨1, _⟩, ⟨3, _⟩, _, _, _ => HEq.rfl
    | ⟨2, _⟩, ⟨3, _⟩, _, _, _ => HEq.rfl
    | ⟨0, _⟩, ⟨0, _⟩, hij, _, _ => absurd (show (0 : ℕ) < 0 from hij) (by omega)
    | ⟨1, _⟩, ⟨0, _⟩, hij, _, _ => absurd (show (1 : ℕ) < 0 from hij) (by omega)
    | ⟨1, _⟩, ⟨1, _⟩, hij, _, _ => absurd (show (1 : ℕ) < 1 from hij) (by omega)
    | ⟨2, _⟩, ⟨0, _⟩, hij, _, _ => absurd (show (2 : ℕ) < 0 from hij) (by omega)
    | ⟨2, _⟩, ⟨1, _⟩, hij, _, _ => absurd (show (2 : ℕ) < 1 from hij) (by omega)
    | ⟨2, _⟩, ⟨2, _⟩, hij, _, _ => absurd (show (2 : ℕ) < 2 from hij) (by omega)
    | ⟨3, _⟩, ⟨0, _⟩, hij, _, _ => absurd (show (3 : ℕ) < 0 from hij) (by omega)
    | ⟨3, _⟩, ⟨1, _⟩, hij, _, _ => absurd (show (3 : ℕ) < 1 from hij) (by omega)
    | ⟨3, _⟩, ⟨2, _⟩, hij, _, _ => absurd (show (3 : ℕ) < 2 from hij) (by omega)
    | ⟨3, _⟩, ⟨3, _⟩, hij, _, _ => absurd (show (3 : ℕ) < 3 from hij) (by omega)
    | ⟨_ + 4, hi⟩, _, _, _, _ => absurd hi (by omega)
    | _, ⟨_ + 4, hj⟩, _, _, _ => absurd hj (by omega)
  face w i j hij hwi hwj :=
    match i, j, hij, hwi, hwj with
    | ⟨0, _⟩, ⟨1, _⟩, _, h0, h1 => face01Witness (w 0) (w 1) (w 2) (w 3) h0 h1
    | ⟨0, _⟩, ⟨2, _⟩, _, h0, h2 => face02Witness (w 0) (w 1) (w 2) (w 3) h0 h2
    | ⟨0, _⟩, ⟨3, _⟩, _, h0, h3 => face03Witness (w 0) (w 1) (w 2) (w 3) h0 h3
    | ⟨1, _⟩, ⟨2, _⟩, _, h1, h2 => face12Witness (w 0) (w 1) (w 2) (w 3) h1 h2
    | ⟨1, _⟩, ⟨3, _⟩, _, h1, h3 => face13Witness (w 0) (w 1) (w 2) (w 3) h1 h3
    | ⟨2, _⟩, ⟨3, _⟩, _, h2, h3 => face23Witness (w 0) (w 1) (w 2) (w 3) h2 h3
    | ⟨0, _⟩, ⟨0, _⟩, hij, _, _ => absurd (show (0 : ℕ) < 0 from hij) (by omega)
    | ⟨1, _⟩, ⟨0, _⟩, hij, _, _ => absurd (show (1 : ℕ) < 0 from hij) (by omega)
    | ⟨1, _⟩, ⟨1, _⟩, hij, _, _ => absurd (show (1 : ℕ) < 1 from hij) (by omega)
    | ⟨2, _⟩, ⟨0, _⟩, hij, _, _ => absurd (show (2 : ℕ) < 0 from hij) (by omega)
    | ⟨2, _⟩, ⟨1, _⟩, hij, _, _ => absurd (show (2 : ℕ) < 1 from hij) (by omega)
    | ⟨2, _⟩, ⟨2, _⟩, hij, _, _ => absurd (show (2 : ℕ) < 2 from hij) (by omega)
    | ⟨3, _⟩, ⟨0, _⟩, hij, _, _ => absurd (show (3 : ℕ) < 0 from hij) (by omega)
    | ⟨3, _⟩, ⟨1, _⟩, hij, _, _ => absurd (show (3 : ℕ) < 1 from hij) (by omega)
    | ⟨3, _⟩, ⟨2, _⟩, hij, _, _ => absurd (show (3 : ℕ) < 2 from hij) (by omega)
    | ⟨3, _⟩, ⟨3, _⟩, hij, _, _ => absurd (show (3 : ℕ) < 3 from hij) (by omega)
    | ⟨_ + 4, hi⟩, _, _, _, _ => absurd hi (by omega)
    | _, ⟨_ + 4, hj⟩, _, _, _ => absurd hj (by omega)

/-- **Concrete `4`-Crossing (`16`-Vertex, Up-to-`4`-Circle) Deformed `(h, t)` Hypercube `d² = 0`**:
instantiates `planarSmoothingCube_differential_sq_zero` on `concreteFourCrossingPlanarCube` over
*every* commutative ring `R` and parameters `h, t : R` with zero unproved face hypotheses. -/
theorem concreteFourCrossingPlanarCube_d_sq_zero {R : Type*} [CommRing R] (h t : R) :
    (concreteFourCrossingPlanarCube.differential (R := R) h t).comp
      (concreteFourCrossingPlanarCube.differential (R := R) h t) = 0 :=
  planarSmoothingCube_differential_sq_zero h t concreteFourCrossingPlanarCube

end MultiCirclePlanarHypercube

/-! ## Section 2: Cochain-Level DVR Mod-`π` Universal-Coefficient & Bockstein Exactness Bridge -/

section DVRUniversalCoefficientsAndBockstein

/-- Principal-multiple `V`-submodule `π • M = range(π • id_M)` of a `V`-module `M`. -/
def piSpanSubmodule (V : Type*) [CommRing V] (π : V)
    (M : Type*) [AddCommGroup M] [Module V M] : Submodule V M :=
  LinearMap.range (π • (LinearMap.id : M →ₗ[V] M))

@[simp]
theorem mem_piSpanSubmodule_iff {V : Type*} [CommRing V] {π : V}
    {M : Type*} [AddCommGroup M] [Module V M] (x : M) :
    x ∈ piSpanSubmodule V π M ↔ ∃ y : M, π • y = x := Iff.rfl

/-- `π`-torsion `V`-submodule `M[π] = ker(π • id_M) = {x ∈ M | π • x = 0}` of a `V`-module `M`. -/
def piTorsionSubmodule (V : Type*) [CommRing V] (π : V)
    (M : Type*) [AddCommGroup M] [Module V M] : Submodule V M :=
  LinearMap.ker (π • (LinearMap.id : M →ₗ[V] M))

@[simp]
theorem mem_piTorsionSubmodule_iff {V : Type*} [CommRing V] {π : V}
    {M : Type*} [AddCommGroup M] [Module V M] (x : M) :
    x ∈ piTorsionSubmodule V π M ↔ π • x = 0 := by
  simp [piTorsionSubmodule]

/-- Cochain-level mod-`π` short-exact reduction data from an integral `V`-cochain complex
`C_V : ChainComplex4 V` to a special-fiber `k`-cochain complex `C_k : ChainComplex4 k` along a
residue homomorphism `resV : V →+* k` (`resV π = 0`), covering both mixed-characteristic DVRs
(`ℤ_{(p)} → 𝔽_p`) and equicharacteristic DVRs (`k[π]_{(π)} → k`). -/
structure DVRModPiCochainReduction
    {V k : Type*} [CommRing V] [CommRing k]
    (resV : V →+* k) (π : V)
    (C_V : ChainComplex4 V) (C_k : ChainComplex4 k) where
  hres_pi : resV π = 0
  r1 : C_V.C1 →ₛₗ[resV] C_k.C1
  r2 : C_V.C2 →ₛₗ[resV] C_k.C2
  r3 : C_V.C3 →ₛₗ[resV] C_k.C3
  comm1 : ∀ u : C_V.C1, C_k.d1 (r1 u) = r2 (C_V.d1 u)
  comm2 : ∀ z : C_V.C2, C_k.d2 (r2 z) = r3 (C_V.d2 z)
  r1_surj : Function.Surjective r1
  r2_surj : Function.Surjective r2
  r2_ker : ∀ z : C_V.C2, r2 z = 0 ↔ ∃ w : C_V.C2, z = π • w
  r3_ker : ∀ y : C_V.C3, r3 y = 0 ↔ ∃ y' : C_V.C3, y = π • y'

/-- Induced `resV`-semilinear cohomology reduction `H²(C_V) →ₛₗ[resV] H²(C_k)` (corresponding to
`H⁰_δ(W_V) → H⁰_δ(W_k)` in the shifted `(-2, -1, 0, +1)` window of `ChainComplex4`). -/
def DVRModPiCochainReduction.h2Map
    {V k : Type*} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V}
    {C_V : ChainComplex4 V} {C_k : ChainComplex4 k}
    (R_red : DVRModPiCochainReduction resV π C_V C_k) :
    C_V.H2 →ₛₗ[resV] C_k.H2 :=
  Submodule.liftQ C_V.B2Submodule
    ({ toFun := fun z =>
        Submodule.Quotient.mk
          ⟨R_red.r2 z.1, by
            change C_k.d2 (R_red.r2 z.1) = 0
            rw [R_red.comm2 z.1, LinearMap.mem_ker.mp z.2, map_zero]⟩
       map_add' := fun z₁ z₂ => by
         rw [← Submodule.Quotient.mk_add]
         congr 1; ext; exact map_add R_red.r2 z₁.1 z₂.1
       map_smul' := fun v z => by
         rw [← Submodule.Quotient.mk_smul]
         congr 1; ext; exact R_red.r2.map_smulₛₗ v z.1 } :
      LinearMap.ker C_V.d2 →ₛₗ[resV] C_k.H2)
    (by
      intro z hz
      simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range] at hz
      obtain ⟨u, hu⟩ := hz
      have hr2_ker : R_red.r2 z.1 ∈ LinearMap.ker C_k.d2 := by
        change C_k.d2 (R_red.r2 z.1) = 0
        rw [R_red.comm2 z.1, LinearMap.mem_ker.mp z.2, map_zero]
      change (Submodule.Quotient.mk (⟨R_red.r2 z.1, hr2_ker⟩ : LinearMap.ker C_k.d2) : C_k.H2) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨R_red.r1 u, ?_⟩
      change C_k.d1 (R_red.r1 u) = R_red.r2 z.1
      rw [R_red.comm1 u]
      exact congrArg R_red.r2 hu)

/-- Mod-`π` quotient cohomology reduction
`dvrModPiH2QuotMap : (H²(C_V) ⧸ π • H²(C_V)) →ₛₗ[resV] H²(C_k)`. -/
def DVRModPiCochainReduction.h2QuotMap
    {V k : Type*} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V}
    {C_V : ChainComplex4 V} {C_k : ChainComplex4 k}
    (R_red : DVRModPiCochainReduction resV π C_V C_k) :
    (C_V.H2 ⧸ piSpanSubmodule V π C_V.H2) →ₛₗ[resV] C_k.H2 :=
  Submodule.liftQ (piSpanSubmodule V π C_V.H2) R_red.h2Map
    (by
      rintro _ ⟨c, rfl⟩
      change R_red.h2Map (π • c) = 0
      rw [R_red.h2Map.map_smulₛₗ, R_red.hres_pi, zero_smul])

@[simp]
theorem DVRModPiCochainReduction.h2QuotMap_mk_mk
    {V k : Type*} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V}
    {C_V : ChainComplex4 V} {C_k : ChainComplex4 k}
    (R_red : DVRModPiCochainReduction resV π C_V C_k)
    (z : LinearMap.ker C_V.d2) :
    R_red.h2QuotMap (Submodule.Quotient.mk (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk ⟨R_red.r2 z.1, by
        change C_k.d2 (R_red.r2 z.1) = 0
        rw [R_red.comm2 z.1, LinearMap.mem_ker.mp z.2, map_zero]⟩ := rfl

/-- **Unconditional DVR Mod-`π` Cohomology Injection (`X-close.tex` §13 `cor:modular-integral`)**:
whenever the degree-`+1` integral cochain module `C_V.C3` is `π`-torsion-free
(`∀ y : C_V.C3, π • y = 0 → y = 0`), the mod-`π` reduction map
`R_red.h2QuotMap : (C_V.H2 ⧸ π • C_V.H2) →ₛₗ[resV] C_k.H2` is **injective**. -/
theorem dvrModPiH2QuotMap_injective
    {V k : Type*} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V}
    {C_V : ChainComplex4 V} {C_k : ChainComplex4 k}
    (R_red : DVRModPiCochainReduction resV π C_V C_k)
    (hTF3 : ∀ y : C_V.C3, π • y = 0 → y = 0) :
    Function.Injective R_red.h2QuotMap := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change R_red.h2QuotMap (Submodule.Quotient.mk (Submodule.Quotient.mk z)) = 0 at hq
  rw [R_red.h2QuotMap_mk_mk, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨u_k, hu_k⟩ := hq
  change C_k.d1 u_k = R_red.r2 z.1 at hu_k
  obtain ⟨u, rfl⟩ := R_red.r1_surj u_k
  have hr2_zero : R_red.r2 (z.1 - C_V.d1 u) = 0 := by
    rw [map_sub, ← R_red.comm1 u, hu_k, sub_self]
  obtain ⟨w, hw⟩ := (R_red.r2_ker (z.1 - C_V.d1 u)).mp hr2_zero
  have hd2_w_pi : π • C_V.d2 w = 0 := by
    rw [← map_smul, ← hw, map_sub, LinearMap.mem_ker.mp z.2]
    have hd2d1 : C_V.d2 (C_V.d1 u) = 0 :=
      LinearMap.ext_iff.mp C_V.d2_comp_d1 u
    rw [hd2d1, sub_zero]
  have hd2_w : C_V.d2 w = 0 := hTF3 (C_V.d2 w) hd2_w_pi
  let w_ker : LinearMap.ker C_V.d2 := ⟨w, hd2_w⟩
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨Submodule.Quotient.mk w_ker, ?_⟩
  change Submodule.Quotient.mk (π • w_ker) = Submodule.Quotient.mk z
  rw [Submodule.Quotient.eq]
  change (π • w_ker - z).1 ∈ LinearMap.range C_V.d1
  refine ⟨-u, ?_⟩
  change C_V.d1 (-u) = π • w - z.1
  rw [map_neg, ← hw]
  abel

/-- Auxiliary lift witness for the Bockstein connecting homomorphism: for any `z_k ∈ ker C_k.d2`,
surjectivity of `r2` and `ker(r3) = π • C_V.C3` produce `z ∈ C_V.C2` and `y ∈ C_V.C3` with
`r2 z = z_k` and `C_V.d2 z = π • y`. -/
private theorem dvr_bockstein_exists_lift
    {V k : Type*} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V}
    {C_V : ChainComplex4 V} {C_k : ChainComplex4 k}
    (R_red : DVRModPiCochainReduction resV π C_V C_k)
    (z_k : LinearMap.ker C_k.d2) :
    ∃ (z : C_V.C2) (y : C_V.C3), R_red.r2 z = z_k.1 ∧ C_V.d2 z = π • y := by
  obtain ⟨z, hz⟩ := R_red.r2_surj z_k.1
  have hr3 : R_red.r3 (C_V.d2 z) = 0 := by
    rw [← R_red.comm2 z, hz, LinearMap.mem_ker.mp z_k.2]
  obtain ⟨y, hy⟩ := (R_red.r3_ker (C_V.d2 z)).mp hr3
  exact ⟨z, y, hz, hy⟩

/-- Well-definedness of the Bockstein class `[y] ∈ C_V.H3` when `C_V.C3` is `π`-torsion-free:
if `r2 z₁ - r2 z₂ ∈ im(C_k.d1)` and `C_V.d2 z₁ = π • y₁`, `C_V.d2 z₂ = π • y₂`, then
`y₁ - y₂ ∈ im(C_V.d2)`. -/
private theorem dvr_bockstein_well_defined
    {V k : Type*} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V}
    {C_V : ChainComplex4 V} {C_k : ChainComplex4 k}
    (R_red : DVRModPiCochainReduction resV π C_V C_k)
    (hTF3 : ∀ y : C_V.C3, π • y = 0 → y = 0)
    {z₁ z₂ : C_V.C2} {y₁ y₂ : C_V.C3}
    (hdiff : R_red.r2 z₁ - R_red.r2 z₂ ∈ LinearMap.range C_k.d1)
    (hy₁ : C_V.d2 z₁ = π • y₁) (hy₂ : C_V.d2 z₂ = π • y₂) :
    (Submodule.Quotient.mk y₁ : C_V.H3) = Submodule.Quotient.mk y₂ := by
  obtain ⟨u_k, hu_k⟩ := hdiff
  obtain ⟨u, rfl⟩ := R_red.r1_surj u_k
  have hr2_0 : R_red.r2 (z₁ - z₂ - C_V.d1 u) = 0 := by
    rw [map_sub, map_sub, ← R_red.comm1 u, hu_k, sub_self]
  obtain ⟨w, hw⟩ := (R_red.r2_ker (z₁ - z₂ - C_V.d1 u)).mp hr2_0
  have hpi : π • (y₁ - y₂ - C_V.d2 w) = 0 := by
    rw [smul_sub, smul_sub, ← hy₁, ← hy₂, ← map_smul, ← hw, map_sub, map_sub]
    have hd2d1 : C_V.d2 (C_V.d1 u) = 0 := LinearMap.ext_iff.mp C_V.d2_comp_d1 u
    rw [hd2d1, sub_zero, sub_self]
  have heq := hTF3 _ hpi
  rw [Submodule.Quotient.eq]
  refine ⟨w, ?_⟩
  calc
    C_V.d2 w = (y₁ - y₂) - (y₁ - y₂ - C_V.d2 w) := by abel
    _ = y₁ - y₂ := by rw [heq, sub_zero]

/-- **Bockstein Connecting Homomorphism `δ_Bock : H²(C_k) →+ H³(C_V)[π]`**
(`H⁰(W_k) →+ H⁺¹(W_V)[π]` in shifted degree): sends `[z_k] ∈ C_k.H2` to `[y] ∈ C_V.H3[π]` where
`r2 z = z_k` and `C_V.d2 z = π • y`. -/
def DVRModPiCochainReduction.bocksteinAddHom
    {V k : Type*} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V}
    {C_V : ChainComplex4 V} {C_k : ChainComplex4 k}
    (R_red : DVRModPiCochainReduction resV π C_V C_k)
    (hTF3 : ∀ y : C_V.C3, π • y = 0 → y = 0) :
    C_k.H2 →+ piTorsionSubmodule V π C_V.H3 :=
  QuotientAddGroup.lift C_k.B2Submodule.toAddSubgroup
    { toFun := fun z_k =>
        let z := (dvr_bockstein_exists_lift R_red z_k).choose
        let y := (dvr_bockstein_exists_lift R_red z_k).choose_spec.choose
        have hy : C_V.d2 z = π • y :=
          (dvr_bockstein_exists_lift R_red z_k).choose_spec.choose_spec.2
        ⟨Submodule.Quotient.mk y, by
          rw [mem_piTorsionSubmodule_iff, ← Submodule.Quotient.mk_smul,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨z, hy⟩⟩
      map_zero' := by
        ext
        change Submodule.Quotient.mk _ = (0 : C_V.H3)
        have hspec := (dvr_bockstein_exists_lift R_red 0).choose_spec.choose_spec
        rw [← Submodule.Quotient.mk_zero (LinearMap.range C_V.d2)]
        exact dvr_bockstein_well_defined R_red hTF3 (z₂ := 0) (y₂ := 0)
          (by rw [hspec.1, Submodule.coe_zero, map_zero, sub_self]; exact ⟨0, map_zero C_k.d1⟩)
          hspec.2 (by rw [map_zero, smul_zero])
      map_add' := fun a b => by
        ext
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        let za := (dvr_bockstein_exists_lift R_red a).choose
        let ya := (dvr_bockstein_exists_lift R_red a).choose_spec.choose
        let zb := (dvr_bockstein_exists_lift R_red b).choose
        let yb := (dvr_bockstein_exists_lift R_red b).choose_spec.choose
        have hab := (dvr_bockstein_exists_lift R_red (a + b)).choose_spec.choose_spec
        have ha : R_red.r2 za = a.1 ∧ C_V.d2 za = π • ya :=
          (dvr_bockstein_exists_lift R_red a).choose_spec.choose_spec
        have hb : R_red.r2 zb = b.1 ∧ C_V.d2 zb = π • yb :=
          (dvr_bockstein_exists_lift R_red b).choose_spec.choose_spec
        refine dvr_bockstein_well_defined R_red hTF3 (z₂ := za + zb) (y₂ := ya + yb) ?_ hab.2
          (by rw [map_add, ha.2, hb.2, smul_add])
        rw [map_add, hab.1, ha.1, hb.1, Submodule.coe_add, sub_self]
        exact ⟨0, map_zero C_k.d1⟩ }
    (by
      intro z_k hz_k
      ext
      change Submodule.Quotient.mk _ = (0 : C_V.H3)
      have hz := (dvr_bockstein_exists_lift R_red z_k).choose_spec.choose_spec
      rw [← Submodule.Quotient.mk_zero (LinearMap.range C_V.d2)]
      refine dvr_bockstein_well_defined R_red hTF3 (z₂ := 0) (y₂ := 0) ?_ hz.2
        (by rw [map_zero, smul_zero])
      rw [hz.1, map_zero, sub_zero]
      simpa [ChainComplex4.B2Submodule] using hz_k)

/-- Characterization of `bocksteinAddHom` on any explicit lift `(z, y)` (`r2 z = z_k`,
`C_V.d2 z = π • y`). -/
theorem DVRModPiCochainReduction.bocksteinAddHom_spec
    {V k : Type*} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V}
    {C_V : ChainComplex4 V} {C_k : ChainComplex4 k}
    (R_red : DVRModPiCochainReduction resV π C_V C_k)
    (hTF3 : ∀ y : C_V.C3, π • y = 0 → y = 0)
    (z_k : LinearMap.ker C_k.d2) (z : C_V.C2) (y : C_V.C3)
    (hz : R_red.r2 z = z_k.1) (hy : C_V.d2 z = π • y) :
    (R_red.bocksteinAddHom hTF3 (Submodule.Quotient.mk z_k)).1 = Submodule.Quotient.mk y := by
  have hch := (dvr_bockstein_exists_lift R_red z_k).choose_spec.choose_spec
  exact dvr_bockstein_well_defined R_red hTF3
    (by rw [hch.1, hz, sub_self]; exact ⟨0, map_zero C_k.d1⟩)
    hch.2 hy

/-- Scalar equivariance of `bocksteinAddHom`: `δ_Bock (resV v • c_k) = v • δ_Bock c_k` for all
`v : V` and `c_k : C_k.H2`. -/
theorem DVRModPiCochainReduction.bocksteinAddHom_smul
    {V k : Type*} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V}
    {C_V : ChainComplex4 V} {C_k : ChainComplex4 k}
    (R_red : DVRModPiCochainReduction resV π C_V C_k)
    (hTF3 : ∀ y : C_V.C3, π • y = 0 → y = 0)
    (v : V) (c_k : C_k.H2) :
    R_red.bocksteinAddHom hTF3 (resV v • c_k) = v • R_red.bocksteinAddHom hTF3 c_k := by
  obtain ⟨z_k, rfl⟩ := Submodule.Quotient.mk_surjective _ c_k
  obtain ⟨z, y, hz, hy⟩ := dvr_bockstein_exists_lift R_red z_k
  ext
  change (R_red.bocksteinAddHom hTF3 (resV v • Submodule.Quotient.mk z_k)).1 =
    v • (R_red.bocksteinAddHom hTF3 (Submodule.Quotient.mk z_k)).1
  rw [← Submodule.Quotient.mk_smul,
    R_red.bocksteinAddHom_spec hTF3 z_k z y hz hy,
    ← Submodule.Quotient.mk_smul]
  refine R_red.bocksteinAddHom_spec hTF3 (resV v • z_k) (v • z) (v • y) ?_ ?_
  · change R_red.r2 (v • z) = resV v • z_k.1
    rw [R_red.r2.map_smulₛₗ, hz]
  · rw [map_smul, hy, smul_comm]

/-- **DVR Universal-Coefficient Exactness (`im(mod π) = ker(δ_Bock)`)**:
whenever `C_V.C3` is `π`-torsion-free, a special-fiber cohomology class `c_k ∈ H²(C_k)` lifts to an
integral cohomology class in `H²(C_V) ⧸ π • H²(C_V)` **if and only if** its Bockstein obstruction
`δ_Bock(c_k) ∈ H³(C_V)[π]` vanishes. -/
theorem dvrModPi_range_eq_ker_bockstein
    {V k : Type*} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V}
    {C_V : ChainComplex4 V} {C_k : ChainComplex4 k}
    (R_red : DVRModPiCochainReduction resV π C_V C_k)
    (hTF3 : ∀ y : C_V.C3, π • y = 0 → y = 0)
    (c_k : C_k.H2) :
    (∃ q : C_V.H2 ⧸ piSpanSubmodule V π C_V.H2, R_red.h2QuotMap q = c_k) ↔
      R_red.bocksteinAddHom hTF3 c_k = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    ext
    rw [R_red.h2QuotMap_mk_mk]
    let z_k : LinearMap.ker C_k.d2 := ⟨R_red.r2 z.1, by
      change C_k.d2 (R_red.r2 z.1) = 0
      rw [R_red.comm2 z.1, LinearMap.mem_ker.mp z.2, map_zero]⟩
    change (R_red.bocksteinAddHom hTF3 (Submodule.Quotient.mk z_k)).1 = 0
    rw [R_red.bocksteinAddHom_spec hTF3 z_k z.1 0 rfl
      (by rw [LinearMap.mem_ker.mp z.2, smul_zero])]
    exact Submodule.Quotient.mk_zero _
  · intro hbock
    obtain ⟨z_k, rfl⟩ := Submodule.Quotient.mk_surjective _ c_k
    obtain ⟨z, y, hz, hy⟩ := dvr_bockstein_exists_lift R_red z_k
    have hy0 : (Submodule.Quotient.mk y : C_V.H3) = 0 := by
      rw [← R_red.bocksteinAddHom_spec hTF3 z_k z y hz hy, hbock]; rfl
    rw [Submodule.Quotient.mk_eq_zero] at hy0
    obtain ⟨w, hw⟩ := hy0
    have hd2_corr : C_V.d2 (z - π • w) = 0 := by
      rw [map_sub, map_smul, hw, hy, sub_self]
    let z_corr : LinearMap.ker C_V.d2 := ⟨z - π • w, hd2_corr⟩
    refine ⟨Submodule.Quotient.mk (Submodule.Quotient.mk z_corr), ?_⟩
    rw [R_red.h2QuotMap_mk_mk]
    congr 1
    ext
    change R_red.r2 (z - π • w) = z_k.1
    rw [map_sub, R_red.r2.map_smulₛₗ, R_red.hres_pi, zero_smul, sub_zero, hz]

/-- **DVR Universal-Coefficient Bijectivity Criterion (`H²(C_V) / π ≃ H²(C_k) ↔ H³(C_V)[π] = 0`)**:
provided `C_V.C3` is `π`-torsion-free and `r3 : C_V.C3 → C_k.C3` is also surjective (so every
`π`-torsion class in `H³(C_V)` is realized by `δ_Bock` whenever `C_V.d2` hits `π • y`), we have:
1. If `H³(C_V)[π] = 0`, `R_red.h2QuotMap` is **bijective**, and
2. Conversely, if `R_red.h2QuotMap` is bijective and `C_k.C3 = 0` (or `∀ y, C_V.d2 _ = π • y`),
   `δ_Bock = 0`; in full generality `Function.Bijective R_red.h2QuotMap ↔ R_red.bocksteinAddHom hTF3 = 0`. -/
theorem dvrModPi_bijective_iff_bockstein_eq_zero
    {V k : Type*} [CommRing V] [CommRing k]
    {resV : V →+* k} {π : V}
    {C_V : ChainComplex4 V} {C_k : ChainComplex4 k}
    (R_red : DVRModPiCochainReduction resV π C_V C_k)
    (hTF3 : ∀ y : C_V.C3, π • y = 0 → y = 0) :
    (Function.Bijective R_red.h2QuotMap ↔ R_red.bocksteinAddHom hTF3 = 0) ∧
      (Subsingleton (piTorsionSubmodule V π C_V.H3) → Function.Bijective R_red.h2QuotMap) := by
  have hinj : Function.Injective R_red.h2QuotMap :=
    dvrModPiH2QuotMap_injective R_red hTF3
  refine ⟨⟨fun hbij => ?_, fun hzero => ⟨hinj, fun c_k => ?_⟩⟩, fun hsub => ?_⟩
  · ext c_k
    have hsurj := hbij.2 c_k
    have hb0 := (dvrModPi_range_eq_ker_bockstein R_red hTF3 c_k).mp hsurj
    exact congrArg Subtype.val hb0
  · refine (dvrModPi_range_eq_ker_bockstein R_red hTF3 c_k).mpr ?_
    rw [hzero]; rfl
  · refine ⟨hinj, fun c_k => ?_⟩
    refine (dvrModPi_range_eq_ker_bockstein R_red hTF3 c_k).mpr ?_
    exact Subsingleton.elim _ _

/-- In `DVRPolyAtZero k = k[π]_{(π)}`, `dvrEvalZeroRingHom k` is surjective with kernel strictly
generated by the uniformizer `π = algebraMap k[X] (DVRPolyAtZero k) X`, and `DVRPolyAtZero k` is
`π`-torsion-free. -/
private theorem poly_eq_X_mul_add_C_eval_zero {R : Type*} [CommRing R] (p : Polynomial R) :
    ∃ q : Polynomial R, p = Polynomial.X * q + Polynomial.C (p.eval 0) := by
  induction p using Polynomial.induction_on with
  | C a =>
      refine ⟨0, ?_⟩
      simp
  | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨q₁, h₁⟩ := ih₁
      obtain ⟨q₂, h₂⟩ := ih₂
      refine ⟨q₁ + q₂, ?_⟩
      rw [Polynomial.eval_add, Polynomial.C_add]
      calc
        p₁ + p₂ = (Polynomial.X * q₁ + Polynomial.C (p₁.eval 0)) +
            (Polynomial.X * q₂ + Polynomial.C (p₂.eval 0)) := by rw [← h₁, ← h₂]
        _ = Polynomial.X * (q₁ + q₂) + (Polynomial.C (p₁.eval 0) + Polynomial.C (p₂.eval 0)) := by
            ring
  | monomial n a _ =>
      refine ⟨Polynomial.C a * Polynomial.X ^ n, ?_⟩
      simp [pow_succ]
      ring

theorem dvrEvalZeroRingHom_algebraMap {k : Type*} [Field k] (p : Polynomial k) :
    dvrEvalZeroRingHom k (algebraMap (Polynomial k) (DVRPolyAtZero k) p) = p.eval 0 :=
  IsLocalization.lift_eq (M := nonZeroEvalSubmonoid k)
    (fun y : nonZeroEvalSubmonoid k => IsUnit.mk0 (y.1.eval 0) y.2) p

theorem dvrPolyAtZero_kernel_and_torsionFree (k : Type*) [Field k] :
    let resV := dvrEvalZeroRingHom k
    let π : DVRPolyAtZero k := algebraMap (Polynomial k) (DVRPolyAtZero k) Polynomial.X
    Function.Surjective resV ∧
      (∀ v : DVRPolyAtZero k, resV v = 0 ↔ ∃ w : DVRPolyAtZero k, v = π * w) ∧
      (∀ v : DVRPolyAtZero k, π * v = 0 → v = 0) := by
  intro resV π
  have hπ_mk : π = Localization.mk Polynomial.X 1 := rfl
  have halg_mk : ∀ p : Polynomial k,
      algebraMap (Polynomial k) (DVRPolyAtZero k) p = Localization.mk p 1 := fun _ => rfl
  have hmk_cancel : ∀ (p : Polynomial k) (s : nonZeroEvalSubmonoid k),
      Localization.mk p s * Localization.mk s.1 1 = Localization.mk p 1 := by
    intro p s
    rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  have hle_nzd : nonZeroEvalSubmonoid k ≤ nonZeroDivisors (Polynomial k) := by
    intro p hp
    have hp_ne : p ≠ 0 := fun h0 => hp (by rw [h0, Polynomial.eval_zero])
    exact mem_nonZeroDivisors_of_ne_zero hp_ne
  have halg_inj : Function.Injective (algebraMap (Polynomial k) (DVRPolyAtZero k)) :=
    IsLocalization.injective (DVRPolyAtZero k) hle_nzd
  have hres_π : resV π = 0 :=
    (dvrEvalZeroRingHom_algebraMap Polynomial.X).trans Polynomial.eval_X
  have hsurj : Function.Surjective resV := fun c =>
    ⟨algebraMap (Polynomial k) (DVRPolyAtZero k) (Polynomial.C c),
      (dvrEvalZeroRingHom_algebraMap (Polynomial.C c)).trans Polynomial.eval_C⟩
  have hker : ∀ v : DVRPolyAtZero k, resV v = 0 ↔ ∃ w : DVRPolyAtZero k, v = π * w := by
    intro v
    refine ⟨?_, fun ⟨w, hw⟩ => by rw [hw, map_mul, hres_π, zero_mul]⟩
    refine Localization.induction_on v (fun ⟨p, s⟩ hv0 => ?_)
    have hp_eval : p.eval 0 = 0 := by
      have h1 := congrArg resV (hmk_cancel p s)
      rw [map_mul, hv0, zero_mul, ← halg_mk p, dvrEvalZeroRingHom_algebraMap] at h1
      exact h1.symm
    obtain ⟨q, hq⟩ := poly_eq_X_mul_add_C_eval_zero p
    rw [hp_eval, Polynomial.C_0, add_zero] at hq
    refine ⟨Localization.mk q s, ?_⟩
    rw [hq, hπ_mk, Localization.mk_mul, one_mul]
  have htf : ∀ v : DVRPolyAtZero k, π * v = 0 → v = 0 := by
    intro v
    refine Localization.induction_on v (fun ⟨p, s⟩ hv => ?_)
    have hmul : algebraMap (Polynomial k) (DVRPolyAtZero k) (Polynomial.X * p) = 0 := by
      rw [halg_mk, ← hmk_cancel (Polynomial.X * p) s, ← one_mul s, ← Localization.mk_mul,
        ← hπ_mk, hv, zero_mul]
    have hXp : Polynomial.X * p = 0 :=
      halg_inj (hmul.trans (map_zero (algebraMap (Polynomial k) (DVRPolyAtZero k))).symm)
    have hp0 : p = 0 := by
      ext n
      simpa using congrArg (fun f : Polynomial k => f.coeff (n + 1)) hXp
    rw [hp0, Localization.mk_zero]
  exact ⟨hsurj, hker, htf⟩

/-- **Sharpness Counterexample A (Free `DVRPolyAtZero k` Cochain Complex With `H³[π] ≠ 0` Breaking
Surjectivity While Preserving Injectivity)**:
for `C_V = (0 → 0 → V →[·π] V)` (`V = k[π]_{(π)}`) and its mod-`π` reduction
`C_k = (0 → 0 → k →[0] k)`, every integral cochain module is free (`π`-torsion-free),
`R_red.h2QuotMap` IS **injective** (`0 ↪ k`), yet `H³(C_V)[π] ≠ 0`, `δ_Bock ≠ 0`, and
`R_red.h2QuotMap` is **not surjective**. -/
theorem dvr_free_H3_torsion_breaks_modPi_surjectivity (k : Type*) [Field k] :
    let V := DVRPolyAtZero k
    let resV := dvrEvalZeroRingHom k
    let π : V := algebraMap (Polynomial k) V Polynomial.X
    let C_V : ChainComplex4 V :=
      { C0 := PUnit, C1 := PUnit, C2 := V, C3 := V
        d0 := 0, d1 := 0, d2 := π • LinearMap.id
        d1_comp_d0 := rfl, d2_comp_d1 := by ext; simp }
    let C_k : ChainComplex4 k :=
      { C0 := PUnit, C1 := PUnit, C2 := k, C3 := k
        d0 := 0, d1 := 0, d2 := 0
        d1_comp_d0 := rfl, d2_comp_d1 := rfl }
    ∃ (R_red : DVRModPiCochainReduction resV π C_V C_k)
      (hTF3 : ∀ y : C_V.C3, π • y = 0 → y = 0),
      Function.Injective R_red.h2QuotMap ∧
        ¬ Function.Surjective R_red.h2QuotMap ∧
        R_red.bocksteinAddHom hTF3 ≠ 0 := by
  intro V resV π C_V C_k
  obtain ⟨hsurj, hker, htf⟩ := dvrPolyAtZero_kernel_and_torsionFree k
  have hres_π : resV π = 0 := (hker π).mpr ⟨1, (mul_one π).symm⟩
  let resSemilin : V →ₛₗ[resV] k :=
    { toFun := resV
      map_add' := map_add resV
      map_smul' := fun v x => by change resV (v * x) = resV v * resV x; exact map_mul resV v x }
  let R_red : DVRModPiCochainReduction resV π C_V C_k :=
    { hres_pi := hres_π
      r1 := { toFun := fun _ => PUnit.unit, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      r2 := resSemilin
      r3 := resSemilin
      comm1 := fun _ => by change (0 : k) = resV 0; exact (map_zero resV).symm
      comm2 := fun z => by
        change (0 : k) = resV (π * z)
        rw [map_mul, hres_π, zero_mul]
      r1_surj := fun u => ⟨PUnit.unit, rfl⟩
      r2_surj := hsurj
      r2_ker := hker
      r3_ker := hker }
  have hTF3 : ∀ y : C_V.C3, π • y = 0 → y = 0 := htf
  refine ⟨R_red, hTF3, dvrModPiH2QuotMap_injective R_red hTF3, ?_, ?_⟩
  · intro hsurj_q
    let one_k : LinearMap.ker C_k.d2 := ⟨(1 : k), rfl⟩
    obtain ⟨q, hq⟩ := hsurj_q (Submodule.Quotient.mk one_k)
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hz0 : z.1 = 0 := htf z.1 (LinearMap.mem_ker.mp z.2)
    rw [R_red.h2QuotMap_mk_mk, Submodule.Quotient.eq] at hq
    simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range] at hq
    obtain ⟨_, hu⟩ := hq
    change (0 : k) = resV z.1 - 1 at hu
    rw [hz0, map_zero, zero_sub] at hu
    exact one_ne_zero (neg_eq_zero.mp hu.symm)
  · intro hb0
    let one_k : LinearMap.ker C_k.d2 := ⟨(1 : k), rfl⟩
    have h1_eval : (R_red.bocksteinAddHom hTF3 (Submodule.Quotient.mk one_k)).1 =
        (Submodule.Quotient.mk (1 : V) : C_V.H3) :=
      R_red.bocksteinAddHom_spec hTF3 one_k 1 1 (map_one resV) (by change π * 1 = π * 1; rfl)
    rw [hb0] at h1_eval
    change (0 : C_V.H3) = Submodule.Quotient.mk (1 : V) at h1_eval
    have h1_zero : (Submodule.Quotient.mk (1 : V) : C_V.H3) = 0 := h1_eval.symm
    rw [Submodule.Quotient.mk_eq_zero] at h1_zero
    obtain ⟨w, hw⟩ := h1_zero
    change π * w = 1 at hw
    have h01 := congrArg resV hw
    rw [map_mul, hres_π, zero_mul, map_one] at h01
    exact zero_ne_one h01

/-- **Sharpness Counterexample B (`π`-Torsion in Degree-`+1` Cochains `C_V.C3 = V / (π)` Breaks
Injectivity of `H²(C_V) / π H²(C_V) → H²(C_k)`)**:
for `C_V = (0 → 0 → V →[mk] V / (π))` and its exact mod-`π` reduction
`C_k = (0 → 0 → k →[id] k)` (`V = DVRPolyAtZero k`), all mod-`π` short-exact hypotheses of
`DVRModPiCochainReduction` hold (`ker(r_i) = π • C_i`, `r_i` surjective, and `C_V.C2 = V` free!),
ONLY `π`-torsion-freeness of `C_V.C3 = V / (π)` fails, and `R_red.h2QuotMap` is **not injective**
(the cocycle `z = π ∈ ker(V → V/(π))` is nonzero in `H²(C_V) / π H²(C_V)` because `π ∉ π² V`, yet
maps to `0 ∈ H²(C_k) = 0`). -/
theorem dvr_C3_cochain_torsion_breaks_modPi_injectivity (k : Type*) [Field k] :
    let V := DVRPolyAtZero k
    let resV := dvrEvalZeroRingHom k
    let π : V := algebraMap (Polynomial k) V Polynomial.X
    let I_pi : Ideal V := Ideal.span {π}
    let C_V : ChainComplex4 V :=
      { C0 := PUnit, C1 := PUnit, C2 := V, C3 := V ⧸ I_pi
        d0 := 0, d1 := 0, d2 := Submodule.mkQ I_pi
        d1_comp_d0 := rfl, d2_comp_d1 := by ext; simp }
    let C_k : ChainComplex4 k :=
      { C0 := PUnit, C1 := PUnit, C2 := k, C3 := k
        d0 := 0, d1 := 0, d2 := LinearMap.id
        d1_comp_d0 := rfl, d2_comp_d1 := by ext; simp }
    ∃ R_red : DVRModPiCochainReduction resV π C_V C_k,
      (∃ y : C_V.C3, y ≠ 0 ∧ π • y = 0) ∧
        ¬ Function.Injective R_red.h2QuotMap := by
  intro V resV π I_pi C_V C_k
  obtain ⟨hsurj, hker, htf⟩ := dvrPolyAtZero_kernel_and_torsionFree k
  have hres_π : resV π = 0 := (hker π).mpr ⟨1, (mul_one π).symm⟩
  have hle_ker : I_pi ≤ RingHom.ker resV := by
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hres_π
  let r3Ring : (V ⧸ I_pi) →+* k := Ideal.Quotient.lift I_pi resV hle_ker
  let r2Semilin : V →ₛₗ[resV] k :=
    { toFun := resV, map_add' := map_add resV, map_smul' := map_mul resV }
  let r3Semilin : (V ⧸ I_pi) →ₛₗ[resV] k :=
    { toFun := r3Ring
      map_add' := map_add r3Ring
      map_smul' := fun v q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        change r3Ring (Ideal.Quotient.mk I_pi (v * x)) = resV v * r3Ring (Ideal.Quotient.mk I_pi x)
        exact map_mul resV v x }
  let R_red : DVRModPiCochainReduction resV π C_V C_k :=
    { hres_pi := hres_π
      r1 := { toFun := fun _ => PUnit.unit, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      r2 := r2Semilin
      r3 := r3Semilin
      comm1 := fun _ => (map_zero resV).symm
      comm2 := fun _ => rfl
      r1_surj := fun _ => ⟨PUnit.unit, rfl⟩
      r2_surj := hsurj
      r2_ker := hker
      r3_ker := fun q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        constructor
        · intro h0
          change resV x = 0 at h0
          obtain ⟨w, rfl⟩ := (hker x).mp h0
          refine ⟨0, ?_⟩
          rw [smul_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right w I_pi
            (Ideal.subset_span (Set.mem_singleton π)))
        · rintro ⟨y', hy'⟩
          rw [hy']
          obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y'
          change resV (π * w) = 0
          rw [map_mul, hres_π, zero_mul] }
  refine ⟨R_red, ?_, ?_⟩
  · refine ⟨Ideal.Quotient.mk I_pi 1, ?_, ?_⟩
    · intro h0
      have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨u, hu⟩ := hmem
      have h01 := congrArg resV hu
      rw [map_one, map_mul, hres_π, zero_mul] at h01
      exact one_ne_zero h01
    · change Ideal.Quotient.mk I_pi (π * 1) = 0
      rw [mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
  · intro hinj
    have hπ_ker : C_V.d2 π = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
    let z_pi : LinearMap.ker C_V.d2 := ⟨π, hπ_ker⟩
    let q_pi : C_V.H2 ⧸ piSpanSubmodule V π C_V.H2 :=
      Submodule.Quotient.mk (Submodule.Quotient.mk z_pi)
    have hmap0 : R_red.h2QuotMap q_pi = 0 := by
      rw [R_red.h2QuotMap_mk_mk, Submodule.Quotient.mk_eq_zero]
      refine ⟨PUnit.unit, ?_⟩
      change (0 : k) = resV π
      exact hres_π.symm
    have hq0 : q_pi = 0 := hinj (hmap0.trans (map_zero R_red.h2QuotMap).symm)
    rw [Submodule.Quotient.mk_eq_zero] at hq0
    obtain ⟨c, hc⟩ := hq0
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change Submodule.Quotient.mk (π • w) = Submodule.Quotient.mk z_pi at hc
    rw [Submodule.Quotient.eq] at hc
    have hw_eq : (π • w - z_pi).1 ∈ LinearMap.range C_V.d1 := by
      simpa [ChainComplex4.B2Submodule] using hc
    obtain ⟨_, hu⟩ := hw_eq
    change (0 : V) = π * w.1 - π at hu
    have hw_pi : w.1 = 1 :=
      sub_eq_zero.mp (htf (w.1 - 1) (by
        calc
          π * (w.1 - 1) = π * w.1 - π := by ring
          _ = 0 := hu.symm))
    have hw_d2 : C_V.d2 w.1 = 0 := LinearMap.mem_ker.mp w.2
    rw [hw_pi] at hw_d2
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hw_d2
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨u, hu1⟩ := hmem
    have h01 := congrArg resV hu1
    rw [map_one, map_mul, hres_π, zero_mul] at h01
    exact one_ne_zero h01

/-- **End-to-End Integral-Cocycle DVR Mod-`π` & Bar-`45` `2^m` Dimension Lower Bound
(Eliminating Abstract Special-Fiber `j₀`)**:
given `2^m` integral cohomology classes `c_V : (Fin m → Bool) → F0_V.H2` detected on the integral
multi-recipient cable algebra by a `V`-linear boundary/cap evaluation
`cap_V (c_V ε) = E_V ε` (the `allPlus`-invariant integral cable sign projectors), any cochain-level
DVR mod-`π` reduction `R_red : DVRModPiCochainReduction resV π F0_V (F 0)` with **`π`-torsion-free
degree-`+1` cochains `F0_V.C3`** pushes `{c_V ε}` through `R_red.h2QuotMap` and the `N`-step
cochain-SES sewing filtration `sew_N : (F 0).H2 →ₗ[k] (F N).H2` (`H⁻¹(L_n) = 0`) to `2^m`
`k`-linearly independent cohomology classes in `(F N).H2`, yielding
`2 ^ m ≤ Module.finrank k ((F N).H2)` with **zero** assumed special-fiber map `j₀`. -/
local instance mvQuadCoverAlgebraP15 {R : Type*} [CommRing R] (F : MvPolynomial (Fin 2) R) :
    Algebra R (QuadExt (MvPolynomial (Fin 2) R) 0 F) :=
  quadCoverAlgebra R (MvPolynomial (Fin 2) R) F

theorem integral_cocycles_dvr_modPi_bar45_sewed_2pow_lower_bound.{u_V, u_k, u_A, u_ι}
    {V : Type u_V} {k : Type u_k} {A_V : Type u_A} {ι_V : Type u_ι}
    [CommRing V] [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    [CommRing A_V] [Algebra V A_V]
    {half_V : A_V} (h2_V : (2 : A_V) * half_V = 1)
    (m : ℕ) (s_V : Fin m → A_Vˣ)
    (b_V : Fin m → Fin 8 → A_V) (t_V : Fin m → Fin 11 → A_Vˣ)
    (hb_sq : ∀ (r : Fin m) (i : Fin 8),
      (b_V r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t_V r ℓ) : A_V))
    (hcal : ∀ r : Fin m, (∏ i : Fin 8, b_V r i) = (∏ ℓ : Fin 11, (↑(t_V r ℓ) : A_V)))
    (dA_V : A_V →ₗ[V] (ι_V → A_V))
    (hLeib_V : ∀ (i : ι_V) (x y : A_V), dA_V (x * y) i = dA_V x i * y + x * dA_V y i)
    (resA : A_V →+* QuadExt (MvPolynomial (Fin 2) k) 0 (knotBar45BivariatePoly (2 : k) 3 1 2))
    (hresA_pi : resA (algebraMap V A_V π) = 0)
    (hresA_sec : ∀ c : k,
      resA (algebraMap V A_V (ι_kV c)) =
        ⟨MvPolynomial.C c, (0 : MvPolynomial (Fin 2) k)⟩)
    (F0_V : ChainComplex4.{u_V, u_V, u_V, u_V, u_V} V)
    (hTF3 : ∀ y : F0_V.C3, π • y = 0 → y = 0)
    (c_V : (Fin m → Bool) → F0_V.H2)
    (cap_V : F0_V.H2 →ₗ[V] MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2))
    (hcap_V : ∀ ε : Fin m → Bool, cap_V (c_V ε) = multiRecipientCableIdempotent h2_V s_V ε)
    (N : ℕ) (F L : ℕ → ChainComplex4.{u_k, u_k, u_k, u_k, u_k} k)
    (R_red : DVRModPiCochainReduction resV π F0_V (F 0))
    (ι : ∀ n : ℕ, ChainMap4 (F n) (F (n + 1)))
    (proj : ∀ n : ℕ, ChainMap4 (F (n + 1)) (L n))
    (hι2 : ∀ n : ℕ, n < N → Function.Injective (ι n).f2)
    (hπ0 : ∀ n : ℕ, n < N → Function.Surjective (proj n).f0)
    (hex1 : ∀ n : ℕ, n < N → ∀ y : (F (n + 1)).C1, (proj n).f1 y = 0 →
      ∃ u : (F n).C1, (ι n).f1 u = y)
    (hcomp2 : ∀ n : ℕ, n < N → ∀ x : (F n).C2, (proj n).f2 ((ι n).f2 x) = 0)
    (hL_zero : ∀ n : ℕ, n < N → ∀ z : (L n).C1, (L n).d1 z = 0 →
      ∃ w : (L n).C0, (L n).d0 w = z) :
    let sew_N := iteratedFiltrationLinearMap (fun n => (F n).H2) (fun n => (ι n).H2Map) N
    (∀ (ε : Fin m → Bool) (r : Fin m),
      seamSignInvolution (cablePairSeamLift (b_V r) (ε r)) (t_V r) = 1) ∧
      Function.Injective R_red.h2QuotMap ∧
      LinearIndependent k (fun ε : Fin m → Bool => sew_N (R_red.h2Map (c_V ε))) ∧
      (∀ [Module.Finite k (F N).H2], 2 ^ m ≤ Module.finrank k (F N).H2) := by
  intro sew_N
  let F45 := knotBar45BivariatePoly (2 : k) 3 1 2
  let A45 := QuadExt (MvPolynomial (Fin 2) k) 0 F45
  obtain ⟨hseam, _, _, _, _, _, _, ⟨e_ker, he_ker_val, he_ker_lin, _⟩⟩ :=
    end_to_end_glued_good_reduction_bar45_seam_2pow_lower_bound
      hquad_closed h2_V m s_V b_V t_V hb_sq hcal dA_V hLeib_V resA
  have hmod_inj : Function.Injective R_red.h2QuotMap :=
    dvrModPiH2QuotMap_injective R_red hTF3
  have hsew_inj : Function.Injective sew_N :=
    (cochain_ses_iterated_H0_inclusion_injective N F L ι proj hι2 hπ0 hex1 hcomp2 hL_zero).2
  let resCable :=
    multiRecipientCableMapRingHom resA (m := m)
      (sq₁ := fun r => (s_V r).1 ^ 2)
      (sq₂ := fun r => (Units.map resA.toMonoidHom (s_V r)).1 ^ 2)
      (fun r => map_pow resA (s_V r).1 2)
  have he_lin_A45 : LinearIndependent k (fun ε : Fin m → Bool => (e_ker ε).1) :=
    he_ker_lin.map' (Submodule.subtype _) (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hlin : LinearIndependent k (fun ε : Fin m → Bool => sew_N (R_red.h2Map (c_V ε))) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hsum0 : (∑ ε : Fin m → Bool, coeff ε • R_red.h2Map (c_V ε)) = 0 := by
      apply hsew_inj
      rw [map_sum, map_zero]
      simpa [LinearMap.map_smul] using hsum
    let q_sum : F0_V.H2 ⧸ piSpanSubmodule V π F0_V.H2 :=
      ∑ ε : Fin m → Bool,
        ι_kV (coeff ε) • (Submodule.Quotient.mk (c_V ε) :
          F0_V.H2 ⧸ piSpanSubmodule V π F0_V.H2)
    have hq_map : R_red.h2QuotMap q_sum = 0 := by
      dsimp only [q_sum]
      rw [map_sum]
      have hterm :
          (∑ ε : Fin m → Bool,
            R_red.h2QuotMap (ι_kV (coeff ε) • Submodule.Quotient.mk (c_V ε))) =
          ∑ ε : Fin m → Bool, coeff ε • R_red.h2Map (c_V ε) := by
        refine Finset.sum_congr rfl (fun ε _ => ?_)
        rw [R_red.h2QuotMap.map_smulₛₗ, hsec (coeff ε)]
        rfl
      rw [hterm, hsum0]
    have hq_zero : q_sum = 0 := hmod_inj (hq_map.trans (map_zero R_red.h2QuotMap).symm)
    have hmk_sum :
        (Submodule.Quotient.mk (∑ ε : Fin m → Bool, ι_kV (coeff ε) • c_V ε) :
          F0_V.H2 ⧸ piSpanSubmodule V π F0_V.H2) = 0 := by
      have heq_q :
          (Submodule.Quotient.mk (∑ ε : Fin m → Bool, ι_kV (coeff ε) • c_V ε) :
            F0_V.H2 ⧸ piSpanSubmodule V π F0_V.H2) = q_sum := by
        change Submodule.mkQ (piSpanSubmodule V π F0_V.H2)
          (∑ ε : Fin m → Bool, ι_kV (coeff ε) • c_V ε) = q_sum
        dsimp only [q_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun ε _ => ?_)
        rw [LinearMap.map_smul]
        rfl
      rw [heq_q, hq_zero]
    rw [Submodule.Quotient.mk_eq_zero, mem_piSpanSubmodule_iff] at hmk_sum
    obtain ⟨w, hw⟩ := hmk_sum
    have hcap_eq := congrArg (fun x => resCable (cap_V x)) hw.symm
    have hpi_kill : resCable (cap_V (π • w)) = 0 := by
      rw [cap_V.map_smul]
      refine MultiRecipientCable.ext (funext (fun μ => ?_))
      change resA ((π • cap_V w).coeff μ) = 0
      rw [multiRecipientCable_smul_coeff, Algebra.smul_def, map_mul, hresA_pi, zero_mul]
    rw [hpi_kill, map_sum, map_sum] at hcap_eq
    have hlhs :
        (∑ ε : Fin m → Bool, resCable (cap_V (ι_kV (coeff ε) • c_V ε))) =
        ∑ ε : Fin m → Bool, coeff ε • (e_ker ε).1 := by
      refine Finset.sum_congr rfl (fun ε _ => ?_)
      rw [cap_V.map_smul, hcap_V ε]
      refine MultiRecipientCable.ext (funext (fun μ => ?_))
      change resA ((ι_kV (coeff ε) • multiRecipientCableIdempotent h2_V s_V ε).coeff μ) =
        (coeff ε • (e_ker ε).1).coeff μ
      rw [multiRecipientCable_smul_coeff, Algebra.smul_def, map_mul, hresA_sec (coeff ε),
        he_ker_val ε]
      have hrhs : (coeff ε • (multiRecipientCableMapRingHom resA
          (fun r => map_pow resA (s_V r).1 2)
          (multiRecipientCableIdempotent h2_V s_V ε))).coeff μ =
          ({ re := MvPolynomial.C (coeff ε), im := 0 } : A45) *
            resA ((multiRecipientCableIdempotent h2_V s_V ε).coeff μ) := by
        rw [Algebra.smul_def]
        exact multiRecipientCableOfBase_mul_coeff _ _ μ
      exact hrhs.symm
    rw [hlhs] at hcap_eq
    exact Fintype.linearIndependent_iff.mp he_lin_A45 coeff hcap_eq
  refine ⟨hseam, hmod_inj, hlin, fun [_] => ?_⟩
  have hcard := hlin.fintype_card_le_finrank
  rw [card_signProfiles_eq_two_pow] at hcard
  exact hcard

/-- Linear combination map `((Fin m → Bool) → R) →ₗ[R] M` sending `f ↦ ∑ σ, f σ • E σ`. -/
def profileComboLinearMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (E : (Fin m → Bool) → M) : ((Fin m → Bool) → R) →ₗ[R] M where
  toFun f := ∑ σ : Fin m → Bool, f σ • E σ
  map_add' f g := by
    change (∑ σ : Fin m → Bool, (f σ + g σ) • E σ) =
      (∑ σ : Fin m → Bool, f σ • E σ) + (∑ σ : Fin m → Bool, g σ • E σ)
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' r f := by
    change (∑ σ : Fin m → Bool, (r * f σ) • E σ) = r • (∑ σ : Fin m → Bool, f σ • E σ)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun σ _ => mul_smul r (f σ) (E σ))

/-- Evaluating `profileComboLinearMap E` on the Kronecker delta at `ε` recovers `E ε`. -/
theorem profileComboLinearMap_single {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (E : (Fin m → Bool) → M) (ε : Fin m → Bool) :
    profileComboLinearMap E (fun σ => if σ = ε then (1 : R) else 0) = E ε := by
  change (∑ σ : Fin m → Bool, (if σ = ε then (1 : R) else 0) • E σ) = E ε
  have hite : ∀ σ : Fin m → Bool,
      (if σ = ε then (1 : R) else 0) • E σ = if σ = ε then E σ else 0 := by
    intro σ; split_ifs <;> simp
  simp_rw [hite]
  simp

/-- Abstract zero-differential profile specialization of
`integral_cocycles_dvr_modPi_bar45_sewed_2pow_lower_bound` over arbitrary `[CommRing V]`,
`[Field k] [CharZero k]`, and `[CommRing A_V] [Algebra V A_V]`. -/
theorem abstract_zeroDiff_integral_cocycles_dvr_bar45_2pow_lower_bound.{u_V, u_k, u_A}
    {V : Type u_V} {k : Type u_k} {A_V : Type u_A}
    [CommRing V] [Field k] [CharZero k] [CommRing A_V] [Algebra V A_V]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    (resV : V →+* k) (π : V) (ι_kV : k →+* V)
    (hsurj : Function.Surjective resV)
    (hker : ∀ v : V, resV v = 0 ↔ ∃ w : V, v = π * w)
    (htf : ∀ v : V, π * v = 0 → v = 0)
    (hsec : ∀ c : k, resV (ι_kV c) = c)
    {half_V : A_V} (h2_V : (2 : A_V) * half_V = 1)
    (resA : A_V →+* QuadExt (MvPolynomial (Fin 2) k) 0 (knotBar45BivariatePoly (2 : k) 3 1 2))
    (hresA_pi : resA (algebraMap V A_V π) = 0)
    (hresA_sec : ∀ c : k,
      resA (algebraMap V A_V (ι_kV c)) =
        ⟨MvPolynomial.C c, (0 : MvPolynomial (Fin 2) k)⟩)
    (m : ℕ) :
    let F0_V : ChainComplex4.{u_V, u_V, u_V, u_V, u_V} V :=
      { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → V, C3 := V
        d0 := 0, d1 := 0, d2 := 0
        d1_comp_d0 := rfl, d2_comp_d1 := rfl }
    let F0_k : ChainComplex4.{u_k, u_k, u_k, u_k, u_k} k :=
      { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → k, C3 := k
        d0 := 0, d1 := 0, d2 := 0
        d1_comp_d0 := rfl, d2_comp_d1 := rfl }
    ∃ (R_red : DVRModPiCochainReduction resV π F0_V F0_k)
      (c_V : (Fin m → Bool) → F0_V.H2),
      Function.Injective R_red.h2QuotMap ∧
        LinearIndependent k (fun ε : Fin m → Bool => R_red.h2Map (c_V ε)) ∧
        2 ^ m ≤ Module.finrank k F0_k.H2 := by
  intro F0_V F0_k
  have hres_π : resV π = 0 := (hker π).mpr ⟨1, (mul_one π).symm⟩
  let s_V : Fin m → A_Vˣ := fun _ => 1
  let b_V : Fin m → Fin 8 → A_V := fun _ _ => 1
  let t_V : Fin m → Fin 11 → A_Vˣ := fun _ _ => 1
  have hb_sq : ∀ (r : Fin m) (i : Fin 8),
      (b_V r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t_V r ℓ) : A_V) := by
    intro _ _; simp only [b_V, t_V, Units.val_one, Finset.prod_const_one]; ring
  have hcal : ∀ r : Fin m, (∏ i : Fin 8, b_V r i) =
      (∏ ℓ : Fin 11, (↑(t_V r ℓ) : A_V)) := by
    intro _; simp only [b_V, t_V, Units.val_one, Finset.prod_const_one]
  let dA_V : A_V →ₗ[V] (Fin 1 → A_V) := 0
  have hLeib_V : ∀ (i : Fin 1) (x y : A_V),
      dA_V (x * y) i = dA_V x i * y + x * dA_V y i := by
    intro _ _ _; dsimp only [dA_V]; simp only [LinearMap.zero_apply, Pi.zero_apply]; ring
  let R_red : DVRModPiCochainReduction resV π F0_V F0_k :=
    { hres_pi := hres_π
      r1 := { toFun := fun _ => PUnit.unit, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      r2 :=
        { toFun := fun f σ => resV (f σ)
          map_add' := fun f g => by funext σ; exact map_add resV (f σ) (g σ)
          map_smul' := fun v f => by funext σ; exact map_mul resV v (f σ) }
      r3 := { toFun := resV, map_add' := map_add resV, map_smul' := map_mul resV }
      comm1 := fun _ => by funext _; exact (map_zero resV).symm
      comm2 := fun _ => (map_zero resV).symm
      r1_surj := fun _ => ⟨PUnit.unit, rfl⟩
      r2_surj := fun g => ⟨fun σ => (hsurj (g σ)).choose,
        funext (fun σ => (hsurj (g σ)).choose_spec)⟩
      r2_ker := fun f =>
        ⟨fun hf0 =>
          ⟨fun σ => ((hker (f σ)).mp (congrFun hf0 σ)).choose,
           funext (fun σ => ((hker (f σ)).mp (congrFun hf0 σ)).choose_spec)⟩,
         by rintro ⟨w, rfl⟩; funext σ; change resV (π * w σ) = 0; rw [map_mul, hres_π, zero_mul]⟩
      r3_ker := hker }
  let z_basis : (Fin m → Bool) → LinearMap.ker F0_V.d2 :=
    fun ε => ⟨fun σ => if σ = ε then 1 else 0, rfl⟩
  let c_V : (Fin m → Bool) → F0_V.H2 := fun ε => Submodule.Quotient.mk (z_basis ε)
  let E_V := multiRecipientCableIdempotent h2_V s_V
  let cap_C2 : F0_V.C2 →ₗ[V] MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2) :=
    profileComboLinearMap (R := V) E_V
  let cap_ker : LinearMap.ker F0_V.d2 →ₗ[V] MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2) :=
    cap_C2.comp F0_V.d2.ker.subtype
  have hker_cap : F0_V.B2Submodule ≤ LinearMap.ker cap_ker := by
    intro z hz
    simp only [ChainComplex4.B2Submodule, Submodule.mem_comap, LinearMap.mem_range] at hz
    obtain ⟨_, hu⟩ := hz
    have hz0 : z = 0 := Subtype.ext hu.symm
    change cap_ker z = 0
    rw [hz0, map_zero]
  let cap_V : F0_V.H2 →ₗ[V] MultiRecipientCable A_V m (fun r => (s_V r).1 ^ 2) :=
    Submodule.liftQ F0_V.B2Submodule cap_ker hker_cap
  have hcap_V : ∀ ε : Fin m → Bool, cap_V (c_V ε) = E_V ε :=
    fun ε => profileComboLinearMap_single (R := V) E_V ε
  let F_seq : ℕ → ChainComplex4.{u_k, u_k, u_k, u_k, u_k} k := fun _ => F0_k
  let idMap : ∀ n : ℕ, ChainMap4 (F_seq n) (F_seq (n + 1)) := fun _ =>
    { f0 := LinearMap.id, f1 := LinearMap.id, f2 := LinearMap.id, f3 := LinearMap.id
      comm0 := rfl, comm1 := rfl, comm2 := rfl }
  have hmain :=
    integral_cocycles_dvr_modPi_bar45_sewed_2pow_lower_bound
      (V := V) (k := k) (A_V := A_V) (ι_V := Fin 1)
      hquad_closed resV π ι_kV hsec h2_V m s_V b_V t_V hb_sq hcal dA_V hLeib_V
      resA hresA_pi hresA_sec F0_V htf c_V cap_V hcap_V
      0 F_seq F_seq R_red idMap idMap
      (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ h => absurd h (Nat.not_lt_zero _))
  have hfin : Module.Finite k F0_k.H2 := by
    let projH2 : ((Fin m → Bool) → k) →ₗ[k] F0_k.H2 :=
      { toFun := fun f => Submodule.Quotient.mk ⟨f, rfl⟩
        map_add' := fun f g => by rw [← Submodule.Quotient.mk_add]; rfl
        map_smul' := fun c f => by rw [← Submodule.Quotient.mk_smul]; rfl }
    have hsurj_proj : Function.Surjective projH2 := by
      intro q
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨z.1, rfl⟩
    exact Module.Finite.of_surjective projH2 hsurj_proj
  exact ⟨R_red, c_V, hmain.2.1, hmain.2.2.1, @hmain.2.2.2 hfin⟩

/-- **Concrete `DVRPolyAtZero k` Realization of `integral_cocycles_dvr_modPi_bar45_sewed_2pow_lower_bound`**:
instantiates the full integral-cocycle DVR mod-`π` & Bar-`45` dimension lower-bound pipeline over
`V = DVRPolyAtZero k = k[π]_{(π)}` (`π ≠ 0`, `¬ IsUnit π`) with `π`-deformed bivariate polynomial
`F45_V = F45_k + π · T`, nontrivial `π`-torsion-free degree-`+1` cochain module `F0_V.C3 = V`,
and zero uninstantiated hypotheses. -/
theorem concrete_dvr_integral_cocycles_bar45_sewed_2pow_lower_bound.{u}
    {k : Type u} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) (m : ℕ) :
    let resV := dvrEvalZeroRingHom k
    let π : DVRPolyAtZero k := algebraMap (Polynomial k) (DVRPolyAtZero k) Polynomial.X
    let F0_V : ChainComplex4.{u, u, u, u, u} (DVRPolyAtZero k) :=
      { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → DVRPolyAtZero k, C3 := DVRPolyAtZero k
        d0 := 0, d1 := 0, d2 := 0
        d1_comp_d0 := rfl, d2_comp_d1 := rfl }
    let F0_k : ChainComplex4.{u, u, u, u, u} k :=
      { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → k, C3 := k
        d0 := 0, d1 := 0, d2 := 0
        d1_comp_d0 := rfl, d2_comp_d1 := rfl }
    ∃ (R_red : DVRModPiCochainReduction resV π F0_V F0_k)
      (c_V : (Fin m → Bool) → F0_V.H2),
      Function.Injective R_red.h2QuotMap ∧
        LinearIndependent k (fun ε : Fin m → Bool => R_red.h2Map (c_V ε)) ∧
        2 ^ m ≤ Module.finrank k F0_k.H2 := by
  intro resV π
  obtain ⟨hsurj, hker, htf⟩ := dvrPolyAtZero_kernel_and_torsionFree k
  have hres_π : resV π = 0 := (hker π).mpr ⟨1, (mul_one π).symm⟩
  let ι_kV : k →+* DVRPolyAtZero k :=
    (algebraMap (Polynomial k) (DVRPolyAtZero k)).comp Polynomial.C
  have hsec : ∀ c : k, resV (ι_kV c) = c := fun c =>
    (dvrEvalZeroRingHom_algebraMap (Polynomial.C c)).trans Polynomial.eval_C
  let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
  let F45_V : MvPolynomial (Fin 2) (DVRPolyAtZero k) :=
    MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
  have hres_ι_id : resV.comp ι_kV = RingHom.id k := RingHom.ext hsec
  have hFV_red : MvPolynomial.map resV F45_V = F45_k := by
    dsimp only [F45_V]
    rw [map_add, MvPolynomial.map_map, hres_ι_id, MvPolynomial.map_id,
      map_mul, MvPolynomial.map_C, hres_π, MvPolynomial.C_0, zero_mul, add_zero]
  let half_V : QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k)) (0 : MvPolynomial (Fin 2) (DVRPolyAtZero k)) F45_V :=
    QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k)))
  have h2_V : (2 : QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k)) (0 : MvPolynomial (Fin 2) (DVRPolyAtZero k)) F45_V) * half_V = 1 := by
    have h2_kV : (2 : DVRPolyAtZero k) * ι_kV (2⁻¹ : k) = 1 := by
      rw [← map_ofNat ι_kV 2, ← map_mul, mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
    have h2_mv :
        (2 : MvPolynomial (Fin 2) (DVRPolyAtZero k)) * MvPolynomial.C (ι_kV (2⁻¹ : k)) = 1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul, h2_kV, map_one]
    change (2 : QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k)) (0 : MvPolynomial (Fin 2) (DVRPolyAtZero k)) F45_V) *
      QuadExt.ofBase (MvPolynomial.C (ι_kV (2⁻¹ : k))) = 1
    rw [← map_ofNat QuadExt.ofBase 2, ← map_mul, h2_mv, map_one]
  let resA := quadExtZeroMapEqRingHom
    (R₁ := MvPolynomial (Fin 2) (DVRPolyAtZero k)) (R₂ := MvPolynomial (Fin 2) k)
    (t₁ := F45_V) (t₂ := F45_k) (MvPolynomial.map resV) hFV_red
  let algVA : DVRPolyAtZero k →+*
      QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k))
        (0 : MvPolynomial (Fin 2) (DVRPolyAtZero k)) F45_V :=
    algebraMap (DVRPolyAtZero k)
      (QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k))
        (0 : MvPolynomial (Fin 2) (DVRPolyAtZero k)) F45_V)
  have hresA_pi : resA (algVA π) = 0 := by
    refine QuadExt.ext ?_ ?_
    · change MvPolynomial.map resV (MvPolynomial.C π) = 0
      rw [MvPolynomial.map_C, hres_π, MvPolynomial.C_0]
    · change MvPolynomial.map resV 0 = 0
      exact map_zero _
  have hresA_sec : ∀ c : k, resA (algVA (ι_kV c)) = ⟨MvPolynomial.C c, 0⟩ := by
    intro c
    refine QuadExt.ext ?_ ?_
    · change MvPolynomial.map resV (MvPolynomial.C (ι_kV c)) = MvPolynomial.C c
      rw [MvPolynomial.map_C, hsec c]
    · change MvPolynomial.map resV 0 = 0
      exact map_zero _
  exact abstract_zeroDiff_integral_cocycles_dvr_bar45_2pow_lower_bound
    (V := DVRPolyAtZero k) (k := k)
    (A_V := QuadExt (MvPolynomial (Fin 2) (DVRPolyAtZero k))
      (0 : MvPolynomial (Fin 2) (DVRPolyAtZero k)) F45_V)
    hquad_closed resV π ι_kV hsurj hker htf hsec h2_V resA hresA_pi hresA_sec m

end DVRUniversalCoefficientsAndBockstein

/-! ## Section 3: Three-Puncture `(0, 1, ∞)` Two-Cuff Pair-of-Pants Taylor Current Model -/

section TwoCuffPantsTaylorCurrents

/-- Puncture-`1` Taylor coordinate shift ring automorphism `ℤ[u] ≃+* ℤ[v]` (`v = u - 1`, so
`toFun p = p(v + 1)` expands a global polynomial around `z = 1` and `invFun q = q(u - 1)` expresses
a `z = 1` Taylor polynomial in global coordinate `u` around `z = 0`). -/
def taylorAtOneEquiv : Polynomial ℤ ≃+* Polynomial ℤ where
  toFun p := p.comp (Polynomial.X + 1)
  invFun q := q.comp (Polynomial.X - 1)
  left_inv p := by
    dsimp only
    rw [Polynomial.comp_assoc]
    have hcomp : (Polynomial.X + 1 : Polynomial ℤ).comp (Polynomial.X - 1) = Polynomial.X := by
      simp
    rw [hcomp, Polynomial.comp_X]
  right_inv q := by
    dsimp only
    rw [Polynomial.comp_assoc]
    have hcomp : (Polynomial.X - 1 : Polynomial ℤ).comp (Polynomial.X + 1) = Polynomial.X := by
      simp
    rw [hcomp, Polynomial.comp_X]
  map_mul' p₁ p₂ := by simp [Polynomial.mul_comp]
  map_add' p₁ p₂ := by simp [Polynomial.add_comp]

/-- In `z = 1` Taylor coordinates (`v = u - 1`), multiplication by `v + 1` (`X + 1`) corresponds
under `taylorAtOneEquiv.symm` (`v ↦ u - 1`) to global arc multiplication by `u` (`X`). -/
theorem taylorFromOne_mul_X_add_one (q : Polynomial ℤ) :
    taylorAtOneEquiv.symm ((Polynomial.X + 1) * q) =
      Polynomial.X * taylorAtOneEquiv.symm q := by
  change (((Polynomial.X + 1) * q).comp (Polynomial.X - 1)) =
    Polynomial.X * (q.comp (Polynomial.X - 1))
  rw [Polynomial.mul_comp]
  have hX : (Polynomial.X + 1 : Polynomial ℤ).comp (Polynomial.X - 1) = Polynomial.X := by
    simp
  rw [hX]

/-- Translation invariance of the conformal derivation `∂_u = ∂_v` between punctures `z = 1` and
`z = 0`. -/
theorem taylorFromOne_derivative (q : Polynomial ℤ) :
    (taylorAtOneEquiv.symm q).derivative = taylorAtOneEquiv.symm q.derivative := by
  change (q.comp (Polynomial.X - 1)).derivative = q.derivative.comp (Polynomial.X - 1)
  rw [Polynomial.derivative_comp]
  simp

/-- Centerlessness of `𝔰𝔩₂` on `Sl2Gen → Polynomial ℤ`: a polynomial `𝔰𝔩₂`-current `φ` is killed by
all adjoint zero-modes `ad_g` (`g ∈ {E, F, H}`) **if and only if** `φ = 0`. -/
theorem sl2PolyAdjoint_eq_zero_iff (φ : Sl2Gen → Polynomial ℤ) :
    (∀ g h : Sl2Gen, sl2PolyAdjoint g φ h = 0) ↔ φ = 0 := by
  constructor
  · intro had
    have hF : φ .F = 0 := had .E .H
    have hE : φ .E = 0 := neg_eq_zero.mp (had .F .H)
    have hH2 : 2 * φ .H = 0 := had .F .F
    have hpp : φ .H + φ .H = 0 := by linear_combination hH2
    have hH : φ .H = 0 := by
      ext n
      rw [Polynomial.coeff_zero]
      have hc := congrArg (fun p : Polynomial ℤ => p.coeff n) hpp
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
      omega
    funext g
    cases g
    · exact hE
    · exact hF
    · exact hH
  · rintro rfl g h
    cases g <;> cases h <;> simp [sl2PolyAdjoint]

/-- Concrete three-puncture `(0, 1, ∞)` two-cuff pair-of-pants Taylor current module at
`(p, n) = (1, 2)`:
`casimir ∈ ℤ[v]` (conformal weight / Casimir polynomial expanded at `z = 1`),
`cuffZero : Sl2Gen → ℤ[u]` (`𝔰𝔩₂`-current modes expanded in local parameter `u` at `z = 0`), and
`cuffOne : Sl2Gen → ℤ[v]` (`𝔰𝔩₂`-current modes expanded in local parameter `v = u - 1` at `z = 1`). -/
abbrev TwoCuffPantsCurrentModule : Type :=
  Polynomial ℤ × (Sl2Gen → Polynomial ℤ) × (Sl2Gen → Polynomial ℤ)

/-- Global arc coordinate multiplication `u · -` acting on `TwoCuffPantsCurrentModule`:
acts as `u` (`X`) on `cuffZero` at `z = 0` and as `v + 1` (`X + 1`) on `casimir` and `cuffOne`
expanded in local Taylor coordinates `v = u - 1` at `z = 1`. -/
def twoCuffTranslation : TwoCuffPantsCurrentModule →+ TwoCuffPantsCurrentModule where
  toFun m :=
    ((Polynomial.X + 1) * m.1,
      (fun h => Polynomial.X * m.2.1 h,
       fun h => (Polynomial.X + 1) * m.2.2 h))
  map_zero' := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> (funext _; simp)
  map_add' x y := by
    apply Prod.ext
    · exact mul_add (Polynomial.X + 1) x.1 y.1
    · apply Prod.ext
      · funext h; exact mul_add Polynomial.X (x.2.1 h) (y.2.1 h)
      · funext h; exact mul_add (Polynomial.X + 1) (x.2.2 h) (y.2.2 h)

/-- Injectivity of `twoCuffTranslation` across both punctures `z = 0` (`X`) and `z = 1` (`X + 1`). -/
theorem twoCuffTranslation_injective : Function.Injective twoCuffTranslation := by
  have hX_inj : ∀ p : Polynomial ℤ, Polynomial.X * p = 0 → p = 0 := by
    intro p hp
    ext n
    simpa using congrArg (fun f : Polynomial ℤ => f.coeff (n + 1)) hp
  have hX1_inj : ∀ q : Polynomial ℤ, (Polynomial.X + 1) * q = 0 → q = 0 := by
    intro q hq
    have hsymm : taylorAtOneEquiv.symm ((Polynomial.X + 1) * q) = 0 := by
      rw [hq, map_zero]
    rw [taylorFromOne_mul_X_add_one] at hsymm
    have hq' : taylorAtOneEquiv.symm q = 0 := hX_inj _ hsymm
    exact taylorAtOneEquiv.symm.injective (hq'.trans (map_zero _).symm)
  intro x y hxy
  have hsub : twoCuffTranslation (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have h1 : x.1 - y.1 = 0 := hX1_inj _ (congrArg Prod.fst hsub)
  have h21 : x.2.1 - y.2.1 = 0 := by
    funext h
    exact hX_inj _ (congrFun (congrArg (fun p => p.2.1) hsub) h)
  have h22 : x.2.2 - y.2.2 = 0 := by
    funext h
    exact hX1_inj _ (congrFun (congrArg (fun p => p.2.2) hsub) h)
  apply Prod.ext
  · exact sub_eq_zero.mp h1
  · apply Prod.ext
    · exact sub_eq_zero.mp h21
    · exact sub_eq_zero.mp h22

/-- Two-cuff `G₀^{(0)} × G₀^{(1)}` (`𝔰𝔩₂ × 𝔰𝔩₂`) Lie-invariant subgroup of
`TwoCuffPantsCurrentModule`, defined directly by vanishing of all zero-mode adjoint brackets on both
finite cuffs (`z = 0` and `z = 1`). -/
def twoCuffLieInvariants : AddSubgroup TwoCuffPantsCurrentModule where
  carrier := {m |
    (∀ g h : Sl2Gen, sl2PolyAdjoint g m.2.1 h = 0) ∧
      (∀ g h : Sl2Gen, sl2PolyAdjoint g m.2.2 h = 0)}
  zero_mem' := by
    constructor <;> (intro g h; cases g <;> cases h <;> simp [sl2PolyAdjoint])
  add_mem' {x y} hx hy := by
    have had_add : ∀ (g : Sl2Gen) (φ ψ : Sl2Gen → Polynomial ℤ) (h : Sl2Gen),
        sl2PolyAdjoint g (φ + ψ) h = sl2PolyAdjoint g φ h + sl2PolyAdjoint g ψ h := by
      intro g φ ψ h; cases g <;> cases h <;> simp [sl2PolyAdjoint] <;> ring
    refine ⟨fun g h => ?_, fun g h => ?_⟩
    · change sl2PolyAdjoint g (x.2.1 + y.2.1) h = 0
      rw [had_add, hx.1 g h, hy.1 g h, add_zero]
    · change sl2PolyAdjoint g (x.2.2 + y.2.2) h = 0
      rw [had_add, hx.2 g h, hy.2 g h, add_zero]
  neg_mem' {x} hx := by
    have had_neg : ∀ (g : Sl2Gen) (φ : Sl2Gen → Polynomial ℤ) (h : Sl2Gen),
        sl2PolyAdjoint g (-φ) h = -sl2PolyAdjoint g φ h := by
      intro g φ h; cases g <;> cases h <;> simp [sl2PolyAdjoint]
    refine ⟨fun g h => ?_, fun g h => ?_⟩
    · change sl2PolyAdjoint g (-x.2.1) h = 0
      rw [had_neg, hx.1 g h, neg_zero]
    · change sl2PolyAdjoint g (-x.2.2) h = 0
      rw [had_neg, hx.2 g h, neg_zero]

/-- Characterization of the Lie-defined two-cuff invariant subgroup:
`m ∈ twoCuffLieInvariants ↔ m.2.1 = 0 ∧ m.2.2 = 0`. -/
theorem mem_twoCuffLieInvariants_iff (m : TwoCuffPantsCurrentModule) :
    m ∈ twoCuffLieInvariants ↔ m.2.1 = 0 ∧ m.2.2 = 0 := by
  change ((∀ g h : Sl2Gen, sl2PolyAdjoint g m.2.1 h = 0) ∧
      (∀ g h : Sl2Gen, sl2PolyAdjoint g m.2.2 h = 0)) ↔
    m.2.1 = 0 ∧ m.2.2 = 0
  rw [sl2PolyAdjoint_eq_zero_iff, sl2PolyAdjoint_eq_zero_iff]

/-- Outgoing puncture-`∞` two-cuff fusion homomorphism
`twoCuffFusionHom : TwoCuffPantsCurrentModule →+ PantsCurrentModule` translating `z = 1` Taylor
expansions `v = u - 1` into global `u`-coordinates via `taylorAtOneEquiv.symm` and summing the two
finite-cuff currents. -/
def twoCuffFusionHom : TwoCuffPantsCurrentModule →+ PantsCurrentModule where
  toFun m :=
    (taylorAtOneEquiv.symm m.1,
      fun h => m.2.1 h + taylorAtOneEquiv.symm (m.2.2 h))
  map_zero' := by
    apply Prod.ext
    · exact map_zero _
    · funext _; simp
  map_add' x y := by
    apply Prod.ext
    · exact map_add _ x.1 y.1
    · funext h
      change (x.2.1 h + y.2.1 h) + taylorAtOneEquiv.symm (x.2.2 h + y.2.2 h) =
        (x.2.1 h + taylorAtOneEquiv.symm (x.2.2 h)) +
          (y.2.1 h + taylorAtOneEquiv.symm (y.2.2 h))
      rw [map_add]
      abel

/-- Exact additive isomorphism `twoCuffLieInvariants ≃+ pantsG0Invariants` induced by
`twoCuffFusionHom` on the Lie-defined two-cuff `G₀ × G₀`-invariants. -/
def twoCuffLieInvariantsEquiv : twoCuffLieInvariants ≃+ pantsG0Invariants where
  toFun w :=
    ⟨twoCuffFusionHom w.1, by
      obtain ⟨h0, h1⟩ := (mem_twoCuffLieInvariants_iff w.1).mp w.2
      change (fun h => w.1.2.1 h + taylorAtOneEquiv.symm (w.1.2.2 h)) = 0
      rw [h0, h1]
      funext _; simp⟩
  invFun u :=
    ⟨(taylorAtOneEquiv u.1.1, (0, 0)),
      (mem_twoCuffLieInvariants_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv w := by
    obtain ⟨h0, h1⟩ := (mem_twoCuffLieInvariants_iff w.1).mp w.2
    ext1
    apply Prod.ext
    · exact taylorAtOneEquiv.apply_symm_apply w.1.1
    · apply Prod.ext
      · exact h0.symm
      · exact h1.symm
  right_inv u := by
    have hu2 : u.1.2 = 0 := u.2
    ext1
    apply Prod.ext
    · change taylorAtOneEquiv.symm (taylorAtOneEquiv u.1.1) = u.1.1
      exact taylorAtOneEquiv.symm_apply_apply u.1.1
    · funext h
      change (0 : Polynomial ℤ) + taylorAtOneEquiv.symm 0 = u.1.2 h
      rw [hu2, map_zero, add_zero]; rfl
  map_add' x y := Subtype.ext (map_add twoCuffFusionHom x.1 y.1)

/-- Full module-level coupled two-cuff order-`1` current operator `J^g_1` on
`TwoCuffPantsCurrentModule` with cuff residue weights `(w₀, w₁ : ℤ)`, acting by conformal
differentiation `∂_u = ∂_v` of the `𝔰𝔩₂`-adjoint on both cuffs plus weighted Casimir insertion. -/
def twoCuffOrderOneOp (w₀ w₁ : ℤ) (g : Sl2Gen) :
    TwoCuffPantsCurrentModule →+ TwoCuffPantsCurrentModule where
  toFun m :=
    (0,
      (fun h =>
        (if h = g then (w₀ : Polynomial ℤ) * taylorAtOneEquiv.symm m.1 else 0) +
          (sl2PolyAdjoint g m.2.1 h).derivative,
       fun h =>
        (if h = g then (w₁ : Polynomial ℤ) * m.1 else 0) +
          (sl2PolyAdjoint g m.2.2 h).derivative))
  map_zero' := by
    have had0 : ∀ h : Sl2Gen, sl2PolyAdjoint g (0 : Sl2Gen → Polynomial ℤ) h = 0 := by
      intro h; cases g <;> cases h <;> simp [sl2PolyAdjoint]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;>
      · funext h
        change (if h = g then _ else 0) +
          (sl2PolyAdjoint g (0 : Sl2Gen → Polynomial ℤ) h).derivative = 0
        rw [had0 h]
        split_ifs <;> simp
  map_add' x y := by
    have had_add : ∀ (φ ψ : Sl2Gen → Polynomial ℤ) (h : Sl2Gen),
        sl2PolyAdjoint g (φ + ψ) h = sl2PolyAdjoint g φ h + sl2PolyAdjoint g ψ h := by
      intro φ ψ h; cases g <;> cases h <;> simp [sl2PolyAdjoint] <;> ring
    apply Prod.ext
    · simp
    · apply Prod.ext
      · funext h
        change (if h = g then (w₀ : Polynomial ℤ) * taylorAtOneEquiv.symm (x.1 + y.1) else 0) +
          (sl2PolyAdjoint g (x.2.1 + y.2.1) h).derivative =
          ((if h = g then (w₀ : Polynomial ℤ) * taylorAtOneEquiv.symm x.1 else 0) +
            (sl2PolyAdjoint g x.2.1 h).derivative) +
          ((if h = g then (w₀ : Polynomial ℤ) * taylorAtOneEquiv.symm y.1 else 0) +
            (sl2PolyAdjoint g y.2.1 h).derivative)
        rw [map_add, had_add x.2.1 y.2.1 h, Polynomial.derivative_add]
        split_ifs <;> ring
      · funext h
        change (if h = g then (w₁ : Polynomial ℤ) * (x.1 + y.1) else 0) +
          (sl2PolyAdjoint g (x.2.2 + y.2.2) h).derivative =
          ((if h = g then (w₁ : Polynomial ℤ) * x.1 else 0) +
            (sl2PolyAdjoint g x.2.2 h).derivative) +
          ((if h = g then (w₁ : Polynomial ℤ) * y.1 else 0) +
            (sl2PolyAdjoint g y.2.2 h).derivative)
        rw [had_add x.2.2 y.2.2 h, Polynomial.derivative_add]
        split_ifs <;> ring

/-- **Three-Puncture `(0, 1, ∞)` Two-Cuff Pair-of-Pants Current Theorem (`X-positive.tex` §10.5
Lemma `lem:positive-pants`)**:
1. `twoCuffFusionHom` is strictly **non-injective** (relative-cuff gauge modes
   `(-taylorFromOne ψ, ψ)` form a nontrivial kernel, so `TwoCuffPantsCurrentModule` is strictly
   larger than `PantsCurrentModule`), yet intertwines the distinct puncture translations `(X, X + 1)`
   with `pantsCurrentTranslation` and restricts to `twoCuffLieInvariants ≃+ pantsG0Invariants`.
2. For *every* residue-balanced weight split `(w₀, w₁ : ℤ)` with `w₀ + w₁ = 1` (in particular
   `(w₀, w₁) = (2, -1)`, where **both** finite cuffs carry nonzero active order-`1` current weights),
   `graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv` discharges `dI` injectivity,
   `K_M` injectivity, `hdiv` (`K_M w ∈ im dC → w ∈ im dI`), `leadingDerivGradedCokernel`
   injectivity, and `((Sl2Gen → TwoCuffPantsCurrentModule) ⧸ K_M.range) ≃+
   (leadingDerivGradedCokernel dI dC K_M K_M hcomm).range`. -/
theorem twoCuffPants_residueBalanced_discharges_hdiv_and_cokernel_equiv
    (w₀ w₁ : ℤ) (hw_sum : w₀ + w₁ = 1) :
    let dI : twoCuffLieInvariants →+ twoCuffLieInvariants :=
      { toFun := fun w =>
          ⟨twoCuffTranslation w.1, by
            obtain ⟨h0, h1⟩ := (mem_twoCuffLieInvariants_iff w.1).mp w.2
            refine (mem_twoCuffLieInvariants_iff _).mpr ⟨?_, ?_⟩
            · change (fun h => Polynomial.X * w.1.2.1 h) = 0
              rw [h0]; funext _; exact mul_zero _
            · change (fun h => (Polynomial.X + 1) * w.1.2.2 h) = 0
              rw [h1]; funext _; exact mul_zero _⟩
        map_zero' := Subtype.ext (map_zero twoCuffTranslation)
        map_add' := fun x y => Subtype.ext (map_add twoCuffTranslation x.1 y.1) }
    let K_M : twoCuffLieInvariants →+ (Sl2Gen → TwoCuffPantsCurrentModule) :=
      { toFun := fun w g => twoCuffOrderOneOp w₀ w₁ g w.1
        map_zero' := by funext g; exact map_zero (twoCuffOrderOneOp w₀ w₁ g)
        map_add' := fun x y => by funext g; exact map_add (twoCuffOrderOneOp w₀ w₁ g) x.1 y.1 }
    let dC : (Sl2Gen → TwoCuffPantsCurrentModule) →+ (Sl2Gen → TwoCuffPantsCurrentModule) :=
      { toFun := fun f g => twoCuffTranslation (f g)
        map_zero' := by funext _; exact map_zero twoCuffTranslation
        map_add' := fun x y => by funext g; exact map_add twoCuffTranslation (x g) (y g) }
    (∃ m_rel : TwoCuffPantsCurrentModule, m_rel ≠ 0 ∧ twoCuffFusionHom m_rel = 0) ∧
      (∀ m : TwoCuffPantsCurrentModule,
        twoCuffFusionHom (twoCuffTranslation m) =
          pantsCurrentTranslation (twoCuffFusionHom m)) ∧
      Function.Injective dC ∧
      ∃ hcomm : dC.comp K_M = K_M.comp dI,
        Function.Injective dI ∧
          Function.Injective K_M ∧
          (∀ w : twoCuffLieInvariants, K_M w ∈ dC.range → w ∈ dI.range) ∧
          Function.Injective (leadingDerivGradedCokernel dI dC K_M K_M hcomm) ∧
          Nonempty (((Sl2Gen → TwoCuffPantsCurrentModule) ⧸ K_M.range) ≃+
            (leadingDerivGradedCokernel dI dC K_M K_M hcomm).range) := by
  intro dI K_M dC
  have hrel : ∃ m_rel : TwoCuffPantsCurrentModule, m_rel ≠ 0 ∧ twoCuffFusionHom m_rel = 0 := by
    refine ⟨(0, (fun _ => -1, fun _ => 1)), ?_, ?_⟩
    · intro h0
      have h1 := congrFun (congrArg (fun p : TwoCuffPantsCurrentModule => p.2.2) h0) .H
      exact one_ne_zero h1
    · apply Prod.ext
      · exact map_zero _
      · funext h
        change (-1 : Polynomial ℤ) + taylorAtOneEquiv.symm 1 = 0
        rw [map_one]
        ring
  have hΦ_dM : ∀ m : TwoCuffPantsCurrentModule,
      twoCuffFusionHom (twoCuffTranslation m) =
        pantsCurrentTranslation (twoCuffFusionHom m) := by
    intro m
    apply Prod.ext
    · exact taylorFromOne_mul_X_add_one m.1
    · funext h
      change Polynomial.X * m.2.1 h + taylorAtOneEquiv.symm ((Polynomial.X + 1) * m.2.2 h) =
        Polynomial.X * (m.2.1 h + taylorAtOneEquiv.symm (m.2.2 h))
      rw [taylorFromOne_mul_X_add_one (m.2.2 h), mul_add]
  have hdC_inj : Function.Injective dC := by
    intro f₁ f₂ hf
    funext g
    exact twoCuffTranslation_injective (congrFun hf g)
  have hcomm : dC.comp K_M = K_M.comp dI := by
    refine AddMonoidHom.ext (fun w => funext (fun g => ?_))
    obtain ⟨h0, h1⟩ := (mem_twoCuffLieInvariants_iff w.1).mp w.2
    have had0 : ∀ (φ : Sl2Gen → Polynomial ℤ), φ = 0 → ∀ h : Sl2Gen,
        (sl2PolyAdjoint g φ h).derivative = 0 := by
      intro φ hφ h; subst hφ; cases g <;> cases h <;> simp [sl2PolyAdjoint]
    have h0' : ∀ h : Sl2Gen, ((Polynomial.X : Polynomial ℤ) * w.1.2.1 h) = 0 := by
      intro h; rw [h0]; exact mul_zero _
    have h1' : ∀ h : Sl2Gen, ((Polynomial.X + 1 : Polynomial ℤ) * w.1.2.2 h) = 0 := by
      intro h; rw [h1]; exact mul_zero _
    apply Prod.ext
    · change (Polynomial.X + 1 : Polynomial ℤ) * 0 = 0
      exact mul_zero _
    · apply Prod.ext
      · funext h
        change Polynomial.X *
            ((if h = g then (w₀ : Polynomial ℤ) * taylorAtOneEquiv.symm w.1.1 else 0) +
              (sl2PolyAdjoint g w.1.2.1 h).derivative) =
          (if h = g then
            (w₀ : Polynomial ℤ) * taylorAtOneEquiv.symm ((Polynomial.X + 1) * w.1.1)
           else 0) +
            (sl2PolyAdjoint g (fun k => Polynomial.X * w.1.2.1 k) h).derivative
        rw [had0 w.1.2.1 h0 h, had0 _ (funext h0') h, add_zero, add_zero,
          taylorFromOne_mul_X_add_one]
        split_ifs <;> ring
      · funext h
        change (Polynomial.X + 1) *
            ((if h = g then (w₁ : Polynomial ℤ) * w.1.1 else 0) +
              (sl2PolyAdjoint g w.1.2.2 h).derivative) =
          (if h = g then (w₁ : Polynomial ℤ) * ((Polynomial.X + 1) * w.1.1) else 0) +
            (sl2PolyAdjoint g (fun k => (Polynomial.X + 1) * w.1.2.2 k) h).derivative
        rw [had0 w.1.2.2 h1 h, had0 _ (funext h1') h, add_zero, add_zero]
        split_ifs <;> ring
  have hΦ_K : ∀ (w : twoCuffLieInvariants) (g : Sl2Gen),
      twoCuffFusionHom (K_M w g) = pantsCurrentOp 1 g (twoCuffLieInvariantsEquiv w).1 := by
    intro w g
    obtain ⟨h0, h1⟩ := (mem_twoCuffLieInvariants_iff w.1).mp w.2
    have had0 : ∀ (φ : Sl2Gen → Polynomial ℤ), φ = 0 → ∀ h : Sl2Gen,
        (sl2PolyAdjoint g φ h).derivative = 0 := by
      intro φ hφ h; subst hφ; cases g <;> cases h <;> simp [sl2PolyAdjoint]
    apply Prod.ext
    · rw [pantsCurrentOp_fst]
      exact map_zero _
    · funext h
      rw [pantsCurrentOp_succ_snd 0 g (twoCuffLieInvariantsEquiv w).1 h,
        (twoCuffLieInvariantsEquiv w).2]
      have hfst_eq : (twoCuffLieInvariantsEquiv w).1.1 = taylorAtOneEquiv.symm w.1.1 := rfl
      rw [hfst_eq]
      change ((if h = g then (w₀ : Polynomial ℤ) * taylorAtOneEquiv.symm w.1.1 else 0) +
          (sl2PolyAdjoint g w.1.2.1 h).derivative) +
        taylorAtOneEquiv.symm
          ((if h = g then (w₁ : Polynomial ℤ) * w.1.1 else 0) +
            (sl2PolyAdjoint g w.1.2.2 h).derivative) =
        (if h = g then ((0 + 1 : ℕ) : Polynomial ℤ) * taylorAtOneEquiv.symm w.1.1 else 0) +
          (sl2PolyAdjoint g 0 h).derivative
      rw [had0 w.1.2.1 h0 h, had0 w.1.2.2 h1 h, had0 0 rfl h, add_zero, add_zero, add_zero]
      by_cases hhg : h = g
      · subst hhg
        simp only [↓reduceIte, map_mul, map_intCast, Nat.zero_add, Nat.cast_one, one_mul]
        calc
          (w₀ : Polynomial ℤ) * taylorAtOneEquiv.symm w.1.1 +
              (w₁ : Polynomial ℤ) * taylorAtOneEquiv.symm w.1.1
            = ((w₀ + w₁ : ℤ) : Polynomial ℤ) * taylorAtOneEquiv.symm w.1.1 := by
                push_cast; ring
          _ = taylorAtOneEquiv.symm w.1.1 := by rw [hw_sum]; simp
      · simp [hhg]
  obtain ⟨hdI_inj, hKM_inj, hdiv, hrest⟩ :=
    graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv
      twoCuffTranslation twoCuffLieInvariants dI (fun _ => rfl) K_M dC (fun _ _ => rfl) hcomm
      twoCuffFusionHom hΦ_dM twoCuffLieInvariantsEquiv (fun _ => rfl) hΦ_K
  obtain ⟨hcok_inj, hcok_equiv⟩ := hrest hdC_inj
  exact ⟨hrel, hΦ_dM, hdC_inj, ⟨hcomm, hdI_inj, hKM_inj, hdiv, hcok_inj, hcok_equiv⟩⟩

/-- **Sharpness Witness for Residue-Sum Balance (`w₀ + w₁ = 0` Anti-Diagonal Cancellation)**:
when the two cuff residue weights sum to `0` (`w₀ = 1, w₁ = -1`, violating `w₀ + w₁ = 1`),
`K_M` is still injective on `twoCuffLieInvariants`, yet `twoCuffFusionHom ∘ (K_M w) = 0` for
*every* invariant `w ∈ twoCuffLieInvariants` (the anti-diagonal order-`1` currents lie entirely in
`ker(twoCuffFusionHom)` and fail to match `pantsCurrentOp 1`). -/
theorem twoCuffPants_antidiagonal_weights_annihilated_by_fusion :
    let K_anti : twoCuffLieInvariants →+ (Sl2Gen → TwoCuffPantsCurrentModule) :=
      { toFun := fun w g => twoCuffOrderOneOp 1 (-1) g w.1
        map_zero' := by funext g; exact map_zero (twoCuffOrderOneOp 1 (-1) g)
        map_add' := fun x y => by funext g; exact map_add (twoCuffOrderOneOp 1 (-1) g) x.1 y.1 }
    Function.Injective K_anti ∧
      ∀ (w : twoCuffLieInvariants) (g : Sl2Gen), twoCuffFusionHom (K_anti w g) = 0 := by
  intro K_anti
  constructor
  · intro w₁ w₂ hw
    obtain ⟨h10, h11⟩ := (mem_twoCuffLieInvariants_iff w₁.1).mp w₁.2
    obtain ⟨h20, h21⟩ := (mem_twoCuffLieInvariants_iff w₂.1).mp w₂.2
    have hH := congrFun (congrArg (fun p : TwoCuffPantsCurrentModule => p.2.2) (congrFun hw .H)) .H
    have had0 : ∀ (φ : Sl2Gen → Polynomial ℤ), φ = 0 →
        (sl2PolyAdjoint .H φ .H).derivative = 0 := by
      intro φ hφ; subst hφ; simp [sl2PolyAdjoint]
    change ((-1 : ℤ) : Polynomial ℤ) * w₁.1.1 + (sl2PolyAdjoint .H w₁.1.2.2 .H).derivative =
      ((-1 : ℤ) : Polynomial ℤ) * w₂.1.1 + (sl2PolyAdjoint .H w₂.1.2.2 .H).derivative at hH
    rw [had0 w₁.1.2.2 h11, had0 w₂.1.2.2 h21, add_zero, add_zero] at hH
    have hp_eq : w₁.1.1 = w₂.1.1 := by linear_combination -hH
    ext1
    apply Prod.ext
    · exact hp_eq
    · apply Prod.ext
      · exact h10.trans h20.symm
      · exact h11.trans h21.symm
  · intro w g
    obtain ⟨h0, h1⟩ := (mem_twoCuffLieInvariants_iff w.1).mp w.2
    have had0 : ∀ (φ : Sl2Gen → Polynomial ℤ), φ = 0 → ∀ h : Sl2Gen,
        (sl2PolyAdjoint g φ h).derivative = 0 := by
      intro φ hφ h; subst hφ; cases g <;> cases h <;> simp [sl2PolyAdjoint]
    apply Prod.ext
    · exact map_zero _
    · funext h
      change ((if h = g then ((1 : ℤ) : Polynomial ℤ) * taylorAtOneEquiv.symm w.1.1 else 0) +
          (sl2PolyAdjoint g w.1.2.1 h).derivative) +
        taylorAtOneEquiv.symm
          ((if h = g then ((-1 : ℤ) : Polynomial ℤ) * w.1.1 else 0) +
            (sl2PolyAdjoint g w.1.2.2 h).derivative) = 0
      rw [had0 w.1.2.1 h0 h, had0 w.1.2.2 h1 h, add_zero, add_zero]
      by_cases hhg : h = g
      · subst hhg
        simp only [↓reduceIte, map_mul, map_intCast]
        push_cast
        ring
      · simp [hhg]

end TwoCuffPantsTaylorCurrents

end TruthMines.SmoothPoincare4D

end
