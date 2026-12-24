module

public import TruthMines.MorreyAnisotropicDM.Basic
public import TruthMines.MorreyAnisotropicDM.PutinarCertificateData

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the 14-Block Preordering SOS Certificate and Full-4D Calibrated Heat Dissipation

This module bridges the zero-import pure-kernel integer checkers `CertData.all14PSD_ok` and
`CertData.identity660_ok` (`TruthMines.MorreyAnisotropicDM.PutinarCertificateData`) to the full
`ℝ^{2×2}` curl-free 2-jet space:

1. **Trie Evaluation Bridge (`evalTrie`)**: interprets `CertData.IntTrie` structurally over `ℝ`
   without unfolding the merged certificate trie in the elaborator.
2. **Symmetric Diagonally-Dominant PSD Soundness (`checkBlockPSD_quadMat_nonneg`)**: proves that
   every `blk : BlockCert` passing `checkBlockPSD nLcm blk = true` defines a positive semidefinite
   quadratic form on `ℝ^{blk.rDim}` via integer `L Lᵀ` shift plus symmetric diagonal dominance.
3. **Slice Inequality at `X₀₁ + X₁₀ = 0`**: combines all 14 blocks with `identity660_ok` to prove
   pointwise nonnegativity of the calibrated dissipation on the 9-variable curl-free slice for all
   `0 ≤ α ≤ 1` and `3 γ² + 2 α γ + 4 α - 4 ≤ 0`.
4. **Conformal `SO(2)` Half-Angle Lifting (`pointwise_calibrated_dissipation_nonneg`)**: lifts the
   slice inequality to arbitrary `X ∈ ℝ^{2×2}` and arbitrary curl-free 1-jets `(D₁, D₂)` using the
   exact degree-5 conformal rotation invariance of both the Hessian dissipation and all 7 planar
   scalar-Jacobian null Lagrangians.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open TruthMines.MorreyAnisotropicDM.CertData

namespace TruthMines.MorreyAnisotropicDM

/-! ### 1. Second directional derivative and 7 planar scalar-Jacobian null Lagrangians -/

/-- Traceless diagonal shear coordinate `z_r(X) = X₀₀ - X₁₁`. -/
def shearDiag (X : Mat2) : ℝ := X 0 0 - X 1 1

/-- Traceless off-diagonal shear coordinate `z_i(X) = X₀₁ + X₁₀`. -/
def shearOff (X : Mat2) : ℝ := X 0 1 + X 1 0

/-- Symmetric bilinear polarization of `anisoQuad α`. -/
def anisoQuadBilin (α : ℝ) (X V : Mat2) : ℝ :=
  (1 + α) * divTrace X * divTrace V + (1 - α) * curlSkew X * curlSkew V +
    shearDiag X * shearDiag V + shearOff X * shearOff V

/-- Symmetric bilinear polarization of `det` on `ℝ^{2×2}`:
`det(X + t V) = det X + t detBilin X V + t² det V`. -/
def detBilin (X V : Mat2) : ℝ :=
  X 0 0 * V 1 1 + X 1 1 * V 0 0 - X 0 1 * V 1 0 - X 1 0 * V 0 1

/-- Second directional derivative `(d²/dt²)|_{t=0} anisoDM α γ (X + t V)` of `anisoDM α γ`. -/
def anisoDMHessQuad (α γ : ℝ) (X V : Mat2) : ℝ :=
  anisoQuad α X * anisoQuad α V -
    2 * γ * (anisoQuad α X * V.det + anisoQuad α V * X.det) +
    2 * anisoQuadBilin α X V ^ 2 - 4 * γ * anisoQuadBilin α X V * detBilin X V

/-- Curl-free compatibility condition `∂₂ X_{i, 0} = ∂₁ X_{i, 1}` (`i ∈ {0, 1}`) on a matrix
1-jet `(D₁, D₂) = (∂₁ X, ∂₂ X)` arising from `X = A + ∇φ`. -/
def IsCurlFreeJet (D₁ D₂ : Mat2) : Prop :=
  D₂ 0 0 = D₁ 0 1 ∧ D₂ 1 0 = D₁ 1 1

/-- A pair `(Φ, Ψ)` of polynomial scalar functions on `ℝ^{2×2}` together with their exact
directional derivatives `dΦ, dΨ : Mat2 → Mat2 → ℝ`, forming the 2D scalar Jacobian
`dΦ(X)[D₁] dΨ(X)[D₂] - dΦ(X)[D₂] dΨ(X)[D₁]`. -/
structure NullJacPair where
  Φ : Mat2 → ℝ
  dΦ : Mat2 → Mat2 → ℝ
  Ψ : Mat2 → ℝ
  dΨ : Mat2 → Mat2 → ℝ

/-- Evaluation of a 2D scalar Jacobian `∂₁(Φ(X)) ∂₂(Ψ(X)) - ∂₂(Φ(X)) ∂₁(Ψ(X))` on `(X, D₁, D₂)`. -/
def evalNullPair (P : NullJacPair) (X D₁ D₂ : Mat2) : ℝ :=
  P.dΦ X D₁ * P.dΨ X D₂ - P.dΦ X D₂ * P.dΨ X D₁

def d_zr_d2 (X V : Mat2) : ℝ :=
  shearDiag V * divTrace X ^ 2 + 2 * shearDiag X * divTrace X * divTrace V
def d_zi_d2 (X V : Mat2) : ℝ :=
  shearOff V * divTrace X ^ 2 + 2 * shearOff X * divTrace X * divTrace V
def d_zr_w2 (X V : Mat2) : ℝ :=
  shearDiag V * curlSkew X ^ 2 + 2 * shearDiag X * curlSkew X * curlSkew V
def d_zi_w2 (X V : Mat2) : ℝ :=
  shearOff V * curlSkew X ^ 2 + 2 * shearOff X * curlSkew X * curlSkew V
def d_zr_z2 (X V : Mat2) : ℝ :=
  (3 * shearDiag X ^ 2 + shearOff X ^ 2) * shearDiag V +
    2 * shearDiag X * shearOff X * shearOff V
def d_zi_z2 (X V : Mat2) : ℝ :=
  2 * shearDiag X * shearOff X * shearDiag V +
    (shearDiag X ^ 2 + 3 * shearOff X ^ 2) * shearOff V
def d_zr_dw (X V : Mat2) : ℝ :=
  shearDiag V * divTrace X * curlSkew X +
    shearDiag X * divTrace V * curlSkew X +
    shearDiag X * divTrace X * curlSkew V
def d_zi_dw (X V : Mat2) : ℝ :=
  shearOff V * divTrace X * curlSkew X +
    shearOff X * divTrace V * curlSkew X +
    shearOff X * divTrace X * curlSkew V
def d_d3 (X V : Mat2) : ℝ :=
  3 * divTrace X ^ 2 * divTrace V
def d_d_w2 (X V : Mat2) : ℝ :=
  divTrace V * curlSkew X ^ 2 + 2 * divTrace X * curlSkew X * curlSkew V
def d_d_z2 (X V : Mat2) : ℝ :=
  divTrace V * (shearDiag X ^ 2 + shearOff X ^ 2) +
    2 * divTrace X * (shearDiag X * shearDiag V + shearOff X * shearOff V)

/-- The 11 explicit polynomial scalar-Jacobian pairs spanning the 7 `SO(2)`-invariant curl-free
null-Lagrangian calibration generators. -/
def anisoNullPair : Fin 11 → NullJacPair
  | ⟨0, _⟩ => ⟨fun X => shearDiag X * divTrace X ^ 2, d_zr_d2, shearOff, fun _ V => shearOff V⟩
  | ⟨1, _⟩ => ⟨fun X => shearOff X * divTrace X ^ 2, d_zi_d2, shearDiag, fun _ V => shearDiag V⟩
  | ⟨2, _⟩ => ⟨fun X => shearDiag X * curlSkew X ^ 2, d_zr_w2, shearOff, fun _ V => shearOff V⟩
  | ⟨3, _⟩ => ⟨fun X => shearOff X * curlSkew X ^ 2, d_zi_w2, shearDiag, fun _ V => shearDiag V⟩
  | ⟨4, _⟩ => ⟨fun X => shearDiag X * (shearDiag X ^ 2 + shearOff X ^ 2), d_zr_z2,
      shearOff, fun _ V => shearOff V⟩
  | ⟨5, _⟩ => ⟨fun X => shearOff X * (shearDiag X ^ 2 + shearOff X ^ 2), d_zi_z2,
      shearDiag, fun _ V => shearDiag V⟩
  | ⟨6, _⟩ => ⟨fun X => shearDiag X * divTrace X * curlSkew X, d_zr_dw,
      shearDiag, fun _ V => shearDiag V⟩
  | ⟨7, _⟩ => ⟨fun X => shearOff X * divTrace X * curlSkew X, d_zi_dw,
      shearOff, fun _ V => shearOff V⟩
  | ⟨8, _⟩ => ⟨fun X => divTrace X ^ 3, d_d3, curlSkew, fun _ V => curlSkew V⟩
  | ⟨9, _⟩ => ⟨fun X => divTrace X * curlSkew X ^ 2, d_d_w2, curlSkew, fun _ V => curlSkew V⟩
  | ⟨10, _⟩ => ⟨fun X => divTrace X * (shearDiag X ^ 2 + shearOff X ^ 2), d_d_z2,
      curlSkew, fun _ V => curlSkew V⟩

/-- Exact first-order Taylor expansion certifying that `(anisoNullPair r).dΦ X V` and
`(anisoNullPair r).dΨ X V` are the directional derivatives of `Φ` and `Ψ` at `X` along `V`:
specifically, `(d/dt)|_{t=0} Φ(X + t V) = dΦ X V` and `(d/dt)|_{t=0} Ψ(X + t V) = dΨ X V` via
explicit polynomial remainders `Φ(X + t V) - Φ(X) - t dΦ(X, V) = t² R(X, V, t)`. -/
lemma anisoNullPair_taylor (r : Fin 11) (X V : Mat2) :
    (∃ R₁ R₂ : ℝ, ∀ t : ℝ,
      (anisoNullPair r).Φ (X + t • V) =
        (anisoNullPair r).Φ X + t * (anisoNullPair r).dΦ X V + t ^ 2 * R₁ + t ^ 3 * R₂) ∧
    (∀ t : ℝ, (anisoNullPair r).Ψ (X + t • V) =
      (anisoNullPair r).Ψ X + t * (anisoNullPair r).dΨ X V) := by
  fin_cases r
  · refine ⟨⟨2 * shearDiag V * divTrace X * divTrace V + shearDiag X * divTrace V ^ 2,
      shearDiag V * divTrace V ^ 2, fun t => ?_⟩, fun t => ?_⟩ <;>
    (simp only [anisoNullPair, d_zr_d2, shearDiag, shearOff, divTrace, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  · refine ⟨⟨2 * shearOff V * divTrace X * divTrace V + shearOff X * divTrace V ^ 2,
      shearOff V * divTrace V ^ 2, fun t => ?_⟩, fun t => ?_⟩ <;>
    (simp only [anisoNullPair, d_zi_d2, shearDiag, shearOff, divTrace, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  · refine ⟨⟨2 * shearDiag V * curlSkew X * curlSkew V + shearDiag X * curlSkew V ^ 2,
      shearDiag V * curlSkew V ^ 2, fun t => ?_⟩, fun t => ?_⟩ <;>
    (simp only [anisoNullPair, d_zr_w2, shearDiag, shearOff, curlSkew, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  · refine ⟨⟨2 * shearOff V * curlSkew X * curlSkew V + shearOff X * curlSkew V ^ 2,
      shearOff V * curlSkew V ^ 2, fun t => ?_⟩, fun t => ?_⟩ <;>
    (simp only [anisoNullPair, d_zi_w2, shearDiag, shearOff, curlSkew, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  · refine ⟨⟨3 * shearDiag X * shearDiag V ^ 2 + shearDiag X * shearOff V ^ 2 +
        2 * shearDiag V * shearOff X * shearOff V,
      shearDiag V * (shearDiag V ^ 2 + shearOff V ^ 2), fun t => ?_⟩, fun t => ?_⟩ <;>
    (simp only [anisoNullPair, d_zr_z2, shearDiag, shearOff, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  · refine ⟨⟨shearOff X * shearDiag V ^ 2 + 3 * shearOff X * shearOff V ^ 2 +
        2 * shearDiag X * shearDiag V * shearOff V,
      shearOff V * (shearDiag V ^ 2 + shearOff V ^ 2), fun t => ?_⟩, fun t => ?_⟩ <;>
    (simp only [anisoNullPair, d_zi_z2, shearDiag, shearOff, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  · refine ⟨⟨shearDiag V * divTrace V * curlSkew X + shearDiag V * divTrace X * curlSkew V +
        shearDiag X * divTrace V * curlSkew V,
      shearDiag V * divTrace V * curlSkew V, fun t => ?_⟩, fun t => ?_⟩ <;>
    (simp only [anisoNullPair, d_zr_dw, shearDiag, divTrace, curlSkew, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  · refine ⟨⟨shearOff V * divTrace V * curlSkew X + shearOff V * divTrace X * curlSkew V +
        shearOff X * divTrace V * curlSkew V,
      shearOff V * divTrace V * curlSkew V, fun t => ?_⟩, fun t => ?_⟩ <;>
    (simp only [anisoNullPair, d_zi_dw, shearOff, divTrace, curlSkew, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  · refine ⟨⟨3 * divTrace X * divTrace V ^ 2, divTrace V ^ 3, fun t => ?_⟩, fun t => ?_⟩ <;>
    (simp only [anisoNullPair, d_d3, divTrace, curlSkew, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  · refine ⟨⟨2 * divTrace V * curlSkew X * curlSkew V + divTrace X * curlSkew V ^ 2,
      divTrace V * curlSkew V ^ 2, fun t => ?_⟩, fun t => ?_⟩ <;>
    (simp only [anisoNullPair, d_d_w2, divTrace, curlSkew, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  · refine ⟨⟨2 * divTrace V * (shearDiag X * shearDiag V + shearOff X * shearOff V) +
        divTrace X * (shearDiag V ^ 2 + shearOff V ^ 2),
      divTrace V * (shearDiag V ^ 2 + shearOff V ^ 2), fun t => ?_⟩, fun t => ?_⟩ <;>
    (simp only [anisoNullPair, d_d_z2, divTrace, curlSkew, shearDiag, shearOff,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)

/-- Exact quartic Taylor expansion of `anisoDM α γ (X + t • V)` showing that the `t²` coefficient is
`(1 / 2) * anisoDMHessQuad α γ X V`. -/
lemma anisoDM_taylor (α γ : ℝ) (X V : Mat2) :
    ∃ c₁ c₃ c₄ : ℝ, ∀ t : ℝ,
      anisoDM α γ (X + t • V) =
        anisoDM α γ X + c₁ * t + (1 / 2 : ℝ) * anisoDMHessQuad α γ X V * t ^ 2 +
          c₃ * t ^ 3 + c₄ * t ^ 4 := by
  refine ⟨anisoQuadBilin α X V * (anisoQuad α X - 2 * γ * X.det) -
      γ * anisoQuad α X * detBilin X V,
    anisoQuadBilin α X V * (anisoQuad α V - 2 * γ * V.det) -
      γ * anisoQuad α V * detBilin X V,
    anisoDM α γ V, fun t => ?_⟩
  simp only [anisoDM, anisoDMHessQuad, anisoQuad, anisoQuadBilin, detBilin, divTrace, curlSkew,
    shearNormSq, shearDiag, shearOff, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- The 7 `SO(2)`-invariant curl-free null-Lagrangian generators `D₀, …, D₆`. -/
def nullGen (j : Fin 7) (X D₁ D₂ : Mat2) : ℝ :=
  match j with
  | ⟨0, _⟩ => -evalNullPair (anisoNullPair 0) X D₁ D₂ + evalNullPair (anisoNullPair 1) X D₁ D₂
  | ⟨1, _⟩ => -evalNullPair (anisoNullPair 2) X D₁ D₂ + evalNullPair (anisoNullPair 3) X D₁ D₂
  | ⟨2, _⟩ => -evalNullPair (anisoNullPair 4) X D₁ D₂ + evalNullPair (anisoNullPair 5) X D₁ D₂
  | ⟨3, _⟩ => evalNullPair (anisoNullPair 6) X D₁ D₂ + evalNullPair (anisoNullPair 7) X D₁ D₂
  | ⟨4, _⟩ => -evalNullPair (anisoNullPair 8) X D₁ D₂
  | ⟨5, _⟩ => -evalNullPair (anisoNullPair 9) X D₁ D₂
  | ⟨6, _⟩ => -evalNullPair (anisoNullPair 10) X D₁ D₂

/-- Parameter-monomial basis `agMonVal α γ mi` (`mi < 10`). -/
def agMonVal (α γ : ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => γ
  | 2 => γ ^ 2
  | 3 => γ ^ 3
  | 4 => α
  | 5 => α * γ
  | 6 => α * γ ^ 2
  | 7 => α ^ 2
  | 8 => α ^ 2 * γ
  | 9 => α ^ 3
  | _ => 0

/-- Evaluation of a `(mi, coeff)` linear combination against `agMonVal α γ`. -/
def evalAGList (α γ : ℝ) : List (Nat × Int) → ℝ
  | [] => 0
  | (mi, c) :: rest => (c : ℝ) * agMonVal α γ mi + evalAGList α γ rest

/-- Exact rational polynomial multiplier `u_j(α, γ)` (`j ∈ Fin 7`) from `CertData.uHatTerms`. -/
def certMultiplier (α γ : ℝ) (j : Fin 7) : ℝ :=
  evalAGList α γ (getAtPairs uHatTerms j.1) / (sMult : ℝ)

/-- Coefficients `pairCoeff α γ r` (`r ∈ Fin 11`) rewriting `∑_{j=0}^6 u_j D_j` directly as a
11-term linear combination of single 2D scalar Jacobians `evalNullPair (anisoNullPair r)`. -/
def pairCoeff (α γ : ℝ) : Fin 11 → ℝ
  | ⟨0, _⟩ => -certMultiplier α γ 0
  | ⟨1, _⟩ => certMultiplier α γ 0
  | ⟨2, _⟩ => -certMultiplier α γ 1
  | ⟨3, _⟩ => certMultiplier α γ 1
  | ⟨4, _⟩ => -certMultiplier α γ 2
  | ⟨5, _⟩ => certMultiplier α γ 2
  | ⟨6, _⟩ => certMultiplier α γ 3
  | ⟨7, _⟩ => certMultiplier α γ 3
  | ⟨8, _⟩ => -certMultiplier α γ 4
  | ⟨9, _⟩ => -certMultiplier α γ 5
  | ⟨10, _⟩ => -certMultiplier α γ 6

lemma sum_nullGen_eq_sum_nullPair (α γ : ℝ) (X D₁ D₂ : Mat2) :
    (∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂) =
      ∑ r : Fin 11, pairCoeff α γ r * evalNullPair (anisoNullPair r) X D₁ D₂ := by
  have h7 : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  have h11 : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [h7, h11]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, not_false_eq_true, or_self]
  dsimp only [nullGen, pairCoeff]
  ring

/-! ### 2. Structural `IntTrie` evaluation bridge -/

private def decodeBits : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * decodeBits bs
  | true :: bs => 1 + 2 * decodeBits bs

private lemma length_miBits4 {mi : Nat} (hmi : mi < 10) :
    (getAtBits miBits4 mi).length = 4 := by
  interval_cases mi <;> rfl

private lemma decodeBits_miBits4 {mi : Nat} (hmi : mi < 10) :
    decodeBits (getAtBits miBits4 mi) = mi := by
  interval_cases mi <;> rfl

private lemma decodeBits_kiBits7 {ki : Nat} (hki : ki < 66) :
    decodeBits (getAtBits kiBits7 ki) = ki := by
  interval_cases ki <;> rfl

private lemma take4_append_of_len4 {xs ys : List Bool} (h : xs.length = 4) :
    (xs ++ ys).take 4 = xs := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp_all

private lemma drop4_append_of_len4 {xs ys : List Bool} (h : xs.length = 4) :
    (xs ++ ys).drop 4 = ys := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp_all

private def evalTrie (val : List Bool → ℝ) (revPath : List Bool) : IntTrie → ℝ
  | .empty => 0
  | .node v l r =>
    (v : ℝ) * val revPath.reverse +
      evalTrie val (false :: revPath) l +
      evalTrie val (true :: revPath) r

private lemma evalTrie_trieSingle (val : List Bool → ℝ) (bs : List Bool) :
    ∀ (revPath : List Bool) (v : Int),
      evalTrie val revPath (trieSingle bs v) = (v : ℝ) * val (revPath.reverse ++ bs) := by
  induction bs with
  | nil =>
    intro revPath v
    simp [trieSingle, evalTrie]
  | cons b rest ih =>
    intro revPath v
    cases b
    · simp only [trieSingle, evalTrie, Int.cast_zero, zero_mul, zero_add, add_zero]
      rw [ih (false :: revPath) v]
      simp [List.reverse_cons]
    · simp only [trieSingle, evalTrie, Int.cast_zero, zero_mul, zero_add]
      rw [ih (true :: revPath) v]
      simp [List.reverse_cons]

private lemma evalTrie_trieMerge (val : List Bool → ℝ) :
    ∀ (t₁ t₂ : IntTrie) (revPath : List Bool),
      evalTrie val revPath (trieMerge t₁ t₂) =
        evalTrie val revPath t₁ + evalTrie val revPath t₂ := by
  intro t₁
  induction t₁ with
  | empty =>
    intro t₂ revPath
    cases t₂ <;> simp [trieMerge, evalTrie]
  | node v1 l1 r1 ihl ihr =>
    intro t₂ revPath
    cases t₂ with
    | empty => simp [trieMerge, evalTrie]
    | node v2 l2 r2 =>
      simp only [trieMerge, evalTrie, Int.cast_add, ihl l2 _, ihr r2 _]
      ring

private lemma evalTrie_mergePairs (val : List Bool → ℝ) :
    ∀ (ts : List IntTrie),
      ((mergePairs ts).map (evalTrie val [])).sum = (ts.map (evalTrie val [])).sum := by
  intro ts
  match ts with
  | [] => simp [mergePairs]
  | [t] => simp [mergePairs]
  | t1 :: t2 :: rest =>
    simp only [mergePairs, List.map_cons, List.sum_cons]
    rw [evalTrie_trieMerge, evalTrie_mergePairs val rest]
    ring

private lemma evalTrie_foldl (val : List Bool → ℝ) :
    ∀ (ts : List IntTrie) (acc : IntTrie),
      evalTrie val [] (ts.foldl trieMerge acc) =
        evalTrie val [] acc + (ts.map (evalTrie val [])).sum := by
  intro ts
  induction ts with
  | nil => intro acc; simp
  | cons t rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalTrie_trieMerge]
    ring

private lemma evalTrie_mergeAll (val : List Bool → ℝ) :
    ∀ (fuel : Nat) (ts : List IntTrie),
      evalTrie val [] (mergeAll fuel ts) = (ts.map (evalTrie val [])).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro ts
    match ts with
    | [] => simp [mergeAll, evalTrie]
    | [t] => simp [mergeAll]
    | t1 :: t2 :: rest =>
      simp only [mergeAll, List.foldl_cons, List.map_cons, List.sum_cons, evalTrie_foldl,
        evalTrie_trieMerge]
      ring
  | succ fuel ih =>
    intro ts
    match ts with
    | [] => simp [mergeAll, evalTrie]
    | [t] => simp [mergeAll]
    | t1 :: t2 :: rest =>
      change evalTrie val [] (mergeAll fuel (mergePairs (t1 :: t2 :: rest))) = _
      rw [ih, evalTrie_mergePairs]

private lemma evalTrie_eq_zero_of_trieAllZero (val : List Bool → ℝ) :
    ∀ (t : IntTrie) (revPath : List Bool),
      trieAllZero t = true → evalTrie val revPath t = 0 := by
  intro t
  induction t with
  | empty => intro _ _; rfl
  | node v l r ihl ihr =>
    intro revPath h
    unfold trieAllZero at h
    by_cases hv : (v == 0) = true
    · simp only [hv, ↓reduceIte] at h
      have hv0 : v = 0 := beq_iff_eq.mp hv
      by_cases hl : trieAllZero l = true
      · simp only [hl, ↓reduceIte] at h
        simp [evalTrie, hv0, ihl _ hl, ihr _ h]
      · simp only [hl] at h
        contradiction
    · simp only [hv] at h
      contradiction

/-! ### 3. 9-variable curl-free slice monomials and index validity -/

/-- Structural list indexing on `List ℝ` (with `0` default) so `dsimp` reduces lookups without
`DecidableEq` branches. -/
def getAtReal : List ℝ → Nat → ℝ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ n => getAtReal xs n

/-- Spatial curl-free slice monomial basis `jetMonVal` (`ki < 66`). -/
def jetMonVal (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) (ki : Nat) : ℝ :=
  getAtReal
    [zr ^ 2 * p3i ^ 2, zr ^ 2 * p1i * p3i, zr ^ 2 * p1i ^ 2,
     zr ^ 2 * m1i * p3i, zr ^ 2 * m1i * p1i, zr ^ 2 * m1i ^ 2,
     zr ^ 2 * p3r ^ 2, zr ^ 2 * p1r * p3r, zr ^ 2 * p1r ^ 2,
     zr ^ 2 * m1r * p3r, zr ^ 2 * m1r * p1r, zr ^ 2 * m1r ^ 2,
     wv * zr * p3r * p3i, wv * zr * p3r * p1i, wv * zr * p3r * m1i,
     wv * zr * p1r * p3i, wv * zr * p1r * p1i, wv * zr * p1r * m1i,
     wv * zr * m1r * p3i, wv * zr * m1r * p1i, wv * zr * m1r * m1i,
     wv ^ 2 * p3i ^ 2, wv ^ 2 * p1i * p3i, wv ^ 2 * p1i ^ 2,
     wv ^ 2 * m1i * p3i, wv ^ 2 * m1i * p1i, wv ^ 2 * m1i ^ 2,
     wv ^ 2 * p3r ^ 2, wv ^ 2 * p1r * p3r, wv ^ 2 * p1r ^ 2,
     wv ^ 2 * m1r * p3r, wv ^ 2 * m1r * p1r, wv ^ 2 * m1r ^ 2,
     dv * zr * p3i ^ 2, dv * zr * p1i * p3i, dv * zr * p1i ^ 2,
     dv * zr * m1i * p3i, dv * zr * m1i * p1i, dv * zr * m1i ^ 2,
     dv * zr * p3r ^ 2, dv * zr * p1r * p3r, dv * zr * p1r ^ 2,
     dv * zr * m1r * p3r, dv * zr * m1r * p1r, dv * zr * m1r ^ 2,
     dv * wv * p3r * p3i, dv * wv * p3r * p1i, dv * wv * p3r * m1i,
     dv * wv * p1r * p3i, dv * wv * p1r * p1i, dv * wv * p1r * m1i,
     dv * wv * m1r * p3i, dv * wv * m1r * p1i, dv * wv * m1r * m1i,
     dv ^ 2 * p3i ^ 2, dv ^ 2 * p1i * p3i, dv ^ 2 * p1i ^ 2,
     dv ^ 2 * m1i * p3i, dv ^ 2 * m1i * p1i, dv ^ 2 * m1i ^ 2,
     dv ^ 2 * p3r ^ 2, dv ^ 2 * p1r * p3r, dv ^ 2 * p1r ^ 2,
     dv ^ 2 * m1r * p3r, dv ^ 2 * m1r * p1r, dv ^ 2 * m1r ^ 2]
    ki

private def evalBitKey (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) (bs : List Bool) : ℝ :=
  agMonVal α γ (decodeBits (bs.take 4)) *
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (decodeBits (bs.drop 4))

private lemma evalTrie_trieSingleMK (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {mi ki : Nat} (hmi : mi < 10) (hki : ki < 66) (v : Int) :
    evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (trieSingleMK mi ki v) =
      (v : ℝ) * agMonVal α γ mi * jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i ki := by
  unfold trieSingleMK
  rw [evalTrie_trieSingle]
  simp only [List.reverse_nil, List.nil_append, evalBitKey]
  have hlen := length_miBits4 hmi
  rw [take4_append_of_len4 hlen, drop4_append_of_len4 hlen,
    decodeBits_miBits4 hmi, decodeBits_kiBits7 hki, mul_assoc]

/-! ### 4. Symmetric diagonally-dominant PSD soundness (`checkBlockPSD`) -/

private def quadMat (r : Nat) (mRows : List (List Int)) (y : Nat → ℝ) : ℝ :=
  ∑ i ∈ range r, ∑ j ∈ range r, (getAtInt (getAtList mRows i) j : ℝ) * y i * y j

private lemma getAtInt_lt_of_all {xs : List Int} {P : Int → Bool} :
    xs.all P = true → ∀ k < xs.length, P (getAtInt xs k) = true := by
  induction xs with
  | nil => intro _ k hk; simp at hk
  | cons x rest ih =>
    intro hall k hk
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases k with
    | zero => exact hall.1
    | succ k' =>
      simp only [List.length_cons] at hk
      exact ih hall.2 k' (by omega)

private lemma checkSymmPair_sound (i : Nat) (allMRows : List (List Int)) :
    ∀ (row : List Int) (j : Nat),
      checkSymmPair i j allMRows row = true →
        ∀ k < row.length, getAtInt row k = getAtInt (getAtList allMRows (j + k)) i := by
  intro row
  induction row with
  | nil => intro _ _ k hk; simp at hk
  | cons mij rest ih =>
    intro j h k hk
    unfold checkSymmPair at h
    by_cases heq : (mij == getAtInt (getAtList allMRows j) i) = true
    · simp only [heq, ↓reduceIte] at h
      cases k with
      | zero =>
        simp only [getAtInt, Nat.add_zero]
        exact beq_iff_eq.mp heq
      | succ k' =>
        simp only [List.length_cons] at hk
        have hrec := ih (j + 1) h k' (by omega)
        simpa only [getAtInt, show j + 1 + k' = j + (k' + 1) by omega] using hrec
    · simp only [heq] at h
      contradiction

private lemma checkSymmRows_sound (allMRows : List (List Int)) :
    ∀ (rows : List (List Int)) (i : Nat),
      checkSymmRows i allMRows rows = true →
        ∀ a < rows.length, ∀ b < (getAtList rows a).length,
          getAtInt (getAtList rows a) b = getAtInt (getAtList allMRows b) (i + a) := by
  intro rows
  induction rows with
  | nil => intro _ _ a ha; simp at ha
  | cons mRow rest ih =>
    intro i h a ha b hb
    unfold checkSymmRows at h
    by_cases hp : checkSymmPair i 0 allMRows mRow = true
    · simp only [hp, ↓reduceIte] at h
      cases a with
      | zero =>
        simp only [getAtList, Nat.add_zero] at hb ⊢
        simpa using checkSymmPair_sound i allMRows mRow 0 hp b hb
      | succ a' =>
        simp only [List.length_cons] at ha
        simp only [getAtList] at hb ⊢
        have hrec := ih (i + 1) h a' (by omega) b hb
        simpa only [show i + 1 + a' = i + (a' + 1) by omega] using hrec
    · simp only [hp] at h
      contradiction

private lemma dotList_comm : ∀ (u v : List Int), dotList u v = dotList v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [dotList, mul_comm x y, dotList_comm xs ys]

private lemma dotList_eq_sum :
    ∀ (N : Nat) (u v : List Int), u.length ≤ N →
      (dotList u v : ℝ) = ∑ k ∈ range N, (getAtInt u k : ℝ) * (getAtInt v k : ℝ) := by
  intro N
  induction N with
  | zero =>
    intro u v hu
    cases u with
    | nil => cases v <;> simp [dotList]
    | cons _ _ => simp at hu
  | succ N ih =>
    intro u v hu
    cases u with
    | nil =>
      have hz : ∀ k, getAtInt [] k = 0 := fun k => by cases k <;> rfl
      cases v <;> simp [dotList, hz]
    | cons x xs =>
      cases v with
      | nil =>
        have hz : ∀ k, getAtInt [] k = 0 := fun k => by cases k <;> rfl
        simp [dotList, hz]
      | cons y ys =>
        simp only [List.length_cons] at hu
        rw [Finset.sum_range_succ']
        simp only [dotList, getAtInt, Int.cast_add, Int.cast_mul, ih xs ys (by omega)]
        ring

private lemma offDiagAbsSum_eq_sum (scale : Int) (i : Nat) (mRow lRow : List Int) :
    ∀ (mSub : List Int) (lSub : List (List Int)) (cur : Nat),
      mSub.length = lSub.length →
        (offDiagAbsSum scale i cur mRow lRow mSub lSub : ℝ) =
          ∑ t ∈ range mSub.length,
            if i = cur + t then 0
            else |(getAtInt mSub t : ℝ) - (scale : ℝ) * (dotList lRow (getAtList lSub t) : ℝ)| := by
  intro mSub
  induction mSub with
  | nil =>
    intro lSub cur _
    cases lSub <;> simp [offDiagAbsSum]
  | cons mij mRest ih =>
    intro lSub cur hlen
    cases lSub with
    | nil => simp at hlen
    | cons lOther lRest =>
      simp only [List.length_cons] at hlen ⊢
      rw [Finset.sum_range_succ']
      unfold offDiagAbsSum
      have hrec := ih lRest (cur + 1) (by omega)
      have htail : (∑ k ∈ range mRest.length,
          if i = cur + (k + 1) then (0 : ℝ)
          else |(getAtInt (mij :: mRest) (k + 1) : ℝ) -
            (scale : ℝ) * (dotList lRow (getAtList (lOther :: lRest) (k + 1)) : ℝ)|) =
          (offDiagAbsSum scale i (Nat.succ cur) mRow lRow mRest lRest : ℝ) := by
        rw [hrec]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [getAtInt, getAtList, show cur + (k + 1) = cur + 1 + k by omega]
      rw [htail]
      by_cases hic : i = cur
      · simp [hic]
      · have hb : Nat.beq i cur = false := Bool.eq_false_iff.mpr fun h => hic (Nat.beq_eq.mp h)
        have hcast : (Int.ofNat (Int.natAbs (mij - scale * dotList lRow lOther)) : ℝ) =
            |(mij : ℝ) - (scale : ℝ) * (dotList lRow lOther : ℝ)| := by
          have h1 : (Int.ofNat (Int.natAbs (mij - scale * dotList lRow lOther)) : ℝ) =
              (((mij - scale * dotList lRow lOther).natAbs : ℕ) : ℝ) := rfl
          rw [h1, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hic, getAtInt, getAtList,
          Int.cast_add, hcast]
        ring

private lemma checkDiagDomLoop_sound (scale : Int) (allMRows allLRows : List (List Int)) :
    ∀ (mSub lSub : List (List Int)) (i : Nat),
      checkDiagDomLoop scale i allMRows allLRows mSub lSub = true →
        mSub.length = lSub.length ∧
        ∀ t < mSub.length,
          (getAtList mSub t).length = allMRows.length ∧
          (getAtList lSub t).length = allMRows.length ∧
          offDiagAbsSum scale (i + t) 0 (getAtList mSub t) (getAtList lSub t)
              (getAtList mSub t) allLRows ≤
            getAtInt (getAtList mSub t) (i + t) -
              scale * dotList (getAtList lSub t) (getAtList lSub t) := by
  intro mSub
  induction mSub with
  | nil =>
    intro lSub i h
    cases lSub with
    | nil => exact ⟨rfl, fun _ ht => by simp at ht⟩
    | cons _ _ => simp [checkDiagDomLoop] at h
  | cons mRow mRest ih =>
    intro lSub i h
    cases lSub with
    | nil => simp [checkDiagDomLoop] at h
    | cons lRow lRest =>
      unfold checkDiagDomLoop at h
      by_cases hlen_ok : (Nat.beq mRow.length allMRows.length &&
          Nat.beq lRow.length allMRows.length) = true
      · simp only [hlen_ok, ↓reduceIte] at h
        simp only [Bool.and_eq_true, Nat.beq_eq] at hlen_ok
        by_cases hdom : offDiagAbsSum scale i 0 mRow lRow mRow allLRows ≤
            getAtInt mRow i - scale * dotList lRow lRow
        · simp only [hdom, ↓reduceIte] at h
          obtain ⟨hrest_len, hrest⟩ := ih lRest (i + 1) h
          refine ⟨by simp [hrest_len], fun t ht => ?_⟩
          cases t with
          | zero =>
            simpa only [getAtList, Nat.add_zero] using ⟨hlen_ok.1, hlen_ok.2, hdom⟩
          | succ t' =>
            simp only [List.length_cons] at ht
            have hr := hrest t' (by omega)
            simpa only [getAtList, show i + (t' + 1) = i + 1 + t' by omega] using hr
        · simp only [hdom, ↓reduceIte] at h
          contradiction
      · simp only [hlen_ok] at h
        contradiction

private lemma abs_pair_quad_nonneg (e a b : ℝ) :
    0 ≤ |e| * a ^ 2 + |e| * b ^ 2 + 2 * e * a * b := by
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he]
    have : |e| * a ^ 2 + |e| * b ^ 2 + 2 * e * a * b = e * (a + b) ^ 2 := by
      rw [abs_of_nonneg he]; ring
    nlinarith [sq_nonneg (a + b)]
  · rw [abs_of_nonpos he]
    nlinarith [sq_nonneg (a - b)]

private lemma symm_diagDom_quad_nonneg (r : Nat) (E : Nat → Nat → ℝ)
    (hsymm : ∀ i ∈ range r, ∀ j ∈ range r, E i j = E j i)
    (hdom : ∀ i ∈ range r, (∑ j ∈ range r, if i = j then 0 else |E i j|) ≤ E i i)
    (y : Nat → ℝ) :
    0 ≤ ∑ i ∈ range r, ∑ j ∈ range r, E i j * y i * y j := by
  have h2 : 2 * (∑ i ∈ range r, ∑ j ∈ range r, E i j * y i * y j) =
      2 * (∑ i ∈ range r, (E i i - ∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2) +
        ∑ i ∈ range r, ∑ j ∈ range r,
          if i = j then 0 else (|E i j| * y i ^ 2 + |E j i| * y j ^ 2 + 2 * E i j * y i * y j) := by
    have hsplit : ∀ i ∈ range r,
        (∑ j ∈ range r, E i j * y i * y j) =
          E i i * y i ^ 2 + ∑ j ∈ range r, if i = j then 0 else E i j * y i * y j := by
      intro i hi
      have hcongr : (∑ j ∈ range r, E i j * y i * y j) =
          ∑ j ∈ range r, ((if i = j then E i i * y i ^ 2 else 0) +
            (if i = j then 0 else E i j * y i * y j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
      rw [hcongr, Finset.sum_add_distrib]
      simp [hi]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, mul_add]
    have hterm_rhs :
        (∑ i ∈ range r, ∑ j ∈ range r,
          if i = j then 0 else (|E i j| * y i ^ 2 + |E j i| * y j ^ 2 + 2 * E i j * y i * y j)) =
        (∑ i ∈ range r, (∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2) +
        (∑ i ∈ range r, (∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2) +
        2 * ∑ i ∈ range r, ∑ j ∈ range r, if i = j then 0 else E i j * y i * y j := by
      have hsplit3 : ∀ i ∈ range r,
          (∑ j ∈ range r,
            if i = j then 0 else (|E i j| * y i ^ 2 + |E j i| * y j ^ 2 + 2 * E i j * y i * y j)) =
          (∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2 +
          (∑ j ∈ range r, if i = j then 0 else |E j i| * y j ^ 2) +
          2 * ∑ j ∈ range r, if i = j then 0 else E i j * y i * y j := by
        intro i _
        rw [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]; ring
      rw [Finset.sum_congr rfl hsplit3, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have hswap : (∑ i ∈ range r, ∑ j ∈ range r, if i = j then 0 else |E j i| * y j ^ 2) =
          ∑ j ∈ range r, (∑ i ∈ range r, if j = i then 0 else |E j i|) * y j ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
      rw [hswap]
    rw [hterm_rhs]
    have hsub : 2 * (∑ i ∈ range r, (E i i - ∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2) =
        2 * (∑ i ∈ range r, E i i * y i ^ 2) -
          2 * (∑ i ∈ range r, (∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hnn1 : 0 ≤ ∑ i ∈ range r,
      (E i i - ∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (hdom i hi)) (sq_nonneg _)
  have hnn2 : 0 ≤ ∑ i ∈ range r, ∑ j ∈ range r,
      if i = j then 0 else (|E i j| * y i ^ 2 + |E j i| * y j ^ 2 + 2 * E i j * y i * y j) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      rw [hsymm j hj i hi]
      exact abs_pair_quad_nonneg (E i j) (y i) (y j)
  linarith

private lemma checkBlockPSD_quadMat_nonneg {scale : Int} (hscale : 0 ≤ scale) {blk : BlockCert}
    (hpsd : checkBlockPSD scale blk = true) (y : Nat → ℝ) :
    0 ≤ quadMat blk.rDim blk.mRows y := by
  unfold checkBlockPSD at hpsd
  simp only [Bool.and_eq_true, Nat.beq_eq] at hpsd
  rcases hpsd with ⟨⟨⟨⟨⟨⟨⟨hm_len, hl_len⟩, _⟩, _⟩, _⟩, _⟩, hsymm_b⟩, hdom_b⟩
  obtain ⟨_, hloop⟩ := checkDiagDomLoop_sound scale blk.mRows blk.lRows blk.mRows blk.lRows 0 hdom_b
  let E : Nat → Nat → ℝ := fun i j =>
    (getAtInt (getAtList blk.mRows i) j : ℝ) -
      (scale : ℝ) * (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ)
  have hsymm_M : ∀ i ∈ range blk.rDim, ∀ j ∈ range blk.rDim,
      getAtInt (getAtList blk.mRows i) j = getAtInt (getAtList blk.mRows j) i := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    have hrow_len : (getAtList blk.mRows i).length = blk.rDim := by
      have h := (hloop i (by omega)).1
      omega
    simpa using checkSymmRows_sound blk.mRows blk.mRows 0 hsymm_b i (by omega) j (by omega)
  have hsymm_E : ∀ i ∈ range blk.rDim, ∀ j ∈ range blk.rDim, E i j = E j i := by
    intro i hi j hj
    dsimp [E]
    rw [hsymm_M i hi j hj, dotList_comm]
  have hdom_E : ∀ i ∈ range blk.rDim,
      (∑ j ∈ range blk.rDim, if i = j then 0 else |E i j|) ≤ E i i := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨hm_i_len, _, hdom_i⟩ := hloop i (by omega)
    simp only [Nat.zero_add] at hdom_i
    have hdom_r : (offDiagAbsSum scale i 0 (getAtList blk.mRows i) (getAtList blk.lRows i)
        (getAtList blk.mRows i) blk.lRows : ℝ) ≤ E i i := by
      dsimp [E]
      exact_mod_cast hdom_i
    have hoff_eq := offDiagAbsSum_eq_sum scale i (getAtList blk.mRows i) (getAtList blk.lRows i)
      (getAtList blk.mRows i) blk.lRows 0 (by omega)
    have hr_eq : (getAtList blk.mRows i).length = blk.rDim := by omega
    rw [hr_eq] at hoff_eq
    simp only [Nat.zero_add] at hoff_eq
    rwa [hoff_eq] at hdom_r
  have hE_nn := symm_diagDom_quad_nonneg blk.rDim E hsymm_E hdom_E y
  have hL_nn : 0 ≤ ∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
      (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ) * y i * y j := by
    have hrewrite : (∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
        (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ) * y i * y j) =
        ∑ k ∈ range blk.rDim,
          (∑ i ∈ range blk.rDim, (getAtInt (getAtList blk.lRows i) k : ℝ) * y i) ^ 2 := by
      have hdot_ij : ∀ i ∈ range blk.rDim, ∀ j ∈ range blk.rDim,
          (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ) * y i * y j =
            ∑ k ∈ range blk.rDim,
              ((getAtInt (getAtList blk.lRows i) k : ℝ) * y i) *
                ((getAtInt (getAtList blk.lRows j) k : ℝ) * y j) := by
        intro i hi j _
        rw [Finset.mem_range] at hi
        have hli_len : (getAtList blk.lRows i).length ≤ blk.rDim := by
          have h := (hloop i (by omega)).2.1
          omega
        rw [dotList_eq_sum blk.rDim _ _ hli_len, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      calc (∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
            (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ) * y i * y j)
          = ∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim, ∑ k ∈ range blk.rDim,
              ((getAtInt (getAtList blk.lRows i) k : ℝ) * y i) *
                ((getAtInt (getAtList blk.lRows j) k : ℝ) * y j) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hdot_ij i hi j hj
        _ = ∑ i ∈ range blk.rDim, ∑ k ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
              ((getAtInt (getAtList blk.lRows i) k : ℝ) * y i) *
                ((getAtInt (getAtList blk.lRows j) k : ℝ) * y j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k ∈ range blk.rDim, ∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
              ((getAtInt (getAtList blk.lRows i) k : ℝ) * y i) *
                ((getAtInt (getAtList blk.lRows j) k : ℝ) * y j) := Finset.sum_comm
        _ = ∑ k ∈ range blk.rDim,
              (∑ i ∈ range blk.rDim, (getAtInt (getAtList blk.lRows i) k : ℝ) * y i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hrewrite]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdecomp : quadMat blk.rDim blk.mRows y =
      (∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim, E i j * y i * y j) +
        (scale : ℝ) * (∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
          (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ) * y i * y j) := by
    unfold quadMat
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp [E]; ring
  rw [hdecomp]
  have hsc_r : (0 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  exact add_nonneg hE_nn (mul_nonneg hsc_r hL_nn)

/-! ### 5. Factorization of `blockTrie` and slice nonnegativity at `X₀₁ + X₁₀ = 0` -/

private def getAtGrp : List (List (List Int)) → Nat → List (List Int)
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, Nat.succ n => getAtGrp xs n

private def bEvenVec (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) (i : Nat) : ℝ :=
  getAtReal
    [dv * m1r, dv * p1r, dv * p3r, zr * m1r, zr * p1r, zr * p3r, wv * m1i, wv * p1i, wv * p3i]
    i

private def bOddVec (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) (i : Nat) : ℝ :=
  getAtReal
    [dv * m1i, dv * p1i, dv * p3i, zr * m1i, zr * p1i, zr * p3i, wv * m1r, wv * p1r, wv * p3r]
    i

private lemma bEvMon_lt66 : ∀ r ∈ bEvMon, ∀ k ∈ r, k < 66 := by decide
private lemma bOdMon_lt66 : ∀ r ∈ bOdMon, ∀ k ∈ r, k < 66 := by decide

private lemma bEvMon_entry_lt66 {i1 i2 : Nat} (h1 : i1 < 9) (h2 : i2 < 9) :
    getAtNat (getAtNatList bEvMon i1) i2 < 66 := by
  interval_cases i1 <;> interval_cases i2 <;> decide

private lemma bOdMon_entry_lt66 {i1 i2 : Nat} (h1 : i1 < 9) (h2 : i2 < 9) :
    getAtNat (getAtNatList bOdMon i1) i2 < 66 := by
  interval_cases i1 <;> interval_cases i2 <;> decide

private lemma jetMonVal_bEvMon_lt3 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1 : i1 < 3) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bEvMon i1) i2) =
      bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bEvMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bEvenVec]; ring)

private lemma jetMonVal_bEvMon_3_6 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1a : 3 ≤ i1) (h1b : i1 < 6) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bEvMon i1) i2) =
      bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bEvMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bEvenVec]; ring)

private lemma jetMonVal_bEvMon_6_9 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1a : 6 ≤ i1) (h1b : i1 < 9) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bEvMon i1) i2) =
      bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bEvMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bEvenVec]; ring)

private lemma jetMonVal_bEvMon (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1 : i1 < 9) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bEvMon i1) i2) =
      bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  by_cases h3 : i1 < 3
  · exact jetMonVal_bEvMon_lt3 dv wv zr m1r p1r p3r m1i p1i p3i h3 h2
  · by_cases h6 : i1 < 6
    · exact jetMonVal_bEvMon_3_6 dv wv zr m1r p1r p3r m1i p1i p3i (by omega) h6 h2
    · exact jetMonVal_bEvMon_6_9 dv wv zr m1r p1r p3r m1i p1i p3i (by omega) h1 h2

private lemma jetMonVal_bOdMon_lt3 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1 : i1 < 3) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bOdMon i1) i2) =
      bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bOdMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bOddVec]; ring)

private lemma jetMonVal_bOdMon_3_6 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1a : 3 ≤ i1) (h1b : i1 < 6) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bOdMon i1) i2) =
      bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bOdMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bOddVec]; ring)

private lemma jetMonVal_bOdMon_6_9 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1a : 6 ≤ i1) (h1b : i1 < 9) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bOdMon i1) i2) =
      bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bOdMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bOddVec]; ring)

private lemma jetMonVal_bOdMon (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1 : i1 < 9) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bOdMon i1) i2) =
      bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  by_cases h3 : i1 < 3
  · exact jetMonVal_bOdMon_lt3 dv wv zr m1r p1r p3r m1i p1i p3i h3 h2
  · by_cases h6 : i1 < 6
    · exact jetMonVal_bOdMon_3_6 dv wv zr m1r p1r p3r m1i p1i p3i (by omega) h6 h2
    · exact jetMonVal_bOdMon_6_9 dv wv zr m1r p1r p3r m1i p1i p3i (by omega) h1 h2

private def checkAllTermIndices : Bool :=
  hessTerms.all (fun (mi, ki, _) => decide (mi < 10) && decide (ki < 66)) &&
  genTerms.all (fun gt => gt.all (fun (ki, _) => decide (ki < 66))) &&
  uHatTerms.all (fun ut => ut.all (fun (mi, _) => decide (mi < 10))) &&
  allBlocks.all (fun blk =>
    blk.agSlotGrid.all (fun row => row.all (fun wl => wl.all (fun (mi, _) => decide (mi < 10)))))

private lemma allTermIndices_ok : checkAllTermIndices = true := by decide

private lemma evalTrie_slotTries (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {ki : Nat} (hki : ki < 66) (qVal : Int) (wList : List (Nat × Int))
    (hw : ∀ p ∈ wList, p.1 < 10) :
    evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (slotTries ki qVal wList) =
      (qVal : ℝ) * evalAGList α γ wList * jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i ki := by
  unfold slotTries
  rw [evalTrie_mergeAll]
  induction wList with
  | nil => simp [evalAGList]
  | cons p rest ih =>
    rcases p with ⟨mi, w8⟩
    simp only [List.map_cons, List.sum_cons, evalAGList]
    have hmi : mi < 10 := hw (mi, w8) (by simp)
    rw [evalTrie_trieSingleMK _ _ _ _ _ _ _ _ _ _ _ hmi hki (w8 * qVal),
      ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))]
    push_cast
    ring

private lemma dotList_matVec_eq_sum :
    ∀ (mRows : List (List Int)) (u : List Int) (v : List Int) (r : Nat),
      mRows.length = r →
      (∀ a < r, (getAtList mRows a).length ≤ r) →
      u.length ≤ mRows.length →
      (dotList u (matVec mRows v) : ℝ) =
        ∑ a ∈ range r, ∑ b ∈ range r,
          (getAtInt (getAtList mRows a) b : ℝ) * (getAtInt u a : ℝ) * (getAtInt v b : ℝ) := by
  intro mRows u v r hmr hrow hu
  have h1 : ∀ (rows : List (List Int)) (w : List Int),
      w.length ≤ rows.length →
      (dotList w (matVec rows v) : ℝ) =
        ∑ a ∈ range rows.length, (getAtInt w a : ℝ) * (dotList (getAtList rows a) v : ℝ) := by
    intro rows
    induction rows with
    | nil =>
      intro w hw
      cases w with
      | nil => simp [dotList]
      | cons _ _ => simp at hw
    | cons r0 rRest ih =>
      intro w hw
      cases w with
      | nil =>
        have hz : ∀ k, getAtInt [] k = 0 := fun k => by cases k <;> rfl
        simp [dotList, hz]
      | cons x xs =>
        simp only [List.length_cons] at hw ⊢
        have hstep : (dotList (x :: xs) (matVec (r0 :: rRest) v) : ℝ) =
            (x : ℝ) * (dotList r0 v : ℝ) + (dotList xs (matVec rRest v) : ℝ) := by
          change ((x * dotList r0 v + dotList xs (matVec rRest v) : Int) : ℝ) = _
          push_cast; rfl
        rw [hstep, ih xs (by omega), Finset.sum_range_succ']
        simp only [getAtInt, getAtList]
        ring
  rw [h1 mRows u hu, hmr]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [dotList_eq_sum r (getAtList mRows a) v (hrow a ha), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

private lemma evalTrie_cols2Tries (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (bMonRow : List Nat) (wList : List (Nat × Int)) (vCol1 : List Int)
    (hw : ∀ p ∈ wList, p.1 < 10) :
    ∀ (mvSub : List (List Int)) (i2 : Nat),
      (∀ t < mvSub.length, getAtNat bMonRow (i2 + t) < 66) →
      ((cols2Tries bMonRow wList vCol1 i2 mvSub).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
        evalAGList α γ wList *
          ∑ t ∈ range mvSub.length,
            (dotList vCol1 (getAtList mvSub t) : ℝ) *
              jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow (i2 + t)) := by
  intro mvSub
  induction mvSub with
  | nil => intro _ _; simp [cols2Tries]
  | cons mvCol2 mvRest ih =>
    intro i2 hb
    simp only [cols2Tries, List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ']
    have hrec := ih (i2 + 1) (fun t ht => by
      have h := hb (t + 1) (by simp [List.length_cons]; omega)
      simpa only [show i2 + (t + 1) = i2 + 1 + t by omega] using h)
    have htail : (∑ k ∈ range mvRest.length,
        (dotList vCol1 (getAtList (mvCol2 :: mvRest) (k + 1)) : ℝ) *
          jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow (i2 + (k + 1)))) =
        ∑ k ∈ range mvRest.length,
          (dotList vCol1 (getAtList mvRest k) : ℝ) *
            jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow (i2 + 1 + k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [getAtList, show i2 + (k + 1) = i2 + 1 + k by omega]
    rw [hrec, htail]
    have hki0 : getAtNat bMonRow i2 < 66 := by
      simpa using hb 0 (by simp)
    by_cases hq : (dotList vCol1 mvCol2 == 0) = true
    · have hq0 : dotList vCol1 mvCol2 = 0 := beq_iff_eq.mp hq
      simp [evalTrie, getAtList, hq0]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, getAtList, Nat.add_zero]
      rw [evalTrie_slotTries _ _ _ _ _ _ _ _ _ _ _ hki0 _ _ hw]
      ring

private lemma getAtList_map_matVec (mRows : List (List Int)) :
    ∀ (grp : List (List Int)) (t : Nat),
      t < grp.length →
      getAtList (grp.map (fun vc => matVec mRows vc)) t = matVec mRows (getAtList grp t) := by
  intro grp
  induction grp with
  | nil => intro t ht; simp at ht
  | cons c rest ih =>
    intro t ht
    cases t with
    | zero => rfl
    | succ t' =>
      simp only [List.length_cons] at ht
      exact ih t' (by omega)

private lemma getAtGrp_map (mRows : List (List Int)) :
    ∀ (grps : List (List (List Int))) (m : Nat),
      m < grps.length →
      getAtGrp (grps.map (fun grp => grp.map (fun vc => matVec mRows vc))) m =
        (getAtGrp grps m).map (fun vc => matVec mRows vc) := by
  intro grps
  induction grps with
  | nil => intro m hm; simp at hm
  | cons g rest ih =>
    intro m hm
    cases m with
    | zero => rfl
    | succ m' =>
      simp only [List.length_cons] at hm
      exact ih m' (by omega)

private lemma evalTrie_groups2Tries (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (bMonRow : List Nat) (wRow : List (List (Nat × Int))) (vCol1 : List Int)
    (hb : ∀ i2 < 9, getAtNat bMonRow i2 < 66)
    (hw_idx : ∀ m2 < wRow.length, ∀ p ∈ getAtPairs wRow m2, p.1 < 10) :
    ∀ (mvSub : List (List (List Int))) (m2 : Nat),
      m2 + mvSub.length ≤ wRow.length →
      (∀ s < mvSub.length, (getAtGrp mvSub s).length = 9) →
      ((groups2Tries bMonRow wRow vCol1 m2 mvSub).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
        ∑ s ∈ range mvSub.length,
          evalAGList α γ (getAtPairs wRow (m2 + s)) *
            ∑ i2 ∈ range 9,
              (dotList vCol1 (getAtList (getAtGrp mvSub s) i2) : ℝ) *
                jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow i2) := by
  intro mvSub
  induction mvSub with
  | nil => intro _ _ _; simp [groups2Tries]
  | cons mvGrp2 mvRest ih =>
    intro m2 hmlen h9
    simp only [groups2Tries, List.map_cons, List.sum_cons, List.length_cons, evalTrie_mergeAll]
    rw [Finset.sum_range_succ']
    have h9_0 : mvGrp2.length = 9 := h9 0 (by simp)
    have hw0 : ∀ p ∈ getAtPairs wRow m2, p.1 < 10 :=
      hw_idx m2 (by simp [List.length_cons] at hmlen; omega)
    rw [evalTrie_cols2Tries _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw0 mvGrp2 0
      (fun t ht => by rw [h9_0] at ht; simpa using hb t ht)]
    rw [h9_0]
    simp only [Nat.zero_add, Nat.add_zero]
    have hrec := ih (m2 + 1) (by simp [List.length_cons] at hmlen; omega)
      (fun s hs => h9 (s + 1) (by simp [List.length_cons]; omega))
    rw [hrec]
    have htail : (∑ k ∈ range mvRest.length,
        evalAGList α γ (getAtPairs wRow (m2 + (k + 1))) *
          ∑ i2 ∈ range 9,
            (dotList vCol1 (getAtList (getAtGrp (mvGrp2 :: mvRest) (k + 1)) i2) : ℝ) *
              jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow i2)) =
        ∑ k ∈ range mvRest.length,
          evalAGList α γ (getAtPairs wRow (m2 + 1 + k)) *
            ∑ i2 ∈ range 9,
              (dotList vCol1 (getAtList (getAtGrp mvRest k) i2) : ℝ) *
                jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow i2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [getAtGrp, show m2 + (k + 1) = m2 + 1 + k by omega]
    rw [htail, getAtGrp]
    ring

private lemma evalTrie_cols1Tries (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (bMon : List (List Nat)) (wRow : List (List (Nat × Int)))
    (mvGroups : List (List (List Int)))
    (hb : ∀ i1 < 9, ∀ i2 < 9, getAtNat (getAtNatList bMon i1) i2 < 66)
    (hw_len : mvGroups.length ≤ wRow.length)
    (hw_idx : ∀ m2 < wRow.length, ∀ p ∈ getAtPairs wRow m2, p.1 < 10)
    (hmv9 : ∀ m2 < mvGroups.length, (getAtGrp mvGroups m2).length = 9) :
    ∀ (vSub : List (List Int)) (i1 : Nat),
      i1 + vSub.length ≤ 9 →
      ((cols1Tries bMon wRow mvGroups i1 vSub).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
        ∑ t ∈ range vSub.length,
          ∑ m2 ∈ range mvGroups.length,
            evalAGList α γ (getAtPairs wRow m2) *
              ∑ i2 ∈ range 9,
                (dotList (getAtList vSub t) (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                  jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                    (getAtNat (getAtNatList bMon (i1 + t)) i2) := by
  intro vSub
  induction vSub with
  | nil => intro _ _; simp [cols1Tries]
  | cons vCol1 vRest ih =>
    intro i1 hi1
    simp only [cols1Tries, List.map_cons, List.sum_cons, List.length_cons, evalTrie_mergeAll]
    rw [Finset.sum_range_succ']
    have hi1_lt : i1 < 9 := by simp [List.length_cons] at hi1; omega
    rw [evalTrie_groups2Tries _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hb i1 hi1_lt) hw_idx mvGroups 0
      (by omega) hmv9]
    simp only [Nat.zero_add, Nat.add_zero]
    have hrec := ih (i1 + 1) (by simp [List.length_cons] at hi1; omega)
    rw [hrec]
    have htail : (∑ k ∈ range vRest.length,
        ∑ m2 ∈ range mvGroups.length,
          evalAGList α γ (getAtPairs wRow m2) *
            ∑ i2 ∈ range 9,
              (dotList (getAtList (vCol1 :: vRest) (k + 1)) (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                  (getAtNat (getAtNatList bMon (i1 + (k + 1))) i2)) =
        ∑ k ∈ range vRest.length,
          ∑ m2 ∈ range mvGroups.length,
            evalAGList α γ (getAtPairs wRow m2) *
              ∑ i2 ∈ range 9,
                (dotList (getAtList vRest k) (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                  jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                    (getAtNat (getAtNatList bMon (i1 + 1 + k)) i2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [getAtList, show i1 + (k + 1) = i1 + 1 + k by omega]
    rw [htail, getAtList]
    ring

private lemma evalTrie_groups1Tries (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (bMon : List (List Nat)) (agSlotGrid : List (List (List (Nat × Int))))
    (mvGroups : List (List (List Int)))
    (hb : ∀ i1 < 9, ∀ i2 < 9, getAtNat (getAtNatList bMon i1) i2 < 66)
    (hgrid_row : ∀ m1 < agSlotGrid.length, mvGroups.length ≤ (getAtGrid agSlotGrid m1).length)
    (hgrid_idx : ∀ m1 < agSlotGrid.length, ∀ m2 < (getAtGrid agSlotGrid m1).length,
      ∀ p ∈ getAtPairs (getAtGrid agSlotGrid m1) m2, p.1 < 10)
    (hmv9 : ∀ m2 < mvGroups.length, (getAtGrp mvGroups m2).length = 9) :
    ∀ (vGrpsSub : List (List (List Int))) (m1 : Nat),
      m1 + vGrpsSub.length ≤ agSlotGrid.length →
      (∀ s < vGrpsSub.length, (getAtGrp vGrpsSub s).length = 9) →
      ((groups1Tries bMon agSlotGrid mvGroups m1 vGrpsSub).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
        ∑ s ∈ range vGrpsSub.length,
          ∑ i1 ∈ range 9,
            ∑ m2 ∈ range mvGroups.length,
              evalAGList α γ (getAtPairs (getAtGrid agSlotGrid (m1 + s)) m2) *
                ∑ i2 ∈ range 9,
                  (dotList (getAtList (getAtGrp vGrpsSub s) i1)
                    (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                      (getAtNat (getAtNatList bMon i1) i2) := by
  intro vGrpsSub
  induction vGrpsSub with
  | nil => intro _ _ _; simp [groups1Tries]
  | cons vGrp1 vGrpsRest ih =>
    intro m1 hm1 hv9
    simp only [groups1Tries, List.map_cons, List.sum_cons, List.length_cons, evalTrie_mergeAll]
    rw [Finset.sum_range_succ']
    have hm1_lt : m1 < agSlotGrid.length := by simp [List.length_cons] at hm1; omega
    have hv9_0 : vGrp1.length = 9 := hv9 0 (by simp)
    rw [evalTrie_cols1Tries _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb
      (hgrid_row m1 hm1_lt) (hgrid_idx m1 hm1_lt) hmv9 vGrp1 0 (by omega)]
    rw [hv9_0]
    simp only [Nat.zero_add, Nat.add_zero]
    have hrec := ih (m1 + 1) (by simp [List.length_cons] at hm1; omega)
      (fun s hs => hv9 (s + 1) (by simp [List.length_cons]; omega))
    rw [hrec]
    have htail : (∑ k ∈ range vGrpsRest.length,
        ∑ i1 ∈ range 9,
          ∑ m2 ∈ range mvGroups.length,
            evalAGList α γ (getAtPairs (getAtGrid agSlotGrid (m1 + (k + 1))) m2) *
              ∑ i2 ∈ range 9,
                (dotList (getAtList (getAtGrp (vGrp1 :: vGrpsRest) (k + 1)) i1)
                  (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                  jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                    (getAtNat (getAtNatList bMon i1) i2)) =
        ∑ k ∈ range vGrpsRest.length,
          ∑ i1 ∈ range 9,
            ∑ m2 ∈ range mvGroups.length,
              evalAGList α γ (getAtPairs (getAtGrid agSlotGrid (m1 + 1 + k)) m2) *
                ∑ i2 ∈ range 9,
                  (dotList (getAtList (getAtGrp vGrpsRest k) i1)
                    (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                      (getAtNat (getAtNatList bMon i1) i2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [getAtGrp, show m1 + (k + 1) = m1 + 1 + k by omega]
    rw [htail, getAtGrp]
    ring

private lemma all_list_getAtGrp {α' : Type} (P : α' → Bool) (d : α') :
    ∀ (xs : List α'), xs.all P = true →
      ∀ k < xs.length, P (match xs, k with
        | [], _ => d
        | x :: _, 0 => x
        | _ :: rest, n + 1 => (List.getD rest n d)) = true := by
  intro xs
  induction xs with
  | nil => intro _ k hk; simp at hk
  | cons x rest ih =>
    intro hall k hk
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases k with
    | zero => exact hall.1
    | succ n =>
      simp only [List.length_cons] at hk
      have h := ih hall.2 n (by omega)
      cases rest with
      | nil => simp at hk
      | cons y ys =>
        cases n <;> simpa [List.getD] using h

private lemma list_all_at_grp :
    ∀ (grps : List (List (List Int))) (P : List (List Int) → Bool),
      grps.all P = true → ∀ m < grps.length, P (getAtGrp grps m) = true := by
  intro grps P
  induction grps with
  | nil => intro _ m hm; simp at hm
  | cons g rest ih =>
    intro hall m hm
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases m with
    | zero => exact hall.1
    | succ m' =>
      simp only [List.length_cons] at hm
      exact ih hall.2 m' (by omega)

private lemma list_all_at_list :
    ∀ (cols : List (List Int)) (P : List Int → Bool),
      cols.all P = true → ∀ i < cols.length, P (getAtList cols i) = true := by
  intro cols P
  induction cols with
  | nil => intro _ i hi; simp at hi
  | cons c rest ih =>
    intro hall i hi
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases i with
    | zero => exact hall.1
    | succ i' =>
      simp only [List.length_cons] at hi
      exact ih hall.2 i' (by omega)

private lemma list_all_at_grid :
    ∀ (grid : List (List (List (Nat × Int)))) (P : List (List (Nat × Int)) → Bool),
      grid.all P = true → ∀ m < grid.length, P (getAtGrid grid m) = true := by
  intro grid P
  induction grid with
  | nil => intro _ m hm; simp at hm
  | cons r rest ih =>
    intro hall m hm
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases m with
    | zero => exact hall.1
    | succ m' =>
      simp only [List.length_cons] at hm
      exact ih hall.2 m' (by omega)

private lemma list_all_at_pairs :
    ∀ (row : List (List (Nat × Int))) (P : List (Nat × Int) → Bool),
      row.all P = true → ∀ m < row.length, P (getAtPairs row m) = true := by
  intro row P
  induction row with
  | nil => intro _ m hm; simp at hm
  | cons wl rest ih =>
    intro hall m hm
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases m with
    | zero => exact hall.1
    | succ m' =>
      simp only [List.length_cons] at hm
      exact ih hall.2 m' (by omega)

private lemma evalTrie_blockTrie_nonneg
    (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {blk : BlockCert} (hpsd : checkBlockPSD nLcm blk = true)
    (hidx : blk.agSlotGrid.all
      (fun row => row.all (fun wl => wl.all (fun (mi, _) => decide (mi < 10)))) = true)
    {W : ℝ} (hW : 0 ≤ W) (zSlot : Nat → ℝ)
    (hfac : ∀ m1 < blk.nSlots, ∀ m2 < blk.nSlots,
      evalAGList α γ (getAtPairs (getAtGrid blk.agSlotGrid m1) m2) =
        8 * W * zSlot m1 * zSlot m2) :
    0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blk) := by
  have hpsd_copy := hpsd
  unfold checkBlockPSD at hpsd
  simp only [Bool.and_eq_true, Nat.beq_eq] at hpsd
  rcases hpsd with ⟨⟨⟨⟨⟨⟨⟨hm_len, hl_len⟩, hv_len⟩, hg_len⟩, hg_rows⟩, hv_cols⟩, _⟩, hdom_b⟩
  obtain ⟨_, hloop⟩ := checkDiagDomLoop_sound nLcm blk.mRows blk.lRows blk.mRows blk.lRows 0 hdom_b
  have hm_row_le : ∀ a < blk.rDim, (getAtList blk.mRows a).length ≤ blk.rDim := by
    intro a ha
    have h := (hloop a (by omega)).1
    omega
  let bVec : Nat → ℝ :=
    if blk.isEven then bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i
    else bOddVec dv wv zr m1r p1r p3r m1i p1i p3i
  let bMon := if blk.isEven then bEvMon else bOdMon
  have hb_lt : ∀ i1 < 9, ∀ i2 < 9, getAtNat (getAtNatList bMon i1) i2 < 66 := by
    intro i1 h1 i2 h2
    dsimp [bMon]
    split_ifs
    · exact bEvMon_entry_lt66 h1 h2
    · exact bOdMon_entry_lt66 h1 h2
  have hb_fac : ∀ i1 < 9, ∀ i2 < 9,
      jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bMon i1) i2) =
        bVec i1 * bVec i2 := by
    intro i1 h1 i2 h2
    dsimp [bMon, bVec]
    split_ifs
    · exact jetMonVal_bEvMon dv wv zr m1r p1r p3r m1i p1i p3i h1 h2
    · exact jetMonVal_bOdMon dv wv zr m1r p1r p3r m1i p1i p3i h1 h2
  let mvGroups := blk.vGroups.map (fun grp => grp.map (fun vc => matVec blk.mRows vc))
  have hmv_len : mvGroups.length = blk.nSlots := by simp [mvGroups, hv_len]
  have hv_grp9 : ∀ m < blk.nSlots, (getAtGrp blk.vGroups m).length = 9 := by
    intro m hm
    have h1 := list_all_at_grp blk.vGroups _ hv_cols m (by omega)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h1
    exact h1.1
  have hv_col_r : ∀ m < blk.nSlots, ∀ i < 9,
      (getAtList (getAtGrp blk.vGroups m) i).length = blk.rDim := by
    intro m hm i hi
    have h1 := list_all_at_grp blk.vGroups _ hv_cols m (by omega)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h1
    have h2 := list_all_at_list (getAtGrp blk.vGroups m) _ h1.2 i (by rw [h1.1]; exact hi)
    exact Nat.beq_eq.mp h2
  have hmv9 : ∀ m2 < mvGroups.length, (getAtGrp mvGroups m2).length = 9 := by
    intro m2 hm2
    rw [hmv_len] at hm2
    rw [getAtGrp_map blk.mRows blk.vGroups m2 (by omega), List.length_map]
    exact hv_grp9 m2 hm2
  have hgrid_row : ∀ m1 < blk.agSlotGrid.length,
      mvGroups.length ≤ (getAtGrid blk.agSlotGrid m1).length := by
    intro m1 hm1
    have hr := Nat.beq_eq.mp (list_all_at_grid blk.agSlotGrid _ hg_rows m1 hm1)
    omega
  have hgrid_idx : ∀ m1 < blk.agSlotGrid.length, ∀ m2 < (getAtGrid blk.agSlotGrid m1).length,
      ∀ p ∈ getAtPairs (getAtGrid blk.agSlotGrid m1) m2, p.1 < 10 := by
    intro m1 hm1 m2 hm2 p hp
    have hr1 := list_all_at_grid blk.agSlotGrid _ hidx m1 hm1
    have hr2 := list_all_at_pairs (getAtGrid blk.agSlotGrid m1) _ hr1 m2 hm2
    rw [List.all_eq_true] at hr2
    exact of_decide_eq_true (hr2 p hp)
  unfold blockTrie
  rw [evalTrie_mergeAll]
  show (0 : ℝ) ≤ ((groups1Tries bMon blk.agSlotGrid mvGroups 0 blk.vGroups).map
    (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum
  rw [evalTrie_groups1Tries _ _ _ _ _ _ _ _ _ _ _ bMon blk.agSlotGrid mvGroups
    hb_lt hgrid_row hgrid_idx hmv9 blk.vGroups 0 (by omega)
    (fun s hs => hv_grp9 s (by omega))]
  rw [hv_len, hmv_len]
  simp only [Nat.zero_add]
  let y : Nat → ℝ := fun a =>
    ∑ m ∈ range blk.nSlots, ∑ i ∈ range 9,
      zSlot m * bVec i * (getAtInt (getAtList (getAtGrp blk.vGroups m) i) a : ℝ)
  have hquad_eq :
      (∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9, ∑ m2 ∈ range blk.nSlots,
        evalAGList α γ (getAtPairs (getAtGrid blk.agSlotGrid m1) m2) *
          ∑ i2 ∈ range 9,
            (dotList (getAtList (getAtGrp blk.vGroups m1) i1)
              (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
              jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                (getAtNat (getAtNatList bMon i1) i2)) =
      8 * W * quadMat blk.rDim blk.mRows y := by
    have hinner : ∀ m1 ∈ range blk.nSlots, ∀ i1 ∈ range 9, ∀ m2 ∈ range blk.nSlots,
        evalAGList α γ (getAtPairs (getAtGrid blk.agSlotGrid m1) m2) *
          (∑ i2 ∈ range 9,
            (dotList (getAtList (getAtGrp blk.vGroups m1) i1)
              (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
              jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                (getAtNat (getAtNatList bMon i1) i2)) =
        8 * W * ∑ i2 ∈ range 9, ∑ a ∈ range blk.rDim, ∑ b ∈ range blk.rDim,
          (getAtInt (getAtList blk.mRows a) b : ℝ) *
            (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
            (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)) := by
      intro m1 hm1 i1 hi1 m2 hm2
      rw [Finset.mem_range] at hm1 hi1 hm2
      rw [hfac m1 hm1 m2 hm2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i2 hi2 => ?_
      rw [Finset.mem_range] at hi2
      rw [hb_fac i1 hi1 i2 hi2]
      have hmv_col : getAtList (getAtGrp mvGroups m2) i2 =
          matVec blk.mRows (getAtList (getAtGrp blk.vGroups m2) i2) := by
        dsimp [mvGroups]
        rw [getAtGrp_map blk.mRows blk.vGroups m2 (by omega)]
        exact getAtList_map_matVec blk.mRows (getAtGrp blk.vGroups m2) i2
          (by rw [hv_grp9 m2 hm2]; exact hi2)
      rw [hmv_col]
      have hu_le : (getAtList (getAtGrp blk.vGroups m1) i1).length ≤ blk.mRows.length := by
        rw [hv_col_r m1 hm1 i1 hi1, hm_len]
      rw [dotList_matVec_eq_sum blk.mRows _ _ blk.rDim hm_len hm_row_le hu_le]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    calc (∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9, ∑ m2 ∈ range blk.nSlots,
          evalAGList α γ (getAtPairs (getAtGrid blk.agSlotGrid m1) m2) *
            ∑ i2 ∈ range 9,
              (dotList (getAtList (getAtGrp blk.vGroups m1) i1)
                (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                  (getAtNat (getAtNatList bMon i1) i2))
        = ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9, ∑ m2 ∈ range blk.nSlots,
            (8 * W * ∑ i2 ∈ range 9, ∑ a ∈ range blk.rDim, ∑ b ∈ range blk.rDim,
              (getAtInt (getAtList blk.mRows a) b : ℝ) *
                (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ))) :=
          Finset.sum_congr rfl fun m1 hm1 => Finset.sum_congr rfl fun i1 hi1 =>
            Finset.sum_congr rfl fun m2 hm2 => hinner m1 hm1 i1 hi1 m2 hm2
      _ = 8 * W * ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9, ∑ m2 ∈ range blk.nSlots,
            ∑ i2 ∈ range 9, ∑ a ∈ range blk.rDim, ∑ b ∈ range blk.rDim,
              (getAtInt (getAtList blk.mRows a) b : ℝ) *
                (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)) := by
          simp_rw [← Finset.mul_sum]
      _ = 8 * W * quadMat blk.rDim blk.mRows y := by
          congr 1
          unfold quadMat
          simp only [y]
          have hrhs : (∑ a ∈ range blk.rDim, ∑ b ∈ range blk.rDim,
              (getAtInt (getAtList blk.mRows a) b : ℝ) *
                (∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9,
                  zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                (∑ m2 ∈ range blk.nSlots, ∑ i2 ∈ range 9,
                  zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ))) =
              ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9, ∑ m2 ∈ range blk.nSlots,
                ∑ i2 ∈ range 9, ∑ a ∈ range blk.rDim, ∑ b ∈ range blk.rDim,
                  (getAtInt (getAtList blk.mRows a) b : ℝ) *
                    (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                    (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)) := by
            trans (∑ a ∈ range blk.rDim, ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9,
                ∑ b ∈ range blk.rDim, ∑ m2 ∈ range blk.nSlots, ∑ i2 ∈ range 9,
                  (getAtInt (getAtList blk.mRows a) b : ℝ) *
                    (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                    (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)))
            · refine Finset.sum_congr rfl fun a _ => ?_
              trans (∑ b ∈ range blk.rDim, ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9,
                  ∑ m2 ∈ range blk.nSlots, ∑ i2 ∈ range 9,
                    (getAtInt (getAtList blk.mRows a) b : ℝ) *
                      (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                      (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)))
              · refine Finset.sum_congr rfl fun b _ => ?_
                have hM1 : (getAtInt (getAtList blk.mRows a) b : ℝ) *
                    (∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9,
                      zSlot m1 * bVec i1 *
                        (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) =
                    ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9,
                      (getAtInt (getAtList blk.mRows a) b : ℝ) *
                        (zSlot m1 * bVec i1 *
                          (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) := by
                  simp only [Finset.mul_sum]
                rw [hM1, Finset.sum_mul]
                refine Finset.sum_congr rfl fun m1 _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i1 _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m2 _ => Finset.mul_sum _ _ _
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m1 _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i1 _ => ?_
              trans (∑ a ∈ range blk.rDim, ∑ m2 ∈ range blk.nSlots, ∑ i2 ∈ range 9,
                  ∑ b ∈ range blk.rDim,
                    (getAtInt (getAtList blk.mRows a) b : ℝ) *
                      (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                      (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)))
              · refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m2 _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m2 _ => Finset.sum_comm
          exact hrhs.symm
  rw [hquad_eq]
  have hq_nn := checkBlockPSD_quadMat_nonneg (by decide : (0 : Int) ≤ nLcm) hpsd_copy y
  exact mul_nonneg (by linarith) hq_nn

private def zSlot3 (α γ : ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => γ
  | 2 => α
  | _ => 0

private def zSlot1 : Nat → ℝ
  | 0 => 1
  | _ => 0

private lemma all14Blocks_eval_nonneg
    {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 ≤ 0)
    (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    0 ≤ ((allBlocks.map blockTrie).map
      (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum := by
  have hpsd_all := all14PSD_ok
  unfold checkAll14PSD allBlocks at hpsd_all
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hpsd_all
  rcases hpsd_all with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13⟩
  have hidx_all := allTermIndices_ok
  unfold checkAllTermIndices at hidx_all
  simp only [Bool.and_eq_true] at hidx_all
  have hidx_blks := hidx_all.2
  unfold allBlocks at hidx_blks
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hidx_blks
  rcases hidx_blks with ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12, hi13⟩
  have hΔ : 0 ≤ 4 - 4 * α - 2 * α * γ - 3 * γ ^ 2 := by linarith
  have h1mα : 0 ≤ 1 - α := by linarith
  have hb0 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert0) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp0 hi0 zero_le_one (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert0, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb1 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert1) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp1 hi1 zero_le_one (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert1, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb2 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert2) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp2 hi2 hα0 (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert2, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb3 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert3) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp3 hi3 hα0 (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert3, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb4 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert4) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp4 hi4 h1mα (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert4, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb5 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert5) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp5 hi5 h1mα (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert5, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb6 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert6) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp6 hi6 hΔ zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert6, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb7 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert7) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp7 hi7 hΔ zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert7, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb8 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert8) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp8 hi8 (mul_nonneg hα0 h1mα) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert8, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb9 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert9) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp9 hi9 (mul_nonneg hα0 h1mα) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert9, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb10 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert10) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp10 hi10 (mul_nonneg hα0 hΔ) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert10, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb11 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert11) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp11 hi11 (mul_nonneg hα0 hΔ) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert11, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb12 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert12) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp12 hi12 (mul_nonneg h1mα hΔ) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert12, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb13 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert13) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp13 hi13 (mul_nonneg h1mα hΔ) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert13, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  unfold allBlocks
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith

/-! ### 6. Connecting `scaledTermsTrie` and `allGensTries` to `anisoDMHessQuad` and `nullGen` -/

private def evalHessList (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    List (Nat × Nat × Int) → ℝ
  | [] => 0
  | (mi, ki, c) :: rest =>
    (c : ℝ) * agMonVal α γ mi * jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i ki +
      evalHessList α γ dv wv zr m1r p1r p3r m1i p1i p3i rest

private def evalJetList (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) : List (Nat × Int) → ℝ
  | [] => 0
  | (ki, c) :: rest =>
    (c : ℝ) * jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i ki +
      evalJetList dv wv zr m1r p1r p3r m1i p1i p3i rest

private lemma evalTrie_scaledTermsTrie (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (scale : Int) (terms : List (Nat × Nat × Int))
    (hidx : ∀ t ∈ terms, t.1 < 10 ∧ t.2.1 < 66) :
    evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (scaledTermsTrie scale terms) =
      (scale : ℝ) * evalHessList α γ dv wv zr m1r p1r p3r m1i p1i p3i terms := by
  unfold scaledTermsTrie
  rw [evalTrie_mergeAll]
  induction terms with
  | nil => simp [evalHessList]
  | cons tr rest ih =>
    rcases tr with ⟨mi, ki, c⟩
    have ht := hidx (mi, ki, c) (by simp)
    simp only [List.map_cons, List.sum_cons, evalHessList]
    rw [evalTrie_trieSingleMK _ _ _ _ _ _ _ _ _ _ _ ht.1 ht.2 (scale * c),
      ih (fun q hq => hidx q (List.mem_cons_of_mem _ hq))]
    push_cast
    ring

private lemma evalTrie_genUTrie_row (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (mi : Nat) (hmi : mi < 10) (uVal : Int) (gTerms : List (Nat × Int))
    (hg : ∀ p ∈ gTerms, p.1 < 66) :
    ((gTerms.map (fun (ki, gc) => trieSingleMK mi ki (-(uVal * gc)))).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
      -((uVal : ℝ) * agMonVal α γ mi *
        evalJetList dv wv zr m1r p1r p3r m1i p1i p3i gTerms) := by
  induction gTerms with
  | nil => simp [evalJetList]
  | cons gp gRest ihg =>
    rcases gp with ⟨ki, gc⟩
    have hki : ki < 66 := hg (ki, gc) (by simp)
    simp only [List.map_cons, List.sum_cons, evalJetList]
    rw [evalTrie_trieSingleMK _ _ _ _ _ _ _ _ _ _ _ hmi hki (-(uVal * gc)),
      ihg (fun q hq => hg q (List.mem_cons_of_mem _ hq))]
    push_cast
    ring

private lemma evalTrie_genUTrie (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (gTerms uTerms : List (Nat × Int))
    (hg : ∀ p ∈ gTerms, p.1 < 66) (hu : ∀ p ∈ uTerms, p.1 < 10) :
    evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (genUTrie gTerms uTerms) =
      -(evalAGList α γ uTerms * evalJetList dv wv zr m1r p1r p3r m1i p1i p3i gTerms) := by
  unfold genUTrie
  rw [evalTrie_mergeAll]
  induction uTerms with
  | nil => simp [evalAGList]
  | cons up uRest ihu =>
    rcases up with ⟨mi, uVal⟩
    have hmi : mi < 10 := hu (mi, uVal) (by simp)
    simp only [List.map_cons, List.sum_cons, evalAGList]
    rw [evalTrie_mergeAll,
      evalTrie_genUTrie_row α γ dv wv zr m1r p1r p3r m1i p1i p3i mi hmi uVal gTerms hg,
      ihu (fun q hq => hu q (List.mem_cons_of_mem _ hq))]
    ring

private def sliceMat (dv wv zr : ℝ) : Mat2 :=
  !![(dv + zr) / 2, -wv / 2; wv / 2, (dv - zr) / 2]

private def sliceD1 (m1r p1r p3r m1i p1i p3i : ℝ) : Mat2 :=
  !![(m1r + 2 * p1r + p3r) / 2, (p3i - m1i) / 2;
     (m1i + 2 * p1i + p3i) / 2, (m1r - p3r) / 2]

private def sliceD2 (m1r p1r p3r m1i p1i p3i : ℝ) : Mat2 :=
  !![(p3i - m1i) / 2, (2 * p1r - p3r - m1r) / 2;
     (m1r - p3r) / 2, (2 * p1i - p3i - m1i) / 2]

private def sliceHessSum (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) : ℝ :=
  anisoDMHessQuad α γ (sliceMat dv wv zr) (sliceD1 m1r p1r p3r m1i p1i p3i) +
    anisoDMHessQuad α γ (sliceMat dv wv zr) (sliceD2 m1r p1r p3r m1i p1i p3i)

private def hessJet (targetMi : Nat) : List (Nat × Int) :=
  (hessTerms.filter (fun t => Nat.beq t.1 targetMi)).map (fun t => (t.2.1, t.2.2))

private lemma evalHessTerms_ag_decomp (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalHessList α γ dv wv zr m1r p1r p3r m1i p1i p3i hessTerms =
      evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 0) +
      γ * evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 1) +
      α * evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 4) +
      (α * γ) * evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 5) +
      (α ^ 2) * evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 7) := by
  dsimp only [hessTerms, hessJet, List.filter, List.map, Nat.beq, evalHessList, evalJetList,
    agMonVal]
  push_cast
  ring

private lemma sliceHessSum_ag_decomp (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    sliceHessSum α γ dv wv zr m1r p1r p3r m1i p1i p3i =
      sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i +
      γ * (sliceHessSum 0 1 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i) +
      α * ((sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i) / 2) +
      (α * γ) * (((sliceHessSum 1 1 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum (-1) 1 dv wv zr m1r p1r p3r m1i p1i p3i) -
        (sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i -
          sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i)) / 2) +
      (α ^ 2) * ((sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i +
        sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i -
        2 * sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i) / 2) := by
  dsimp only [sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin]
  ring

private lemma hessJet0_eq (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 0) =
      sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i := by
  dsimp only [hessJet, hessTerms, List.filter, List.map, Nat.beq, evalJetList, jetMonVal,
    getAtReal, sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin, detBilin, divTrace,
    curlSkew, shearNormSq, shearDiag, shearOff]
  simp only [Matrix.det_fin_two, sliceMat, sliceD1, sliceD2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma hessJet1_eq (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 1) =
      sliceHessSum 0 1 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i := by
  dsimp only [hessJet, hessTerms, List.filter, List.map, Nat.beq, evalJetList, jetMonVal,
    getAtReal, sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin, detBilin, divTrace,
    curlSkew, shearNormSq, shearDiag, shearOff]
  simp only [Matrix.det_fin_two, sliceMat, sliceD1, sliceD2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma hessJet4_eq (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 4) =
      (sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i) / 2 := by
  dsimp only [hessJet, hessTerms, List.filter, List.map, Nat.beq, evalJetList, jetMonVal,
    getAtReal, sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin, detBilin, divTrace,
    curlSkew, shearNormSq, shearDiag, shearOff]
  simp only [Matrix.det_fin_two, sliceMat, sliceD1, sliceD2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma hessJet5_eq (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 5) =
      ((sliceHessSum 1 1 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum (-1) 1 dv wv zr m1r p1r p3r m1i p1i p3i) -
        (sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i -
          sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i)) / 2 := by
  dsimp only [hessJet, hessTerms, List.filter, List.map, Nat.beq, evalJetList, jetMonVal,
    getAtReal, sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin, detBilin, divTrace,
    curlSkew, shearNormSq, shearDiag, shearOff]
  simp only [Matrix.det_fin_two, sliceMat, sliceD1, sliceD2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma hessJet7_eq (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 7) =
      (sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i +
        sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i -
        2 * sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i) / 2 := by
  dsimp only [hessJet, hessTerms, List.filter, List.map, Nat.beq, evalJetList, jetMonVal,
    getAtReal, sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin, detBilin, divTrace,
    curlSkew, shearNormSq, shearDiag, shearOff]
  simp only [Matrix.det_fin_two, sliceMat, sliceD1, sliceD2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma evalHessTerms_eq_slice (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalHessList α γ dv wv zr m1r p1r p3r m1i p1i p3i hessTerms =
      anisoDMHessQuad α γ (sliceMat dv wv zr) (sliceD1 m1r p1r p3r m1i p1i p3i) +
        anisoDMHessQuad α γ (sliceMat dv wv zr) (sliceD2 m1r p1r p3r m1i p1i p3i) := by
  change evalHessList α γ dv wv zr m1r p1r p3r m1i p1i p3i hessTerms =
    sliceHessSum α γ dv wv zr m1r p1r p3r m1i p1i p3i
  rw [evalHessTerms_ag_decomp, sliceHessSum_ag_decomp,
    hessJet0_eq, hessJet1_eq, hessJet4_eq, hessJet5_eq, hessJet7_eq]

private lemma evalGenTerms_eq_slice_lt4 (j : Fin 7) (hj : j.1 < 4)
    (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (getAtPairs genTerms j.1) =
      nullGen j (sliceMat dv wv zr)
        (sliceD1 m1r p1r p3r m1i p1i p3i) (sliceD2 m1r p1r p3r m1i p1i p3i) := by
  fin_cases j
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_zr_d2, d_zi_d2, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_zr_w2, d_zi_w2, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_zr_z2, d_zi_z2, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_zr_dw, d_zi_dw, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · simp at hj
  · simp at hj
  · simp at hj

private lemma evalGenTerms_eq_slice_ge4 (j : Fin 7) (hj : 4 ≤ j.1)
    (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (getAtPairs genTerms j.1) =
      nullGen j (sliceMat dv wv zr)
        (sliceD1 m1r p1r p3r m1i p1i p3i) (sliceD2 m1r p1r p3r m1i p1i p3i) := by
  fin_cases j
  · simp at hj
  · simp at hj
  · simp at hj
  · simp at hj
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_d3, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_d_w2, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_d_z2, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring

private lemma evalGenTerms_eq_slice (j : Fin 7) (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (getAtPairs genTerms j.1) =
      nullGen j (sliceMat dv wv zr)
        (sliceD1 m1r p1r p3r m1i p1i p3i) (sliceD2 m1r p1r p3r m1i p1i p3i) := by
  by_cases hj : j.1 < 4
  · exact evalGenTerms_eq_slice_lt4 j hj dv wv zr m1r p1r p3r m1i p1i p3i
  · exact evalGenTerms_eq_slice_ge4 j (by omega) dv wv zr m1r p1r p3r m1i p1i p3i

private lemma slice_calibrated_dissipation_nonneg
    {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 ≤ 0)
    (X D₁ D₂ : Mat2) (hzi : shearOff X = 0) (hcf : IsCurlFreeJet D₁ D₂) :
    0 ≤ anisoDMHessQuad α γ X D₁ + anisoDMHessQuad α γ X D₂ +
      ∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂ := by
  set dv := divTrace X
  set wv := curlSkew X
  set zr := shearDiag X
  set m1r := ((D₁ 0 0 + D₁ 1 1) + (D₂ 1 0 - D₂ 0 1)) / 2
  set p1r := ((D₁ 0 0 + D₁ 1 1) - (D₂ 1 0 - D₂ 0 1)) / 2
  set m1i := ((D₁ 1 0 - D₁ 0 1) - (D₂ 0 0 + D₂ 1 1)) / 2
  set p1i := ((D₁ 1 0 - D₁ 0 1) + (D₂ 0 0 + D₂ 1 1)) / 2
  set p3r := (D₁ 0 0 - D₁ 1 1) - p1r
  set p3i := (D₁ 0 1 + D₁ 1 0) - p1i
  have hX_eq : X = sliceMat dv wv zr := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sliceMat, dv, wv, zr, divTrace, curlSkew,
        shearDiag, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one];
       dsimp only [shearOff] at hzi; linarith)
  have hD1_eq : D₁ = sliceD1 m1r p1r p3r m1i p1i p3i := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sliceD1, m1r, p1r, p3r, m1i, p1i, p3i,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
       linarith [hcf.1, hcf.2])
  have hD2_eq : D₂ = sliceD2 m1r p1r p3r m1i p1i p3i := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sliceD2, m1r, p1r, p3r, m1i, p1i, p3i,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
       linarith [hcf.1, hcf.2])
  have hid := evalTrie_eq_zero_of_trieAllZero
    (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) _ [] identity660_ok
  rw [evalTrie_trieMerge, evalTrie_trieMerge, evalTrie_mergeAll, evalTrie_mergeAll] at hid
  have hidx_all := allTermIndices_ok
  unfold checkAllTermIndices at hidx_all
  simp only [Bool.and_eq_true] at hidx_all
  rcases hidx_all with ⟨⟨⟨hidx_hess, hidx_gen⟩, hidx_u⟩, _⟩
  have hhess_eval :
      evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) []
        (scaledTermsTrie (-sMult) hessTerms) =
      -(sMult : ℝ) * (anisoDMHessQuad α γ X D₁ + anisoDMHessQuad α γ X D₂) := by
    rw [evalTrie_scaledTermsTrie _ _ _ _ _ _ _ _ _ _ _ (-sMult) hessTerms]
    · rw [evalHessTerms_eq_slice, ← hX_eq, ← hD1_eq, ← hD2_eq]
      push_cast; ring
    · intro t ht
      rw [List.all_eq_true] at hidx_hess
      have h := hidx_hess t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
  have hgens_eval :
      ((allGensTries genTerms uHatTerms).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
      -(sMult : ℝ) * ∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂ := by
    have hg_len : genTerms.length = 7 := by decide
    have hu_len : uHatTerms.length = 7 := by decide
    have hg_idx : ∀ j : Fin 7, ∀ p ∈ getAtPairs genTerms j.1, p.1 < 66 := by
      intro j p hp
      have h1 := list_all_at_pairs genTerms _ hidx_gen j.1 (by rw [hg_len]; exact j.2)
      rw [List.all_eq_true] at h1
      exact of_decide_eq_true (h1 p hp)
    have hu_idx : ∀ j : Fin 7, ∀ p ∈ getAtPairs uHatTerms j.1, p.1 < 10 := by
      intro j p hp
      have h1 := list_all_at_pairs uHatTerms _ hidx_u j.1 (by rw [hu_len]; exact j.2)
      rw [List.all_eq_true] at h1
      exact of_decide_eq_true (h1 p hp)
    have hall7 : allGensTries genTerms uHatTerms =
        [genUTrie (getAtPairs genTerms (0 : Fin 7).1) (getAtPairs uHatTerms (0 : Fin 7).1),
         genUTrie (getAtPairs genTerms (1 : Fin 7).1) (getAtPairs uHatTerms (1 : Fin 7).1),
         genUTrie (getAtPairs genTerms (2 : Fin 7).1) (getAtPairs uHatTerms (2 : Fin 7).1),
         genUTrie (getAtPairs genTerms (3 : Fin 7).1) (getAtPairs uHatTerms (3 : Fin 7).1),
         genUTrie (getAtPairs genTerms (4 : Fin 7).1) (getAtPairs uHatTerms (4 : Fin 7).1),
         genUTrie (getAtPairs genTerms (5 : Fin 7).1) (getAtPairs uHatTerms (5 : Fin 7).1),
         genUTrie (getAtPairs genTerms (6 : Fin 7).1) (getAtPairs uHatTerms (6 : Fin 7).1)] := rfl
    rw [hall7]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 0) (hu_idx 0),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 1) (hu_idx 1),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 2) (hu_idx 2),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 3) (hu_idx 3),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 4) (hu_idx 4),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 5) (hu_idx 5),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 6) (hu_idx 6)]
    rw [evalGenTerms_eq_slice 0, evalGenTerms_eq_slice 1, evalGenTerms_eq_slice 2,
        evalGenTerms_eq_slice 3, evalGenTerms_eq_slice 4, evalGenTerms_eq_slice 5,
        evalGenTerms_eq_slice 6]
    rw [← hX_eq, ← hD1_eq, ← hD2_eq]
    have h7 : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
    rw [h7]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, not_false_eq_true, or_self, certMultiplier]
    have hs_ne : (sMult : ℝ) ≠ 0 := by
      have : (0 : Int) < sMult := by decide
      have hr : (0 : ℝ) < (sMult : ℝ) := by exact_mod_cast this
      exact ne_of_gt hr
    field_simp
    ring
  rw [hhess_eval, hgens_eval] at hid
  have hblks_nn := all14Blocks_eval_nonneg hα0 hα1 hbd dv wv zr m1r p1r p3r m1i p1i p3i
  have hs_pos : (0 : ℝ) < (sMult : ℝ) := by
    have : (0 : Int) < sMult := by decide
    exact_mod_cast this
  have hscaled_nn : 0 ≤ (sMult : ℝ) *
      (anisoDMHessQuad α γ X D₁ + anisoDMHessQuad α γ X D₂ +
        ∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂) := by
    linarith
  exact nonneg_of_mul_nonneg_right hscaled_nn hs_pos

/-! ### 7. Conformal `SO(2)` half-angle lifting to arbitrary 4D curl-free 1-jets -/

private def confRot (c s : ℝ) : Mat2 := !![c, -s; s, c]

private def conjRot (c s : ℝ) (M : Mat2) : Mat2 :=
  confRot c s * M * (confRot c s).transpose

private def jetRot1 (c s : ℝ) (D₁ D₂ : Mat2) : Mat2 :=
  c • conjRot c s D₁ - s • conjRot c s D₂

private def jetRot2 (c s : ℝ) (D₁ D₂ : Mat2) : Mat2 :=
  s • conjRot c s D₁ + c • conjRot c s D₂

private lemma isCurlFreeJet_rot (c s : ℝ) {D₁ D₂ : Mat2} (hcf : IsCurlFreeJet D₁ D₂) :
    IsCurlFreeJet (jetRot1 c s D₁ D₂) (jetRot2 c s D₁ D₂) := by
  rcases hcf with ⟨h0, h1⟩
  refine ⟨?_, ?_⟩ <;>
    (simp only [jetRot1, jetRot2, conjRot, confRot, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, h0, h1]; ring)

private lemma spin_coords_conjRot (α c s : ℝ) (M : Mat2) :
    divTrace (conjRot c s M) = (c ^ 2 + s ^ 2) * divTrace M ∧
    curlSkew (conjRot c s M) = (c ^ 2 + s ^ 2) * curlSkew M ∧
    shearDiag (conjRot c s M) = (c ^ 2 - s ^ 2) * shearDiag M - 2 * c * s * shearOff M ∧
    shearOff (conjRot c s M) = 2 * c * s * shearDiag M + (c ^ 2 - s ^ 2) * shearOff M ∧
    (conjRot c s M).det = (c ^ 2 + s ^ 2) ^ 2 * M.det ∧
    anisoQuad α (conjRot c s M) = (c ^ 2 + s ^ 2) ^ 2 * anisoQuad α M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [conjRot, confRot, anisoQuad, divTrace, curlSkew, shearNormSq, shearDiag, shearOff,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring)

private lemma spin_coords_jetRot1 (c s : ℝ) (D₁ D₂ : Mat2) :
    divTrace (jetRot1 c s D₁ D₂) = (c ^ 2 + s ^ 2) * (c * divTrace D₁ - s * divTrace D₂) ∧
    curlSkew (jetRot1 c s D₁ D₂) = (c ^ 2 + s ^ 2) * (c * curlSkew D₁ - s * curlSkew D₂) ∧
    shearDiag (jetRot1 c s D₁ D₂) =
      c * ((c ^ 2 - s ^ 2) * shearDiag D₁ - 2 * c * s * shearOff D₁) -
      s * ((c ^ 2 - s ^ 2) * shearDiag D₂ - 2 * c * s * shearOff D₂) ∧
    shearOff (jetRot1 c s D₁ D₂) =
      c * (2 * c * s * shearDiag D₁ + (c ^ 2 - s ^ 2) * shearOff D₁) -
      s * (2 * c * s * shearDiag D₂ + (c ^ 2 - s ^ 2) * shearOff D₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [jetRot1, conjRot, confRot, divTrace, curlSkew, shearDiag, shearOff,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]; ring)

private lemma spin_coords_jetRot2 (c s : ℝ) (D₁ D₂ : Mat2) :
    divTrace (jetRot2 c s D₁ D₂) = (c ^ 2 + s ^ 2) * (s * divTrace D₁ + c * divTrace D₂) ∧
    curlSkew (jetRot2 c s D₁ D₂) = (c ^ 2 + s ^ 2) * (s * curlSkew D₁ + c * curlSkew D₂) ∧
    shearDiag (jetRot2 c s D₁ D₂) =
      s * ((c ^ 2 - s ^ 2) * shearDiag D₁ - 2 * c * s * shearOff D₁) +
      c * ((c ^ 2 - s ^ 2) * shearDiag D₂ - 2 * c * s * shearOff D₂) ∧
    shearOff (jetRot2 c s D₁ D₂) =
      s * (2 * c * s * shearDiag D₁ + (c ^ 2 - s ^ 2) * shearOff D₁) +
      c * (2 * c * s * shearDiag D₂ + (c ^ 2 - s ^ 2) * shearOff D₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [jetRot2, conjRot, confRot, divTrace, curlSkew, shearDiag, shearOff,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]; ring)

private lemma det_eq_spin (M : Mat2) :
    M.det = (divTrace M ^ 2 + curlSkew M ^ 2 - shearDiag M ^ 2 - shearOff M ^ 2) / 4 := by
  simp only [divTrace, curlSkew, shearDiag, shearOff, Matrix.det_fin_two]; ring

private lemma detBilin_eq_spin (X V : Mat2) :
    detBilin X V =
      (divTrace X * divTrace V + curlSkew X * curlSkew V -
        shearDiag X * shearDiag V - shearOff X * shearOff V) / 2 := by
  simp only [detBilin, divTrace, curlSkew, shearDiag, shearOff]; ring

private lemma anisoQuad_eq_spin (α : ℝ) (M : Mat2) :
    anisoQuad α M =
      (1 + α) * divTrace M ^ 2 + (1 - α) * curlSkew M ^ 2 + shearDiag M ^ 2 + shearOff M ^ 2 := by
  simp only [anisoQuad, shearNormSq, shearDiag, shearOff]; ring

private lemma anisoDMHessQuad_rot_eq (α γ c s : ℝ) (X D₁ D₂ : Mat2) :
    anisoDMHessQuad α γ (conjRot c s X) (jetRot1 c s D₁ D₂) +
      anisoDMHessQuad α γ (conjRot c s X) (jetRot2 c s D₁ D₂) =
      (c ^ 2 + s ^ 2) ^ 5 * (anisoDMHessQuad α γ X D₁ + anisoDMHessQuad α γ X D₂) := by
  have hx := spin_coords_conjRot α c s X
  have h1 := spin_coords_jetRot1 c s D₁ D₂
  have h2 := spin_coords_jetRot2 c s D₁ D₂
  simp only [anisoDMHessQuad, anisoQuadBilin, det_eq_spin, detBilin_eq_spin, anisoQuad_eq_spin,
    hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
  ring

private lemma nullGen_rot_eq (j : Fin 7) (c s : ℝ) (X D₁ D₂ : Mat2) :
    nullGen j (conjRot c s X) (jetRot1 c s D₁ D₂) (jetRot2 c s D₁ D₂) =
      (c ^ 2 + s ^ 2) ^ 5 * nullGen j X D₁ D₂ := by
  have hx := spin_coords_conjRot 0 c s X
  have h1 := spin_coords_jetRot1 c s D₁ D₂
  have h2 := spin_coords_jetRot2 c s D₁ D₂
  fin_cases j <;>
    (simp only [nullGen, evalNullPair, anisoNullPair, d_zr_d2, d_zi_d2, d_zr_w2, d_zi_w2,
      d_zr_z2, d_zi_z2, d_zr_dw, d_zi_dw, d_d3, d_d_w2, d_d_z2,
      hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
      h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]; ring)

private lemma exists_confRot_shearOff_zero (X : Mat2) :
    ∃ c s : ℝ, 0 < c ^ 2 + s ^ 2 ∧ shearOff (conjRot c s X) = 0 := by
  by_cases hzi : shearOff X = 0
  · refine ⟨1, 0, by norm_num, ?_⟩
    rw [(spin_coords_conjRot 0 1 0 X).2.2.2.1, hzi]
    ring
  · set zr := shearDiag X
    set zi := shearOff X
    set r := Real.sqrt (zr ^ 2 + zi ^ 2)
    refine ⟨r + zr, -zi, ?_, ?_⟩
    · have hzi_pos : 0 < (-zi) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hzi)
      linarith [sq_nonneg (r + zr)]
    · rw [(spin_coords_conjRot 0 (r + zr) (-zi) X).2.2.2.1]
      have hr2 : r ^ 2 = zr ^ 2 + zi ^ 2 := Real.sq_sqrt (by positivity)
      change 2 * (r + zr) * (-zi) * zr + ((r + zr) ^ 2 - (-zi) ^ 2) * zi = 0
      linear_combination zi * hr2

/-- **Pointwise Full-4D Null-Lagrangian-Calibrated Heat-Dissipation Inequality**:
For all `0 ≤ α ≤ 1` and `γ ∈ ℝ` satisfying `3 γ² + 2 α γ + 4 α - 4 ≤ 0`, every matrix `X ∈ ℝ^{2×2}`
and every curl-free matrix 1-jet `(D₁, D₂)` satisfies
`0 ≤ D²P_{α, γ}(X)[D₁, D₁] + D²P_{α, γ}(X)[D₂, D₂] + ∑_{j=0}^6 u_j(α, γ) D_j(X, D₁, D₂)`. -/
theorem pointwise_calibrated_dissipation_nonneg
    {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 ≤ 0)
    (X D₁ D₂ : Mat2) (hcf : IsCurlFreeJet D₁ D₂) :
    0 ≤ anisoDMHessQuad α γ X D₁ + anisoDMHessQuad α γ X D₂ +
      ∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂ := by
  obtain ⟨c, s, hcs_pos, hzi0⟩ := exists_confRot_shearOff_zero X
  have hslice := slice_calibrated_dissipation_nonneg hα0 hα1 hbd
    (conjRot c s X) (jetRot1 c s D₁ D₂) (jetRot2 c s D₁ D₂) hzi0 (isCurlFreeJet_rot c s hcf)
  rw [anisoDMHessQuad_rot_eq] at hslice
  have hgens : (∑ j : Fin 7, certMultiplier α γ j *
      nullGen j (conjRot c s X) (jetRot1 c s D₁ D₂) (jetRot2 c s D₁ D₂)) =
      (c ^ 2 + s ^ 2) ^ 5 * ∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nullGen_rot_eq]; ring
  rw [hgens, ← mul_add] at hslice
  exact nonneg_of_mul_nonneg_right hslice (pow_pos hcs_pos 5)

end TruthMines.MorreyAnisotropicDM
