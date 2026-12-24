module

public import TruthMines.Results.MorreySymmetricStrainQuartic.Basic
public import TruthMines.Results.MorreySymmetricStrainQuartic.HeatFlowCertificate
public import TruthMines.Results.MorreyAnisotropicDM.HeatFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Vector Heat-Flow Quasiconvexity Proof on the Extreme Boundary Arc `E_t` (`t ∈ [1/3, 2/3]`)

This module connects the Bernstein-basis diagonal-block certificate `heatFlowDiagBlock_nonneg`
(`HeatFlowCertificate.lean`) and the general periodic heat-flow bridge
`quasiconvex_of_anisoNullPair_heatFlow` (`MorreyAnisotropicDM/HeatFlow.lean`) to prove Morrey
quasiconvexity of the extreme strain-quartic boundary family
`extremeSymStrainQuarticLift t := symStrainQuarticLift (3 t² / 8) (-t) (1 - t)`
for every `t ∈ [1 / 3, 2 / 3]`.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open TruthMines.Results.MorreyAnisotropicDM

namespace TruthMines.Results.MorreySymmetricStrainQuartic

/-- Full-gradient lift `E_t ∘ symPart` on `ℝ^{2×2}` of the extreme boundary family
`E_t(S) = (3 t² / 8) (Tr S)⁴ - t (Tr S)² det S + (1 - t) (det S)²`. -/
def extremeSymStrainQuarticLift (t : ℝ) (X : Mat2) : ℝ :=
  symStrainQuarticLift (3 * t ^ 2 / 8) (-t) (1 - t) X

/-- Squared traceless symmetric shear norm `(X₀₀ - X₁₁)² + (X₀₁ + X₁₀)²`. -/
def shearSq (X : Mat2) : ℝ :=
  shearDiag X ^ 2 + shearOff X ^ 2

/-- Symmetric bilinear polarization of `shearSq`. -/
def shearDot (X V : Mat2) : ℝ :=
  shearDiag X * shearDiag V + shearOff X * shearOff V

lemma extremeSymStrainQuarticLift_eq_coords (t : ℝ) (X : Mat2) :
    extremeSymStrainQuarticLift t X =
      ((3 * t - 1) * (2 * t - 1) * divTrace X ^ 4 +
        2 * (3 * t - 1) * divTrace X ^ 2 * shearSq X +
        (1 - t) * shearSq X ^ 2) / 16 := by
  simp only [extremeSymStrainQuarticLift, symStrainQuarticLift, symStrainQuartic, symPart,
    divTrace, shearSq, shearDiag, shearOff, Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- First directional derivative `(d/ds)|_{s=0}` of `(A (Tr X)⁴ + B (Tr X)² |ζ(X)|² + C |ζ(X)|⁴) / 16`. -/
def liftDerivABC (A B C : ℝ) (X V : Mat2) : ℝ :=
  (4 * A * divTrace X ^ 3 * divTrace V +
    2 * B * (divTrace X * divTrace V * shearSq X + divTrace X ^ 2 * shearDot X V) +
    4 * C * shearSq X * shearDot X V) / 16

/-- Second directional derivative `(d²/ds²)|_{s=0}` of
`(A (Tr X)⁴ + B (Tr X)² |ζ(X)|² + C |ζ(X)|⁴) / 16`. -/
def liftHessABC (A B C : ℝ) (X V : Mat2) : ℝ :=
  (12 * A * divTrace X ^ 2 * divTrace V ^ 2 +
    2 * B * (divTrace V ^ 2 * shearSq X + 4 * divTrace X * divTrace V * shearDot X V +
      divTrace X ^ 2 * shearSq V) +
    4 * C * (shearSq X * shearSq V + 2 * shearDot X V ^ 2)) / 16

/-- First directional derivative `(d/ds)|_{s=0} extremeSymStrainQuarticLift t (X + s V)`. -/
def extremeLiftDeriv (t : ℝ) (X V : Mat2) : ℝ :=
  liftDerivABC ((3 * t - 1) * (2 * t - 1)) (2 * (3 * t - 1)) (1 - t) X V

/-- Second directional derivative `(d²/ds²)|_{s=0} extremeSymStrainQuarticLift t (X + s V)`. -/
def extremeLiftHessQuad (t : ℝ) (X V : Mat2) : ℝ :=
  liftHessABC ((3 * t - 1) * (2 * t - 1)) (2 * (3 * t - 1)) (1 - t) X V

/-- Polynomial weights on `anisoNullPair : Fin 11 → NullJacPair` realizing
`k₁(t) N₁ + k₂(t) N₂ + k₃(t) N₃ + k₄(t) N₄`. -/
def extremeNullCoeff (t : ℝ) (r : Fin 11) : ℝ :=
  if r = 0 then (3 * t - 1) / 4
  else if r = 1 then -(3 * t - 1) / 4
  else if r = 4 then -(3 * t - 2) / 8
  else if r = 5 then (3 * t - 2) / 8
  else if r = 8 then -(3 * t - 2) * (3 * t - 1) * (3 * t ^ 2 + 1) / 8
  else if r = 10 then (3 * t - 2) * (3 * t - 1) / 8
  else 0

private lemma hasDerivAt_congr_local {f g : ℝ → ℝ} {f' g' s₀ : ℝ}
    (hg : HasDerivAt g g' s₀) (hf : ∀ s, f s = g s) (hf' : f' = g') :
    HasDerivAt f f' s₀ := by
  have hfg : f = g := funext hf
  subst hfg hf'
  exact hg

private lemma hasDerivAt_coords {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => divTrace (Y s)) (divTrace V) s₀ ∧
    HasDerivAt (fun s => shearDiag (Y s)) (shearDiag V) s₀ ∧
    HasDerivAt (fun s => shearOff (Y s)) (shearOff V) s₀ ∧
    HasDerivAt (fun s => shearSq (Y s)) (2 * shearDot (Y s₀) V) s₀ := by
  have hd : HasDerivAt (fun s => divTrace (Y s)) (divTrace V) s₀ :=
    hasDerivAt_congr_local (HasDerivAt.add (hY 0 0) (hY 1 1)) (fun s => by simp [divTrace]) rfl
  have hzr : HasDerivAt (fun s => shearDiag (Y s)) (shearDiag V) s₀ :=
    hasDerivAt_congr_local (HasDerivAt.sub (hY 0 0) (hY 1 1)) (fun s => by simp [shearDiag]) rfl
  have hzi : HasDerivAt (fun s => shearOff (Y s)) (shearOff V) s₀ :=
    hasDerivAt_congr_local (HasDerivAt.add (hY 0 1) (hY 1 0)) (fun s => by simp [shearOff]) rfl
  have hsq : HasDerivAt (fun s => shearSq (Y s)) (2 * shearDot (Y s₀) V) s₀ :=
    hasDerivAt_congr_local (HasDerivAt.add (hzr.pow 2) (hzi.pow 2)) (fun s => by simp [shearSq])
      (by simp [shearDot]; ring)
  exact ⟨hd, hzr, hzi, hsq⟩

lemma hasDerivAt_liftABC (A B C : ℝ) {f : Mat2 → ℝ}
    (hf : ∀ X, f X = (A * divTrace X ^ 4 + B * divTrace X ^ 2 * shearSq X + C * shearSq X ^ 2) / 16)
    {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => f (Y s)) (liftDerivABC A B C (Y s₀) V) s₀ := by
  obtain ⟨hd, _, _, hsq⟩ := hasDerivAt_coords hY
  have h1 := (hd.pow 4).const_mul A
  have h2 := (HasDerivAt.mul (hd.pow 2) hsq).const_mul B
  have h3 := (hsq.pow 2).const_mul C
  exact hasDerivAt_congr_local (((HasDerivAt.add h1 h2).add h3).div_const 16)
    (fun s => by rw [hf (Y s)]; simp; ring)
    (by simp [liftDerivABC]; ring)

lemma hasDerivAt_liftDerivABC (A B C : ℝ) {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀)
    (hW : ∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) :
    HasDerivAt (fun s => liftDerivABC A B C (Y s) (W s))
      (liftHessABC A B C (Y s₀) (W s₀) + liftDerivABC A B C (Y s₀) W') s₀ := by
  obtain ⟨hdY, hzrY, hziY, hsqY⟩ := hasDerivAt_coords hY
  obtain ⟨hdW, hzrW, hziW, _⟩ := hasDerivAt_coords hW
  have hdot : HasDerivAt (fun s => shearDot (Y s) (W s))
      (shearSq (W s₀) + shearDot (Y s₀) W') s₀ :=
    hasDerivAt_congr_local (HasDerivAt.add (HasDerivAt.mul hzrY hzrW) (HasDerivAt.mul hziY hziW))
      (fun s => by simp [shearDot])
      (by simp [shearSq, shearDot]; ring)
  have hA := (HasDerivAt.mul (hdY.pow 3) hdW).const_mul (4 * A)
  have hB1 := HasDerivAt.mul (HasDerivAt.mul hdY hdW) hsqY
  have hB2 := HasDerivAt.mul (hdY.pow 2) hdot
  have hB := (HasDerivAt.add hB1 hB2).const_mul (2 * B)
  have hC := (HasDerivAt.mul hsqY hdot).const_mul (4 * C)
  exact hasDerivAt_congr_local (((HasDerivAt.add hA hB).add hC).div_const 16)
    (fun s => by simp [liftDerivABC]; ring)
    (by simp [liftHessABC, liftDerivABC]; ring)

private lemma cont_entry (i j : Fin 2) : Continuous (fun X : Mat2 => X i j) := by
  have h1 : Continuous (fun X : Fin 2 → Fin 2 → ℝ => X i) := continuous_apply i
  have h2 : Continuous (fun r : Fin 2 → ℝ => r j) := continuous_apply j
  exact h2.comp h1

lemma continuous_liftDerivABC (A B C : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => liftDerivABC A B C p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) := (cont_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) := (cont_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) := (cont_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) := (cont_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) := (cont_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) := (cont_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) := (cont_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) := (cont_entry 1 1).comp continuous_snd
  have dX := x00.add x11
  have dV := v00.add v11
  have z2X := ((x00.sub x11).pow 2).add ((x01.add x10).pow 2)
  have zDot := ((x00.sub x11).mul (v00.sub v11)).add ((x01.add x10).mul (v01.add v10))
  unfold liftDerivABC divTrace shearSq shearDot shearDiag shearOff
  exact ((((continuous_const.mul (dX.pow 3)).mul dV).add
    (continuous_const.mul (((dX.mul dV).mul z2X).add ((dX.pow 2).mul zDot)))).add
    ((continuous_const.mul z2X).mul zDot)).div_const 16

lemma continuous_liftHessABC (A B C : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => liftHessABC A B C p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) := (cont_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) := (cont_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) := (cont_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) := (cont_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) := (cont_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) := (cont_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) := (cont_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) := (cont_entry 1 1).comp continuous_snd
  have dX := x00.add x11
  have dV := v00.add v11
  have z2X := ((x00.sub x11).pow 2).add ((x01.add x10).pow 2)
  have z2V := ((v00.sub v11).pow 2).add ((v01.add v10).pow 2)
  have zDot := ((x00.sub x11).mul (v00.sub v11)).add ((x01.add x10).mul (v01.add v10))
  unfold liftHessABC divTrace shearSq shearDot shearDiag shearOff
  exact ((((continuous_const.mul (dX.pow 2)).mul (dV.pow 2)).add
    (continuous_const.mul ((((dV.pow 2).mul z2X).add
      (((continuous_const.mul dX).mul dV).mul zDot)).add ((dX.pow 2).mul z2V)))).add
    (continuous_const.mul ((z2X.mul z2V).add (continuous_const.mul (zDot.pow 2))))).div_const 16

/-- Pointwise calibrated dissipation of `extremeSymStrainQuarticLift t`. -/
def extremeCalibratedDiss (t : ℝ) (X D₁ D₂ : Mat2) : ℝ :=
  extremeLiftHessQuad t X D₁ + extremeLiftHessQuad t X D₂ +
    ∑ r : Fin 11, extremeNullCoeff t r * evalNullPair (anisoNullPair r) X D₁ D₂

private lemma extremeCalibratedDiss_expand (t : ℝ) (X D₁ D₂ : Mat2) :
    extremeCalibratedDiss t X D₁ D₂ =
      extremeLiftHessQuad t X D₁ + extremeLiftHessQuad t X D₂ +
        ((3 * t - 1) / 4 * (evalNullPair (anisoNullPair 0) X D₁ D₂ -
            evalNullPair (anisoNullPair 1) X D₁ D₂) -
         (3 * t - 2) / 8 * (evalNullPair (anisoNullPair 4) X D₁ D₂ -
            evalNullPair (anisoNullPair 5) X D₁ D₂) -
         (3 * t - 2) * (3 * t - 1) * (3 * t ^ 2 + 1) / 8 *
            evalNullPair (anisoNullPair 8) X D₁ D₂ +
         (3 * t - 2) * (3 * t - 1) / 8 *
            evalNullPair (anisoNullPair 10) X D₁ D₂) := by
  unfold extremeCalibratedDiss
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, extremeNullCoeff]
  norm_num
  ring

private lemma coords_conj_rotMat {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (V : Mat2) :
    divTrace ((rotMat c s).transpose * V * rotMat c s) = divTrace V ∧
    curlSkew ((rotMat c s).transpose * V * rotMat c s) = curlSkew V ∧
    shearDiag ((rotMat c s).transpose * V * rotMat c s) =
      (c ^ 2 - s ^ 2) * shearDiag V + 2 * c * s * shearOff V ∧
    shearOff ((rotMat c s).transpose * V * rotMat c s) =
      -2 * c * s * shearDiag V + (c ^ 2 - s ^ 2) * shearOff V ∧
    shearSq ((rotMat c s).transpose * V * rotMat c s) = shearSq V := by
  set V' := (rotMat c s).transpose * V * rotMat c s
  have h1 : divTrace V' = (c ^ 2 + s ^ 2) * divTrace V := by
    simp only [V', rotMat, divTrace, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h2 : curlSkew V' = (c ^ 2 + s ^ 2) * curlSkew V := by
    simp only [V', rotMat, curlSkew, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h3 : shearDiag V' = (c ^ 2 - s ^ 2) * shearDiag V + 2 * c * s * shearOff V := by
    simp only [V', rotMat, shearDiag, shearOff, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have h4 : shearOff V' = -2 * c * s * shearDiag V + (c ^ 2 - s ^ 2) * shearOff V := by
    simp only [V', rotMat, shearDiag, shearOff, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [h1, h2, hcs, one_mul, one_mul]
  refine ⟨rfl, rfl, h3, h4, ?_⟩
  unfold shearSq
  rw [h3, h4]
  calc ((c ^ 2 - s ^ 2) * shearDiag V + 2 * c * s * shearOff V) ^ 2 +
        (-2 * c * s * shearDiag V + (c ^ 2 - s ^ 2) * shearOff V) ^ 2
      = (c ^ 2 + s ^ 2) ^ 2 * (shearDiag V ^ 2 + shearOff V ^ 2) := by ring
    _ = shearDiag V ^ 2 + shearOff V ^ 2 := by rw [hcs]; ring

private lemma shearDot_conj_rotMat {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (X V : Mat2) :
    shearDot ((rotMat c s).transpose * X * rotMat c s)
      ((rotMat c s).transpose * V * rotMat c s) = shearDot X V := by
  obtain ⟨_, _, h3X, h4X, _⟩ := coords_conj_rotMat hcs X
  obtain ⟨_, _, h3V, h4V, _⟩ := coords_conj_rotMat hcs V
  unfold shearDot
  rw [h3X, h4X, h3V, h4V]
  calc ((c ^ 2 - s ^ 2) * shearDiag X + 2 * c * s * shearOff X) *
        ((c ^ 2 - s ^ 2) * shearDiag V + 2 * c * s * shearOff V) +
      (-2 * c * s * shearDiag X + (c ^ 2 - s ^ 2) * shearOff X) *
        (-2 * c * s * shearDiag V + (c ^ 2 - s ^ 2) * shearOff V)
      = (c ^ 2 + s ^ 2) ^ 2 * (shearDiag X * shearDiag V + shearOff X * shearOff V) := by ring
    _ = shearDiag X * shearDiag V + shearOff X * shearOff V := by rw [hcs]; ring

private def rotJet1 (c s : ℝ) (D₁ D₂ : Mat2) : Mat2 :=
  (rotMat c s).transpose * (c • D₁ + s • D₂) * rotMat c s

private def rotJet2 (c s : ℝ) (D₁ D₂ : Mat2) : Mat2 :=
  (rotMat c s).transpose * ((-s) • D₁ + c • D₂) * rotMat c s

private lemma isCurlFreeJet_rotJet (c s : ℝ) {D₁ D₂ : Mat2} (hcf : IsCurlFreeJet D₁ D₂) :
    IsCurlFreeJet (rotJet1 c s D₁ D₂) (rotJet2 c s D₁ D₂) := by
  rcases hcf with ⟨h0, h1⟩
  constructor <;>
  · simp only [rotJet1, rotJet2, rotMat, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, h1]
    ring

private lemma extremeCalibratedDiss_rot_eq {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (t : ℝ) (X D₁ D₂ : Mat2) :
    extremeCalibratedDiss t ((rotMat c s).transpose * X * rotMat c s)
      (rotJet1 c s D₁ D₂) (rotJet2 c s D₁ D₂) =
    extremeCalibratedDiss t X D₁ D₂ := by
  set X' := (rotMat c s).transpose * X * rotMat c s
  set W₁ := (rotMat c s).transpose * D₁ * rotMat c s
  set W₂ := (rotMat c s).transpose * D₂ * rotMat c s
  have hJ1 : rotJet1 c s D₁ D₂ = c • W₁ + s • W₂ := by
    dsimp [rotJet1, W₁, W₂]
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  have hJ2 : rotJet2 c s D₁ D₂ = (-s) • W₁ + c • W₂ := by
    dsimp [rotJet2, W₁, W₂]
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  rw [extremeCalibratedDiss_expand, extremeCalibratedDiss_expand, hJ1, hJ2]
  have hlin : ∀ (A B : Mat2) (a b : ℝ),
      divTrace (a • A + b • B) = a * divTrace A + b * divTrace B ∧
      curlSkew (a • A + b • B) = a * curlSkew A + b * curlSkew B ∧
      shearDiag (a • A + b • B) = a * shearDiag A + b * shearDiag B ∧
      shearOff (a • A + b • B) = a * shearOff A + b * shearOff B := by
    intro A B a b
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [divTrace, curlSkew, shearDiag, shearOff, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
  obtain ⟨hd1, hw1, hzr1, hzi1⟩ := hlin W₁ W₂ c s
  obtain ⟨hd2, hw2, hzr2, hzi2⟩ := hlin W₁ W₂ (-s) c
  obtain ⟨hdX, hwX, hzrX, hziX, hsqX⟩ := coords_conj_rotMat hcs X
  obtain ⟨hdW1, hwW1, hzrW1, hziW1, hsqW1⟩ := coords_conj_rotMat hcs D₁
  obtain ⟨hdW2, hwW2, hzrW2, hziW2, hsqW2⟩ := coords_conj_rotMat hcs D₂
  have hdot1 := shearDot_conj_rotMat hcs X D₁
  have hdot2 := shearDot_conj_rotMat hcs X D₂
  have hHess_dom : extremeLiftHessQuad t X' (c • W₁ + s • W₂) +
      extremeLiftHessQuad t X' ((-s) • W₁ + c • W₂) =
      extremeLiftHessQuad t X D₁ + extremeLiftHessQuad t X D₂ := by
    have hstep1 : extremeLiftHessQuad t X' (c • W₁ + s • W₂) +
        extremeLiftHessQuad t X' ((-s) • W₁ + c • W₂) =
        (c ^ 2 + s ^ 2) * (extremeLiftHessQuad t X' W₁ + extremeLiftHessQuad t X' W₂) := by
      unfold extremeLiftHessQuad liftHessABC shearSq shearDot
      rw [hd1, hzr1, hzi1, hd2, hzr2, hzi2]
      ring
    rw [hstep1, hcs, one_mul]
    unfold extremeLiftHessQuad liftHessABC
    rw [hdX, hsqX, hdW1, hsqW1, hdW2, hsqW2, hdot1, hdot2]
  have hCS : (c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2 = 1 := by
    calc (c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2 = (c ^ 2 + s ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hcs]; ring
  have hP01 : evalNullPair (anisoNullPair 0) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) -
      evalNullPair (anisoNullPair 1) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
      evalNullPair (anisoNullPair 0) X D₁ D₂ - evalNullPair (anisoNullPair 1) X D₁ D₂ := by
    have hs1 : evalNullPair (anisoNullPair 0) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) -
        evalNullPair (anisoNullPair 1) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
        (c ^ 2 + s ^ 2) * (evalNullPair (anisoNullPair 0) X' W₁ W₂ -
          evalNullPair (anisoNullPair 1) X' W₁ W₂) := by
      dsimp only [evalNullPair, anisoNullPair, d_zr_d2, d_zi_d2]
      rw [hd1, hzr1, hzi1, hd2, hzr2, hzi2]
      ring
    rw [hs1, hcs, one_mul]
    have hs2 : evalNullPair (anisoNullPair 0) X' W₁ W₂ -
        evalNullPair (anisoNullPair 1) X' W₁ W₂ =
        ((c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2) *
          (evalNullPair (anisoNullPair 0) X D₁ D₂ - evalNullPair (anisoNullPair 1) X D₁ D₂) := by
      dsimp only [evalNullPair, anisoNullPair, d_zr_d2, d_zi_d2]
      rw [hdX, hzrX, hziX, hdW1, hzrW1, hziW1, hdW2, hzrW2, hziW2]
      ring
    rw [hs2, hCS, one_mul]
  have hP45 : evalNullPair (anisoNullPair 4) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) -
      evalNullPair (anisoNullPair 5) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
      evalNullPair (anisoNullPair 4) X D₁ D₂ - evalNullPair (anisoNullPair 5) X D₁ D₂ := by
    have hs1 : evalNullPair (anisoNullPair 4) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) -
        evalNullPair (anisoNullPair 5) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
        (c ^ 2 + s ^ 2) * (evalNullPair (anisoNullPair 4) X' W₁ W₂ -
          evalNullPair (anisoNullPair 5) X' W₁ W₂) := by
      dsimp only [evalNullPair, anisoNullPair, d_zr_z2, d_zi_z2]
      rw [hzr1, hzi1, hzr2, hzi2]
      ring
    rw [hs1, hcs, one_mul]
    have hs2 : evalNullPair (anisoNullPair 4) X' W₁ W₂ -
        evalNullPair (anisoNullPair 5) X' W₁ W₂ =
        ((c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2) ^ 2 *
          (evalNullPair (anisoNullPair 4) X D₁ D₂ - evalNullPair (anisoNullPair 5) X D₁ D₂) := by
      dsimp only [evalNullPair, anisoNullPair, d_zr_z2, d_zi_z2]
      rw [hzrX, hziX, hzrW1, hziW1, hzrW2, hziW2]
      ring
    rw [hs2, hCS]; ring
  have hP8 : evalNullPair (anisoNullPair 8) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
      evalNullPair (anisoNullPair 8) X D₁ D₂ := by
    have hs1 : evalNullPair (anisoNullPair 8) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
        (c ^ 2 + s ^ 2) * evalNullPair (anisoNullPair 8) X' W₁ W₂ := by
      dsimp only [evalNullPair, anisoNullPair, d_d3]
      rw [hd1, hw1, hd2, hw2]
      ring
    rw [hs1, hcs, one_mul]
    dsimp only [evalNullPair, anisoNullPair, d_d3]
    rw [hdX, hdW1, hwW1, hdW2, hwW2]
  have hP10 : evalNullPair (anisoNullPair 10) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
      evalNullPair (anisoNullPair 10) X D₁ D₂ := by
    have hs1 : evalNullPair (anisoNullPair 10) X' (c • W₁ + s • W₂) ((-s) • W₁ + c • W₂) =
        (c ^ 2 + s ^ 2) * evalNullPair (anisoNullPair 10) X' W₁ W₂ := by
      dsimp only [evalNullPair, anisoNullPair, d_d_z2]
      rw [hd1, hw1, hzr1, hzi1, hd2, hw2, hzr2, hzi2]
      ring
    rw [hs1, hcs, one_mul]
    have hsqX' : shearDiag X' ^ 2 + shearOff X' ^ 2 = shearDiag X ^ 2 + shearOff X ^ 2 := hsqX
    have hd1' : shearDiag X' * shearDiag W₁ + shearOff X' * shearOff W₁ =
        shearDiag X * shearDiag D₁ + shearOff X * shearOff D₁ := hdot1
    have hd2' : shearDiag X' * shearDiag W₂ + shearOff X' * shearOff W₂ =
        shearDiag X * shearDiag D₂ + shearOff X * shearOff D₂ := hdot2
    dsimp only [evalNullPair, anisoNullPair, d_d_z2]
    rw [hdX, hdW1, hwW1, hdW2, hwW2, hsqX', hd1', hd2']
  rw [hHess_dom, hP01, hP45, hP8, hP10]

private lemma extremeCalibratedDiss_diag_slice (t : ℝ) (X D₁ D₂ : Mat2)
    (hzi0 : shearOff X = 0) (hcf : IsCurlFreeJet D₁ D₂) :
    extremeCalibratedDiss t X D₁ D₂ =
      heatFlowDiagBlock t (X 0 0) (X 1 1) (D₁ 0 0) (D₂ 0 1) (D₁ 1 1) +
      heatFlowDiagBlock t (X 1 1) (X 0 0) (D₂ 1 1) (D₁ 1 0) (D₁ 0 1) := by
  rcases hcf with ⟨hcf0, hcf1⟩
  have hx10 : X 1 0 = -X 0 1 := by
    unfold shearOff at hzi0
    linarith
  rw [extremeCalibratedDiss_expand]
  dsimp only [extremeLiftHessQuad, liftHessABC, evalNullPair, anisoNullPair,
    d_zr_d2, d_zi_d2, d_zr_z2, d_zi_z2, d_d3, d_d_z2,
    divTrace, curlSkew, shearSq, shearDot, shearDiag, shearOff,
    heatFlowDiagBlock]
  rw [hcf0, hcf1, hx10]
  ring

/-- Pointwise nonnegativity of the calibrated periodic heat-flow dissipation of
`extremeSymStrainQuarticLift t` across all `t ∈ [1 / 3, 2 / 3]`, all `X ∈ ℝ^{2×2}`, and all
curl-free 1-jets `(D₁, D₂)`. -/
theorem extremeCalibratedDiss_nonneg {t : ℝ} (ht₁ : 1 / 3 ≤ t) (ht₂ : t ≤ 2 / 3)
    (X D₁ D₂ : Mat2) (hcf : IsCurlFreeJet D₁ D₂) :
    0 ≤ extremeCalibratedDiss t X D₁ D₂ := by
  obtain ⟨c, s, x, y, hcs, hdiagS⟩ := exists_rotMat_diag_of_isSymMat2 (isSymMat2_symPart X)
  let Q := rotMat c s
  let X' := Q.transpose * X * Q
  have hzi0 : shearOff X' = 0 := by
    have hsym_conj : Q.transpose * symPart X * Q = symPart X' := by
      dsimp [X', symPart]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul, Fin.sum_univ_two]
      ring
    rw [hsym_conj] at hdiagS
    have h01 := congr_fun (congr_fun hdiagS 0) 1
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
    unfold shearOff
    linarith
  rw [← extremeCalibratedDiss_rot_eq hcs t X D₁ D₂,
    extremeCalibratedDiss_diag_slice t X' (rotJet1 c s D₁ D₂) (rotJet2 c s D₁ D₂) hzi0
      (isCurlFreeJet_rotJet c s hcf)]
  exact add_nonneg
    (heatFlowDiagBlock_nonneg ht₁ ht₂ _ _ _ _ _)
    (heatFlowDiagBlock_nonneg ht₁ ht₂ _ _ _ _ _)

/-- **Morrey Quasiconvexity on the Extreme Boundary Arc `E_t` (`t ∈ [1 / 3, 2 / 3]`)**:
For every `t ∈ [1 / 3, 2 / 3]`, `extremeSymStrainQuarticLift t` is Morrey quasiconvex on
`ℝ^{2×2}`. -/
theorem quasiconvex_extremeSymStrainQuarticLift {t : ℝ} (ht₁ : 1 / 3 ≤ t) (ht₂ : t ≤ 2 / 3) :
    Quasiconvex (extremeSymStrainQuarticLift t) := by
  refine quasiconvex_of_anisoNullPair_heatFlow (extremeNullCoeff t)
    (continuous_symStrainQuarticLift (3 * t ^ 2 / 8) (-t) (1 - t))
    (continuous_liftDerivABC _ _ _)
    (fun X V₁ V₂ => by
      simp only [liftDerivABC, divTrace, shearSq, shearDot, shearDiag, shearOff, Matrix.add_apply]
      ring)
    (fun hY => hasDerivAt_liftABC _ _ _ (extremeSymStrainQuarticLift_eq_coords t) hY)
    (continuous_liftHessABC _ _ _)
    (fun hY hW => hasDerivAt_liftDerivABC _ _ _ hY hW)
    (fun X D₁ D₂ hcf => extremeCalibratedDiss_nonneg ht₁ ht₂ X D₁ D₂ hcf)

end TruthMines.Results.MorreySymmetricStrainQuartic
