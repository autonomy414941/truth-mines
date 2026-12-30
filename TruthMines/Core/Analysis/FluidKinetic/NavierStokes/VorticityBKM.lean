module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Fourier.PoissonSummation
public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.Convection

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3D Vorticity, Biot–Savart Law, and the Beale–Kato–Majda Logarithmic Sobolev Inequality

This module defines the 3D vorticity operator `ω = curl u` on `PeriodicSobolevVec 3 s = H^s(𝕋³)³`,
proves the Biot–Savart identity and enstrophy equality, defines the exact `L^∞` norms
(`linfNormVec`, `gradInfNorm`, `curlInfNorm`) compatible with `eLpNorm · ⊤ volume`, provides
iterated Fubini helpers on `Fin 3 → ℝ` and `UnitAddTorus (Fin 3)`, and proves the classical
Beale–Kato–Majda logarithmic Sobolev inequality on `𝕋³`:
`‖∇ u‖_{L^∞} ≤ C_BKM(s) * (1 + ‖curl u‖_{L^∞} * (1 + log (1 + ‖u‖_{H^s})))`
for every `s > 5/2` and every divergence-free `u ∈ H^s(𝕋³)³`.

References:
* J. T. Beale, T. Kato, and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D
  Euler equations*, Comm. Math. Phys. 94 (1984), 61–66.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Ch. 3, §3.2.
* J. C. Robinson, J. L. Rodrigo, and W. Sadowski, *The Three-Dimensional Navier–Stokes Equations*,
  Ch. 13, §13.1.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.NavierStokes

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace FourierTransform
open TruthMines.Core.Geometry.EuclideanPeriodization MeasureTheory Set Filter Topology

/-! ## 3D Vorticity Operator `curl` and Biot–Savart Law -/

/-- Spectral 3D curl symbol `(i ξ_k) × w`. -/
def curlSymbol (k : Fin 3 → ℤ) (w : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![Complex.I * ((torusFreq k 1 : ℂ) * w 2 - (torusFreq k 2 : ℂ) * w 1),
    Complex.I * ((torusFreq k 2 : ℂ) * w 0 - (torusFreq k 0 : ℂ) * w 2),
    Complex.I * ((torusFreq k 0 : ℂ) * w 1 - (torusFreq k 1 : ℂ) * w 0)]

/-- Spectral 3D curl (vorticity) operator `curl : H^{s+1}(𝕋³)³ →L[ℂ] H^s(𝕋³)³`. -/
def curlCLM (s : ℝ) : PeriodicSobolevVec 3 (s + 1) →L[ℂ] PeriodicSobolevVec 3 s :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => PeriodicSobolev 3 s)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      match i with
      | 0 => (partialDerivCLM 1 s).comp (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 (s + 1)) 2) -
             (partialDerivCLM 2 s).comp (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 (s + 1)) 1)
      | 1 => (partialDerivCLM 2 s).comp (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 (s + 1)) 0) -
             (partialDerivCLM 0 s).comp (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 (s + 1)) 2)
      | 2 => (partialDerivCLM 0 s).comp (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 (s + 1)) 1) -
             (partialDerivCLM 1 s).comp (PiLp.proj 2 (fun _ : Fin 3 => PeriodicSobolev 3 (s + 1)) 0))

@[simp]
theorem curlCLM_apply_zero (s : ℝ) (u : PeriodicSobolevVec 3 (s + 1)) :
    curlCLM s u 0 = partialDerivCLM 1 s (u 2) - partialDerivCLM 2 s (u 1) := rfl

@[simp]
theorem curlCLM_apply_one (s : ℝ) (u : PeriodicSobolevVec 3 (s + 1)) :
    curlCLM s u 1 = partialDerivCLM 2 s (u 0) - partialDerivCLM 0 s (u 2) := rfl

@[simp]
theorem curlCLM_apply_two (s : ℝ) (u : PeriodicSobolevVec 3 (s + 1)) :
    curlCLM s u 2 = partialDerivCLM 0 s (u 1) - partialDerivCLM 1 s (u 0) := rfl

theorem coeff_curlCLM (s : ℝ) (u : PeriodicSobolevVec 3 (s + 1))
    (i : Fin 3) (k : Fin 3 → ℤ) :
    (curlCLM s u i).coeff k = curlSymbol k (fun j => (u j).coeff k) i := by
  fin_cases i <;> simp [curlSymbol] <;> ring

theorem curlCLM_inclusion {s t : ℝ} (hst : t ≤ s) (u : PeriodicSobolevVec 3 (s + 1)) :
    inclusionVec hst (curlCLM s u) =
      curlCLM t (inclusionVec (by linarith : t + 1 ≤ s + 1) u) := by
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  rw [coeff_inclusionVec, coeff_curlCLM, coeff_curlCLM]
  congr 1; funext j; simp

theorem isRealVec_curlCLM (s : ℝ) {u : PeriodicSobolevVec 3 (s + 1)} (hu : IsRealVec u) :
    IsRealVec (curlCLM s u) := by
  intro i k
  fin_cases i
  · change (curlCLM s u 0).coeff (-k) = conj ((curlCLM s u 0).coeff k)
    rw [curlCLM_apply_zero, PeriodicSobolev.coeff_sub, PeriodicSobolev.coeff_sub, map_sub,
      isRealValued_partialDerivCLM 1 s (hu 2) k, isRealValued_partialDerivCLM 2 s (hu 1) k]
  · change (curlCLM s u 1).coeff (-k) = conj ((curlCLM s u 1).coeff k)
    rw [curlCLM_apply_one, PeriodicSobolev.coeff_sub, PeriodicSobolev.coeff_sub, map_sub,
      isRealValued_partialDerivCLM 2 s (hu 0) k, isRealValued_partialDerivCLM 0 s (hu 2) k]
  · change (curlCLM s u 2).coeff (-k) = conj ((curlCLM s u 2).coeff k)
    rw [curlCLM_apply_two, PeriodicSobolev.coeff_sub, PeriodicSobolev.coeff_sub, map_sub,
      isRealValued_partialDerivCLM 0 s (hu 1) k, isRealValued_partialDerivCLM 1 s (hu 0) k]

theorem isDivFree_curlCLM (s : ℝ) (u : PeriodicSobolevVec 3 (s + 1)) :
    IsDivFree (curlCLM s u) := by
  intro k
  rw [Fin.sum_univ_three]
  simp only [coeff_curlCLM, curlSymbol, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Vorticity `curl u ∈ H^{s-1}(𝕋³)³` for any `u ∈ H^s(𝕋³)³`. -/
def curlVec {s : ℝ} (u : PeriodicSobolevVec 3 s) : PeriodicSobolevVec 3 (s - 1) :=
  curlCLM (s - 1) (inclusionVec (by linarith : s - 1 + 1 ≤ s) u)

theorem coeff_curlVec {s : ℝ} (u : PeriodicSobolevVec 3 s) (i : Fin 3) (k : Fin 3 → ℤ) :
    (curlVec u i).coeff k = curlSymbol k (fun j => (u j).coeff k) i := by
  unfold curlVec
  rw [coeff_curlCLM]
  congr 1; funext j; simp

theorem norm_curlCLM_le (s : ℝ) (u : PeriodicSobolevVec 3 (s + 1)) :
    ‖curlCLM s u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hsq : ‖curlCLM s u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : ‖partialDerivCLM 1 s (u 2) - partialDerivCLM 2 s (u 1)‖ ^ 2 ≤
        2 * (‖partialDerivCLM 1 s (u 2)‖ ^ 2 + ‖partialDerivCLM 2 s (u 1)‖ ^ 2) := by
      have h := norm_sub_le (partialDerivCLM 1 s (u 2)) (partialDerivCLM 2 s (u 1))
      nlinarith [norm_nonneg (partialDerivCLM 1 s (u 2) - partialDerivCLM 2 s (u 1)),
        sq_nonneg (‖partialDerivCLM 1 s (u 2)‖ - ‖partialDerivCLM 2 s (u 1)‖)]
    have h1 : ‖partialDerivCLM 2 s (u 0) - partialDerivCLM 0 s (u 2)‖ ^ 2 ≤
        2 * (‖partialDerivCLM 2 s (u 0)‖ ^ 2 + ‖partialDerivCLM 0 s (u 2)‖ ^ 2) := by
      have h := norm_sub_le (partialDerivCLM 2 s (u 0)) (partialDerivCLM 0 s (u 2))
      nlinarith [norm_nonneg (partialDerivCLM 2 s (u 0) - partialDerivCLM 0 s (u 2)),
        sq_nonneg (‖partialDerivCLM 2 s (u 0)‖ - ‖partialDerivCLM 0 s (u 2)‖)]
    have h2 : ‖partialDerivCLM 0 s (u 1) - partialDerivCLM 1 s (u 0)‖ ^ 2 ≤
        2 * (‖partialDerivCLM 0 s (u 1)‖ ^ 2 + ‖partialDerivCLM 1 s (u 0)‖ ^ 2) := by
      have h := norm_sub_le (partialDerivCLM 0 s (u 1)) (partialDerivCLM 1 s (u 0))
      nlinarith [norm_nonneg (partialDerivCLM 0 s (u 1) - partialDerivCLM 1 s (u 0)),
        sq_nonneg (‖partialDerivCLM 0 s (u 1)‖ - ‖partialDerivCLM 1 s (u 0)‖)]
    have hb0 : ‖partialDerivCLM 2 s (u 0)‖ ^ 2 + ‖partialDerivCLM 1 s (u 0)‖ ^ 2 ≤ ‖u 0‖ ^ 2 := by
      have hs := norm_sq_succ_eq s (u 0)
      rw [Fin.sum_univ_three] at hs
      nlinarith [sq_nonneg ‖PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) (u 0)‖,
        sq_nonneg ‖partialDerivCLM 0 s (u 0)‖]
    have hb1 : ‖partialDerivCLM 2 s (u 1)‖ ^ 2 + ‖partialDerivCLM 0 s (u 1)‖ ^ 2 ≤ ‖u 1‖ ^ 2 := by
      have hs := norm_sq_succ_eq s (u 1)
      rw [Fin.sum_univ_three] at hs
      nlinarith [sq_nonneg ‖PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) (u 1)‖,
        sq_nonneg ‖partialDerivCLM 1 s (u 1)‖]
    have hb2 : ‖partialDerivCLM 1 s (u 2)‖ ^ 2 + ‖partialDerivCLM 0 s (u 2)‖ ^ 2 ≤ ‖u 2‖ ^ 2 := by
      have hs := norm_sq_succ_eq s (u 2)
      rw [Fin.sum_univ_three] at hs
      nlinarith [sq_nonneg ‖PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) (u 2)‖,
        sq_nonneg ‖partialDerivCLM 2 s (u 2)‖]
    simp only [curlCLM_apply_zero, curlCLM_apply_one, curlCLM_apply_two]
    linarith
  have hnn : 0 ≤ Real.sqrt 2 * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hsq) hnn

/-- Classical physical-space bridge: the pullback of `curlCLM` equals the classical coordinate
curl of `liftReal` on `ℝ³` whenever `s > 3/2`. -/
theorem hasDerivAt_curl_liftReal {s : ℝ} (hs : 3 < 2 * s)
    (u : PeriodicSobolevVec 3 (s + 1)) (x : Space 3) :
    let hs1 : 3 < 2 * (s + 1) := by linarith
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    HasDerivAt (fun t : ℝ => liftReal hs1 (u 2) (x + t • e 1) - liftReal hs1 (u 1) (x + t • e 2))
      (liftReal hs (curlCLM s u 0) x) 0 ∧
    HasDerivAt (fun t : ℝ => liftReal hs1 (u 0) (x + t • e 2) - liftReal hs1 (u 2) (x + t • e 0))
      (liftReal hs (curlCLM s u 1) x) 0 ∧
    HasDerivAt (fun t : ℝ => liftReal hs1 (u 1) (x + t • e 0) - liftReal hs1 (u 0) (x + t • e 1))
      (liftReal hs (curlCLM s u 2) x) 0 := by
  intro hs1 e
  have hs2 : 3 + 2 < 2 * (s + 1) := by linarith
  have hd : ∀ (j i : Fin 3),
      HasDerivAt (fun t : ℝ => liftReal hs1 (u i) (x + t • e j))
        (liftReal hs (partialDerivCLM j s (u i)) x) 0 := fun j i => by
    have h := hasDerivAt_liftReal hs1 hs2 j (u i) x
    have hl : ∀ (x : Space 3),
        liftReal (by linarith : (3 : ℝ) < 2 * (s + 1 - 1))
          (partialDerivCLM j (s + 1 - 1)
            (PeriodicSobolev.inclusionCLM (by linarith : s + 1 - 1 + 1 ≤ s + 1) (u i))) x =
          liftReal hs (partialDerivCLM j s (u i)) x := fun x => by
      simp only [liftReal]
      rw [← (hasSum_toContinuousMapCLM_apply _ _ _).tsum_eq,
          ← (hasSum_toContinuousMapCLM_apply _ _ _).tsum_eq]
      refine tsum_congr fun k => ?_; simp
    have hcast : ∀ (t : ℝ) (ht : t = s + 1) (f : PeriodicSobolev 3 (s + 1)),
        (congrArg (PeriodicSobolev 3) ht).mpr f =
          PeriodicSobolev.inclusionCLM (d := 3) ht.le f := by
      intro t ht f; subst ht; simp
    simpa only [e, EuclideanSpace.basisFun_apply] using h.congr_deriv (by
      have hl' : liftReal (by linarith : (3 : ℝ) < 2 * (s + 1 - 1))
          (partialDerivCLM j (s + 1 - 1)
            ((congrArg (PeriodicSobolev 3) (by ring : s + 1 - 1 + 1 = s + 1)).mpr (u i))) x =
          liftReal (by linarith : (3 : ℝ) < 2 * (s + 1 - 1))
          (partialDerivCLM j (s + 1 - 1)
            (PeriodicSobolev.inclusionCLM (by linarith : s + 1 - 1 + 1 ≤ s + 1) (u i))) x := by
        rw [hcast (s + 1 - 1 + 1) (by ring)]
      exact hl'.trans (hl x))
  have hsub : ∀ (a b : PeriodicSobolev 3 s),
      liftReal hs a x - liftReal hs b x = liftReal hs (a - b) x := fun a b => by
    simp [liftReal, map_sub]
  refine ⟨?_, ?_, ?_⟩
  · have h := (hd 1 2).sub (hd 2 1)
    rw [hsub, ← curlCLM_apply_zero] at h
    exact h
  · have h := (hd 2 0).sub (hd 0 2)
    rw [hsub, ← curlCLM_apply_one] at h
    exact h
  · have h := (hd 0 1).sub (hd 1 0)
    rw [hsub, ← curlCLM_apply_two] at h
    exact h

/-- Vector identity `(i ξ_k) × ((i ξ_k) × w) = ‖ξ_k‖² w - (ξ_k · w) ξ_k`. -/
theorem curlSymbol_curlSymbol (k : Fin 3 → ℤ) (w : Fin 3 → ℂ) (i : Fin 3) :
    curlSymbol k (curlSymbol k w) i =
      ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * w i -
        (∑ j : Fin 3, (torusFreq k j : ℂ) * w j) * (torusFreq k i : ℂ) := by
  have hsq : ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) =
      (torusFreq k 0 : ℂ) ^ 2 + (torusFreq k 1 : ℂ) ^ 2 + (torusFreq k 2 : ℂ) ^ 2 := by
    rw [norm_torusFreq_sq, Fin.sum_univ_three]
    simp only [torusFreq_apply]; push_cast; ring
  rw [hsq, Fin.sum_univ_three]
  fin_cases i
  · change curlSymbol k (curlSymbol k w) 0 =
      ((torusFreq k 0 : ℂ) ^ 2 + (torusFreq k 1 : ℂ) ^ 2 + (torusFreq k 2 : ℂ) ^ 2) * w 0 -
        ((torusFreq k 0 : ℂ) * w 0 + (torusFreq k 1 : ℂ) * w 1 + (torusFreq k 2 : ℂ) * w 2) * (torusFreq k 0 : ℂ)
    simp only [curlSymbol, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring_nf; simp only [Complex.I_sq]; ring
  · change curlSymbol k (curlSymbol k w) 1 =
      ((torusFreq k 0 : ℂ) ^ 2 + (torusFreq k 1 : ℂ) ^ 2 + (torusFreq k 2 : ℂ) ^ 2) * w 1 -
        ((torusFreq k 0 : ℂ) * w 0 + (torusFreq k 1 : ℂ) * w 1 + (torusFreq k 2 : ℂ) * w 2) * (torusFreq k 1 : ℂ)
    simp only [curlSymbol, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring_nf; simp only [Complex.I_sq]; ring
  · change curlSymbol k (curlSymbol k w) 2 =
      ((torusFreq k 0 : ℂ) ^ 2 + (torusFreq k 1 : ℂ) ^ 2 + (torusFreq k 2 : ℂ) ^ 2) * w 2 -
        ((torusFreq k 0 : ℂ) * w 0 + (torusFreq k 1 : ℂ) * w 1 + (torusFreq k 2 : ℂ) * w 2) * (torusFreq k 2 : ℂ)
    simp only [curlSymbol, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring_nf; simp only [Complex.I_sq]; ring

/-- **Biot–Savart spectral identity**: for divergence-free `u ∈ H^{s+1}(𝕋³)³`,
`‖torusFreq k‖² * û_i(k) = ((i ξ_k) × ω̂(k))_i` for every `k ∈ ℤ³`. -/
theorem biot_savart_coeff {s : ℝ} {u : PeriodicSobolevVec 3 (s + 1)} (hdiv : IsDivFree u)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * (u i).coeff k =
      curlSymbol k (fun j => (curlCLM s u j).coeff k) i := by
  have hrew : (fun j => (curlCLM s u j).coeff k) = curlSymbol k (fun j => (u j).coeff k) :=
    funext fun j => coeff_curlCLM s u j k
  rw [hrew, curlSymbol_curlSymbol, hdiv k, zero_mul, sub_zero]

/-- For divergence-free `u ∈ H^{s+2}(𝕋³)³`, `-Δ u = curl (curl u)`. -/
theorem negLaplacianVec_eq_curl_curl {s : ℝ} {u : PeriodicSobolevVec 3 (s + 2)}
    (hdiv : IsDivFree u) :
    negLaplacianVec s u =
      curlCLM s (curlCLM (s + 1) (inclusionVec (by linarith : s + 1 + 1 ≤ s + 2) u)) := by
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  rw [coeff_negLaplacianVec, coeff_curlCLM]
  have hrew : (fun j => (curlCLM (s + 1) (inclusionVec (by linarith : s + 1 + 1 ≤ s + 2) u) j).coeff k) =
      curlSymbol k (fun j => (u j).coeff k) := by
    funext j; rw [coeff_curlCLM]; congr 1; funext l; simp
  rw [hrew, curlSymbol_curlSymbol, hdiv k, zero_mul, sub_zero]

/-- **Enstrophy identity**: for divergence-free `u ∈ H¹(𝕋³)³`,
`‖curl u‖_{L²}² = ‖∇ u‖_{L²}²`. -/
theorem norm_curl_sq_eq_gradNormSq {u : PeriodicSobolevVec 3 1} (hdiv : IsDivFree u) :
    ‖curlCLM 0 (inclusionVec (by norm_num : (0 : ℝ) + 1 ≤ 1) u)‖ ^ 2 =
      gradNormSq (inclusionVec (by norm_num : (0 : ℝ) ≤ 1) u) := by
  have hpt : ∀ k : Fin 3 → ℤ,
      ∑ i : Fin 3, ‖curlSymbol k (fun j => (u j).coeff k) i‖ ^ 2 =
        ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u i).coeff k‖ ^ 2 := fun k => by
    have hsum : ∀ z : ℂ, ‖z‖ ^ 2 = (conj z * z).re := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hL : ∑ i : Fin 3, ‖curlSymbol k (fun j => (u j).coeff k) i‖ ^ 2 =
        (∑ i : Fin 3, conj (curlSymbol k (fun j => (u j).coeff k) i) *
          curlSymbol k (fun j => (u j).coeff k) i).re := by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => hsum _
    have hR : ‖torusFreq k‖ ^ 2 * ∑ i : Fin 3, ‖(u i).coeff k‖ ^ 2 =
        (∑ i : Fin 3, ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) *
          (conj ((u i).coeff k) * (u i).coeff k)).re := by
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsum]
    have hlagrange : ∑ i : Fin 3, conj (curlSymbol k (fun j => (u j).coeff k) i) *
          curlSymbol k (fun j => (u j).coeff k) i =
        ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) *
          ∑ i : Fin 3, conj ((u i).coeff k) * (u i).coeff k -
        conj (∑ i : Fin 3, (torusFreq k i : ℂ) * (u i).coeff k) *
          (∑ i : Fin 3, (torusFreq k i : ℂ) * (u i).coeff k) := by
      have htk : ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) =
          (torusFreq k 0 : ℂ) ^ 2 + (torusFreq k 1 : ℂ) ^ 2 + (torusFreq k 2 : ℂ) ^ 2 := by
        rw [norm_torusFreq_sq, Fin.sum_univ_three]; simp only [torusFreq_apply]; push_cast; ring
      rw [htk, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [curlSymbol, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, map_mul, map_sub, map_add, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hL, hR, hlagrange, hdiv k, map_zero, zero_mul, sub_zero, Finset.mul_sum]
  have hhas : HasSum (fun k : Fin 3 → ℤ =>
      ∑ i : Fin 3, ‖(curlCLM 0 (inclusionVec (by norm_num : (0 : ℝ) + 1 ≤ 1) u) i).coeff k‖ ^ 2)
      (‖curlCLM 0 (inclusionVec (by norm_num : (0 : ℝ) + 1 ≤ 1) u)‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine hasSum_sum fun i _ => ?_
    simpa only [Real.rpow_zero, one_mul] using
      PeriodicSobolev.hasSum_norm_sq_eq (curlCLM 0 (inclusionVec (by norm_num : (0 : ℝ) + 1 ≤ 1) u) i)
  rw [← hhas.tsum_eq]
  unfold gradNormSq
  refine tsum_congr fun k => ?_
  have hrew : ∀ i : Fin 3,
      (curlCLM 0 (inclusionVec (by norm_num : (0 : ℝ) + 1 ≤ 1) u) i).coeff k =
        curlSymbol k (fun j => (u j).coeff k) i := fun i => by
    rw [coeff_curlCLM]; congr 1; funext j; simp
  simp_rw [hrew, coeff_inclusionVec]
  exact hpt k

/-- Real-valued scale-invariant Biot–Savart multiplier symbol for `∂_m u_ℓ` in terms of `ω_p`:
homogeneous of degree `0` (`2π` cancels). -/
def biotSavartSymbol (m ℓ p : Fin 3) (ξ : Space 3) : ℝ :=
  if ‖ξ‖ = 0 then 0
  else
    let num : ℝ :=
      match ℓ, p with
      | 0, 1 => ξ m * ξ 2
      | 0, 2 => -(ξ m * ξ 1)
      | 1, 0 => -(ξ m * ξ 2)
      | 1, 2 => ξ m * ξ 0
      | 2, 0 => ξ m * ξ 1
      | 2, 1 => -(ξ m * ξ 0)
      | _, _ => 0
    num / ‖ξ‖ ^ 2

theorem biotSavartSymbol_scale (m ℓ p : Fin 3) {c : ℝ} (hc : 0 < c) (ξ : Space 3) :
    biotSavartSymbol m ℓ p (c • ξ) = biotSavartSymbol m ℓ p ξ := by
  by_cases hξ : ‖ξ‖ = 0
  · simp [biotSavartSymbol, norm_smul, Real.norm_of_nonneg hc.le, hξ]
  · have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have hcs : ‖c • ξ‖ ≠ 0 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]; exact mul_ne_zero hc.ne' hξ
    unfold biotSavartSymbol
    rw [ite_eq_right hcs, ite_eq_right hξ, norm_smul, Real.norm_of_nonneg hc.le]
    fin_cases ℓ <;> fin_cases p <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, mul_pow] <;>
      field_simp [hc2] <;>
      ring

/-- Exact spectral gradient recovery from vorticity via `biotSavartSymbol`. -/
theorem grad_coeff_eq_biot_savart {s : ℝ} {u : PeriodicSobolevVec 3 (s + 1)} (hdiv : IsDivFree u)
    (m ℓ : Fin 3) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    Complex.I * (torusFreq k m : ℂ) * (u ℓ).coeff k =
      ∑ p : Fin 3,
        ((biotSavartSymbol m ℓ p (WithLp.toLp 2 fun i => (k i : ℝ)) : ℝ) : ℂ) *
          (curlCLM s u p).coeff k := by
  let ξk : Space 3 := WithLp.toLp 2 fun i => (k i : ℝ)
  have hξ_pos : 0 < ‖ξk‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    refine norm_pos_iff.mpr fun hz => hi ?_
    have := congrArg (fun v : Space 3 => v i) hz
    have hki : (k i : ℝ) = 0 := by simpa [ξk] using this
    exact_mod_cast hki
  have htf : ∀ i : Fin 3, torusFreq k i = 2 * Real.pi * ξk i := fun i => by
    simp [torusFreq_apply, ξk]
  have htf_norm : ‖torusFreq k‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖ξk‖ ^ 2 := by
    rw [norm_torusFreq_sq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ξk, Real.norm_eq_abs, sq_abs, mul_pow]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) 2).ne'
  have hξsq_ne : ((‖ξk‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos hξ_pos 2).ne'
  have hbs := biot_savart_coeff hdiv ℓ k
  have hmul : ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * (Complex.I * (torusFreq k m : ℂ) * (u ℓ).coeff k) =
      Complex.I * (torusFreq k m : ℂ) * curlSymbol k (fun j => (curlCLM s u j).coeff k) ℓ := by
    rw [← hbs]; ring
  have hdiv_eq : Complex.I * (torusFreq k m : ℂ) * (u ℓ).coeff k =
      Complex.I * (torusFreq k m : ℂ) * curlSymbol k (fun j => (curlCLM s u j).coeff k) ℓ /
        ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) := by
    have hpos : ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (norm_torusFreq_sq_pos hk).ne'
    exact eq_div_of_mul_eq hpos (by rw [mul_comm]; exact hmul)
  have hξ_ne : ‖WithLp.toLp 2 fun i => (k i : ℝ)‖ ≠ 0 := hξ_pos.ne'
  rw [hdiv_eq, Fin.sum_univ_three]
  unfold biotSavartSymbol
  rw [ite_eq_right hξ_ne, ite_eq_right hξ_ne, ite_eq_right hξ_ne, htf_norm]
  fin_cases ℓ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlSymbol,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, htf, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_zero, zero_div, zero_mul, zero_add] <;>
    field_simp [h2pi_ne, hξsq_ne] <;>
    ring_nf <;>
    (try simp only [Complex.I_sq, ξk, Complex.ofReal_neg, Complex.ofReal_mul]) <;>
    ring

/-! ## Continuous Embedding `H^s(𝕋³)³ ↪ C(𝕋³, ℂ³)` and Exact `L^∞` Norms -/

/-- Continuous vector Sobolev embedding `H^s(𝕋³)³ →L[ℂ] C(𝕋³, EuclideanSpace ℂ (Fin 3))`
for `3 < 2 * s`. -/
def toContinuousMapVecCLM {s : ℝ} (hs : 3 < 2 * s) :
    PeriodicSobolevVec 3 s →L[ℂ] C(UnitAddTorus (Fin 3), EuclideanSpace ℂ (Fin 3)) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨fun x => WithLp.toLp 2 fun i : Fin 3 => toContinuousMapCLM hs (u i) x,
         (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
           (continuous_pi fun i => (toContinuousMapCLM hs (u i)).continuous)⟩
      map_add' := fun u v => by ext x i; simp [map_add]
      map_smul' := fun c u => by ext x i; simp [map_smul] }
    (sobolevEmbedConst 3 s)
    (fun u => by
      rw [ContinuousMap.norm_le _ (mul_nonneg (sobolevEmbedConst_nonneg 3 s) (norm_nonneg u))]
      intro x
      have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 => toContinuousMapCLM hs (u i) x)‖ ^ 2 ≤
          (sobolevEmbedConst 3 s * ‖u‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ‖toContinuousMapCLM hs (u i) x‖ ≤ sobolevEmbedConst 3 s * ‖u i‖ :=
          ((toContinuousMapCLM hs (u i)).norm_coe_le_norm x).trans
            (norm_toContinuousMapCLM_le hs (u i))
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
      exact le_of_sq_le_sq hsq (mul_nonneg (sobolevEmbedConst_nonneg 3 s) (norm_nonneg u)))

@[simp]
theorem toContinuousMapVecCLM_apply {s : ℝ} (hs : 3 < 2 * s)
    (u : PeriodicSobolevVec 3 s) (x : UnitAddTorus (Fin 3)) (i : Fin 3) :
    toContinuousMapVecCLM hs u x i = toContinuousMapCLM hs (u i) x := rfl

/-- Exact Euclidean `L^∞(𝕋³)` norm `sup_{x ∈ 𝕋³} ‖u(x)‖₂` of `u ∈ H^s(𝕋³)³` (`3 < 2 * s`). -/
def linfNormVec {s : ℝ} (hs : 3 < 2 * s) (u : PeriodicSobolevVec 3 s) : ℝ :=
  ‖toContinuousMapVecCLM hs u‖

theorem linfNormVec_nonneg {s : ℝ} (hs : 3 < 2 * s) (u : PeriodicSobolevVec 3 s) :
    0 ≤ linfNormVec hs u := norm_nonneg _

theorem norm_apply_le_linfNormVec {s : ℝ} (hs : 3 < 2 * s) (u : PeriodicSobolevVec 3 s)
    (x : UnitAddTorus (Fin 3)) (i : Fin 3) :
    ‖toContinuousMapCLM hs (u i) x‖ ≤ linfNormVec hs u :=
  (PiLp.norm_apply_le (toContinuousMapVecCLM hs u x) i).trans
    ((toContinuousMapVecCLM hs u).norm_coe_le_norm x)

theorem linfNormVec_le_sobolev {s : ℝ} (hs : 3 < 2 * s) (u : PeriodicSobolevVec 3 s) :
    linfNormVec hs u ≤ sobolevEmbedConst 3 s * ‖u‖ :=
  (toContinuousMapVecCLM hs).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (sobolevEmbedConst_nonneg 3 s) _) u

/-- Exact agreement of `linfNormVec` with the Haar essential supremum `eLpNorm · ⊤ volume`. -/
theorem linfNormVec_eq_eLpNorm {s : ℝ} (hs : 3 < 2 * s) (u : PeriodicSobolevVec 3 s) :
    ENNReal.ofReal (linfNormVec hs u) =
      eLpNorm (fun x : UnitAddTorus (Fin 3) =>
        WithLp.toLp 2 fun i : Fin 3 =>
          toL2VecEquiv 3 (inclusionVec (by linarith : (0 : ℝ) ≤ s) u) i x) ⊤ volume := by
  let fC := toContinuousMapVecCLM hs u
  let fL : UnitAddTorus (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun x =>
    WithLp.toLp 2 fun i : Fin 3 =>
      toL2VecEquiv 3 (inclusionVec (by linarith : (0 : ℝ) ≤ s) u) i x
  have hae : fL =ᵐ[volume] fC := by
    have hi : ∀ i : Fin 3, ∀ᵐ x ∂volume, fL x i = fC x i := fun i => by
      have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (toContinuousMapCLM hs (u i))
      rw [toLp_toContinuousMapCLM hs (u i)] at h1
      have h2 : PeriodicSobolev.toL2CLM (by linarith : (0 : ℝ) ≤ s) (u i) =
          toL2VecEquiv 3 (inclusionVec (by linarith : (0 : ℝ) ≤ s) u) i := by
        simp [PeriodicSobolev.toL2CLM, toL2VecEquiv]
      rw [h2] at h1
      exact h1.mono fun x hx => by simpa [fL, fC] using hx
    filter_upwards [ae_all_iff.mpr hi] with x hx
    exact PiLp.ext hx
  have hfC_meas : AEStronglyMeasurable fC volume := fC.continuous.aestronglyMeasurable
  rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top hfC_meas]
  apply le_antisymm
  · have hopen_pos : ∀ U : Set (UnitAddTorus (Fin 3)), IsOpen U → U.Nonempty → volume U ≠ 0 :=
      fun U hU hne => (hU.measure_pos volume hne).ne'
    have hpt : ∀ x : UnitAddTorus (Fin 3), ‖fC x‖ₑ ≤ eLpNormEssSup fC volume := by
      intro x
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hεr : 0 < (ε : ℝ) := by exact_mod_cast hε
      let U : Set (UnitAddTorus (Fin 3)) := {y | ‖fC x‖ - (ε : ℝ) < ‖fC y‖}
      have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp fC.continuous)
      have hU_ne : U.Nonempty := ⟨x, by change ‖fC x‖ - (ε : ℝ) < ‖fC x‖; linarith⟩
      have hvol_ne : volume U ≠ 0 := hopen_pos U hU_open hU_ne
      have hae_le : ∀ᵐ y ∂volume, ‖fC y‖ₑ ≤ eLpNormEssSup fC volume := ae_le_eLpNormEssSup
      have hnonempty : (U ∩ {y | ‖fC y‖ₑ ≤ eLpNormEssSup fC volume}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : U ⊆ {y | ¬ ‖fC y‖ₑ ≤ eLpNormEssSup fC volume} := fun y hy hle =>
          Set.notMem_empty y (hemp ▸ ⟨hy, hle⟩)
        exact hvol_ne (measure_mono_null hsub (ae_iff.mp hae_le))
      obtain ⟨y, hyU, hyle⟩ := hnonempty
      have h1 : ENNReal.ofReal (‖fC x‖ - (ε : ℝ)) ≤ ‖fC y‖ₑ := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hyU.le
      have h2 : ‖fC x‖ₑ ≤ ENNReal.ofReal (‖fC x‖ - (ε : ℝ)) + (ε : ℝ≥0∞) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        by_cases hsub : 0 ≤ ‖fC x‖ - (ε : ℝ)
        · rw [← ENNReal.ofReal_add hsub hεr.le]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hsub), zero_add]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      exact h2.trans (add_le_add_left (h1.trans hyle) _)
    rw [show linfNormVec hs u = ‖fC‖ from rfl]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have hfin : eLpNormEssSup fC volume ≠ ⊤ :=
      (eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => fC.norm_coe_le_norm x)).trans_lt
        ENNReal.ofReal_lt_top |>.ne
    rw [ContinuousMap.norm_le _ ENNReal.toReal_nonneg]
    intro x
    have hx := hpt x
    rw [← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hx
  · exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => fC.norm_coe_le_norm x)

/-- Exact `L^∞` norm of the velocity gradient `∇ u` (`∑_{m,ℓ} ‖∂_m u_ℓ‖_{L^∞}`). -/
def gradInfNorm {s : ℝ} (hs : 5 < 2 * s) (u : PeriodicSobolevVec 3 s) : ℝ :=
  ∑ m : Fin 3, ∑ ℓ : Fin 3,
    ‖toContinuousMapCLM (by linarith : (3 : ℝ) < 2 * (s - 1))
      (partialDerivCLM m (s - 1) (inclusionVec (by linarith : s - 1 + 1 ≤ s) u ℓ))‖

theorem gradInfNorm_nonneg {s : ℝ} (hs : 5 < 2 * s) (u : PeriodicSobolevVec 3 s) :
    0 ≤ gradInfNorm hs u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_partialDeriv_apply_le_gradInfNorm {s : ℝ} (hs : 5 < 2 * s)
    (u : PeriodicSobolevVec 3 s) (m ℓ : Fin 3) (x : UnitAddTorus (Fin 3)) :
    ‖toContinuousMapCLM (by linarith : (3 : ℝ) < 2 * (s - 1))
      (partialDerivCLM m (s - 1) (inclusionVec (by linarith : s - 1 + 1 ≤ s) u ℓ)) x‖ ≤
      gradInfNorm hs u := by
  have h1 := (toContinuousMapCLM (by linarith : (3 : ℝ) < 2 * (s - 1))
    (partialDerivCLM m (s - 1) (inclusionVec (by linarith : s - 1 + 1 ≤ s) u ℓ))).norm_coe_le_norm x
  have h2 := Finset.single_le_sum (s := Finset.univ)
    (f := fun l : Fin 3 => ‖toContinuousMapCLM (by linarith : (3 : ℝ) < 2 * (s - 1))
      (partialDerivCLM m (s - 1) (inclusionVec (by linarith : s - 1 + 1 ≤ s) u l))‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ ℓ)
  have h3 := Finset.single_le_sum (s := Finset.univ)
    (f := fun k : Fin 3 => ∑ l : Fin 3, ‖toContinuousMapCLM (by linarith : (3 : ℝ) < 2 * (s - 1))
      (partialDerivCLM k (s - 1) (inclusionVec (by linarith : s - 1 + 1 ≤ s) u l))‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ m)
  exact h1.trans (h2.trans h3)

theorem gradInfNorm_le_sobolev {s : ℝ} (hs : 5 < 2 * s) (u : PeriodicSobolevVec 3 s) :
    gradInfNorm hs u ≤ 9 * sobolevEmbedConst 3 (s - 1) * ‖u‖ := by
  have hterm : ∀ m ℓ : Fin 3,
      ‖toContinuousMapCLM (by linarith : (3 : ℝ) < 2 * (s - 1))
        (partialDerivCLM m (s - 1) (inclusionVec (by linarith : s - 1 + 1 ≤ s) u ℓ))‖ ≤
        sobolevEmbedConst 3 (s - 1) * ‖u‖ := fun m ℓ => by
    calc _ ≤ sobolevEmbedConst 3 (s - 1) *
            ‖partialDerivCLM m (s - 1) (inclusionVec (by linarith : s - 1 + 1 ≤ s) u ℓ)‖ :=
            norm_toContinuousMapCLM_le _ _
      _ ≤ sobolevEmbedConst 3 (s - 1) * ‖u ℓ‖ :=
            mul_le_mul_of_nonneg_left
              ((norm_partialDerivCLM_le m (s - 1) _).trans
                (by simpa [inclusionVec_apply] using PeriodicSobolev.norm_inclusionCLM_le _ (u ℓ)))
              (sobolevEmbedConst_nonneg 3 (s - 1))
      _ ≤ sobolevEmbedConst 3 (s - 1) * ‖u‖ :=
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u ℓ) (sobolevEmbedConst_nonneg 3 (s - 1))
  calc gradInfNorm hs u
      ≤ ∑ _m : Fin 3, ∑ _ℓ : Fin 3, sobolevEmbedConst 3 (s - 1) * ‖u‖ :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun ℓ _ => hterm m ℓ
    _ = 9 * sobolevEmbedConst 3 (s - 1) * ‖u‖ := by simp; ring

theorem continuous_gradInfNorm {s : ℝ} (hs : 5 < 2 * s) :
    Continuous (gradInfNorm hs) := by
  unfold gradInfNorm
  refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun ℓ _ => ?_
  refine continuous_norm.comp ((toContinuousMapCLM _).continuous.comp ?_)
  exact (partialDerivCLM m (s - 1)).continuous.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => PeriodicSobolev 3 (s - 1 + 1)) ℓ).comp
      (inclusionVec (by linarith : s - 1 + 1 ≤ s)).continuous)

/-- Exact `L^∞(𝕋³)` vorticity norm `‖curl u‖_{L^∞}`. -/
def curlInfNorm {s : ℝ} (hs : 5 < 2 * s) (u : PeriodicSobolevVec 3 s) : ℝ :=
  linfNormVec (by linarith : (3 : ℝ) < 2 * (s - 1)) (curlVec u)

theorem curlInfNorm_nonneg {s : ℝ} (hs : 5 < 2 * s) (u : PeriodicSobolevVec 3 s) :
    0 ≤ curlInfNorm hs u := linfNormVec_nonneg _ _

theorem curlInfNorm_eq_eLpNorm {s : ℝ} (hs : 5 < 2 * s) (u : PeriodicSobolevVec 3 s) :
    ENNReal.ofReal (curlInfNorm hs u) =
      eLpNorm (fun x : UnitAddTorus (Fin 3) =>
        WithLp.toLp 2 fun i : Fin 3 =>
          toL2VecEquiv 3 (inclusionVec (by linarith : (0 : ℝ) ≤ s - 1) (curlVec u)) i x)
        ⊤ volume :=
  linfNormVec_eq_eLpNorm (by linarith : (3 : ℝ) < 2 * (s - 1)) (curlVec u)

theorem continuous_curlInfNorm {s : ℝ} (hs : 5 < 2 * s) :
    Continuous (curlInfNorm hs) :=
  continuous_norm.comp <| (toContinuousMapVecCLM _).continuous.comp <|
    (curlCLM (s - 1)).continuous.comp (inclusionVec (by linarith : s - 1 + 1 ≤ s)).continuous

/-! ## Iterated Fubini Helpers on `ℝ³` and `𝕋³` -/

/-- Measure-preserving equivalence `(Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ`. -/
def fin3EquivProd : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  measurable_invFun := measurable_pi_iff.mpr fun i => by
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd

theorem measurePreserving_fin3EquivProd :
    MeasurePreserving fin3EquivProd (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      (volume : Measure (Fin 3 → ℝ)) ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 : MeasurePreserving
      (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h12 := h2.comp h1
  refine ⟨fin3EquivProd.measurable, ?_⟩
  exact h12.map_eq

theorem integral_fin3_eq_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 3 → ℝ) → E} (hf : Integrable f volume) :
    ∫ x : Fin 3 → ℝ, f x =
      ∫ x₀ : ℝ, ∫ x₁ : ℝ, ∫ x₂ : ℝ, f ![x₀, x₁, x₂] := by
  have hf' : Integrable (fun p : ℝ × ℝ × ℝ => f ![p.1, p.2.1, p.2.2]) volume :=
    (measurePreserving_fin3EquivProd.symm).integrable_comp_emb
      fin3EquivProd.symm.measurableEmbedding |>.mpr hf
  have h1 : ∫ x : Fin 3 → ℝ, f x = ∫ p : ℝ × ℝ × ℝ, f ![p.1, p.2.1, p.2.2] := by
    have := (measurePreserving_fin3EquivProd.symm.integral_comp' f).symm
    exact this
  rw [h1, show (volume : Measure (ℝ × ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
      integral_prod _ (by exact hf')]
  refine integral_congr_ae ?_
  filter_upwards [hf'.prod_right_ae] with x₀ hx₀
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl]
  exact integral_prod _ (by exact hx₀)

theorem integrable_fin3_to_iter {E : Type*} [NormedAddCommGroup E]
    {f : (Fin 3 → ℝ) → E} (hf : Integrable f volume) :
    Integrable (fun p : ℝ × ℝ × ℝ => f ![p.1, p.2.1, p.2.2]) volume :=
  (measurePreserving_fin3EquivProd.symm).integrable_comp_emb
    fin3EquivProd.symm.measurableEmbedding |>.mpr hf

theorem lintegral_fin3_eq_iter (f : (Fin 3 → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : Fin 3 → ℝ, f x =
      ∫⁻ x₀ : ℝ, ∫⁻ x₁ : ℝ, ∫⁻ x₂ : ℝ, f ![x₀, x₁, x₂] := by
  have h1 : ∫⁻ x : Fin 3 → ℝ, f x = ∫⁻ p : ℝ × ℝ × ℝ, f ![p.1, p.2.1, p.2.2] := by
    have := (measurePreserving_fin3EquivProd.symm.lintegral_comp_emb
      fin3EquivProd.symm.measurableEmbedding f).symm
    exact this
  rw [h1, show (volume : Measure (ℝ × ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
      lintegral_prod (f := fun p : ℝ × ℝ × ℝ => f ![p.1, p.2.1, p.2.2])
        (hf.comp fin3EquivProd.symm.measurable).aemeasurable]
  refine lintegral_congr fun x₀ => ?_
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl]
  exact lintegral_prod _ ((hf.comp fin3EquivProd.symm.measurable).comp
    (measurable_const.prodMk measurable_id)).aemeasurable

theorem lintegral_torus3_eq_iter (f : UnitAddTorus (Fin 3) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : UnitAddTorus (Fin 3), f x =
      ∫⁻ x₀ in Ioc (0 : ℝ) 1, ∫⁻ x₁ in Ioc (0 : ℝ) 1, ∫⁻ x₂ in Ioc (0 : ℝ) 1,
        f (fun i => (![x₀, x₁, x₂] i : UnitAddCircle)) := by
  let S : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ∀ i : Fin 3, x i ∈ Ioc (0 : ℝ) (0 + 1)}
  have hS : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  rw [UnitAddTorus.lintegral_preimage f (fun _ => 0)]
  change ∫⁻ x in S, f (fun i => (x i : UnitAddCircle)) = _
  rw [← lintegral_indicator hS]
  have hm : Measurable (S.indicator fun x : Fin 3 → ℝ => f (fun i => (x i : UnitAddCircle))) :=
    (hf.comp (measurable_pi_iff.mpr fun i =>
      (measurable_quot_mk : Measurable (Quot.mk (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ))).r)).comp
        (measurable_pi_apply i))).indicator hS
  rw [lintegral_fin3_eq_iter _ hm]
  simp_rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun x₀ => ?_
  have hmem : ∀ x₁ x₂ : ℝ, ![x₀, x₁, x₂] ∈ S ↔
      x₀ ∈ Ioc (0 : ℝ) 1 ∧ x₁ ∈ Ioc (0 : ℝ) 1 ∧ x₂ ∈ Ioc (0 : ℝ) 1 := fun x₁ x₂ => by
    simp only [S, mem_ofPred_eq, zero_add]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  by_cases h0 : x₀ ∈ Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem h0]
    refine lintegral_congr fun x₁ => ?_
    by_cases h1 : x₁ ∈ Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem h1]
      refine lintegral_congr fun x₂ => ?_
      by_cases h2 : x₂ ∈ Ioc (0 : ℝ) 1 <;>
        simp [Set.indicator, hmem, h0, h1, h2]
    · rw [Set.indicator_of_notMem h1]
      simp [Set.indicator, hmem, h1]
  · rw [Set.indicator_of_notMem h0]
    simp [Set.indicator, hmem, h0]

theorem integral_torus3_eq_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitAddTorus (Fin 3) → E} (hf : Integrable f volume) :
    ∫ x : UnitAddTorus (Fin 3), f x =
      ∫ x₀ in Ioc (0 : ℝ) 1, ∫ x₁ in Ioc (0 : ℝ) 1, ∫ x₂ in Ioc (0 : ℝ) 1,
        f (fun i => (![x₀, x₁, x₂] i : UnitAddCircle)) := by
  let S : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ∀ i : Fin 3, x i ∈ Ioc (0 : ℝ) (0 + 1)}
  have hS : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  rw [UnitAddTorus.integral_preimage f (fun _ => 0)]
  change ∫ x in S, f (fun i => (x i : UnitAddCircle)) = _
  rw [← integral_indicator hS]
  have hint_ind : Integrable (S.indicator fun x : Fin 3 → ℝ => f (fun i => (x i : UnitAddCircle))) volume := by
    rw [integrable_indicator_iff hS]
    have hmp := (UnitAddTorus.measurePreserving_equivPiIoc (d := Fin 3) (fun _ => 0)).symm
    exact (integrableOn_iff_comap_subtypeVal hS).mpr <|
      (hmp.integrable_comp_emb
        (UnitAddTorus.measurableEquivPiIoc (fun _ => 0)).symm.measurableEmbedding).mpr hf
  rw [integral_fin3_eq_iter hint_ind]
  simp_rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
  have hmem : ∀ x₁ x₂ : ℝ, ![x₀, x₁, x₂] ∈ S ↔
      x₀ ∈ Ioc (0 : ℝ) 1 ∧ x₁ ∈ Ioc (0 : ℝ) 1 ∧ x₂ ∈ Ioc (0 : ℝ) 1 := fun x₁ x₂ => by
    simp only [S, mem_ofPred_eq, zero_add]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  by_cases h0 : x₀ ∈ Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem h0]
    refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
    by_cases h1 : x₁ ∈ Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem h1]
      refine integral_congr_ae (ae_of_all _ fun x₂ => ?_)
      by_cases h2 : x₂ ∈ Ioc (0 : ℝ) 1 <;>
        simp [Set.indicator, hmem, h0, h1, h2]
    · rw [Set.indicator_of_notMem h1]
      simp [Set.indicator, hmem, h1]
  · rw [Set.indicator_of_notMem h0]
    simp [Set.indicator, hmem, h0]

/-! ## Smooth Dyadic Cutoff and Biot–Savart Shell Symbols -/

/-- Smooth radial cutoff `ψ ∈ C_c^∞(ℝ³)` with `ψ(ξ) = 1` for `‖ξ‖ ≤ 1` and `ψ(ξ) = 0` for
`‖ξ‖ ≥ 2`. -/
def dyadicCutoff (ξ : Space 3) : ℝ :=
  (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Space 3)) ξ

/-- Smooth dyadic shell `φ(ξ) = ψ(ξ) - ψ(2 ξ)` supported in `{1/2 ≤ ‖ξ‖ ≤ 2}`. -/
def dyadicShell (ξ : Space 3) : ℝ :=
  dyadicCutoff ξ - dyadicCutoff ((2 : ℝ) • ξ)

theorem contDiff_dyadicCutoff : ContDiff ℝ (⊤ : ℕ∞) dyadicCutoff :=
  (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Space 3)).contDiff

theorem contDiff_dyadicShell : ContDiff ℝ (⊤ : ℕ∞) dyadicShell :=
  contDiff_dyadicCutoff.sub (contDiff_dyadicCutoff.comp (contDiff_const_smul (2 : ℝ)))

theorem dyadicCutoff_nonneg (ξ : Space 3) : 0 ≤ dyadicCutoff ξ :=
  (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Space 3)).nonneg

theorem dyadicCutoff_le_one (ξ : Space 3) : dyadicCutoff ξ ≤ 1 :=
  (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Space 3)).le_one

theorem dyadicCutoff_eq_one_of_norm_le {ξ : Space 3} (hξ : ‖ξ‖ ≤ 1) : dyadicCutoff ξ = 1 :=
  (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Space 3)).one_of_mem_closedBall
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ)

theorem dyadicCutoff_eq_zero_of_norm_ge {ξ : Space 3} (hξ : 2 ≤ ‖ξ‖) : dyadicCutoff ξ = 0 :=
  (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Space 3)).zero_of_le_dist
    (by simpa [dist_zero_right] using hξ)

theorem dyadicShell_eq_zero_of_norm_le {ξ : Space 3} (hξ : ‖ξ‖ ≤ 1 / 2) : dyadicShell ξ = 0 := by
  unfold dyadicShell
  rw [dyadicCutoff_eq_one_of_norm_le (by linarith),
      dyadicCutoff_eq_one_of_norm_le (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
      sub_self]

theorem dyadicShell_eq_zero_of_norm_ge {ξ : Space 3} (hξ : 2 ≤ ‖ξ‖) : dyadicShell ξ = 0 := by
  unfold dyadicShell
  rw [dyadicCutoff_eq_zero_of_norm_ge hξ,
      dyadicCutoff_eq_zero_of_norm_ge (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
      sub_self]

theorem sum_dyadicShell_eq (J : ℕ) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    let ξk : Space 3 := WithLp.toLp 2 fun i => (k i : ℝ)
    ∑ j ∈ Finset.range (J + 1), dyadicShell ((2 : ℝ) ^ (-(j : ℤ)) • ξk) =
      dyadicCutoff ((2 : ℝ) ^ (-(J : ℤ)) • ξk) := by
  intro ξk
  have h1 : 1 ≤ ‖ξk‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    have h1z : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
    have h1r : (1 : ℝ) ≤ |ξk i| := by
      have : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast h1z
      simpa [ξk] using this
    exact h1r.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξk i)
  have htel : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), dyadicShell ((2 : ℝ) ^ (-(j : ℤ)) • ξk) =
        dyadicCutoff ((2 : ℝ) ^ (-(n : ℤ)) • ξk) - dyadicCutoff ((2 : ℝ) • ξk) := by
    intro n
    induction n with
    | zero => simp [dyadicShell]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold dyadicShell
      have hsc : (2 : ℝ) • ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) • ξk) = (2 : ℝ) ^ (-(n : ℤ)) • ξk := by
        rw [smul_smul]; congr 1
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ]
        field_simp
      rw [hsc]; ring
  rw [htel J, dyadicCutoff_eq_zero_of_norm_ge (ξ := (2 : ℝ) • ξk) (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith), sub_zero]

/-- Smooth compactly supported Biot–Savart shell symbol
`σ_{m,ℓ,p}(ξ) = biotSavartSymbol m ℓ p ξ * dyadicShell ξ`. -/
def biotSavartShell (m ℓ p : Fin 3) (ξ : Space 3) : ℂ :=
  ((biotSavartSymbol m ℓ p ξ * dyadicShell ξ : ℝ) : ℂ)

theorem biotSavartShell_eq_zero_of_norm_ge (m ℓ p : Fin 3) {ξ : Space 3} (hξ : 2 ≤ ‖ξ‖) :
    biotSavartShell m ℓ p ξ = 0 := by
  simp [biotSavartShell, dyadicShell_eq_zero_of_norm_ge hξ]

theorem biotSavartShell_eq_zero_of_norm_le (m ℓ p : Fin 3) {ξ : Space 3} (hξ : ‖ξ‖ ≤ 1 / 2) :
    biotSavartShell m ℓ p ξ = 0 := by
  simp [biotSavartShell, dyadicShell_eq_zero_of_norm_le hξ]

theorem contDiff_biotSavartShell (m ℓ p : Fin 3) :
    ContDiff ℝ (4 : ℕ) (biotSavartShell m ℓ p) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hlt : ‖ξ‖ < 1 / 2
  · have hev : biotSavartShell m ℓ p =ᶠ[𝓝 ξ] fun _ => 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact biotSavartShell_eq_zero_of_norm_le m ℓ p hy.le
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  · have hpos : 0 < ‖ξ‖ := by linarith
    have hnorm_sq : ContDiff ℝ (4 : ℕ) (fun y : Space 3 => ‖y‖ ^ 2) := by
      have heq : (fun y : Space 3 => ‖y‖ ^ 2) = fun y : Space 3 => ∑ i : Fin 3, (y i) ^ 2 := by
        funext y; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ContDiff.sum fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
    let numFn : Space 3 → ℝ := fun y =>
      match ℓ, p with
      | 0, 1 => y m * y 2
      | 0, 2 => -(y m * y 1)
      | 1, 0 => -(y m * y 2)
      | 1, 2 => y m * y 0
      | 2, 0 => y m * y 1
      | 2, 1 => -(y m * y 0)
      | _, _ => 0
    have hnum : ContDiff ℝ (4 : ℕ) numFn := by
      have hc : ∀ i : Fin 3, ContDiff ℝ (4 : ℕ) (fun y : Space 3 => y i) :=
        fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      dsimp only [numFn]
      fin_cases ℓ <;> fin_cases p
      · exact contDiff_const
      · exact (hc m).mul (hc 2)
      · exact ((hc m).mul (hc 1)).neg
      · exact ((hc m).mul (hc 2)).neg
      · exact contDiff_const
      · exact (hc m).mul (hc 0)
      · exact (hc m).mul (hc 1)
      · exact ((hc m).mul (hc 0)).neg
      · exact contDiff_const
    have hrat : ContDiffAt ℝ (4 : ℕ) (biotSavartSymbol m ℓ p) ξ := by
      have hsmooth : ContDiffAt ℝ (4 : ℕ) (fun y : Space 3 => numFn y / ‖y‖ ^ 2) ξ :=
        hnum.contDiffAt.div hnorm_sq.contDiffAt (pow_pos hpos 2).ne'
      have hev : biotSavartSymbol m ℓ p =ᶠ[𝓝 ξ] (fun y : Space 3 => numFn y / ‖y‖ ^ 2) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds (norm_pos_iff.mp hpos)] with y hy
        unfold biotSavartSymbol
        rw [ite_eq_right (norm_ne_zero_iff.mpr hy)]
      exact hsmooth.congr_of_eventuallyEq hev
    have hprod : ContDiffAt ℝ (4 : ℕ) (fun y => biotSavartSymbol m ℓ p y * dyadicShell y) ξ :=
      hrat.mul (contDiff_dyadicShell.of_le (by simp)).contDiffAt
    exact (Complex.ofRealCLM.contDiff (n := (4 : ℕ))).contDiffAt.comp ξ hprod

/-! ## 1D Integration by Parts, Inverse Fourier Decay, and 3D Poisson Summation -/

/-- Inverse 3D Fourier transform `σ̌(z) = ∫_{ℝ³} σ(ξ) e^{2π i ξ · z} dξ`. -/
def invFourier3 (σ : Space 3 → ℂ) (z : Space 3) : ℂ :=
  ∫ ξ : Fin 3 → ℝ,
    σ (WithLp.toLp 2 ξ) * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (ξ i * z i : ℝ))

private theorem norm_exp_imag (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem deriv_eq_zero_of_compact {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : Differentiable ℝ f) (hsupp : ∀ t : ℝ, R ≤ |t| → f t = 0)
    {t : ℝ} (ht : R ≤ |t|) : deriv f t = 0 := by
  by_cases hgt : R < |t|
  · have hev : f =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
      exact hsupp s hs.le
    rw [hev.deriv_eq, deriv_const]
  · have habs : |t| = R := le_antisymm (not_lt.mp hgt) ht
    rcases eq_or_eq_neg_of_abs_eq habs with htR | htR
    · have h0 : HasDerivWithinAt f 0 (Ici t) t :=
        (hasDerivWithinAt_const t (Ici t) (0 : ℂ)).congr
          (fun s hs => hsupp s (by rw [abs_of_pos (by linarith [mem_Ici.mp hs])]; linarith [mem_Ici.mp hs]))
          (hsupp t ht)
      exact (uniqueDiffWithinAt_Ici t).eq ((hf t).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt)
        h0.hasFDerivWithinAt |> fun h => by
          simpa using congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h
    · have h0 : HasDerivWithinAt f 0 (Iic t) t :=
        (hasDerivWithinAt_const t (Iic t) (0 : ℂ)).congr
          (fun s hs => hsupp s (by rw [abs_of_nonpos (by linarith [mem_Iic.mp hs])]; linarith [mem_Iic.mp hs]))
          (hsupp t ht)
      exact (uniqueDiffWithinAt_Iic t).eq ((hf t).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt)
        h0.hasFDerivWithinAt |> fun h => by
          simpa using congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h

private theorem ibp_1d_fourier {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ 1 f) (hsupp : ∀ t : ℝ, R ≤ |t| → f t = 0) (ω : ℝ) :
    (2 * Real.pi * Complex.I * (ω : ℂ)) *
        (∫ t : ℝ, f t * Complex.exp (2 * Real.pi * Complex.I * (t * ω : ℝ))) =
      -(∫ t : ℝ, deriv f t * Complex.exp (2 * Real.pi * Complex.I * (t * ω : ℝ))) := by
  let e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * (t * ω : ℝ))
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have he_deriv : ∀ t : ℝ, HasDerivAt e (2 * Real.pi * Complex.I * (ω : ℂ) * e t) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * ((s : ℂ) * (ω : ℂ)))
        (2 * Real.pi * Complex.I * (ω : ℂ)) t := by
      have := ((hasDerivAt_id t).ofReal_comp.mul_const (ω : ℂ)).const_mul (2 * Real.pi * Complex.I)
      simpa using this
    simpa [e, mul_comm] using hlin.cexp
  have hprod_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => f s * e s)
        (deriv f t * e t + (2 * Real.pi * Complex.I * (ω : ℂ)) * (f t * e t)) t := fun t =>
    ((hf.differentiable one_ne_zero t).hasDerivAt.mul (he_deriv t)).congr_deriv (by ring)
  have hcont_d1 : Continuous (fun t => deriv f t * e t) :=
    (hf.continuous_deriv le_rfl).mul he_cont
  have hcont_d2 : Continuous (fun t => f t * e t) := hf.continuous.mul he_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (fun t _ => hprod_deriv t)
    ((hcont_d1.add (continuous_const.mul hcont_d2)).intervalIntegrable _ _)
  rw [hsupp R (by rw [abs_of_pos hR]), hsupp (-R) (by rw [abs_neg, abs_of_pos hR]),
      zero_mul, zero_mul, sub_self] at hftc
  have h1_out : ∀ t : ℝ, t ∉ Ioc (-R) R → f t * e t = 0 := fun t ht => by
    have habs : R ≤ |t| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hsupp t habs]
  have h2_out : ∀ t : ℝ, t ∉ Ioc (-R) R → deriv f t * e t = 0 := fun t ht => by
    have habs : R ≤ |t| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [deriv_eq_zero_of_compact hR (hf.differentiable one_ne_zero) hsupp habs, zero_mul]
  have hi1 : ∫ t : ℝ, f t * e t = ∫ t in (-R)..R, f t * e t := by
    rw [intervalIntegral.integral_of_le (by linarith),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero h1_out]
  have hi2 : ∫ t : ℝ, deriv f t * e t = ∫ t in (-R)..R, deriv f t * e t := by
    rw [intervalIntegral.integral_of_le (by linarith),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero h2_out]
  rw [hi1, hi2]
  rw [intervalIntegral.integral_add (f := fun y => deriv f y * e y)
      (g := fun y => (2 * Real.pi * Complex.I * (ω : ℂ)) * (f y * e y))
      (hcont_d1.intervalIntegrable _ _)
      ((continuous_const.mul hcont_d2).intervalIntegrable _ _)] at hftc
  have hcm : ∫ y in (-R)..R, (2 * Real.pi * Complex.I * (ω : ℂ)) * (f y * e y) =
      (2 * Real.pi * Complex.I * (ω : ℂ)) * ∫ y in (-R)..R, f y * e y :=
    intervalIntegral.integral_const_mul _ _
  rw [hcm] at hftc
  exact eq_neg_of_add_eq_zero_right hftc

private theorem ibp_1d_fourier_iter {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (hf : ContDiff ℝ k f) (hsupp : ∀ t : ℝ, R ≤ |t| → f t = 0) (ω : ℝ) :
    (2 * Real.pi * Complex.I * (ω : ℂ)) ^ k *
        (∫ t : ℝ, f t * Complex.exp (2 * Real.pi * Complex.I * (t * ω : ℝ))) =
      (-1 : ℂ) ^ k *
        (∫ t : ℝ, iteratedDeriv k f t * Complex.exp (2 * Real.pi * Complex.I * (t * ω : ℝ))) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos k)
    have hdf : ContDiff ℝ k (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hdsupp : ∀ t : ℝ, R ≤ |t| → deriv f t = 0 :=
      fun t ht => deriv_eq_zero_of_compact hR (hf1.differentiable one_ne_zero) hsupp ht
    rw [pow_succ, mul_assoc, ibp_1d_fourier hR hf1 hsupp ω, mul_neg, ih hdf hdsupp,
        iteratedDeriv_succ', pow_succ]
    ring

/-- Directional iterated derivative along a line equals the iterated Fréchet derivative. -/
theorem iteratedDeriv_line_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {k : ℕ} (hf : ContDiff ℝ k f) (x v : E) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => f (x + s • v)) t =
      iteratedFDeriv ℝ k f (x + t • v) (fun _ => v) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hf_k : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s : ℝ => f (x + s • v)) =
        fun s : ℝ => iteratedFDeriv ℝ k f (x + s • v) (fun _ => v) from funext (ih hf_k)]
    have hfk : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x + t • v) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k) (x + t • v)
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add x
    have hcomp : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k f (x + s • v))
        (fderiv ℝ (iteratedFDeriv ℝ k f) (x + t • v) v) t :=
      hfk.hasFDerivAt.comp_hasDerivAt t hline
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F →L[ℝ] F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F (fun _ => v)
    have hres : HasDerivAt (fun s : ℝ => ev (iteratedFDeriv ℝ k f (x + s • v)))
        (ev (fderiv ℝ (iteratedFDeriv ℝ k f) (x + t • v) v)) t :=
      ev.hasFDerivAt.comp_hasDerivAt t hcomp
    change deriv (fun s : ℝ => ev (iteratedFDeriv ℝ k f (x + s • v))) t = _
    rw [hres.deriv]
    change fderiv ℝ (iteratedFDeriv ℝ k f) (x + t • v) v (fun _ => v) = _
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := x + t • v) (n := k) (m := fun _ => v)).symm

/-- Decay of the inverse 3D Fourier transform of any `C^4` compactly supported function:
`‖invFourier3 σ z‖ ≤ C / (1 + ‖z‖²)²`. -/
theorem exists_invFourier3_decay {σ : Space 3 → ℂ} (hσ : ContDiff ℝ (4 : ℕ) σ)
    (hsupp : ∀ ξ : Space 3, 2 ≤ ‖ξ‖ → σ ξ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Space 3, ‖invFourier3 σ z‖ ≤ C / (1 + ‖z‖ ^ 2) ^ 2 := by
  let cube : Set (Fin 3 → ℝ) := Set.pi univ fun _ : Fin 3 => Icc (-2 : ℝ) 2
  have hcube_comp : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hσ_out : ∀ ξ : Fin 3 → ℝ, (∃ i : Fin 3, 2 ≤ |ξ i|) → σ (WithLp.toLp 2 ξ) = 0 := by
    rintro ξ ⟨i, hi⟩
    exact hsupp _ (hi.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ξ) i))
  have hσ_cont : Continuous (fun ξ : Fin 3 → ℝ => σ (WithLp.toLp 2 ξ)) :=
    hσ.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
  have hmem_of_not_out : ∀ ξ : Fin 3 → ℝ, ξ ∉ cube → ∃ i : Fin 3, 2 < |ξ i| := by
    intro ξ hξ
    simp only [cube, mem_univ_pi, mem_Icc, not_forall] at hξ
    obtain ⟨i, hi⟩ := hξ
    refine ⟨i, ?_⟩
    by_cases h1 : -2 ≤ ξ i
    · have h2 : 2 < ξ i := by linarith [not_and.mp hi h1]
      rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hcube_vol : (volume cube).toReal = 64 := by
    rw [show cube = Set.Icc (fun _ : Fin 3 => (-2 : ℝ)) (fun _ : Fin 3 => 2) by
          ext ξ; simp [cube, Pi.le_def],
        Real.volume_Icc_pi]
    norm_num
  have hcoord_bound : ∀ a : Fin 3,
      ∃ Ma : ℝ, 0 ≤ Ma ∧ ∀ z : Space 3, (2 * Real.pi * z a) ^ 4 * ‖invFourier3 σ z‖ ≤ Ma := by
    intro a
    let ea : Space 3 := WithLp.toLp 2 (Pi.single a (1 : ℝ))
    let g4 : (Fin 3 → ℝ) → ℂ := fun ξ =>
      iteratedDeriv 4 (fun t => σ (WithLp.toLp 2 (Function.update ξ a t))) (ξ a)
    have hg4_eq : ∀ ξ : Fin 3 → ℝ,
        g4 ξ = iteratedFDeriv ℝ 4 σ (WithLp.toLp 2 ξ) (fun _ => ea) := fun ξ => by
      have hline : ∀ s : ℝ, WithLp.toLp 2 (Function.update ξ a s) =
          WithLp.toLp 2 (Function.update ξ a 0) + s • ea := fun s => by
        ext i
        by_cases hia : i = a
        · subst hia; simp [ea]
        · simp [ea, hia]
      have h := iteratedDeriv_line_eq_iteratedFDeriv hσ (WithLp.toLp 2 (Function.update ξ a 0)) ea (ξ a)
      have heq_fn : (fun s => σ (WithLp.toLp 2 (Function.update ξ a s))) =
          fun s => σ (WithLp.toLp 2 (Function.update ξ a 0) + s • ea) :=
        funext fun s => congrArg σ (hline s)
      have hup : WithLp.toLp 2 (Function.update ξ a 0) + ξ a • ea = WithLp.toLp 2 ξ := by
        rw [← hline, Function.update_eq_self]
      dsimp only [g4]
      rw [heq_fn, h, hup]
    have hg4_cont : Continuous g4 := by
      have hcont_fd := (hσ.continuous_iteratedFDeriv (by norm_num : (4 : WithTop ℕ∞) ≤ 4)).comp
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => Space 3) ℂ
        (fun _ => ea)).continuous.comp hcont_fd |>.congr fun ξ => (hg4_eq ξ).symm
    have hg4_out : ∀ ξ : Fin 3 → ℝ, ξ ∉ cube → g4 ξ = 0 := fun ξ hξ => by
      obtain ⟨i, habs⟩ := hmem_of_not_out ξ hξ
      have hev : (fun t => σ (WithLp.toLp 2 (Function.update ξ a t))) =ᶠ[𝓝 (ξ a)] fun _ => 0 := by
        by_cases hia : i = a
        · subst hia
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds habs] with t ht
          exact hσ_out _ ⟨i, by simpa using ht.le⟩
        · exact Filter.Eventually.of_forall fun t =>
            hσ_out _ ⟨i, by simpa [Function.update_of_ne hia] using habs.le⟩
      simp [g4, hev.iteratedDeriv_eq]
    obtain ⟨M, hM⟩ := hcube_comp.exists_bound_of_continuousOn hg4_cont.continuousOn
    refine ⟨max M 0 * 64, by positivity, fun z => ?_⟩
    have hint_compact : ∀ {h : (Fin 3 → ℝ) → ℂ}, Continuous h → (∀ ξ ∉ cube, h ξ = 0) →
        Integrable h volume := fun {h} hc hout => by
      have h1 : Integrable (cube.indicator h) volume :=
        (integrable_indicator_iff hcube_comp.isClosed.measurableSet).mpr
          (hc.continuousOn.integrableOn_compact hcube_comp)
      exact h1.congr (ae_of_all _ fun ξ => by
        by_cases hξ : ξ ∈ cube
        · simp [Set.indicator_of_mem hξ]
        · simp [Set.indicator_of_notMem hξ, hout ξ hξ])
    have he_cont : Continuous (fun ξ : Fin 3 → ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (ξ i * z i : ℝ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)))
    have hint_f : Integrable (fun ξ : Fin 3 → ℝ =>
        σ (WithLp.toLp 2 ξ) * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (ξ i * z i : ℝ)))
        volume :=
      hint_compact (hσ_cont.mul he_cont) fun ξ hξ => by
        obtain ⟨i, habs⟩ := hmem_of_not_out ξ hξ
        simp [hσ_out ξ ⟨i, habs.le⟩]
    have hint_g4 : Integrable (fun ξ : Fin 3 → ℝ =>
        g4 ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (ξ i * z i : ℝ))) volume :=
      hint_compact (hg4_cont.mul he_cont) fun ξ hξ => by simp [hg4_out ξ hξ]
    have h1d : ∀ (ξ : Fin 3 → ℝ) (ω : ℝ),
        (2 * Real.pi * Complex.I * (ω : ℂ)) ^ 4 *
            (∫ t : ℝ, σ (WithLp.toLp 2 (Function.update ξ a t)) *
              Complex.exp (2 * Real.pi * Complex.I * (t * ω : ℝ))) =
          (-1 : ℂ) ^ 4 *
            (∫ t : ℝ, g4 (Function.update ξ a t) *
              Complex.exp (2 * Real.pi * Complex.I * (t * ω : ℝ))) := fun ξ ω => by
      have hc4 : ContDiff ℝ (4 : ℕ) (fun t : ℝ => σ (WithLp.toLp 2 (Function.update ξ a t))) :=
        hσ.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
          (contDiff_pi.mpr fun i => by
            by_cases hia : i = a
            · subst hia
              have : (fun t : ℝ => Function.update ξ i t i) = id := by funext t; simp
              rw [this]; exact contDiff_id
            · have : (fun t : ℝ => Function.update ξ a t i) = fun _ => ξ i := by
                funext t; simp [Function.update_of_ne hia]
              rw [this]; exact contDiff_const))
      have hs2 : ∀ t : ℝ, 2 ≤ |t| → σ (WithLp.toLp 2 (Function.update ξ a t)) = 0 :=
        fun t ht => hσ_out _ ⟨a, by simpa using ht⟩
      have h := ibp_1d_fourier_iter (by norm_num : (0 : ℝ) < 2) 4 hc4 hs2 ω
      convert h using 3
      ext t; dsimp only [g4]
      simp [Function.update_idem]
    have hphase_split0 : ∀ (x₀ x₁ x₂ : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ)) =
          Complex.exp (2 * Real.pi * Complex.I * (x₀ * z 0 : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * (x₁ * z 1 + x₂ * z 2 : ℝ)) := fun x₀ x₁ x₂ => by
      rw [Fin.sum_univ_three, ← Complex.exp_add]; congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_add, Complex.ofReal_mul]; ring
    have hphase_split1 : ∀ (x₀ x₁ x₂ : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ)) =
          Complex.exp (2 * Real.pi * Complex.I * (x₁ * z 1 : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * (x₀ * z 0 + x₂ * z 2 : ℝ)) := fun x₀ x₁ x₂ => by
      rw [Fin.sum_univ_three, ← Complex.exp_add]; congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_add, Complex.ofReal_mul]; ring
    have hphase_split2 : ∀ (x₀ x₁ x₂ : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ)) =
          Complex.exp (2 * Real.pi * Complex.I * (x₂ * z 2 : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * (x₀ * z 0 + x₁ * z 1 : ℝ)) := fun x₀ x₁ x₂ => by
      rw [Fin.sum_univ_three, ← Complex.exp_add]; congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_add, Complex.ofReal_mul]; ring
    have hswap01 : ∀ {F : (Fin 3 → ℝ) → ℂ}, Continuous F → (∀ ξ ∉ cube, F ξ = 0) →
        (∫ x₀ : ℝ, ∫ x₁ : ℝ, ∫ x₂ : ℝ, F ![x₀, x₁, x₂] *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ))) =
          ∫ x₁ : ℝ, ∫ x₀ : ℝ, ∫ x₂ : ℝ, F ![x₀, x₁, x₂] *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ)) := by
      intro F hFc hFout
      let sq : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
      have hsq : IsCompact sq := isCompact_Icc.prod isCompact_Icc
      have hI_cont : Continuous (fun p : ℝ × ℝ => ∫ x₂ : ℝ, F ![p.1, p.2, x₂] *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![p.1, p.2, x₂] i * z i : ℝ))) := by
        obtain ⟨MF, hMF⟩ := hcube_comp.exists_bound_of_continuousOn hFc.continuousOn
        refine continuous_iff_continuousAt.mpr fun p₀ =>
          continuousAt_of_dominated (bound := (Icc (-2 : ℝ) 2).indicator fun _ => max MF 0)
            (Filter.Eventually.of_forall fun p =>
              ((hFc.comp (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_const; exact continuous_id)).mul
                (he_cont.comp (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_const; exact continuous_id))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun p => ae_of_all _ fun x₂ => by
              rw [norm_mul, norm_exp_imag, mul_one]
              by_cases hm : ![p.1, p.2, x₂] ∈ cube
              · have hx2 : x₂ ∈ Icc (-2 : ℝ) 2 := hm 2 (mem_univ 2)
                rw [Set.indicator_of_mem hx2]; exact (hMF _ hm).trans (le_max_left MF 0)
              · rw [hFout _ hm, norm_zero]; exact Set.indicator_nonneg (fun _ _ => le_max_right MF 0) _)
            ((integrable_indicator_iff isCompact_Icc.isClosed.measurableSet).mpr
              (integrableOn_const (hs := by simp [Real.volume_Icc])))
            (ae_of_all _ fun x₂ =>
              ((hFc.comp (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd; exact continuous_const)).mul
                (he_cont.comp (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd; exact continuous_const))).continuousAt)
      have hI_int : Integrable (fun p : ℝ × ℝ => ∫ x₂ : ℝ, F ![p.1, p.2, x₂] *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![p.1, p.2, x₂] i * z i : ℝ))) volume := by
        refine ((integrable_indicator_iff hsq.isClosed.measurableSet).mpr
          (hI_cont.continuousOn.integrableOn_compact hsq)).congr (ae_of_all _ fun p => ?_)
        by_cases hp : p ∈ sq
        · simp [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp]; symm
          have hzero : ∀ x₂ : ℝ, F ![p.1, p.2, x₂] = 0 := fun x₂ =>
            hFout ![p.1, p.2, x₂] fun hm => hp ⟨hm 0 (mem_univ 0), hm 1 (mem_univ 1)⟩
          simp [hzero]
      exact integral_integral_swap hI_int
    have h4 : (2 * Real.pi * Complex.I * (z a : ℂ)) ^ 4 * invFourier3 σ z =
        (-1 : ℂ) ^ 4 * ∫ ξ : Fin 3 → ℝ,
          g4 ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (ξ i * z i : ℝ)) := by
      unfold invFourier3
      rw [integral_fin3_eq_iter hint_f, integral_fin3_eq_iter hint_g4]
      fin_cases a
      · simp only [Fin.zero_eta, Fin.isValue]
        rw [hswap01 hσ_cont (fun ξ hξ => hσ_out ξ (let ⟨i, hi⟩ := hmem_of_not_out ξ hξ; ⟨i, hi.le⟩)),
            hswap01 hg4_cont hg4_out]
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
        have hswap02 : ∀ (F : (Fin 3 → ℝ) → ℂ), Continuous F → (∀ ξ ∉ cube, F ξ = 0) →
            (∫ x₀ : ℝ, ∫ x₂ : ℝ, F ![x₀, x₁, x₂] *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ))) =
            ∫ x₂ : ℝ, ∫ x₀ : ℝ, F ![x₀, x₁, x₂] *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ)) := by
          intro F hFc hFout
          let sq : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
          have hsq : IsCompact sq := isCompact_Icc.prod isCompact_Icc
          have hFi : Integrable (fun p : ℝ × ℝ => F ![p.1, x₁, p.2] *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![p.1, x₁, p.2] i * z i : ℝ))) volume := by
            have hmap : Continuous (fun p : ℝ × ℝ => (![p.1, x₁, p.2] : Fin 3 → ℝ)) :=
              continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_const; exact continuous_snd
            have hc : Continuous (fun p : ℝ × ℝ => F ![p.1, x₁, p.2] *
                Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![p.1, x₁, p.2] i * z i : ℝ))) :=
              (hFc.comp hmap).mul (he_cont.comp hmap)
            refine ((integrable_indicator_iff hsq.isClosed.measurableSet).mpr
              (hc.continuousOn.integrableOn_compact hsq)).congr (ae_of_all _ fun p => ?_)
            by_cases hp : p ∈ sq
            · simp [Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp]
              symm; apply mul_eq_zero_of_left
              apply hFout
              intro hmem; apply hp
              exact ⟨hmem 0 (mem_univ 0), hmem 2 (mem_univ 2)⟩
          exact integral_integral_swap hFi
        have hswL := hswap02 (fun ξ => σ (WithLp.toLp 2 ξ)) hσ_cont (fun ξ hξ => hσ_out ξ (let ⟨i, hi⟩ := hmem_of_not_out ξ hξ; ⟨i, hi.le⟩))
        have hswR := hswap02 g4 hg4_cont hg4_out
        dsimp only at hswL hswR ⊢
        rw [hswL, hswR, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x₂ => ?_)
        have hl : ∀ (F : (Fin 3 → ℝ) → ℂ),
            ∫ x₀ : ℝ, F ![x₀, x₁, x₂] *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ)) =
            (∫ x₀ : ℝ, F ![x₀, x₁, x₂] *
              Complex.exp (2 * Real.pi * Complex.I * (x₀ * z 0 : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I * (x₁ * z 1 + x₂ * z 2 : ℝ)) := fun F => by
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
          dsimp only
          rw [hphase_split0 x₀ x₁ x₂]; ring
        have hlσ := hl (fun ξ => σ (WithLp.toLp 2 ξ))
        dsimp only at hlσ ⊢
        rw [hlσ, hl g4, ← mul_assoc, ← mul_assoc]
        congr 1
        have hup : ∀ t : ℝ, Function.update ![0, x₁, x₂] 0 t = ![t, x₁, x₂] := fun t => by
          funext i; fin_cases i <;> rfl
        have hres := h1d ![0, x₁, x₂] (z 0)
        convert hres using 2 <;>
          refine integral_congr_ae (ae_of_all _ fun t => ?_) <;>
          (have hti := hup t; dsimp only; rw [← hti]; rfl)
      · simp only [Fin.mk_one, Fin.isValue]
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
        have hswap12 : ∀ (F : (Fin 3 → ℝ) → ℂ), Continuous F → (∀ ξ ∉ cube, F ξ = 0) →
            (∫ x₁ : ℝ, ∫ x₂ : ℝ, F ![x₀, x₁, x₂] *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ))) =
            ∫ x₂ : ℝ, ∫ x₁ : ℝ, F ![x₀, x₁, x₂] *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ)) := by
          intro F hFc hFout
          let sq : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
          have hsq : IsCompact sq := isCompact_Icc.prod isCompact_Icc
          have hFi : Integrable (fun p : ℝ × ℝ => F ![x₀, p.1, p.2] *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, p.1, p.2] i * z i : ℝ))) volume := by
            have hc : Continuous (fun p : ℝ × ℝ => F ![x₀, p.1, p.2] *
                Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, p.1, p.2] i * z i : ℝ))) :=
              (hFc.comp (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_fst; exact continuous_snd)).mul
                (he_cont.comp (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_fst; exact continuous_snd))
            refine ((integrable_indicator_iff hsq.isClosed.measurableSet).mpr
              (hc.continuousOn.integrableOn_compact hsq)).congr (ae_of_all _ fun p => ?_)
            by_cases hp : p ∈ sq
            · simp [Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp]
              symm; apply mul_eq_zero_of_left
              apply hFout
              intro hmem; apply hp
              exact ⟨hmem 1 (mem_univ 1), hmem 2 (mem_univ 2)⟩
          exact integral_integral_swap hFi
        have hswL := hswap12 (fun ξ => σ (WithLp.toLp 2 ξ)) hσ_cont (fun ξ hξ => hσ_out ξ (let ⟨i, hi⟩ := hmem_of_not_out ξ hξ; ⟨i, hi.le⟩))
        have hswR := hswap12 g4 hg4_cont hg4_out
        dsimp only at hswL hswR ⊢
        rw [hswL, hswR, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x₂ => ?_)
        have hl : ∀ (F : (Fin 3 → ℝ) → ℂ),
            ∫ x₁ : ℝ, F ![x₀, x₁, x₂] *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ)) =
            (∫ x₁ : ℝ, F ![x₀, x₁, x₂] *
              Complex.exp (2 * Real.pi * Complex.I * (x₁ * z 1 : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I * (x₀ * z 0 + x₂ * z 2 : ℝ)) := fun F => by
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
          dsimp only
          rw [hphase_split1 x₀ x₁ x₂]; ring
        have hlσ := hl (fun ξ => σ (WithLp.toLp 2 ξ))
        dsimp only at hlσ ⊢
        rw [hlσ, hl g4, ← mul_assoc, ← mul_assoc]
        congr 1
        have hup : ∀ t : ℝ, Function.update ![x₀, 0, x₂] 1 t = ![x₀, t, x₂] := fun t => by
          funext i; fin_cases i <;> rfl
        have hres := h1d ![x₀, 0, x₂] (z 1)
        convert hres using 2 <;>
          refine integral_congr_ae (ae_of_all _ fun t => ?_) <;>
          (have hti := hup t; dsimp only; rw [← hti]; rfl)
      · simp only [Fin.reduceFinMk, Fin.isValue]
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
        dsimp only
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
        have hl : ∀ (F : (Fin 3 → ℝ) → ℂ),
            ∫ x₂ : ℝ, F ![x₀, x₁, x₂] *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (![x₀, x₁, x₂] i * z i : ℝ)) =
            (∫ x₂ : ℝ, F ![x₀, x₁, x₂] *
              Complex.exp (2 * Real.pi * Complex.I * (x₂ * z 2 : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I * (x₀ * z 0 + x₁ * z 1 : ℝ)) := fun F => by
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun x₂ => ?_)
          dsimp only
          rw [hphase_split2 x₀ x₁ x₂]; ring
        have hlσ := hl (fun ξ => σ (WithLp.toLp 2 ξ))
        dsimp only at hlσ ⊢
        rw [hlσ, hl g4, ← mul_assoc, ← mul_assoc]
        congr 1
        have hup : ∀ t : ℝ, Function.update ![x₀, x₁, 0] 2 t = ![x₀, x₁, t] := fun t => by
          funext i; fin_cases i <;> rfl
        have hres := h1d ![x₀, x₁, 0] (z 2)
        convert hres using 2 <;>
          refine integral_congr_ae (ae_of_all _ fun t => ?_) <;>
          (have hti := hup t; dsimp only; rw [← hti]; rfl)
    have hnorm4 : (2 * Real.pi * z a) ^ 4 * ‖invFourier3 σ z‖ =
        ‖∫ ξ : Fin 3 → ℝ,
          g4 ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (ξ i * z i : ℝ))‖ := by
      have := congrArg norm h4
      rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at this
      have hev4 : (2 * Real.pi * |z a|) ^ 4 = (2 * Real.pi * z a) ^ 4 := by
        rw [mul_pow, mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul |z a|, sq_abs, ← pow_mul, ← mul_pow, ← mul_pow]
      rwa [hev4] at this
    rw [hnorm4]
    calc ‖∫ ξ : Fin 3 → ℝ,
            g4 ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (ξ i * z i : ℝ))‖
        ≤ ∫ ξ in cube, ‖g4 ξ‖ := by
          have hout : ∀ ξ : Fin 3 → ℝ, ξ ∉ cube →
              g4 ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (ξ i * z i : ℝ)) = 0 :=
            fun ξ hξ => by simp [hg4_out ξ hξ]
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          refine setIntegral_congr_fun hcube_comp.isClosed.measurableSet fun ξ _ => ?_
          rw [norm_mul, norm_exp_imag, mul_one]
      _ ≤ ∫ _ξ in cube, max M 0 :=
          setIntegral_mono_on (hg4_cont.norm.continuousOn.integrableOn_compact hcube_comp)
            (integrableOn_const (by rw [show cube = Set.Icc (fun _ : Fin 3 => (-2 : ℝ)) (fun _ : Fin 3 => 2) by ext ξ; simp [cube, Pi.le_def], Real.volume_Icc_pi]; simp))
            hcube_comp.isClosed.measurableSet fun ξ hξ => (hM ξ hξ).trans (le_max_left M 0)
      _ = max M 0 * 64 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hcube_vol]; ring
  choose Ma hMa_nn hMa using hcoord_bound
  obtain ⟨M0, hM0⟩ := hcube_comp.exists_bound_of_continuousOn hσ_cont.continuousOn
  let C0 : ℝ := max M0 0 * 64
  let C1 : ℝ := 36 / (2 * Real.pi) ^ 4 * (Ma 0 + Ma 1 + Ma 2)
  refine ⟨max (4 * C0) C1, by positivity, fun z => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  by_cases hz : ‖z‖ ≤ 1
  · have hbound0 : ‖invFourier3 σ z‖ ≤ C0 := by
      unfold invFourier3
      have hout : ∀ ξ : Fin 3 → ℝ, ξ ∉ cube →
          σ (WithLp.toLp 2 ξ) * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (ξ i * z i : ℝ)) = 0 :=
        fun ξ hξ => by obtain ⟨i, hi⟩ := hmem_of_not_out ξ hξ; simp [hσ_out ξ ⟨i, hi.le⟩]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
      calc ‖∫ ξ in cube, σ (WithLp.toLp 2 ξ) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (ξ i * z i : ℝ))‖
          ≤ ∫ ξ in cube, ‖σ (WithLp.toLp 2 ξ)‖ :=
            (norm_integral_le_integral_norm _).trans_eq
              (setIntegral_congr_fun hcube_comp.isClosed.measurableSet fun ξ _ => by
                rw [norm_mul, norm_exp_imag, mul_one])
        _ ≤ ∫ _ξ in cube, max M0 0 :=
            setIntegral_mono_on (hσ_cont.norm.continuousOn.integrableOn_compact hcube_comp)
              (integrableOn_const (by rw [show cube = Set.Icc (fun _ : Fin 3 => (-2 : ℝ)) (fun _ : Fin 3 => 2) by ext ξ; simp [cube, Pi.le_def], Real.volume_Icc_pi]; simp))
              hcube_comp.isClosed.measurableSet fun ξ hξ => (hM0 ξ hξ).trans (le_max_left M0 0)
        _ = C0 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hcube_vol]; dsimp only [C0]; ring
    have h1z : (1 + ‖z‖ ^ 2) ^ 2 ≤ 4 := by
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, hz]
      nlinarith [sq_nonneg ‖z‖]
    calc ‖invFourier3 σ z‖ * (1 + ‖z‖ ^ 2) ^ 2
        ≤ C0 * 4 := mul_le_mul hbound0 h1z (by positivity) (by positivity)
      _ = 4 * C0 := by ring
      _ ≤ max (4 * C0) C1 := le_max_left _ _
  · push Not at hz
    have hmax : ∃ a : Fin 3, ‖z‖ ^ 2 ≤ 3 * (z a) ^ 2 := by
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
      by_cases h0 : (z 1) ^ 2 ≤ (z 0) ^ 2 ∧ (z 2) ^ 2 ≤ (z 0) ^ 2
      · exact ⟨0, by linarith⟩
      · by_cases h1 : (z 0) ^ 2 ≤ (z 1) ^ 2 ∧ (z 2) ^ 2 ≤ (z 1) ^ 2
        · exact ⟨1, by linarith⟩
        · exact ⟨2, by
            rcases not_and_or.mp h0 with h | h <;> rcases not_and_or.mp h1 with h' | h' <;> linarith⟩
    obtain ⟨a, ha⟩ := hmax
    have h1z : (1 + ‖z‖ ^ 2) ^ 2 ≤ 36 * (z a) ^ 4 := by
      have h1 : 1 ≤ ‖z‖ ^ 2 := by nlinarith [hz, norm_nonneg z]
      have h2 : 1 + ‖z‖ ^ 2 ≤ 6 * (z a) ^ 2 := by linarith
      nlinarith [sq_nonneg ‖z‖, sq_nonneg (z a), h2]
    have hMa_le : Ma a ≤ Ma 0 + Ma 1 + Ma 2 := by
      fin_cases a
      · change Ma 0 ≤ _; linarith [hMa_nn 1, hMa_nn 2]
      · change Ma 1 ≤ _; linarith [hMa_nn 0, hMa_nn 2]
      · change Ma 2 ≤ _; linarith [hMa_nn 0, hMa_nn 1]
    have hpi_pos : 0 < (2 * Real.pi) ^ 4 := by positivity
    calc ‖invFourier3 σ z‖ * (1 + ‖z‖ ^ 2) ^ 2
        ≤ ‖invFourier3 σ z‖ * (36 * (z a) ^ 4) :=
          mul_le_mul_of_nonneg_left h1z (norm_nonneg _)
      _ = 36 / (2 * Real.pi) ^ 4 * ((2 * Real.pi * z a) ^ 4 * ‖invFourier3 σ z‖) := by
          field_simp [hpi_pos.ne']
      _ ≤ 36 / (2 * Real.pi) ^ 4 * (Ma 0 + Ma 1 + Ma 2) :=
          mul_le_mul_of_nonneg_left ((hMa a z).trans hMa_le) (by positivity)
      _ = C1 := rfl
      _ ≤ max (4 * C0) C1 := le_max_right _ _

/-- One-dimensional Poisson summation for `C²` compactly supported functions. -/
private theorem poisson_sum_1d_of_compact {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ (2 : ℕ) f) (hsupp : ∀ t : ℝ, R ≤ |t| → f t = 0) :
    ∑' k : ℤ, f (k : ℝ) =
      ∑' n : ℤ, ∫ t : ℝ, f t * Complex.exp (-2 * Real.pi * Complex.I * (t * n : ℝ)) := by
  have hdecay_f : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hev : ∀ᶠ x : ℝ in cocompact ℝ, R ≤ |x| := by
      rw [cocompact_eq_atBot_atTop]
      refine Filter.eventually_sup.mpr ⟨?_, ?_⟩
      · exact eventually_atBot.mpr ⟨-R, fun x hx => by rw [abs_of_nonpos (by linarith)]; linarith⟩
      · exact eventually_atTop.mpr ⟨R, fun x hx => by rw [abs_of_pos (by linarith)]; linarith⟩
    filter_upwards [hev] with x hx
    rw [hsupp x hx, norm_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)
  have hd2_cont : Continuous (iteratedDeriv 2 f) :=
    hf.continuous_iteratedDeriv 2 (by norm_num : (2 : WithTop ℕ∞) ≤ 2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hd2_cont.continuousOn
  have hdecay_Ff : (𝓕 f) =O[cocompact ℝ] (fun ω : ℝ => |ω| ^ (-2 : ℝ)) := by
    let C : ℝ := max M 0 * (2 * R) / (2 * Real.pi) ^ 2
    refine Asymptotics.IsBigO.of_bound C ?_
    have hev : ∀ᶠ ω : ℝ in cocompact ℝ, (1 : ℝ) ≤ |ω| := by
      rw [cocompact_eq_atBot_atTop]
      refine Filter.eventually_sup.mpr ⟨?_, ?_⟩
      · exact eventually_atBot.mpr ⟨-1, fun x hx => by rw [abs_of_nonpos (by linarith)]; linarith⟩
      · exact eventually_atTop.mpr ⟨1, fun x hx => by rw [abs_of_pos (by linarith)]; linarith⟩
    filter_upwards [hev] with ω hω
    have hω_pos : 0 < |ω| := by linarith
    have heq_F : 𝓕 f ω = ∫ t : ℝ, f t * Complex.exp (2 * Real.pi * Complex.I * (t * (-ω) : ℝ)) := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_comm]; congr 2; push_cast; ring
    have hibp := congrArg norm (ibp_1d_fourier_iter hR 2 hf hsupp (-ω))
    rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.norm_eq_abs, abs_neg,
        norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← heq_F] at hibp
    have hbound : ‖∫ t : ℝ, iteratedDeriv 2 f t *
        Complex.exp (2 * Real.pi * Complex.I * (t * (-ω) : ℝ))‖ ≤ max M 0 * (2 * R) := by
      have hout : ∀ t : ℝ, t ∉ Ioc (-R) R →
          iteratedDeriv 2 f t * Complex.exp (2 * Real.pi * Complex.I * (t * (-ω) : ℝ)) = 0 := by
        intro t ht
        have hgt_or : R ≤ |t| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hf1 : Differentiable ℝ f := (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
        have hdf1 : Differentiable ℝ (deriv f) :=
          ((contDiff_succ_iff_deriv.mp (hf.of_le (by norm_num : ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ 2))).2.2).differentiable one_ne_zero
        have hds : ∀ s : ℝ, R ≤ |s| → deriv f s = 0 := fun s hs => deriv_eq_zero_of_compact hR hf1 hsupp hs
        rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_eq_zero_of_compact hR hdf1 hds hgt_or, zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
      calc ‖∫ t in Ioc (-R) R, iteratedDeriv 2 f t *
              Complex.exp (2 * Real.pi * Complex.I * (t * (-ω) : ℝ))‖
          ≤ ∫ t in Ioc (-R) R, ‖iteratedDeriv 2 f t‖ :=
            (norm_integral_le_integral_norm _).trans_eq
              (setIntegral_congr_fun measurableSet_Ioc fun t _ => by
                rw [norm_mul, norm_exp_imag, mul_one])
        _ ≤ ∫ _t in Ioc (-R) R, max M 0 :=
            setIntegral_mono_on (hd2_cont.norm.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
              (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc
              fun t ht => (hM t (Ioc_subset_Icc_self ht)).trans (le_max_left M 0)
        _ = max M 0 * (2 * R) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith)]; ring
    have hmul : (2 * Real.pi) ^ 2 * |ω| ^ 2 * ‖𝓕 f ω‖ ≤ max M 0 * (2 * R) := by
      have : (2 * Real.pi * |ω|) ^ 2 = (2 * Real.pi) ^ 2 * |ω| ^ 2 := mul_pow _ _ 2
      rw [← this, hibp]; exact hbound
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ω) (-2)),
        Real.rpow_neg (abs_nonneg ω), Real.rpow_two]
    dsimp only [C]
    have hpos : 0 < (2 * Real.pi) ^ 2 * |ω| ^ 2 := by positivity
    calc ‖𝓕 f ω‖
        ≤ max M 0 * (2 * R) / ((2 * Real.pi) ^ 2 * |ω| ^ 2) :=
          (le_div_iff₀ hpos).mpr (by linarith)
      _ = max M 0 * (2 * R) / (2 * Real.pi) ^ 2 * (|ω| ^ 2)⁻¹ := by
          field_simp [hpos.ne']
  have hps := Real.tsum_eq_tsum_fourier_of_rpow_decay hf.continuous one_lt_two hdecay_f hdecay_Ff 0
  have hL : ∑' n : ℤ, f (0 + (n : ℝ)) = ∑' k : ℤ, f (k : ℝ) := by simp
  have hR' : ∑' n : ℤ, 𝓕 f (n : ℝ) * fourier n ((0 : ℝ) : UnitAddCircle) =
      ∑' n : ℤ, ∫ t : ℝ, f t * Complex.exp (-2 * Real.pi * Complex.I * (t * (n : ℝ) : ℝ)) := by
    refine tsum_congr fun n => ?_
    rw [show fourier n ((0 : ℝ) : UnitAddCircle) = 1 by simp, mul_one, Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]; congr 2; push_cast; ring
  rw [← hL, hps, hR']

/-- Dyadic Biot–Savart convolution kernel on `𝕋³`:
`K_j(y) = ∑_{k ∈ [-2^{j+1}, 2^{j+1}]³} σ(2^{-j} k) e^{2π i k · y}`. -/
def dyadicKernel (σ : Space 3 → ℂ) (j : ℕ) (y : UnitAddTorus (Fin 3)) : ℂ :=
  ∑ k ∈ freqCube 3 (2 ^ (j + 1)),
    σ ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 (fun i => (k i : ℝ))) *
      UnitAddTorus.mFourier k y

theorem continuous_dyadicKernel (σ : Space 3 → ℂ) (j : ℕ) :
    Continuous (dyadicKernel σ j) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (UnitAddTorus.mFourier k).continuous

/-- Elementary 1D bound `∫⁻ t : ℝ, ENNReal.ofReal ((1 + t²) ^ (-2/3)) ≤ 8`. -/
private theorem lintegral_one_add_sq_rpow_le :
    ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ))) ≤ 8 := by
  have hsplit : (univ : Set ℝ) = Icc (-1 : ℝ) 1 ∪ (Ioi 1 ∪ Iio (-1)) := by
    ext t; simp only [mem_univ, mem_union, mem_Icc, mem_Ioi, mem_Iio, true_iff]
    by_cases h1 : t < -1
    · exact Or.inr (Or.inr h1)
    · by_cases h2 : 1 < t
      · exact Or.inr (Or.inl h2)
      · exact Or.inl ⟨by linarith, by linarith⟩
  have hmid : ∫⁻ t in Icc (-1 : ℝ) 1, ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ))) ≤ 2 := by
    calc _ ≤ ∫⁻ _t in Icc (-1 : ℝ) 1, (1 : ℝ≥0∞) :=
          lintegral_mono fun t => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg t]) (by norm_num))
      _ = volume (Icc (-1 : ℝ) 1) := by simp
      _ = 2 := by rw [Real.volume_Icc]; norm_num
  have hpos_tail : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ))) ≤ 3 := by
    have hle : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ))) ≤
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(4 / 3 : ℝ))) := by
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht => ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      calc (1 + t ^ 2) ^ (-(2 / 3 : ℝ))
          ≤ (t ^ 2) ^ (-(2 / 3 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht0) (by linarith) (by norm_num)
        _ = t ^ (-(4 / 3 : ℝ)) := by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; norm_num
    have hint : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(4 / 3 : ℝ))) = 3 := by
      rw [← ofReal_integral_eq_lintegral_ofReal
            (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4 / 3 : ℝ) < -1) zero_lt_one)
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
              Real.rpow_nonneg (zero_lt_one.trans ht).le _),
          integral_Ioi_rpow_of_lt (by norm_num : -(4 / 3 : ℝ) < -1) zero_lt_one]
      norm_num
    exact hle.trans_eq hint
  have hneg_tail : ∫⁻ t in Iio (-1 : ℝ), ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ))) ≤ 3 := by
    have heq : ∫⁻ t in Iio (-1 : ℝ), ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ))) =
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ))) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by ext t; simp [lt_neg]
      rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi]
      have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        ((Ioi (1 : ℝ)).indicator fun t : ℝ => ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ))))
      rw [← h1]
      refine lintegral_congr fun a => ?_
      change (Iio (-1 : ℝ)).indicator _ a = (Ioi (1 : ℝ)).indicator _ (-a)
      by_cases ha : a ∈ Iio (-1 : ℝ)
      · have hna : -a ∈ Ioi (1 : ℝ) := by simp only [mem_Iio, mem_Ioi] at ha ⊢; linarith
        rw [Set.indicator_of_mem ha, Set.indicator_of_mem hna, neg_sq]
      · have hna : -a ∉ Ioi (1 : ℝ) := fun h => ha (by simp only [mem_Iio, mem_Ioi] at h ⊢; linarith)
        rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hna]
    rw [heq]; exact hpos_tail
  calc ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ)))
      = ∫⁻ t in univ, ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ))) := by simp
    _ = ∫⁻ t in Icc (-1 : ℝ) 1 ∪ (Ioi 1 ∪ Iio (-1)),
          ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ))) := by rw [← hsplit]
    _ ≤ (∫⁻ t in Icc (-1 : ℝ) 1, ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ)))) +
          (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ)))) +
          (∫⁻ t in Iio (-1 : ℝ), ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ)))) := by
        refine (lintegral_union_le _ _ _).trans ?_
        rw [add_assoc]
        exact add_le_add_right (lintegral_union_le _ _ _) _
    _ ≤ 2 + 3 + 3 := add_le_add (add_le_add hmid hpos_tail) hneg_tail
    _ = 8 := by norm_num

private theorem lintegral_inv_one_add_norm_sq_sq_le :
    ∫⁻ z : Fin 3 → ℝ, ENNReal.ofReal (((1 + ‖WithLp.toLp 2 z‖ ^ 2) ^ 2)⁻¹) ≤ 512 := by
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((1 + t ^ 2) ^ (-(2 / 3 : ℝ)))
  have hgm : Measurable g := by fun_prop
  have hpt : ∀ z : Fin 3 → ℝ,
      ENNReal.ofReal (((1 + ‖WithLp.toLp 2 z‖ ^ 2) ^ 2)⁻¹) ≤ g (z 0) * g (z 1) * g (z 2) := fun z => by
    have hsq : ‖WithLp.toLp 2 z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
    have hS : 0 < 1 + ‖WithLp.toLp 2 z‖ ^ 2 := by positivity
    have h0 : 1 + (z 0) ^ 2 ≤ 1 + ‖WithLp.toLp 2 z‖ ^ 2 := by rw [hsq]; nlinarith
    have h1 : 1 + (z 1) ^ 2 ≤ 1 + ‖WithLp.toLp 2 z‖ ^ 2 := by rw [hsq]; nlinarith
    have h2 : 1 + (z 2) ^ 2 ≤ 1 + ‖WithLp.toLp 2 z‖ ^ 2 := by rw [hsq]; nlinarith
    have hmul : ((1 + ‖WithLp.toLp 2 z‖ ^ 2) ^ 2)⁻¹ ≤
        (1 + (z 0) ^ 2) ^ (-(2 / 3 : ℝ)) * (1 + (z 1) ^ 2) ^ (-(2 / 3 : ℝ)) *
          (1 + (z 2) ^ 2) ^ (-(2 / 3 : ℝ)) := by
      have heq : ((1 + ‖WithLp.toLp 2 z‖ ^ 2) ^ 2)⁻¹ =
          (1 + ‖WithLp.toLp 2 z‖ ^ 2) ^ (-(2 / 3 : ℝ)) *
          (1 + ‖WithLp.toLp 2 z‖ ^ 2) ^ (-(2 / 3 : ℝ)) *
          (1 + ‖WithLp.toLp 2 z‖ ^ 2) ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_add hS, ← Real.rpow_add hS, ← Real.rpow_neg_one, ← Real.rpow_natCast,
            ← Real.rpow_mul hS.le]
        congr 1; norm_num
      rw [heq]
      exact mul_le_mul
        (mul_le_mul
          (Real.rpow_le_rpow_of_nonpos (by positivity) h0 (by norm_num))
          (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num))
          (by positivity) (by positivity))
        (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num))
        (by positivity) (by positivity)
    refine (ENNReal.ofReal_le_ofReal hmul).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ z : Fin 3 → ℝ, ENNReal.ofReal (((1 + ‖WithLp.toLp 2 z‖ ^ 2) ^ 2)⁻¹)
      ≤ ∫⁻ z : Fin 3 → ℝ, g (z 0) * g (z 1) * g (z 2) := lintegral_mono hpt
    _ = ∫⁻ z₀ : ℝ, ∫⁻ z₁ : ℝ, ∫⁻ z₂ : ℝ, g z₀ * g z₁ * g z₂ :=
        lintegral_fin3_eq_iter _ (by fun_prop)
    _ = (∫⁻ z₀ : ℝ, g z₀) * (∫⁻ z₁ : ℝ, g z₁) * (∫⁻ z₂ : ℝ, g z₂) := by
        simp_rw [lintegral_const_mul _ hgm]
        have h1 : ∀ z₀ : ℝ,
            ∫⁻ z₁ : ℝ, g z₀ * g z₁ * ∫⁻ z₂ : ℝ, g z₂ =
              g z₀ * (∫⁻ z₁ : ℝ, g z₁) * (∫⁻ z₂ : ℝ, g z₂) := fun z₀ => by
          rw [lintegral_mul_const _ (hgm.const_mul (g z₀)), lintegral_const_mul _ hgm]
        simp_rw [h1]
        rw [lintegral_mul_const _ (hgm.mul_const _), lintegral_mul_const _ hgm]
    _ ≤ 8 * 8 * 8 := by
        have h := lintegral_one_add_sq_rpow_le
        gcongr
    _ = 512 := by norm_num

private theorem lintegral_tsum_shift_1d (h : ℝ → ℝ≥0∞) (_hm : Measurable h) :
    ∑' n : ℤ, ∫⁻ y in Ioc (0 : ℝ) 1, h (y - (n : ℝ)) = ∫⁻ w : ℝ, h w := by
  have hshift : ∀ n : ℤ,
      ∫⁻ y in Ioc (0 : ℝ) 1, h (y - (n : ℝ)) = ∫⁻ w in Ioc (-(n : ℝ)) (1 - (n : ℝ)), h w := fun n => by
    have hmp := measurePreserving_sub_right (volume : Measure ℝ) (n : ℝ)
    have hpre : (fun y : ℝ => y - (n : ℝ)) ⁻¹' Ioc (-(n : ℝ)) (1 - (n : ℝ)) = Ioc (0 : ℝ) 1 := by
      ext y; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.subRight (n : ℝ)).measurableEmbedding
      ((Ioc (-(n : ℝ)) (1 - (n : ℝ))).indicator h)
    rw [← h1]
    refine lintegral_congr fun a => ?_
    change (Ioc (0 : ℝ) 1).indicator (fun y => h (y - (n : ℝ))) a =
      (Ioc (-(n : ℝ)) (1 - (n : ℝ))).indicator h (a - (n : ℝ))
    by_cases ha : a ∈ Ioc (0 : ℝ) 1
    · have hna : a - (n : ℝ) ∈ Ioc (-(n : ℝ)) (1 - (n : ℝ)) := by
        simp only [mem_Ioc] at ha ⊢; exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem ha, Set.indicator_of_mem hna]
    · have hna : a - (n : ℝ) ∉ Ioc (-(n : ℝ)) (1 - (n : ℝ)) := fun hn =>
        ha (by simp only [mem_Ioc] at hn ⊢; exact ⟨by linarith, by linarith⟩)
      rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hna]
  simp_rw [hshift]
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ => Ioc (-(n : ℝ)) (1 - (n : ℝ))) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro w hm hn
    have h1 : (n : ℝ) - (m : ℝ) < 1 := by linarith [hm.1, hn.2]
    have h2 : (m : ℝ) - (n : ℝ) < 1 := by linarith [hn.1, hm.2]
    have h1z : n - m < 1 := by exact_mod_cast h1
    have h2z : m - n < 1 := by exact_mod_cast h2
    exact hmn (by omega)
  have hunion : ⋃ n : ℤ, Ioc (-(n : ℝ)) (1 - (n : ℝ)) = univ := by
    ext w; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    refine ⟨-(⌈w⌉ - 1), ?_, ?_⟩
    · have := Int.ceil_lt_add_one w; push_cast; linarith
    · have := Int.le_ceil w; push_cast; linarith
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj, hunion, setLIntegral_univ]

/-- Helper: `C^2` regularity of a parametric integral `x ↦ ∫ t in s, F t x` over a measurable
subset `s` of a compact set `K` with finite measure. -/
private theorem contDiff_two_parametric_integral_compact {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} {s K : Set α}
    (hsK : s ⊆ K) (hsm : MeasurableSet s) (hK : IsCompact K) (hsfin : μ s < ⊤)
    {F : α → ℝ → ℂ} (hFc : Continuous (Function.uncurry F))
    (hFdc1 : Continuous (fun p : α × ℝ => deriv (fun y => F p.1 y) p.2))
    (hFdc2 : Continuous (fun p : α × ℝ => deriv (fun y => deriv (fun z => F p.1 z) y) p.2))
    (hFcd2 : ∀ t : α, ContDiff ℝ (2 : ℕ) (fun y => F t y)) :
    ContDiff ℝ (2 : ℕ) (fun x : ℝ => ∫ t in s, F t x ∂μ) := by
  have hK_int : ∀ {G : α → ℝ → ℂ}, Continuous (Function.uncurry G) →
      ∀ x : ℝ, IntegrableOn (fun t => G t x) s μ := by
    intro G hGc x
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (hGc.comp (continuous_id.prodMk continuous_const)).continuousOn
    exact (integrableOn_const (hs := hsfin.ne) (C := max M 0)).mono'
      (hGc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      ((ae_restrict_mem hsm).mono fun t ht => (hM t (hsK ht)).trans (le_max_left M 0))
  have hd_step : ∀ (G : α → ℝ → ℂ), Continuous (Function.uncurry G) →
      Continuous (fun p : α × ℝ => deriv (fun y => G p.1 y) p.2) →
      (∀ t x, DifferentiableAt ℝ (fun y => G t y) x) →
      ∀ x₀ : ℝ, HasDerivAt (fun x => ∫ t in s, G t x ∂μ)
        (∫ t in s, deriv (fun y => G t y) x₀ ∂μ) x₀ := by
    intro G hGc hGdc hGd x₀
    let KK : Set (α × ℝ) := K ×ˢ Icc (x₀ - 1) (x₀ + 1)
    obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn (s := KK) hGdc.continuousOn
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict s)
      (F := fun x t => G t x) (F' := fun x t => deriv (fun y => G t y) x)
      (s := Metric.ball x₀ 1) (bound := fun _ => max M 0)
      (Metric.ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun x =>
        (hGc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · exact hK_int hGc x₀
    · exact (hGdc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · refine (ae_restrict_mem hsm).mono fun t ht x hx => ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      exact (hM (t, x) ⟨hsK ht, ⟨by linarith, by linarith⟩⟩).trans (le_max_left M 0)
    · exact integrableOn_const (hs := hsfin.ne)
    · exact ae_of_all _ fun t x _ => (hGd t x).hasDerivAt
  have hF1 : ∀ t x, DifferentiableAt ℝ (fun y => F t y) x := fun t x =>
    ((hFcd2 t).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero x
  have hFd1 : ∀ t x, DifferentiableAt ℝ (fun y => deriv (fun z => F t z) y) x := fun t x =>
    ((contDiff_succ_iff_deriv.mp (hFcd2 t)).2.2).differentiable one_ne_zero x
  have hderiv1 : ∀ x, deriv (fun y => ∫ t in s, F t y ∂μ) x =
      ∫ t in s, deriv (fun y => F t y) x ∂μ :=
    fun x => (hd_step F hFc hFdc1 hF1 x).deriv
  have hderiv2 : ∀ x, deriv (fun y => ∫ t in s, deriv (fun z => F t z) y ∂μ) x =
      ∫ t in s, deriv (fun y => deriv (fun z => F t z) y) x ∂μ :=
    fun x => (hd_step (fun t y => deriv (fun z => F t z) y) hFdc1 hFdc2 hFd1 x).deriv
  rw [show ((2 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hd_step F hFc hFdc1 hF1 x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun y => ∫ t in s, F t y ∂μ) =
      fun x => ∫ t in s, deriv (fun y => F t y) x ∂μ from funext hderiv1,
      contDiff_one_iff_deriv]
  refine ⟨fun x => (hd_step (fun t y => deriv (fun z => F t z) y) hFdc1 hFdc2 hFd1 x).differentiableAt, ?_⟩
  rw [show deriv (fun x => ∫ t in s, deriv (fun y => F t y) x ∂μ) =
      fun x => ∫ t in s, deriv (fun y => deriv (fun z => F t z) y) x ∂μ from funext hderiv2]
  exact continuous_iff_continuousAt.mpr fun x₀ => by
    let KK : Set (α × ℝ) := K ×ˢ Icc (x₀ - 1) (x₀ + 1)
    obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn (s := KK) hFdc2.continuousOn
    exact continuousAt_of_dominated (bound := fun _ => max M 0)
      (Filter.Eventually.of_forall fun x =>
        (hFdc2.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx =>
        (ae_restrict_mem hsm).mono fun t ht => by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
          exact (hM (t, x) ⟨hsK ht, ⟨by linarith, by linarith⟩⟩).trans (le_max_left M 0))
      (integrableOn_const (hs := hsfin.ne))
      (ae_of_all _ fun t => (hFdc2.comp (continuous_const.prodMk continuous_id)).continuousAt)

private theorem contDiff_two_parametric_integral {R : ℝ} (_hR : 0 ≤ R)
    {F : ℝ → ℝ → ℂ} (hF : ContDiff ℝ (2 : ℕ) (Function.uncurry F)) :
    ContDiff ℝ (2 : ℕ) (fun x : ℝ => ∫ t in Ioc (-R) R, F t x) := by
  have hcont_d : ∀ (k : ℕ), k ≤ 2 →
      Continuous (fun p : ℝ × ℝ => iteratedDeriv k (fun y => F p.1 y) p.2) := fun k hk => by
    have hfd : ∀ p : ℝ × ℝ,
        iteratedDeriv k (fun y => F p.1 y) p.2 =
          iteratedFDeriv ℝ k (Function.uncurry F) p (fun _ => (0, 1)) := fun p => by
      have h := iteratedDeriv_line_eq_iteratedFDeriv (hF.of_le (by exact_mod_cast hk)) (p.1, 0) (0, 1) p.2
      have hfn : (fun s : ℝ => Function.uncurry F ((p.1, 0) + s • (0, 1))) = fun s => F p.1 s := by
        funext s; simp [Function.uncurry]
      have hpt : (p.1, 0) + p.2 • (0, (1 : ℝ)) = p := by ext <;> simp
      rw [hfn, hpt] at h; exact h
    have hcf := hF.continuous_iteratedFDeriv (by exact_mod_cast hk)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℂ
      (fun _ => (0, 1))).continuous.comp hcf |>.congr fun p => (hfd p).symm
  exact contDiff_two_parametric_integral_compact Ioc_subset_Icc_self measurableSet_Ioc isCompact_Icc
    (by simp [Real.volume_Ioc]) hF.continuous
    ((hcont_d 1 (by norm_num)).congr fun p => by rw [iteratedDeriv_one])
    ((hcont_d 2 le_rfl).congr fun p => by rw [iteratedDeriv_succ, iteratedDeriv_one])
    (fun t => hF.comp (contDiff_const.prodMk contDiff_id))

private theorem summable_inv_one_add_int_sq :
    Summable fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹ := by
  have h1 := (summable_one_add_norm_torusFreq_sq_rpow_neg (d := 1) (s := 1) (by norm_num)).comp_injective
    (show Function.Injective (fun n : ℤ => (fun _ : Fin 1 => n)) from
      fun _ _ h => congrFun h 0)
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (h1.mul_left ((2 * Real.pi) ^ 2))
  simp only [Function.comp_def, Real.rpow_neg_one, norm_torusFreq_sq, Fin.sum_univ_one]
  have hup : 1 + (2 * Real.pi * (n : ℝ)) ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + (n : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (n : ℝ), hpi]
  have hp1 : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  have hp2 : 0 < 1 + (2 * Real.pi * (n : ℝ)) ^ 2 := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp1 hp2]
  linarith

private theorem integral_fin3_eq_iter_rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 3 → ℝ) → E} (hf : Integrable f volume) :
    ∫ x : Fin 3 → ℝ, f x =
      ∫ x₂ : ℝ, ∫ x₁ : ℝ, ∫ x₀ : ℝ, f ![x₀, x₁, x₂] := by
  let sw : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) sw) volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin 3 => (volume : Measure ℝ)) sw
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) sw
  have hcomp : ∫ x : Fin 3 → ℝ, f x = ∫ y : Fin 3 → ℝ, f (e y) :=
    (hmp.integral_comp' f).symm
  have hfi : Integrable (fun y : Fin 3 → ℝ => f (e y)) volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [hcomp, integral_fin3_eq_iter hfi]
  refine integral_congr_ae (ae_of_all _ fun x₂ =>
    integral_congr_ae (ae_of_all _ fun x₁ =>
      integral_congr_ae (ae_of_all _ fun x₀ => ?_)))
  exact congrArg f (funext fun i => by fin_cases i <;> simp [e, sw, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.swap_apply_def])

private theorem dyadicKernel_deriv_cont_and_out {g : (Fin 3 → ℝ) → ℂ} {R : ℝ}
    (hR_pos : 0 < R) (hg_cd4 : ContDiff ℝ (4 : ℕ) g)
    (hg_out : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, R ≤ |x i|) → g x = 0) :
    (∀ (k₀ k₁ : ℕ), k₀ ≤ 2 → k₁ ≤ 2 →
      Continuous (fun x : Fin 3 → ℝ =>
        iteratedDeriv k₁ (fun x₁ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, x 2]) (x 0)) (x 1))) ∧
    (∀ (k₀ k₁ : ℕ), k₀ ≤ 2 → k₁ ≤ 2 → ∀ (x : Fin 3 → ℝ), (∃ i : Fin 3, R ≤ |x i|) →
      iteratedDeriv k₁ (fun x₁ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, x 2]) (x 0)) (x 1) = 0) := by
  have hdg_cont : ∀ (k₀ k₁ : ℕ), k₀ ≤ 2 → k₁ ≤ 2 →
      Continuous (fun x : Fin 3 → ℝ =>
        iteratedDeriv k₁ (fun x₁ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, x 2]) (x 0)) (x 1)) := by
    intro k₀ k₁ hk₀ hk₁
    let e0 : Fin 3 → ℝ := Pi.single 0 1
    let e1 : Fin 3 → ℝ := Pi.single 1 1
    have hinner : ∀ x : Fin 3 → ℝ,
        iteratedDeriv k₀ (fun x₀ => g ![x₀, x 1, x 2]) (x 0) =
          iteratedFDeriv ℝ k₀ g x (fun _ => e0) := fun x => by
      have h := iteratedDeriv_line_eq_iteratedFDeriv (hg_cd4.of_le (by exact_mod_cast (by omega : k₀ ≤ 4)))
        (![0, x 1, x 2]) e0 (x 0)
      have hfn : (fun s : ℝ => g (![0, x 1, x 2] + s • e0)) = fun s => g ![s, x 1, x 2] := by
        funext s; congr 1; funext i; fin_cases i <;> simp [e0]
      have hpt : ![0, x 1, x 2] + x 0 • e0 = x := by funext i; fin_cases i <;> simp [e0]
      rw [hfn, hpt] at h; exact h
    let ev0 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k₀ => Fin 3 → ℝ) ℂ (fun _ => e0)
    have hcd_mid : ContDiff ℝ (k₁ : ℕ) (fun x : Fin 3 → ℝ => ev0 (iteratedFDeriv ℝ k₀ g x)) :=
      ev0.contDiff.comp (hg_cd4.iteratedFDeriv_right (by exact_mod_cast (by omega : k₁ + k₀ ≤ 4)))
    have houter : ∀ x : Fin 3 → ℝ,
        iteratedDeriv k₁ (fun x₁ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, x 2]) (x 0)) (x 1) =
          iteratedFDeriv ℝ k₁ (fun z => ev0 (iteratedFDeriv ℝ k₀ g z)) x (fun _ => e1) := fun x => by
      have heq : (fun x₁ : ℝ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, x 2]) (x 0)) =
          fun x₁ : ℝ => ev0 (iteratedFDeriv ℝ k₀ g ![x 0, x₁, x 2]) := by
        funext x₁; exact hinner ![x 0, x₁, x 2]
      rw [heq]
      have h := iteratedDeriv_line_eq_iteratedFDeriv hcd_mid (![x 0, 0, x 2]) e1 (x 1)
      have hfn : (fun s : ℝ => ev0 (iteratedFDeriv ℝ k₀ g (![x 0, 0, x 2] + s • e1))) =
          fun s => ev0 (iteratedFDeriv ℝ k₀ g ![x 0, s, x 2]) := by
        funext s; congr 2; funext i; fin_cases i <;> simp [e1]
      have hpt : ![x 0, 0, x 2] + x 1 • e1 = x := by funext i; fin_cases i <;> simp [e1]
      rw [hfn, hpt] at h; exact h
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k₁ => Fin 3 → ℝ) ℂ
      (fun _ => e1)).continuous.comp
      (hcd_mid.continuous_iteratedFDeriv le_rfl) |>.congr fun x => (houter x).symm
  refine ⟨hdg_cont, ?_⟩
  intro k₀ k₁ hk0 hk1 x ⟨i, hi⟩
  have hlim_bd : ∀ s : ℝ, R ≤ |s| → ¬ R < |s| →
      Tendsto (fun t : ℝ => if 0 < s then t else -t) (𝓝[>] R) (𝓝 s) := fun s hs hgt => by
    have hs_abs : |s| = R := le_antisymm (not_lt.mp hgt) hs
    rcases eq_or_eq_neg_of_abs_eq hs_abs with rfl | rfl
    · simp only [hR_pos, ↓reduceIte]; exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    · simp only [show ¬ (0 < -R) by linarith, ↓reduceIte]
      exact tendsto_nhdsWithin_of_tendsto_nhds continuous_neg.continuousAt.tendsto
  fin_cases i
  · have h0 : ∀ s : ℝ, R ≤ |s| → ∀ y₁ : ℝ,
        iteratedDeriv k₀ (fun x₀ => g ![x₀, y₁, x 2]) s = 0 := fun s hs y₁ => by
      by_cases hgt : R < |s|
      · have hev : (fun x₀ => g ![x₀, y₁, x 2]) =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
          exact hg_out _ ⟨0, ht.le⟩
        simp [hev.iteratedDeriv_eq]
      · have hmap0 : Continuous (fun t : ℝ => (![t, y₁, x 2] : Fin 3 → ℝ)) :=
          continuous_pi fun i => by
            fin_cases i
            · exact continuous_id
            · exact continuous_const
            · exact continuous_const
        have hcont0 : Continuous (iteratedDeriv k₀ fun x₀ => g ![x₀, y₁, x 2]) :=
          ((hdg_cont k₀ 0 hk0 (Nat.zero_le 2)).comp hmap0).congr fun t => by simp
        have hev_zero : ∀ᶠ t in 𝓝[>] R,
            iteratedDeriv k₀ (fun x₀ => g ![x₀, y₁, x 2]) (if 0 < s then t else -t) = 0 :=
          eventually_nhdsWithin_of_forall fun t ht => by
            have habs : R < |if 0 < s then t else -t| := by
              split_ifs <;> simp [abs_of_pos (hR_pos.trans ht)] <;> exact ht
            have hev : (fun x₀ => g ![x₀, y₁, x 2]) =ᶠ[𝓝 (if 0 < s then t else -t)] fun _ => 0 := by
              filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds habs] with u hu
              exact hg_out _ ⟨0, hu.le⟩
            simp [hev.iteratedDeriv_eq]
        exact tendsto_nhds_unique ((hcont0.continuousAt.tendsto).comp (hlim_bd s hs hgt))
          (tendsto_const_nhds.congr' (hev_zero.mono fun _ h => h.symm))
    have heq_fn : (fun x₁ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, x 2]) (x 0)) = fun _ => 0 :=
      funext fun y₁ => h0 (x 0) hi y₁
    simp [heq_fn]
  · by_cases hgt : R < |x 1|
    · have hev : (fun x₁ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, x 2]) (x 0)) =ᶠ[𝓝 (x 1)] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
        have hfn : (fun x₀ => g ![x₀, t, x 2]) = fun _ => 0 := funext fun x₀ => hg_out _ ⟨1, ht.le⟩
        simp [hfn]
      simp [hev.iteratedDeriv_eq]
    · have hmap1 : Continuous (fun t : ℝ => (![x 0, t, x 2] : Fin 3 → ℝ)) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_id
          · exact continuous_const
      have hcont1 : Continuous (iteratedDeriv k₁ fun x₁ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, x 2]) (x 0)) :=
        (hdg_cont k₀ k₁ hk0 hk1).comp hmap1
      have hev_zero : ∀ᶠ t in 𝓝[>] R,
          iteratedDeriv k₁ (fun x₁ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, x 2]) (x 0))
            (if 0 < x 1 then t else -t) = 0 :=
        eventually_nhdsWithin_of_forall fun t ht => by
          have habs : R < |if 0 < x 1 then t else -t| := by
            split_ifs <;> simp [abs_of_pos (hR_pos.trans ht)] <;> exact ht
          have hev : (fun x₁ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, x 2]) (x 0)) =ᶠ[𝓝 (if 0 < x 1 then t else -t)] fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds habs] with u hu
            have hfn : (fun x₀ => g ![x₀, u, x 2]) = fun _ => 0 := funext fun x₀ => hg_out _ ⟨1, hu.le⟩
            simp [hfn]
          simp [hev.iteratedDeriv_eq]
      exact tendsto_nhds_unique ((hcont1.continuousAt.tendsto).comp (hlim_bd (x 1) hi hgt))
        (tendsto_const_nhds.congr' (hev_zero.mono fun _ h => h.symm))
  · have hfn : (fun x₁ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, x 2]) (x 0)) = fun _ => 0 :=
      funext fun x₁ => by
        have hfn0 : (fun x₀ => g ![x₀, x₁, x 2]) = fun _ => 0 := funext fun x₀ => hg_out _ ⟨2, hi⟩
        simp [hfn0]
    simp [hfn]

private theorem dyadicKernel_F0_summable {g : (Fin 3 → ℝ) → ℂ} {R : ℝ} (hR_pos : 0 < R)
    (hg_cd4 : ContDiff ℝ (4 : ℕ) g)
    (hg_out : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, R ≤ |x i|) → g x = 0) (k₂ k₁ : ℤ) :
    Summable fun n₀ : ℤ =>
      ∫ x₀ : ℝ, g ![x₀, (k₁ : ℝ), (k₂ : ℝ)] * Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) := by
  have hg_cd : ContDiff ℝ (2 : ℕ) g := hg_cd4.of_le (by norm_num)
  have hdg_out := (dyadicKernel_deriv_cont_and_out hR_pos hg_cd4 hg_out).2
  have hmap_f2 : ContDiff ℝ (2 : ℕ) (fun x₀ : ℝ => ![x₀, (k₁ : ℝ), (k₂ : ℝ)]) :=
    contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_id; exact contDiff_const; exact contDiff_const
  have hf2 : ContDiff ℝ (2 : ℕ) (fun x₀ : ℝ => g ![x₀, (k₁ : ℝ), (k₂ : ℝ)]) := hg_cd.comp hmap_f2
  have hsup : ∀ t : ℝ, R ≤ |t| → g ![t, (k₁ : ℝ), (k₂ : ℝ)] = 0 := fun t ht => hg_out _ ⟨0, ht⟩
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R) hf2.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    (hf2.continuous_iteratedDeriv 2 (by norm_num : (2 : WithTop ℕ∞) ≤ 2)).continuousOn
  let C : ℝ := (max M0 0 + max M2 0 / (2 * Real.pi) ^ 2) * (2 * R)
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n₀ => ?_)
    (summable_inv_one_add_int_sq.mul_left C)
  have hbd : ∀ (k : ℕ), k = 0 ∨ k = 2 →
      ‖∫ x₀ : ℝ, iteratedDeriv k (fun t => g ![t, (k₁ : ℝ), (k₂ : ℝ)]) x₀ *
          Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))‖ ≤
        (if k = 0 then max M0 0 else max M2 0) * (2 * R) := by
    intro k hk
    have hkle : k ≤ 2 := by rcases hk with rfl | rfl <;> omega
    have hout : ∀ t : ℝ, t ∉ Ioc (-R) R →
        iteratedDeriv k (fun x₀ => g ![x₀, (k₁ : ℝ), (k₂ : ℝ)]) t *
          Complex.exp (-2 * Real.pi * Complex.I * (t * (n₀ : ℝ) : ℝ)) = 0 := fun t ht => by
      have habs : R ≤ |t| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      by_cases hk0 : k = 0
      · subst hk0; simp [hsup t habs]
      · exact hdg_out k 0 hkle (Nat.zero_le 2) ![t, (k₁ : ℝ), (k₂ : ℝ)] ⟨0, habs⟩ |> fun h => by
          rw [show iteratedDeriv k (fun x₀ => g ![x₀, (k₁ : ℝ), (k₂ : ℝ)]) t = 0 by simpa using h, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    calc ‖∫ x₀ in Ioc (-R) R, iteratedDeriv k (fun t => g ![t, (k₁ : ℝ), (k₂ : ℝ)]) x₀ *
            Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))‖
        ≤ ∫ x₀ in Ioc (-R) R, ‖iteratedDeriv k (fun t => g ![t, (k₁ : ℝ), (k₂ : ℝ)]) x₀‖ :=
          (norm_integral_le_integral_norm _).trans_eq
            (setIntegral_congr_fun measurableSet_Ioc fun t _ => by
              rw [norm_mul, show -2 * Real.pi * Complex.I * (t * (n₀ : ℝ) : ℝ) =
                2 * Real.pi * Complex.I * (t * (-(n₀ : ℝ)) : ℝ) by push_cast; ring,
                norm_exp_imag, mul_one])
      _ ≤ ∫ _x₀ in Ioc (-R) R, (if k = 0 then max M0 0 else max M2 0) :=
          setIntegral_mono_on
            (((hf2.continuous_iteratedDeriv k (by exact_mod_cast hkle)).norm.continuousOn.integrableOn_compact
              isCompact_Icc).mono_set Ioc_subset_Icc_self)
            (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc
            fun t ht => by
              rcases hk with rfl | rfl
              · rw [ite_eq_left rfl]; exact (hM0 t (Ioc_subset_Icc_self ht)).trans (le_max_left M0 0)
              · rw [ite_eq_right (by norm_num : (2 : ℕ) ≠ 0)]
                exact (hM2 t (Ioc_subset_Icc_self ht)).trans (le_max_left M2 0)
      _ = (if k = 0 then max M0 0 else max M2 0) * (2 * R) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]; ring
  have hb0 := hbd 0 (Or.inl rfl)
  simp only [iteratedDeriv_zero, ↓reduceIte] at hb0
  have hb2 : (2 * Real.pi) ^ 2 * (n₀ : ℝ) ^ 2 *
      ‖∫ x₀ : ℝ, g ![x₀, (k₁ : ℝ), (k₂ : ℝ)] * Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))‖ ≤
      max M2 0 * (2 * R) := by
    have hibp := congrArg norm (ibp_1d_fourier_iter hR_pos 2 hf2 hsup (-(n₀ : ℝ)))
    have heq_e : ∀ x₀ : ℝ,
        Complex.exp (2 * Real.pi * Complex.I * (x₀ * (-(n₀ : ℝ)) : ℝ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) := fun x₀ => by
      congr 1; push_cast; ring
    simp_rw [heq_e] at hibp
    rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.norm_eq_abs, abs_neg,
        norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hibp
    have hsq : (2 * Real.pi * |(n₀ : ℝ)|) ^ 2 = (2 * Real.pi) ^ 2 * (n₀ : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [hsq] at hibp
    rw [hibp]
    simpa using hbd 2 (Or.inr rfl)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h2pi : 0 < (2 * Real.pi) ^ 2 := by positivity
  calc _ * (1 + (n₀ : ℝ) ^ 2)
      = ‖∫ x₀ : ℝ, g ![x₀, (k₁ : ℝ), (k₂ : ℝ)] * Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))‖ +
          (1 / (2 * Real.pi) ^ 2) * ((2 * Real.pi) ^ 2 * (n₀ : ℝ) ^ 2 *
            ‖∫ x₀ : ℝ, g ![x₀, (k₁ : ℝ), (k₂ : ℝ)] * Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))‖) := by
        field_simp [h2pi.ne']
        simp_rw [mul_comm (n₀ : ℝ) _]
    _ ≤ max M0 0 * (2 * R) + (1 / (2 * Real.pi) ^ 2) * (max M2 0 * (2 * R)) := by gcongr
    _ = C := by dsimp only [C]; ring

private theorem dyadicKernel_F1_decay {g : (Fin 3 → ℝ) → ℂ} {R : ℝ} (hR_pos : 0 < R)
    (hg_cd4 : ContDiff ℝ (4 : ℕ) g)
    (hg_out : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, R ≤ |x i|) → g x = 0) (k₂ : ℤ) :
    let F0 : ℤ → ℝ → ℝ → ℂ := fun n₀ x₁ x₂ =>
      ∫ x₀ : ℝ, g ![x₀, x₁, x₂] * Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))
    let F1 : ℤ → ℤ → ℝ → ℂ := fun n₀ n₁ x₂ =>
      ∫ x₁ : ℝ, F0 n₀ x₁ x₂ * Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ n₀ n₁ : ℤ,
      ‖F1 n₀ n₁ (k₂ : ℝ)‖ ≤ C1 / ((1 + (n₀ : ℝ) ^ 2) * (1 + (n₁ : ℝ) ^ 2)) := by
  intro F0 F1
  have hg_cd : ContDiff ℝ (2 : ℕ) g := hg_cd4.of_le (by norm_num)
  obtain ⟨hdg_cont, hdg_out⟩ := dyadicKernel_deriv_cont_and_out hR_pos hg_cd4 hg_out
  let sq : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hsq_comp : IsCompact sq := isCompact_Icc.prod isCompact_Icc
  have hpair : ∀ k₀ k₁ : ℕ, k₀ ≤ 2 → k₁ ≤ 2 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n₀ n₁ : ℤ,
        (2 * Real.pi * |(n₀ : ℝ)|) ^ k₀ * (2 * Real.pi * |(n₁ : ℝ)|) ^ k₁ *
          ‖F1 n₀ n₁ (k₂ : ℝ)‖ ≤ M := by
    intro k₀ k₁ hk₀ hk₁
    let φ : ℝ × ℝ → Fin 3 → ℝ := fun p => ![p.1, p.2, (k₂ : ℝ)]
    have hφ_cont : Continuous φ := continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
      · exact continuous_const
    let d : ℝ × ℝ → ℂ := fun p =>
      iteratedDeriv k₁ (fun x₁ => iteratedDeriv k₀ (fun x₀ => g ![x₀, x₁, (k₂ : ℝ)]) p.1) p.2
    have hd_cont : Continuous d :=
      ((hdg_cont k₀ k₁ hk₀ hk₁).comp hφ_cont).congr fun p => rfl
    obtain ⟨M, hM⟩ := hsq_comp.exists_bound_of_continuousOn hd_cont.continuousOn
    refine ⟨max M 0 * (2 * R) ^ 2, by positivity, fun n₀ n₁ => ?_⟩
    have hstep_ibp0 : ∀ x₁ : ℝ,
        (2 * Real.pi * Complex.I * (-(n₀ : ℝ) : ℂ)) ^ k₀ * F0 n₀ x₁ (k₂ : ℝ) =
          (-1 : ℂ) ^ k₀ * ∫ x₀ : ℝ,
            iteratedDeriv k₀ (fun t => g ![t, x₁, (k₂ : ℝ)]) x₀ *
              Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) := fun x₁ => by
      have hf0 : ContDiff ℝ (k₀ : ℕ) (fun x₀ : ℝ => g ![x₀, x₁, (k₂ : ℝ)]) :=
        (hg_cd.comp (contDiff_pi.mpr fun i => by
          fin_cases i; exact contDiff_id; exact contDiff_const; exact contDiff_const)).of_le
          (by exact_mod_cast hk₀)
      have h := ibp_1d_fourier_iter hR_pos k₀ hf0 (fun t ht => hg_out _ ⟨0, ht⟩) (-(n₀ : ℝ))
      have heq_e : ∀ x₀ : ℝ,
          Complex.exp (2 * Real.pi * Complex.I * (x₀ * (-(n₀ : ℝ)) : ℝ)) =
            Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) := fun x₀ => by
        congr 1; push_cast; ring
      simpa only [heq_e, F0, Complex.ofReal_neg] using h
    have hphase_cont : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-2 * Real.pi * Complex.I * (p.1 * (n₀ : ℝ) : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (p.2 * (n₁ : ℝ) : ℝ))) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.mul continuous_const)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.mul continuous_const))))
    have hH0_cont : Continuous (fun p : ℝ × ℝ =>
        iteratedDeriv k₀ (fun t => g ![t, p.2, (k₂ : ℝ)]) p.1 *
          (Complex.exp (-2 * Real.pi * Complex.I * (p.1 * (n₀ : ℝ) : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (p.2 * (n₁ : ℝ) : ℝ)))) :=
      (((hdg_cont k₀ 0 hk₀ (Nat.zero_le 2)).comp hφ_cont).congr fun p => by simp [φ]).mul hphase_cont
    have hH0_int : Integrable (fun p : ℝ × ℝ =>
        iteratedDeriv k₀ (fun t => g ![t, p.2, (k₂ : ℝ)]) p.1 *
          (Complex.exp (-2 * Real.pi * Complex.I * (p.1 * (n₀ : ℝ) : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (p.2 * (n₁ : ℝ) : ℝ)))) volume :=
      ((integrable_indicator_iff hsq_comp.isClosed.measurableSet).mpr
        (hH0_cont.continuousOn.integrableOn_compact hsq_comp)).congr (ae_of_all _ fun p => by
          by_cases hp : p ∈ sq
          · simp [Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp]; symm; apply mul_eq_zero_of_left
            have : ∃ i : Fin 3, R ≤ |(![p.1, p.2, (k₂ : ℝ)] : Fin 3 → ℝ) i| := by
              simp only [sq, mem_prod, mem_Icc, not_and_or, not_le] at hp
              rcases hp with (h | h) | (h | h)
              · exact ⟨0, by rw [show (![p.1, p.2, (k₂ : ℝ)] : Fin 3 → ℝ) 0 = p.1 from rfl, abs_of_nonpos (by linarith)]; linarith⟩
              · exact ⟨0, by rw [show (![p.1, p.2, (k₂ : ℝ)] : Fin 3 → ℝ) 0 = p.1 from rfl, abs_of_pos (by linarith)]; linarith⟩
              · exact ⟨1, by rw [show (![p.1, p.2, (k₂ : ℝ)] : Fin 3 → ℝ) 1 = p.2 from rfl, abs_of_nonpos (by linarith)]; linarith⟩
              · exact ⟨1, by rw [show (![p.1, p.2, (k₂ : ℝ)] : Fin 3 → ℝ) 1 = p.2 from rfl, abs_of_pos (by linarith)]; linarith⟩
            simpa using hdg_out k₀ 0 hk₀ (Nat.zero_le 2) ![p.1, p.2, (k₂ : ℝ)] this)
    have hboth :
        (2 * Real.pi * Complex.I * (-(n₀ : ℝ) : ℂ)) ^ k₀ *
          (2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁ * F1 n₀ n₁ (k₂ : ℝ) =
        (-1 : ℂ) ^ k₀ * (-1 : ℂ) ^ k₁ *
          ∫ x₀ : ℝ, (∫ x₁ : ℝ, d (x₀, x₁) *
            Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) := by
      dsimp only [F1]
      rw [mul_assoc, ← integral_const_mul, ← integral_const_mul]
      have hrew1 : ∫ x₁ : ℝ,
            (2 * Real.pi * Complex.I * (-(n₀ : ℝ) : ℂ)) ^ k₀ *
              ((2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁ *
                (F0 n₀ x₁ (k₂ : ℝ) * Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ)))) =
          (-1 : ℂ) ^ k₀ *
            ∫ x₁ : ℝ, ∫ x₀ : ℝ,
              iteratedDeriv k₀ (fun t => g ![t, x₁, (k₂ : ℝ)]) x₀ *
                (Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) *
                  Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) *
                (2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
        have h0 := hstep_ibp0 x₁
        calc (2 * Real.pi * Complex.I * (-(n₀ : ℝ) : ℂ)) ^ k₀ *
                ((2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁ *
                  (F0 n₀ x₁ (k₂ : ℝ) * Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))))
            = ((2 * Real.pi * Complex.I * (-(n₀ : ℝ) : ℂ)) ^ k₀ * F0 n₀ x₁ (k₂ : ℝ)) *
                (Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ)) *
                  (2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁) := by ring
          _ = (-1 : ℂ) ^ k₀ *
                ((∫ x₀ : ℝ, iteratedDeriv k₀ (fun t => g ![t, x₁, (k₂ : ℝ)]) x₀ *
                    Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))) *
                  (Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ)) *
                    (2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁)) := by rw [h0, mul_assoc]
          _ = _ := by
              congr 1; rw [← integral_mul_const]
              exact integral_congr_ae (ae_of_all _ fun _ => by ring)
      rw [hrew1, mul_assoc ((-1 : ℂ) ^ k₀)]; congr 1
      have hH0_prod : Integrable (fun p : ℝ × ℝ =>
          iteratedDeriv k₀ (fun t => g ![t, p.2, (k₂ : ℝ)]) p.1 *
            (Complex.exp (-2 * Real.pi * Complex.I * (p.1 * (n₀ : ℝ) : ℝ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (p.2 * (n₁ : ℝ) : ℝ))) *
            (2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact hH0_int.mul_const ((2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁)
      have hswap := (integral_integral_swap
        (f := fun x₁ x₀ : ℝ =>
          iteratedDeriv k₀ (fun t => g ![t, x₁, (k₂ : ℝ)]) x₀ *
            (Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) *
            (2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁)
        (by
          have : Integrable (fun p : ℝ × ℝ =>
              iteratedDeriv k₀ (fun t => g ![t, p.1, (k₂ : ℝ)]) p.2 *
                (Complex.exp (-2 * Real.pi * Complex.I * (p.2 * (n₀ : ℝ) : ℝ)) *
                  Complex.exp (-2 * Real.pi * Complex.I * (p.1 * (n₁ : ℝ) : ℝ))) *
                (2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁) (volume.prod volume) :=
            (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).integrable_comp_emb
              MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hH0_prod
          exact this))
      rw [hswap, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
      dsimp only
      have hfactor : ∫ x₁ : ℝ,
            iteratedDeriv k₀ (fun t => g ![t, x₁, (k₂ : ℝ)]) x₀ *
              (Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) *
              (2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁ =
          ((2 * Real.pi * Complex.I * (-(n₁ : ℝ) : ℂ)) ^ k₁ *
            ∫ x₁ : ℝ, iteratedDeriv k₀ (fun t => g ![t, x₁, (k₂ : ℝ)]) x₀ *
              Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) := by
        rw [← integral_const_mul, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun _ => by ring)
      rw [hfactor]
      have hcd_x1 : ContDiff ℝ (k₁ : ℕ) (fun x₁ : ℝ =>
          iteratedDeriv k₀ (fun t => g ![t, x₁, (k₂ : ℝ)]) x₀) := by
        let e0 : Fin 3 → ℝ := Pi.single 0 1
        let ev0 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k₀ => Fin 3 → ℝ) ℂ (fun _ => e0)
        have heq : (fun x₁ : ℝ => iteratedDeriv k₀ (fun t => g ![t, x₁, (k₂ : ℝ)]) x₀) =
            fun x₁ : ℝ => ev0 (iteratedFDeriv ℝ k₀ g ![x₀, x₁, (k₂ : ℝ)]) := by
          funext x₁
          have h := iteratedDeriv_line_eq_iteratedFDeriv
            (hg_cd4.of_le (by exact_mod_cast (by omega : k₀ ≤ 4)))
            (![0, x₁, (k₂ : ℝ)]) e0 x₀
          have hfn : (fun s : ℝ => g (![0, x₁, (k₂ : ℝ)] + s • e0)) = fun s => g ![s, x₁, (k₂ : ℝ)] := by
            funext s; congr 1; funext i; fin_cases i <;> simp [e0]
          have hpt : ![0, x₁, (k₂ : ℝ)] + x₀ • e0 = ![x₀, x₁, (k₂ : ℝ)] := by
            funext i; fin_cases i <;> simp [e0]
          rw [hfn, hpt] at h; exact h
        rw [heq]
        exact ev0.contDiff.comp
          ((hg_cd4.iteratedFDeriv_right (by exact_mod_cast (by omega : k₁ + k₀ ≤ 4))).comp
            (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_const; exact contDiff_id; exact contDiff_const))
      have hsup1 : ∀ t : ℝ, R ≤ |t| →
          iteratedDeriv k₀ (fun s => g ![s, t, (k₂ : ℝ)]) x₀ = 0 := fun t ht => by
        simpa using hdg_out k₀ 0 hk₀ (Nat.zero_le 2) ![x₀, t, (k₂ : ℝ)] ⟨1, ht⟩
      have hibp1 := ibp_1d_fourier_iter hR_pos k₁ hcd_x1 hsup1 (-(n₁ : ℝ))
      have heq_e1 : ∀ x₁ : ℝ,
          Complex.exp (2 * Real.pi * Complex.I * (x₁ * (-(n₁ : ℝ)) : ℝ)) =
            Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ)) := fun x₁ => by
        congr 1; push_cast; ring
      simp_rw [heq_e1, Complex.ofReal_neg] at hibp1
      rw [hibp1]; dsimp only [d]; ring
    have hn1 : ∀ m : ℤ, ‖(2 * Real.pi * Complex.I * (-(m : ℝ) : ℂ))‖ = 2 * Real.pi * |(m : ℝ)| := fun m => by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_I, mul_one, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.norm_eq_abs]
    have hLHS : (2 * Real.pi * |(n₀ : ℝ)|) ^ k₀ * (2 * Real.pi * |(n₁ : ℝ)|) ^ k₁ *
        ‖F1 n₀ n₁ (k₂ : ℝ)‖ =
        ‖∫ x₀ : ℝ, (∫ x₁ : ℝ, d (x₀, x₁) *
          Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))‖ := by
      have := congrArg norm hboth
      simp only [norm_mul, norm_pow, hn1, norm_neg, norm_one, one_pow, one_mul] at this
      exact this
    rw [hLHS]
    have hout_d : ∀ x₀ x₁ : ℝ, (x₀ ∉ Ioc (-R) R ∨ x₁ ∉ Ioc (-R) R) → d (x₀, x₁) = 0 := by
      rintro x₀ x₁ (h0 | h1)
      · have habs : R ≤ |x₀| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at h0
          rcases h0 with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hdg_out k₀ k₁ hk₀ hk₁ ![x₀, x₁, (k₂ : ℝ)] ⟨0, habs⟩
      · have habs : R ≤ |x₁| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at h1
          rcases h1 with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hdg_out k₀ k₁ hk₀ hk₁ ![x₀, x₁, (k₂ : ℝ)] ⟨1, habs⟩
    have houter_out : ∀ x₀ : ℝ, x₀ ∉ Ioc (-R) R →
        (∫ x₁ : ℝ, d (x₀, x₁) * Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) = 0 := fun x₀ hx₀ => by
      have hz : ∀ x₁ : ℝ, d (x₀, x₁) = 0 := fun x₁ => hout_d x₀ x₁ (Or.inl hx₀)
      simp [hz]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houter_out]
    calc ‖∫ x₀ in Ioc (-R) R, (∫ x₁ : ℝ, d (x₀, x₁) *
            Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))‖
        ≤ ∫ x₀ in Ioc (-R) R, ‖∫ x₁ : ℝ, d (x₀, x₁) *
            Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))‖ :=
          (norm_integral_le_integral_norm _).trans_eq
            (setIntegral_congr_fun measurableSet_Ioc fun x₀ _ => by
              rw [norm_mul, show -2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ) =
                2 * Real.pi * Complex.I * (x₀ * (-(n₀ : ℝ)) : ℝ) by push_cast; ring,
                norm_exp_imag, mul_one])
      _ ≤ ∫ _x₀ in Ioc (-R) R, max M 0 * (2 * R) := by
          refine setIntegral_mono_on
            (by
              have hc : ContinuousOn (fun x₀ : ℝ => ∫ x₁ in Ioc (-R) R, d (x₀, x₁) *
                  Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) (Icc (-R) R) := by
                intro x₀ hx₀
                refine ContinuousAt.continuousWithinAt <|
                  continuousAt_of_dominated (bound := fun _ => max M 0)
                    (Filter.Eventually.of_forall fun x =>
                      (((hd_cont.comp (continuous_const.prodMk continuous_id)).mul
                        (Complex.continuous_exp.comp (continuous_const.mul
                          (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))).aestronglyMeasurable))
                    (by
                      filter_upwards [show ∀ᶠ x in 𝓝 x₀, True from Filter.Eventually.of_forall fun _ => trivial] with x _
                      exact (ae_restrict_mem measurableSet_Ioc).mono fun x₁ hx₁ => by
                        rw [norm_mul, show -2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ) =
                          2 * Real.pi * Complex.I * (x₁ * (-(n₁ : ℝ)) : ℝ) by push_cast; ring,
                          norm_exp_imag, mul_one]
                        by_cases hxR : x ∈ Icc (-R) R
                        · exact (hM (x, x₁) ⟨hxR, Ioc_subset_Icc_self hx₁⟩).trans (le_max_left M 0)
                        · have h0 : d (x, x₁) = 0 := by
                            apply hout_d x x₁; left; intro hmem; exact hxR (Ioc_subset_Icc_self hmem)
                          simp [h0])
                    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                    (ae_of_all _ fun x₁ =>
                      ((hd_cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt)
              have heq_f : (fun x₀ : ℝ => ‖∫ x₁ : ℝ, d (x₀, x₁) *
                  Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))‖) =
                fun x₀ : ℝ => ‖∫ x₁ in Ioc (-R) R, d (x₀, x₁) *
                  Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))‖ :=
                funext fun x₀ => congrArg norm (setIntegral_eq_integral_of_forall_compl_eq_zero fun x₁ hx₁ => by
                  simp [hout_d x₀ x₁ (Or.inr hx₁)]).symm
              rw [heq_f]
              exact (hc.norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x₀ hx₀ => ?_
          have hin_out : ∀ x₁ : ℝ, x₁ ∉ Ioc (-R) R →
              d (x₀, x₁) * Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ)) = 0 :=
            fun x₁ hx₁ => by simp [hout_d x₀ x₁ (Or.inr hx₁)]
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hin_out]
          calc ‖∫ x₁ in Ioc (-R) R, d (x₀, x₁) *
                  Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))‖
              ≤ ∫ x₁ in Ioc (-R) R, ‖d (x₀, x₁)‖ :=
                (norm_integral_le_integral_norm _).trans_eq
                  (setIntegral_congr_fun measurableSet_Ioc fun x₁ _ => by
                    rw [norm_mul, show -2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ) =
                      2 * Real.pi * Complex.I * (x₁ * (-(n₁ : ℝ)) : ℝ) by push_cast; ring,
                      norm_exp_imag, mul_one])
            _ ≤ ∫ _x₁ in Ioc (-R) R, max M 0 :=
                setIntegral_mono_on
                  (((hd_cont.comp (continuous_const.prodMk continuous_id)).norm.continuousOn.integrableOn_compact
                    isCompact_Icc).mono_set Ioc_subset_Icc_self)
                  (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc
                  fun x₁ hx₁ => (hM (x₀, x₁) ⟨Ioc_subset_Icc_self hx₀, Ioc_subset_Icc_self hx₁⟩).trans (le_max_left M 0)
            _ = max M 0 * (2 * R) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                    ENNReal.toReal_ofReal (by linarith)]; ring
      _ = max M 0 * (2 * R) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]; ring
  obtain ⟨M00, hM00_nn, hM00⟩ := hpair 0 0 (by norm_num) (by norm_num)
  obtain ⟨M20, hM20_nn, hM20⟩ := hpair 2 0 (by norm_num) (by norm_num)
  obtain ⟨M02, hM02_nn, hM02⟩ := hpair 0 2 (by norm_num) (by norm_num)
  obtain ⟨M22, hM22_nn, hM22⟩ := hpair 2 2 (by norm_num) (by norm_num)
  let p2 : ℝ := (2 * Real.pi) ^ 2
  have hp2 : 0 < p2 := by positivity
  refine ⟨M00 + M20 / p2 + M02 / p2 + M22 / p2 ^ 2, by positivity, fun n₀ n₁ => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h00 : ‖F1 n₀ n₁ (k₂ : ℝ)‖ ≤ M00 := by simpa using hM00 n₀ n₁
  have h20 : p2 * (n₀ : ℝ) ^ 2 * ‖F1 n₀ n₁ (k₂ : ℝ)‖ ≤ M20 := by
    have := hM20 n₀ n₁; simpa [p2, mul_pow, sq_abs] using this
  have h02 : p2 * (n₁ : ℝ) ^ 2 * ‖F1 n₀ n₁ (k₂ : ℝ)‖ ≤ M02 := by
    have := hM02 n₀ n₁; simpa [p2, mul_pow, sq_abs] using this
  have h22 : p2 ^ 2 * (n₀ : ℝ) ^ 2 * (n₁ : ℝ) ^ 2 * ‖F1 n₀ n₁ (k₂ : ℝ)‖ ≤ M22 := by
    have := hM22 n₀ n₁
    simp only [mul_pow, sq_abs] at this
    calc p2 ^ 2 * (n₀ : ℝ) ^ 2 * (n₁ : ℝ) ^ 2 * ‖F1 n₀ n₁ (k₂ : ℝ)‖
        = (2 ^ 2 * Real.pi ^ 2 * (n₀ : ℝ) ^ 2) * (2 ^ 2 * Real.pi ^ 2 * (n₁ : ℝ) ^ 2) *
            ‖F1 n₀ n₁ (k₂ : ℝ)‖ := by dsimp only [p2]; ring
      _ ≤ M22 := this
  calc ‖F1 n₀ n₁ (k₂ : ℝ)‖ * ((1 + (n₀ : ℝ) ^ 2) * (1 + (n₁ : ℝ) ^ 2))
      = ‖F1 n₀ n₁ (k₂ : ℝ)‖ +
          (p2 * (n₀ : ℝ) ^ 2 * ‖F1 n₀ n₁ (k₂ : ℝ)‖) / p2 +
          (p2 * (n₁ : ℝ) ^ 2 * ‖F1 n₀ n₁ (k₂ : ℝ)‖) / p2 +
          (p2 ^ 2 * (n₀ : ℝ) ^ 2 * (n₁ : ℝ) ^ 2 * ‖F1 n₀ n₁ (k₂ : ℝ)‖) / p2 ^ 2 := by
        field_simp [hp2.ne']; ring
    _ ≤ M00 + M20 / p2 + M02 / p2 + M22 / p2 ^ 2 := by gcongr

private theorem dyadicKernel_F1_contDiff {g : (Fin 3 → ℝ) → ℂ} {R : ℝ} (hR_pos : 0 < R)
    (hg_cd : ContDiff ℝ (2 : ℕ) g)
    (hg_out : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, R ≤ |x i|) → g x = 0) (n₀ n₁ : ℤ) :
    ContDiff ℝ (2 : ℕ) (fun x₂ : ℝ =>
      ∫ x₁ : ℝ, (∫ x₀ : ℝ, g ![x₀, x₁, x₂] * Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) := by
  let sq : Set (ℝ × ℝ) := Ioc (-R) R ×ˢ Ioc (-R) R
  let sqc : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  let H : (ℝ × ℝ) → ℝ → ℂ := fun p x₂ =>
    g ![p.1, p.2, x₂] *
      (Complex.exp (-2 * Real.pi * Complex.I * (p.1 * (n₀ : ℝ) : ℝ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (p.2 * (n₁ : ℝ) : ℝ)))
  have hF1_eq_sq : ∀ x₂ : ℝ,
      (∫ x₁ : ℝ, (∫ x₀ : ℝ, g ![x₀, x₁, x₂] * Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) = ∫ p in sq, H p x₂ := by
    intro x₂
    have hH_int : Integrable (fun p : ℝ × ℝ => H p x₂) volume := by
      have hc : Continuous (fun p : ℝ × ℝ => H p x₂) :=
        (hg_cd.continuous.comp (continuous_pi fun i => by
          fin_cases i; exact continuous_fst; exact continuous_snd; exact continuous_const)).mul
          ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_fst.mul continuous_const)))).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.mul continuous_const)))))
      have hsqc_comp : IsCompact sqc := isCompact_Icc.prod isCompact_Icc
      refine ((integrable_indicator_iff hsqc_comp.isClosed.measurableSet).mpr
        (hc.continuousOn.integrableOn_compact hsqc_comp)).congr (ae_of_all _ fun p => ?_)
      by_cases hp : p ∈ sqc
      · simp [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]; symm; apply mul_eq_zero_of_left
        simp only [sqc, mem_prod, mem_Icc, not_and_or, not_le] at hp
        rcases hp with (h | h) | (h | h)
        · exact hg_out _ ⟨0, by rw [show (![p.1, p.2, x₂] : Fin 3 → ℝ) 0 = p.1 from rfl, abs_of_nonpos (by linarith)]; linarith⟩
        · exact hg_out _ ⟨0, by rw [show (![p.1, p.2, x₂] : Fin 3 → ℝ) 0 = p.1 from rfl, abs_of_pos (by linarith)]; linarith⟩
        · exact hg_out _ ⟨1, by rw [show (![p.1, p.2, x₂] : Fin 3 → ℝ) 1 = p.2 from rfl, abs_of_nonpos (by linarith)]; linarith⟩
        · exact hg_out _ ⟨1, by rw [show (![p.1, p.2, x₂] : Fin 3 → ℝ) 1 = p.2 from rfl, abs_of_pos (by linarith)]; linarith⟩
    have hH_prod : Integrable (sq.indicator fun p => H p x₂) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod ℝ ℝ]
      exact hH_int.indicator (measurableSet_Ioc.prod measurableSet_Ioc)
    rw [← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
        Measure.volume_eq_prod ℝ ℝ,
        integral_prod _ hH_prod]
    rw [integral_integral_swap (f := fun x₀ x₁ : ℝ => sq.indicator (fun p => H p x₂) (x₀, x₁)) hH_prod]
    refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
    dsimp only
    by_cases hx₁ : x₁ ∈ Ioc (-R) R
    · rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
      by_cases hx₀ : x₀ ∈ Ioc (-R) R
      · simp only [sq, Set.indicator_of_mem (show (x₀, x₁) ∈ Ioc (-R) R ×ˢ Ioc (-R) R from ⟨hx₀, hx₁⟩), H]; ring
      · have habs : R ≤ |x₀| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx₀
          rcases hx₀ with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [sq, Set.indicator_of_notMem (show (x₀, x₁) ∉ Ioc (-R) R ×ˢ Ioc (-R) R from fun h => hx₀ h.1),
          hg_out ![x₀, x₁, x₂] ⟨0, habs⟩]
    · have habs : R ≤ |x₁| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx₁
        rcases hx₁ with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hL : ∀ x₀ : ℝ, g ![x₀, x₁, x₂] = 0 := fun x₀ => hg_out ![x₀, x₁, x₂] ⟨1, habs⟩
      have hR : ∀ x₀ : ℝ, sq.indicator (fun p => H p x₂) (x₀, x₁) = 0 := fun x₀ =>
        Set.indicator_of_notMem (fun h => hx₁ h.2) _
      simp [hL, hR]
  have hrew : (fun x₂ : ℝ =>
      ∫ x₁ : ℝ, (∫ x₀ : ℝ, g ![x₀, x₁, x₂] * Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))) = fun x₂ => ∫ p in sq, H p x₂ :=
    funext hF1_eq_sq
  rw [hrew]
  have hH_cd : ContDiff ℝ (2 : ℕ) (Function.uncurry H) := by
    have hg_in : ContDiff ℝ (2 : ℕ) (fun q : (ℝ × ℝ) × ℝ => g ![q.1.1, q.1.2, q.2]) :=
      hg_cd.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_fst.comp contDiff_fst
        · exact contDiff_snd.comp contDiff_fst
        · exact contDiff_snd)
    have he_in : ContDiff ℝ (2 : ℕ) (fun q : (ℝ × ℝ) × ℝ =>
        Complex.exp (-2 * Real.pi * Complex.I * (q.1.1 * (n₀ : ℝ) : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (q.1.2 * (n₁ : ℝ) : ℝ))) :=
      (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_fst).mul contDiff_const)))).mul
        (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_snd.comp contDiff_fst).mul contDiff_const))))
    exact hg_in.mul he_in
  have hcont_d : ∀ (k : ℕ), k ≤ 2 →
      Continuous (fun q : (ℝ × ℝ) × ℝ => iteratedDeriv k (fun y => H q.1 y) q.2) := fun k hk => by
    have hfd : ∀ q : (ℝ × ℝ) × ℝ,
        iteratedDeriv k (fun y => H q.1 y) q.2 =
          iteratedFDeriv ℝ k (Function.uncurry H) q (fun _ => ((0, 0), 1)) := fun q => by
      have h := iteratedDeriv_line_eq_iteratedFDeriv (hH_cd.of_le (by exact_mod_cast hk))
        (q.1, (0 : ℝ)) (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) q.2
      have hfn : (fun s : ℝ => Function.uncurry H ((q.1, (0 : ℝ)) + s • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)))) =
          fun s => H q.1 s := by
        funext s; simp only [Function.uncurry, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
          Prod.mk_zero_zero, add_zero, smul_eq_mul, mul_one, zero_add]
      have hpt : (q.1, (0 : ℝ)) + q.2 • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) = q := by
        ext <;> simp
      rw [hfn, hpt] at h; exact h
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => (ℝ × ℝ) × ℝ) ℂ
      (fun _ => (((0 : ℝ), (0 : ℝ)), (1 : ℝ)))).continuous.comp
      (hH_cd.continuous_iteratedFDeriv (by exact_mod_cast hk)) |>.congr fun q => (hfd q).symm
  exact contDiff_two_parametric_integral_compact
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    (measurableSet_Ioc.prod measurableSet_Ioc)
    (isCompact_Icc.prod isCompact_Icc)
    (by rw [show (volume : Measure (ℝ × ℝ)) sq = volume (Ioc (-R) R) * volume (Ioc (-R) R) from Measure.prod_prod _ _, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    hH_cd.continuous
    ((hcont_d 1 (by norm_num)).congr fun q => by rw [iteratedDeriv_one])
    ((hcont_d 2 le_rfl).congr fun q => by rw [iteratedDeriv_succ, iteratedDeriv_one])
    (fun p => hH_cd.comp (contDiff_const.prodMk contDiff_id))

private theorem dyadicKernel_summable_shifted {σ : Space 3 → ℂ} {Cσ : ℝ} (hCσ_nn : 0 ≤ Cσ)
    (hCσ : ∀ z : Space 3, ‖invFourier3 σ z‖ ≤ Cσ / (1 + ‖z‖ ^ 2) ^ 2) (j : ℕ) (y : Fin 3 → ℝ) :
    Summable fun n : Fin 3 → ℤ =>
      ‖((2 : ℝ) ^ (3 * j) : ℂ) *
        invFourier3 σ ((2 : ℝ) ^ j • WithLp.toLp 2 fun i => y i - (n i : ℝ))‖ := by
  have hsum_lat := summable_one_add_norm_torusFreq_sq_rpow_neg (d := 3) (s := 2) (by norm_num)
  let K : ℝ := 2 * (2 * Real.pi) ^ 2 * (1 + ‖WithLp.toLp 2 y‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (hsum_lat.mul_left ((2 : ℝ) ^ (3 * j) * Cσ * K ^ 2))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_ofNat]
  let u : Space 3 := WithLp.toLp 2 y
  let v : Space 3 := WithLp.toLp 2 fun i => (n i : ℝ)
  let w : Space 3 := (2 : ℝ) ^ j • (u - v)
  have h1 : ‖invFourier3 σ w‖ ≤ Cσ / (1 + ‖w‖ ^ 2) ^ 2 := by simpa [w, u, v] using hCσ w
  have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have huv : ‖u - v‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [show w = (2 : ℝ) ^ j • (u - v) from rfl, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have h2j_sq : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 := by nlinarith [h2j]
    nlinarith [sq_nonneg ‖u - v‖, h2j_sq]
  have hv : ‖v‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    have htri : ‖v‖ ≤ ‖u - v‖ + ‖u‖ := by
      have := norm_sub_le u (u - v); simpa [sub_sub_cancel, add_comm] using this
    nlinarith [norm_nonneg v, norm_nonneg (u - v), norm_nonneg u, sq_nonneg (‖u - v‖ - ‖u‖)]
  have htf : ‖torusFreq n‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_torusFreq_sq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [v, Real.norm_eq_abs, sq_abs, mul_pow]
  have hpi1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  have hlow : 1 + ‖torusFreq n‖ ^ 2 ≤ K * (1 + ‖w‖ ^ 2) := by
    dsimp only [K]; rw [htf]
    have h2 : ‖v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖u‖ ^ 2 := by linarith [hv, huv]
    calc 1 + (2 * Real.pi) ^ 2 * ‖v‖ ^ 2
        ≤ (2 * Real.pi) ^ 2 + (2 * Real.pi) ^ 2 * (2 * ‖w‖ ^ 2 + 2 * ‖u‖ ^ 2) := by nlinarith [hpi1, h2]
      _ = (2 * Real.pi) ^ 2 * (1 + 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2) := by ring
      _ ≤ 2 * (2 * Real.pi) ^ 2 * (1 + ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
          have hkey : 1 + 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 ≤ 2 * (1 + ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
            nlinarith [sq_nonneg (‖u‖ * ‖w‖)]
          calc (2 * Real.pi) ^ 2 * (1 + 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2)
              ≤ (2 * Real.pi) ^ 2 * (2 * (1 + ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hkey (by positivity)
            _ = 2 * (2 * Real.pi) ^ 2 * (1 + ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2) := by ring
  have hsq_low : (1 + ‖torusFreq n‖ ^ 2) ^ 2 ≤ K ^ 2 * (1 + ‖w‖ ^ 2) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlow 2
  calc (2 : ℝ) ^ (3 * j) * ‖invFourier3 σ w‖
      ≤ (2 : ℝ) ^ (3 * j) * (Cσ / (1 + ‖w‖ ^ 2) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (2 : ℝ) ^ (3 * j) * (Cσ * (K ^ 2 * (1 + ‖torusFreq n‖ ^ 2) ^ (-(2 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left ?_ hCσ_nn
        have hpos1 : 0 < (1 + ‖torusFreq n‖ ^ 2) ^ 2 := by positivity
        have hpos2 : 0 < (1 + ‖w‖ ^ 2) ^ 2 := by positivity
        rw [Real.rpow_neg (one_add_norm_torusFreq_sq_pos n).le, Real.rpow_two,
            ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hpos2, div_mul_eq_mul_div, le_div_iff₀ hpos1, one_mul]
        exact hsq_low
    _ = (2 : ℝ) ^ (3 * j) * Cσ * K ^ 2 * (1 + ‖torusFreq n‖ ^ 2) ^ (-(2 : ℝ)) := by ring

private theorem dyadicKernel_poisson_3d {σ : Space 3 → ℂ} (hσ : ContDiff ℝ (4 : ℕ) σ)
    (hsupp : ∀ ξ : Space 3, 2 ≤ ‖ξ‖ → σ ξ = 0) {Cσ : ℝ} (hCσ_nn : 0 ≤ Cσ)
    (hCσ : ∀ z : Space 3, ‖invFourier3 σ z‖ ≤ Cσ / (1 + ‖z‖ ^ 2) ^ 2) (j : ℕ) (y : Fin 3 → ℝ) :
    dyadicKernel σ j (fun i => (y i : UnitAddCircle)) =
      ∑' n : Fin 3 → ℤ,
        ((2 : ℝ) ^ (3 * j) : ℂ) *
          invFourier3 σ ((2 : ℝ) ^ j • WithLp.toLp 2 fun i => y i - (n i : ℝ)) := by
  let R : ℝ := (2 : ℝ) ^ (j + 1)
  have hR_pos : 0 < R := by positivity
  let S : Finset ℤ := Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ)
  have hcube_eq : freqCube 3 (2 ^ (j + 1)) = Fintype.piFinset (fun _ : Fin 3 => S) := by
    ext k; simp [mem_freqCube_iff, S, Fintype.mem_piFinset, abs_le]
  let g : (Fin 3 → ℝ) → ℂ := fun x =>
    σ ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 x) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (x i * y i : ℝ))
  have hg_out : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, R ≤ |x i|) → g x = 0 := by
    rintro x ⟨i, hi⟩
    apply mul_eq_zero_of_left
    refine hsupp _ ?_
    have hcoord : |((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 x) i| ≥ 2 := by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
      have : (2 : ℝ) ^ (-(j : ℤ)) * R = 2 := by
        dsimp only [R]; rw [pow_succ, ← mul_assoc]
        have : (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ j = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
        rw [this, one_mul]
      calc (2 : ℝ) = (2 : ℝ) ^ (-(j : ℤ)) * R := this.symm
        _ ≤ (2 : ℝ) ^ (-(j : ℤ)) * |x i| :=
            mul_le_mul_of_nonneg_left hi (zpow_nonneg (by norm_num) _)
    exact hcoord.trans (by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 x) i)
  have hg_cd4 : ContDiff ℝ (4 : ℕ) g := by
    have hc1 : ContDiff ℝ (4 : ℕ) (fun x : Fin 3 → ℝ => σ ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 x)) :=
      hσ.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.const_smul _)
    have hc2 : ContDiff ℝ (4 : ℕ) (fun x : Fin 3 → ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (x i * y i : ℝ))) := by
      have hlin : ContDiff ℝ (4 : ℕ) (fun x : Fin 3 → ℝ => ∑ i : Fin 3, x i * y i) := by
        have heq : (fun x : Fin 3 → ℝ => ∑ i : Fin 3, x i * y i) =
            fun x : Fin 3 → ℝ => x 0 * y 0 + (x 1 * y 1 + x 2 * y 2) := by
          funext x; rw [Fin.sum_univ_three]; ring
        rw [heq]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.mul contDiff_const).add
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.mul contDiff_const).add
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.mul contDiff_const))
      exact Complex.contDiff_exp.comp
        (contDiff_const.mul ((Complex.ofRealCLM.contDiff (n := (4 : ℕ))).comp hlin))
    exact hc1.mul hc2
  have hg_cd : ContDiff ℝ (2 : ℕ) g := hg_cd4.of_le (by norm_num)
  have hker_eq : dyadicKernel σ j (fun i => (y i : UnitAddCircle)) =
      ∑ k₂ ∈ S, ∑ k₁ ∈ S, ∑ k₀ ∈ S, g ![(k₀ : ℝ), (k₁ : ℝ), (k₂ : ℝ)] := by
    unfold dyadicKernel
    rw [hcube_eq]
    have hterm : ∀ k : Fin 3 → ℤ,
        σ ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 (fun i => (k i : ℝ))) *
          UnitAddTorus.mFourier k (fun i => (y i : UnitAddCircle)) =
        g (fun i => (k i : ℝ)) := fun k => by
      congr 1
      have h := TruthMines.Core.Geometry.TorusSpectralDual.mFourier_torusProj_scaled (-1) k (WithLp.toLp 2 y)
      norm_num at h
      have htp : torusProj (WithLp.toLp 2 y) = fun i => (y i : UnitAddCircle) := rfl
      rw [htp] at h; rw [h]; congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, TruthMines.Core.Geometry.TorusSpectralDual.freqVec]
      norm_num
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    let e : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ :=
      { toFun := fun k => (k 0, k 1, k 2)
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun k => by funext i; fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    have hsum_eq : ∑ k ∈ Fintype.piFinset (fun _ : Fin 3 => S), g (fun i => (k i : ℝ)) =
        ∑ k ∈ Fintype.piFinset (fun _ : Fin 3 => S),
          g ![(e.toEmbedding k).1, (e.toEmbedding k).2.1, (e.toEmbedding k).2.2] :=
      Finset.sum_congr rfl fun k _ => by congr 1; funext i; fin_cases i <;> rfl
    rw [hsum_eq, ← Finset.sum_map (Fintype.piFinset fun _ : Fin 3 => S) e.toEmbedding
          (fun p => g ![(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)])]
    have hmap : (Fintype.piFinset fun _ : Fin 3 => S).map e.toEmbedding = S ×ˢ (S ×ˢ S) := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_map, Fintype.mem_piFinset, Equiv.toEmbedding_apply, Finset.mem_product]
      constructor
      · rintro ⟨k, hk, heq⟩
        have : k 0 = a ∧ k 1 = b ∧ k 2 = c :=
          ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.1) heq, congrArg (fun p => p.2.2) heq⟩
        rcases this with ⟨rfl, rfl, rfl⟩; exact ⟨hk 0, hk 1, hk 2⟩
      · rintro ⟨ha, hb, hc⟩
        exact ⟨![a, b, c], fun i => by fin_cases i <;> assumption, rfl⟩
    rw [hmap, Finset.sum_product]
    simp_rw [Finset.sum_product]
    calc ∑ k₀ ∈ S, ∑ k₁ ∈ S, ∑ k₂ ∈ S, g ![(k₀ : ℝ), (k₁ : ℝ), (k₂ : ℝ)]
        = ∑ k₀ ∈ S, ∑ k₂ ∈ S, ∑ k₁ ∈ S, g ![(k₀ : ℝ), (k₁ : ℝ), (k₂ : ℝ)] :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k₂ ∈ S, ∑ k₀ ∈ S, ∑ k₁ ∈ S, g ![(k₀ : ℝ), (k₁ : ℝ), (k₂ : ℝ)] := Finset.sum_comm
      _ = ∑ k₂ ∈ S, ∑ k₁ ∈ S, ∑ k₀ ∈ S, g ![(k₀ : ℝ), (k₁ : ℝ), (k₂ : ℝ)] :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  let F0 : ℤ → ℝ → ℝ → ℂ := fun n₀ x₁ x₂ =>
    ∫ x₀ : ℝ, g ![x₀, x₁, x₂] * Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ))
  let F1 : ℤ → ℤ → ℝ → ℂ := fun n₀ n₁ x₂ =>
    ∫ x₁ : ℝ, F0 n₀ x₁ x₂ * Complex.exp (-2 * Real.pi * Complex.I * (x₁ * (n₁ : ℝ) : ℝ))
  let F2 : ℤ → ℤ → ℤ → ℂ := fun n₀ n₁ n₂ =>
    ∫ x₂ : ℝ, F1 n₀ n₁ x₂ * Complex.exp (-2 * Real.pi * Complex.I * (x₂ * (n₂ : ℝ) : ℝ))
  have hF2_eq : ∀ n₀ n₁ n₂ : ℤ,
      F2 n₀ n₁ n₂ = ((2 : ℝ) ^ (3 * j) : ℂ) *
        invFourier3 σ ((2 : ℝ) ^ j • WithLp.toLp 2 fun i => y i - (![n₀, n₁, n₂] i : ℝ)) := by
    intro n₀ n₁ n₂
    let n : Fin 3 → ℤ := ![n₀, n₁, n₂]
    let w : Space 3 := (2 : ℝ) ^ j • WithLp.toLp 2 fun i => y i - (n i : ℝ)
    have hfull_int : Integrable (fun x : Fin 3 → ℝ =>
        g x * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin 3, (x i * (n i : ℝ) : ℝ))) volume := by
      let cb : Set (Fin 3 → ℝ) := Set.pi univ fun _ : Fin 3 => Icc (-R) R
      have hcb : IsCompact cb := isCompact_univ_pi fun _ => isCompact_Icc
      have hc : Continuous (fun x : Fin 3 → ℝ =>
          g x * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin 3, (x i * (n i : ℝ) : ℝ))) :=
        hg_cd.continuous.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const))))
      refine ((integrable_indicator_iff hcb.isClosed.measurableSet).mpr
        (hc.continuousOn.integrableOn_compact hcb)).congr (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ cb
      · simp [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        simp only [cb, mem_univ_pi, mem_Icc, not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        have habs : R ≤ |x i| := by
          by_cases h1 : -R ≤ x i
          · rw [abs_of_pos (by linarith [not_and.mp hi h1])]; linarith [not_and.mp hi h1]
          · rw [abs_of_nonpos (by linarith)]; linarith
        simp [hg_out x ⟨i, habs⟩]
    have hF2_iter : F2 n₀ n₁ n₂ =
        ∫ x : Fin 3 → ℝ,
          g x * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin 3, (x i * (n i : ℝ) : ℝ)) := by
      rw [integral_fin3_eq_iter_rev hfull_int]
      dsimp only [F2, F1, F0]
      refine integral_congr_ae (ae_of_all _ fun x₂ => ?_)
      dsimp only; rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
      dsimp only; rw [← integral_mul_const, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
      dsimp only; rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; rw [Fin.sum_univ_three]
      simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; push_cast; ring
    rw [hF2_iter]
    have hrew : (fun x : Fin 3 → ℝ =>
          g x * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin 3, (x i * (n i : ℝ) : ℝ))) =
        fun x : Fin 3 → ℝ =>
          σ ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 x) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (x i * (y i - (n i : ℝ)) : ℝ)) := by
      funext x; dsimp only [g]; rw [mul_assoc, ← Complex.exp_add]; congr 2
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; push_cast; ring
    rw [hrew]
    have hsc := Measure.integral_comp_smul (volume : Measure (Fin 3 → ℝ))
      (fun ξ : Fin 3 → ℝ =>
        σ (WithLp.toLp 2 ξ) * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (ξ i * w i : ℝ)))
      ((2 : ℝ) ^ (-(j : ℤ)))
    have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _) 3)),
        Complex.real_smul] at hsc
    have hlhs : (fun x : Fin 3 → ℝ =>
          σ ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 x) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, (x i * (y i - (n i : ℝ)) : ℝ))) =
        fun x : Fin 3 → ℝ =>
          σ (WithLp.toLp 2 (((2 : ℝ) ^ (-(j : ℤ))) • x)) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3, ((((2 : ℝ) ^ (-(j : ℤ))) • x) i * w i : ℝ)) := by
      funext x; congr 1
      refine congrArg (fun r : ℝ => Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
      have hcan : (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ j = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
      calc x i * (y i - (n i : ℝ))
          = ((2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ j) * (x i * (y i - (n i : ℝ))) := by rw [hcan, one_mul]
        _ = ((2 : ℝ) ^ (-(j : ℤ)) * x i) * ((2 : ℝ) ^ j * (y i - (n i : ℝ))) := by ring
    rw [hlhs, hsc]
    have hpow : (((2 : ℝ) ^ (-(j : ℤ))) ^ 3)⁻¹ = (2 : ℝ) ^ (3 * j) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_neg,
          show -(-(j : ℤ) * (3 : ℕ)) = ((3 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [hpow]; simp [invFourier3, w, n]
  have hF2_sum : Summable (fun n : Fin 3 → ℤ => ‖F2 (n 0) (n 1) (n 2)‖) := by
    refine (dyadicKernel_summable_shifted hCσ_nn hCσ j y).congr fun n => ?_
    rw [hF2_eq (n 0) (n 1) (n 2)]
    have heq_n : ![n 0, n 1, n 2] = n := by funext i; fin_cases i <;> rfl
    rw [heq_n]
  have hF0_sum : ∀ k₂ k₁ : ℤ, Summable fun n₀ : ℤ => F0 n₀ (k₁ : ℝ) (k₂ : ℝ) :=
    fun k₂ k₁ => dyadicKernel_F0_summable hR_pos hg_cd4 hg_out k₂ k₁
  have hF1_bound : ∀ k₂ : ℤ, ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ n₀ n₁ : ℤ,
      ‖F1 n₀ n₁ (k₂ : ℝ)‖ ≤ C1 / ((1 + (n₀ : ℝ) ^ 2) * (1 + (n₁ : ℝ) ^ 2)) :=
    fun k₂ => dyadicKernel_F1_decay hR_pos hg_cd4 hg_out k₂
  have hstep1 : ∀ k₂ k₁ : ℤ, ∑ k₀ ∈ S, g ![(k₀ : ℝ), (k₁ : ℝ), (k₂ : ℝ)] =
      ∑' n₀ : ℤ, F0 n₀ (k₁ : ℝ) (k₂ : ℝ) := by
    intro k₂ k₁
    have hfin : ∑ k₀ ∈ S, g ![(k₀ : ℝ), (k₁ : ℝ), (k₂ : ℝ)] =
        ∑' k₀ : ℤ, g ![(k₀ : ℝ), (k₁ : ℝ), (k₂ : ℝ)] := by
      refine (tsum_eq_sum fun k₀ hk₀ => ?_).symm
      have habs : R ≤ |(k₀ : ℝ)| := by
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk₀
        have hp : (0 : ℤ) < 2 ^ (j + 1) := by positivity
        rcases hk₀ with h | h
        · rw [abs_of_nonpos (by exact_mod_cast (by linarith : k₀ ≤ 0))]
          dsimp only [R]; exact_mod_cast (by linarith : (2 : ℤ) ^ (j + 1) ≤ -k₀)
        · rw [abs_of_pos (by exact_mod_cast (by linarith : 0 < k₀))]
          dsimp only [R]; exact_mod_cast (by linarith : (2 : ℤ) ^ (j + 1) ≤ k₀)
      exact hg_out _ ⟨0, habs⟩
    rw [hfin]
    have hmap0 : ContDiff ℝ (2 : ℕ) (fun t : ℝ => (![t, (k₁ : ℝ), (k₂ : ℝ)] : Fin 3 → ℝ)) :=
      contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_id
        · exact contDiff_const
        · exact contDiff_const
    exact poisson_sum_1d_of_compact hR_pos (hg_cd.comp hmap0)
      (fun t ht => hg_out ![t, (k₁ : ℝ), (k₂ : ℝ)] ⟨0, ht⟩)
  have hstep2 : ∀ n₀ k₂ : ℤ, ∑ k₁ ∈ S, F0 n₀ (k₁ : ℝ) (k₂ : ℝ) =
      ∑' n₁ : ℤ, F1 n₀ n₁ (k₂ : ℝ) := by
    intro n₀ k₂
    have hF0_eq_Ioc : ∀ x₁ : ℝ, F0 n₀ x₁ (k₂ : ℝ) =
        ∫ x₀ in Ioc (-R) R, g ![x₀, x₁, (k₂ : ℝ)] * Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) := fun x₁ =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x₀ hx₀ => by
        have habs : R ≤ |x₀| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx₀
          rcases hx₀ with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [hg_out ![x₀, x₁, (k₂ : ℝ)] ⟨0, habs⟩]).symm
    have hF0_cd : ContDiff ℝ (2 : ℕ) (fun x₁ : ℝ => F0 n₀ x₁ (k₂ : ℝ)) := by
      rw [show (fun x₁ => F0 n₀ x₁ (k₂ : ℝ)) =
          fun x₁ => ∫ x₀ in Ioc (-R) R, g ![x₀, x₁, (k₂ : ℝ)] *
            Complex.exp (-2 * Real.pi * Complex.I * (x₀ * (n₀ : ℝ) : ℝ)) from funext hF0_eq_Ioc]
      refine contDiff_two_parametric_integral hR_pos.le ?_
      have hg_in : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ => g ![p.1, p.2, (k₂ : ℝ)]) :=
        hg_cd.comp (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_fst; exact contDiff_snd; exact contDiff_const)
      exact hg_in.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const))))
    have hF0_out : ∀ t : ℝ, R ≤ |t| → F0 n₀ t (k₂ : ℝ) = 0 := fun t ht => by
      dsimp only [F0]
      have hz : ∀ x₀ : ℝ, g ![x₀, t, (k₂ : ℝ)] = 0 := fun x₀ => hg_out ![x₀, t, (k₂ : ℝ)] ⟨1, ht⟩
      simp [hz]
    have hfin : ∑ k₁ ∈ S, F0 n₀ (k₁ : ℝ) (k₂ : ℝ) = ∑' k₁ : ℤ, F0 n₀ (k₁ : ℝ) (k₂ : ℝ) := by
      refine (tsum_eq_sum fun k₁ hk₁ => ?_).symm
      have habs : R ≤ |(k₁ : ℝ)| := by
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk₁
        have hp : (0 : ℤ) < 2 ^ (j + 1) := by positivity
        rcases hk₁ with h | h
        · rw [abs_of_nonpos (by exact_mod_cast (by linarith : k₁ ≤ 0))]
          dsimp only [R]; exact_mod_cast (by linarith : (2 : ℤ) ^ (j + 1) ≤ -k₁)
        · rw [abs_of_pos (by exact_mod_cast (by linarith : 0 < k₁))]
          dsimp only [R]; exact_mod_cast (by linarith : (2 : ℤ) ^ (j + 1) ≤ k₁)
      exact hF0_out _ habs
    rw [hfin]
    exact poisson_sum_1d_of_compact hR_pos hF0_cd hF0_out
  have hF1_sum : ∀ n₀ k₂ : ℤ, Summable fun n₁ : ℤ => F1 n₀ n₁ (k₂ : ℝ) := fun n₀ k₂ => by
    obtain ⟨C1, _, hC1⟩ := hF1_bound k₂
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n₁ => ?_)
      (summable_inv_one_add_int_sq.mul_left (C1 / (1 + (n₀ : ℝ) ^ 2)))
    calc ‖F1 n₀ n₁ (k₂ : ℝ)‖
        ≤ C1 / ((1 + (n₀ : ℝ) ^ 2) * (1 + (n₁ : ℝ) ^ 2)) := hC1 n₀ n₁
      _ = C1 / (1 + (n₀ : ℝ) ^ 2) * (1 + (n₁ : ℝ) ^ 2)⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hF1_tsum_sum : ∀ k₂ : ℤ, Summable fun n₀ : ℤ => ∑' n₁ : ℤ, F1 n₀ n₁ (k₂ : ℝ) := fun k₂ => by
    obtain ⟨C1, _, hC1⟩ := hF1_bound k₂
    let S1 : ℝ := ∑' n₁ : ℤ, (1 + (n₁ : ℝ) ^ 2)⁻¹
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n₀ => ?_)
      (summable_inv_one_add_int_sq.mul_left (C1 * S1))
    have hsn1 : Summable fun n₁ : ℤ => ‖F1 n₀ n₁ (k₂ : ℝ)‖ := (hF1_sum n₀ k₂).norm
    calc ‖∑' n₁ : ℤ, F1 n₀ n₁ (k₂ : ℝ)‖
        ≤ ∑' n₁ : ℤ, ‖F1 n₀ n₁ (k₂ : ℝ)‖ := norm_tsum_le_tsum_norm hsn1
      _ ≤ ∑' n₁ : ℤ, (C1 * (1 + (n₀ : ℝ) ^ 2)⁻¹) * (1 + (n₁ : ℝ) ^ 2)⁻¹ :=
          hsn1.tsum_le_tsum (fun n₁ => (hC1 n₀ n₁).trans_eq (by
            rw [div_eq_mul_inv, mul_inv]; ring))
            (summable_inv_one_add_int_sq.mul_left _)
      _ = C1 * S1 * (1 + (n₀ : ℝ) ^ 2)⁻¹ := by rw [tsum_mul_left]; dsimp only [S1]; ring
  have hstep3 : ∀ n₀ n₁ : ℤ, ∑ k₂ ∈ S, F1 n₀ n₁ (k₂ : ℝ) = ∑' n₂ : ℤ, F2 n₀ n₁ n₂ := by
    intro n₀ n₁
    have hF1_out : ∀ t : ℝ, R ≤ |t| → F1 n₀ n₁ t = 0 := fun t ht => by
      dsimp only [F1, F0]
      have hz : ∀ x₁ x₀ : ℝ, g ![x₀, x₁, t] = 0 := fun x₁ x₀ => hg_out ![x₀, x₁, t] ⟨2, ht⟩
      simp [hz]
    have hfin : ∑ k₂ ∈ S, F1 n₀ n₁ (k₂ : ℝ) = ∑' k₂ : ℤ, F1 n₀ n₁ (k₂ : ℝ) := by
      refine (tsum_eq_sum fun k₂ hk₂ => ?_).symm
      have habs : R ≤ |(k₂ : ℝ)| := by
        simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk₂
        have hp : (0 : ℤ) < 2 ^ (j + 1) := by positivity
        rcases hk₂ with h | h
        · rw [abs_of_nonpos (by exact_mod_cast (by linarith : k₂ ≤ 0))]
          dsimp only [R]; exact_mod_cast (by linarith : (2 : ℤ) ^ (j + 1) ≤ -k₂)
        · rw [abs_of_pos (by exact_mod_cast (by linarith : 0 < k₂))]
          dsimp only [R]; exact_mod_cast (by linarith : (2 : ℤ) ^ (j + 1) ≤ k₂)
      exact hF1_out _ habs
    rw [hfin]
    exact poisson_sum_1d_of_compact hR_pos (dyadicKernel_F1_contDiff hR_pos hg_cd hg_out n₀ n₁) hF1_out
  rw [hker_eq]
  calc ∑ k₂ ∈ S, ∑ k₁ ∈ S, ∑ k₀ ∈ S, g ![(k₀ : ℝ), (k₁ : ℝ), (k₂ : ℝ)]
      = ∑ k₂ ∈ S, ∑ k₁ ∈ S, ∑' n₀ : ℤ, F0 n₀ (k₁ : ℝ) (k₂ : ℝ) :=
        Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₁ _ => hstep1 k₂ k₁
    _ = ∑ k₂ ∈ S, ∑' n₀ : ℤ, ∑ k₁ ∈ S, F0 n₀ (k₁ : ℝ) (k₂ : ℝ) :=
        Finset.sum_congr rfl fun k₂ _ => (Summable.tsum_finsetSum fun k₁ _ => hF0_sum k₂ k₁).symm
    _ = ∑ k₂ ∈ S, ∑' n₀ : ℤ, ∑' n₁ : ℤ, F1 n₀ n₁ (k₂ : ℝ) :=
        Finset.sum_congr rfl fun k₂ _ => tsum_congr fun n₀ => hstep2 n₀ k₂
    _ = ∑' n₀ : ℤ, ∑ k₂ ∈ S, ∑' n₁ : ℤ, F1 n₀ n₁ (k₂ : ℝ) :=
        (Summable.tsum_finsetSum fun k₂ _ => hF1_tsum_sum k₂).symm
    _ = ∑' n₀ : ℤ, ∑' n₁ : ℤ, ∑ k₂ ∈ S, F1 n₀ n₁ (k₂ : ℝ) :=
        tsum_congr fun n₀ => (Summable.tsum_finsetSum fun k₂ _ => hF1_sum n₀ k₂).symm
    _ = ∑' n₀ : ℤ, ∑' n₁ : ℤ, ∑' n₂ : ℤ, F2 n₀ n₁ n₂ :=
        tsum_congr fun n₀ => tsum_congr fun n₁ => hstep3 n₀ n₁
    _ = ∑' n : Fin 3 → ℤ, F2 (n 0) (n 1) (n 2) := by
        let e : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ :=
          { toFun := fun n => (n 0, n 1, n 2)
            invFun := fun p => ![p.1, p.2.1, p.2.2]
            left_inv := fun n => by funext i; fin_cases i <;> rfl
            right_inv := fun _ => rfl }
        have hsum_e : Summable fun p : ℤ × ℤ × ℤ => F2 p.1 p.2.1 p.2.2 :=
          (Equiv.summable_iff e.symm).mpr (Summable.of_norm hF2_sum)
        have hinner : ∀ n₀ : ℤ, ∑' n₁ : ℤ, ∑' n₂ : ℤ, F2 n₀ n₁ n₂ =
            ∑' p : ℤ × ℤ, F2 n₀ p.1 p.2 := fun n₀ =>
          ((hsum_e.comp_injective (fun _ _ h => by simpa using h : Function.Injective fun p : ℤ × ℤ => (n₀, p))).tsum_prod).symm
        simp_rw [hinner]
        rw [← hsum_e.tsum_prod]
        exact (Equiv.tsum_eq e (fun p => F2 p.1 p.2.1 p.2.2)).symm
    _ = ∑' n : Fin 3 → ℤ, ((2 : ℝ) ^ (3 * j) : ℂ) *
          invFourier3 σ ((2 : ℝ) ^ j • WithLp.toLp 2 fun i => y i - (n i : ℝ)) :=
        tsum_congr fun n => hF2_eq (n 0) (n 1) (n 2)

private theorem lintegral_torus3_tsum_shift_eq (hfun : (Fin 3 → ℝ) → ℝ≥0∞) (hhm : Measurable hfun) :
    ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ y₂ in Ioc (0 : ℝ) 1,
        ∑' n : Fin 3 → ℤ, hfun (fun i => ![y₀, y₁, y₂] i - (n i : ℝ)) =
      ∫⁻ w : Fin 3 → ℝ, hfun w := by
  have hm_inner : ∀ n : Fin 3 → ℤ, Measurable fun p : (ℝ × ℝ) × ℝ =>
      hfun (fun i => ![p.1.1, p.1.2, p.2] i - (n i : ℝ)) := fun n =>
    hhm.comp (measurable_pi_iff.mpr fun i => by
      fin_cases i
      · exact (measurable_fst.comp measurable_fst).sub measurable_const
      · exact (measurable_snd.comp measurable_fst).sub measurable_const
      · exact measurable_snd.sub measurable_const)
  have hswap_tsum : ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ y₂ in Ioc (0 : ℝ) 1,
        ∑' n : Fin 3 → ℤ, hfun (fun i => ![y₀, y₁, y₂] i - (n i : ℝ)) =
      ∑' n : Fin 3 → ℤ, ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ y₂ in Ioc (0 : ℝ) 1,
        hfun (fun i => ![y₀, y₁, y₂] i - (n i : ℝ)) := by
    calc _ = ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∑' n : Fin 3 → ℤ,
              ∫⁻ y₂ in Ioc (0 : ℝ) 1, hfun (fun i => ![y₀, y₁, y₂] i - (n i : ℝ)) :=
            lintegral_congr fun y₀ => lintegral_congr fun y₁ =>
              lintegral_tsum fun n =>
                ((hm_inner n).comp ((measurable_const (a := (y₀, y₁))).prodMk measurable_id)).aemeasurable
      _ = ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∑' n : Fin 3 → ℤ, ∫⁻ y₁ in Ioc (0 : ℝ) 1,
              ∫⁻ y₂ in Ioc (0 : ℝ) 1, hfun (fun i => ![y₀, y₁, y₂] i - (n i : ℝ)) :=
            lintegral_congr fun y₀ => lintegral_tsum fun n =>
              (((hm_inner n).lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).comp
                ((measurable_const (a := y₀)).prodMk measurable_id)).aemeasurable
      _ = ∑' n : Fin 3 → ℤ, ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1,
              ∫⁻ y₂ in Ioc (0 : ℝ) 1, hfun (fun i => ![y₀, y₁, y₂] i - (n i : ℝ)) :=
            lintegral_tsum fun n =>
              (((hm_inner n).lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).lintegral_prod_right'
                (ν := volume.restrict (Ioc (0 : ℝ) 1))).aemeasurable
  have hm3 : Measurable fun p : (ℝ × ℝ) × ℝ => hfun ![p.1.1, p.1.2, p.2] :=
    hhm.comp (measurable_pi_iff.mpr fun i => by
      fin_cases i
      · exact measurable_fst.comp measurable_fst
      · exact measurable_snd.comp measurable_fst
      · exact measurable_snd)
  have hm3_sh : ∀ n₀ n₁ n₂ : ℤ, Measurable fun p : (ℝ × ℝ) × ℝ =>
      hfun ![p.1.1 - (n₀ : ℝ), p.1.2 - (n₁ : ℝ), p.2 - (n₂ : ℝ)] := fun n₀ n₁ n₂ =>
    hm3.comp (((measurable_fst.comp measurable_fst).sub measurable_const |>.prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_const)).prodMk
      (measurable_snd.sub measurable_const))
  have hm2 : Measurable fun p : ℝ × ℝ => ∫⁻ w₂ : ℝ, hfun ![p.1, p.2, w₂] :=
    hm3.lintegral_prod_right'
  have hm1 : Measurable fun w₀ : ℝ => ∫⁻ w₁ : ℝ, ∫⁻ w₂ : ℝ, hfun ![w₀, w₁, w₂] :=
    hm2.lintegral_prod_right'
  let e : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ :=
    { toFun := fun n => (n 0, n 1, n 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun n => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have h2 : ∀ n₀ n₁ : ℤ,
      ∑' n₂ : ℤ, ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ y₂ in Ioc (0 : ℝ) 1,
        hfun ![y₀ - (n₀ : ℝ), y₁ - (n₁ : ℝ), y₂ - (n₂ : ℝ)] =
      ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ w₂ : ℝ,
        hfun ![y₀ - (n₀ : ℝ), y₁ - (n₁ : ℝ), w₂] := fun n₀ n₁ => by
    rw [← lintegral_tsum fun n₂ =>
      (((hm3_sh n₀ n₁ n₂).lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).lintegral_prod_right'
        (ν := volume.restrict (Ioc (0 : ℝ) 1))).aemeasurable]
    refine lintegral_congr fun y₀ => ?_
    have hmy₀ : ∀ n₂ : ℤ, Measurable fun y₁ : ℝ =>
        ∫⁻ y₂ in Ioc (0 : ℝ) 1, hfun ![y₀ - (n₀ : ℝ), y₁ - (n₁ : ℝ), y₂ - (n₂ : ℝ)] := fun n₂ =>
      ((hm3_sh n₀ n₁ n₂).lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).comp
        ((measurable_const (a := y₀)).prodMk measurable_id)
    have hsw2 := lintegral_tsum (μ := volume.restrict (Ioc (0 : ℝ) 1)) fun n₂ => (hmy₀ n₂).aemeasurable
    rw [← hsw2]
    refine lintegral_congr fun y₁ => ?_
    exact lintegral_tsum_shift_1d (fun w₂ => hfun ![y₀ - (n₀ : ℝ), y₁ - (n₁ : ℝ), w₂])
      (hm3.comp ((measurable_const (a := (y₀ - (n₀ : ℝ), y₁ - (n₁ : ℝ)))).prodMk measurable_id))
  have h1 : ∀ n₀ : ℤ,
      ∑' n₁ : ℤ, ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ w₂ : ℝ,
        hfun ![y₀ - (n₀ : ℝ), y₁ - (n₁ : ℝ), w₂] =
      ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ w₁ : ℝ, ∫⁻ w₂ : ℝ,
        hfun ![y₀ - (n₀ : ℝ), w₁, w₂] := fun n₀ => by
    have hmn₁ : ∀ n₁ : ℤ, Measurable fun y₀ : ℝ =>
        ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ w₂ : ℝ, hfun ![y₀ - (n₀ : ℝ), y₁ - (n₁ : ℝ), w₂] := fun n₁ =>
      (hm2.comp ((measurable_fst.sub (measurable_const (a := (n₀ : ℝ)))).prodMk
        (measurable_snd.sub (measurable_const (a := (n₁ : ℝ)))))).lintegral_prod_right'
    have hsw1 := lintegral_tsum (μ := volume.restrict (Ioc (0 : ℝ) 1)) fun n₁ => (hmn₁ n₁).aemeasurable
    rw [← hsw1]
    refine lintegral_congr fun y₀ => ?_
    exact lintegral_tsum_shift_1d (fun w₁ => ∫⁻ w₂ : ℝ, hfun ![y₀ - (n₀ : ℝ), w₁, w₂])
      (hm2.comp ((measurable_const (a := y₀ - (n₀ : ℝ))).prodMk measurable_id))
  calc ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ y₂ in Ioc (0 : ℝ) 1,
          ∑' n : Fin 3 → ℤ, hfun (fun i => ![y₀, y₁, y₂] i - (n i : ℝ))
      = ∑' n : Fin 3 → ℤ, ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ y₂ in Ioc (0 : ℝ) 1,
          hfun (fun i => ![y₀, y₁, y₂] i - (n i : ℝ)) := hswap_tsum
    _ = ∑' n₀ : ℤ, ∑' n₁ : ℤ, ∑' n₂ : ℤ,
          ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ y₂ in Ioc (0 : ℝ) 1,
            hfun ![y₀ - (n₀ : ℝ), y₁ - (n₁ : ℝ), y₂ - (n₂ : ℝ)] := by
        rw [← Equiv.tsum_eq e.symm, ENNReal.tsum_prod']
        refine tsum_congr fun n₀ => ?_
        rw [ENNReal.tsum_prod']
        refine tsum_congr fun n₁ => tsum_congr fun n₂ => ?_
        refine lintegral_congr fun y₀ => lintegral_congr fun y₁ => lintegral_congr fun y₂ => ?_
        congr 1; funext i; fin_cases i <;> rfl
    _ = ∑' n₀ : ℤ, ∑' n₁ : ℤ, ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ w₂ : ℝ,
          hfun ![y₀ - (n₀ : ℝ), y₁ - (n₁ : ℝ), w₂] := tsum_congr fun n₀ => tsum_congr fun n₁ => h2 n₀ n₁
    _ = ∑' n₀ : ℤ, ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ w₁ : ℝ, ∫⁻ w₂ : ℝ,
          hfun ![y₀ - (n₀ : ℝ), w₁, w₂] := tsum_congr fun n₀ => h1 n₀
    _ = ∫⁻ w₀ : ℝ, ∫⁻ w₁ : ℝ, ∫⁻ w₂ : ℝ, hfun ![w₀, w₁, w₂] :=
        lintegral_tsum_shift_1d (fun w₀ => ∫⁻ w₁ : ℝ, ∫⁻ w₂ : ℝ, hfun ![w₀, w₁, w₂]) hm1
    _ = ∫⁻ w : Fin 3 → ℝ, hfun w := (lintegral_fin3_eq_iter hfun hhm).symm

/-- Uniform `L¹(𝕋³)` bound on the dyadic kernels `dyadicKernel σ j` (via 3D Poisson summation
and `‖σ̌(z)‖ ≤ C / (1 + ‖z‖²)²`). -/
theorem exists_dyadicKernel_L1_bound {σ : Space 3 → ℂ} (hσ : ContDiff ℝ (4 : ℕ) σ)
    (hsupp : ∀ ξ : Space 3, 2 ≤ ‖ξ‖ → σ ξ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ), ∫ y : UnitAddTorus (Fin 3), ‖dyadicKernel σ j y‖ ≤ C := by
  obtain ⟨Cσ, hCσ_nn, hCσ⟩ := exists_invFourier3_decay hσ hsupp
  refine ⟨Cσ * 512, by positivity, fun j => ?_⟩
  have hpoisson := dyadicKernel_poisson_3d hσ hsupp hCσ_nn hCσ j
  have hker_int : Integrable (fun y : UnitAddTorus (Fin 3) => ‖dyadicKernel σ j y‖) volume :=
    integrableOn_univ.mp ((continuous_dyadicKernel σ j).norm.continuousOn.integrableOn_compact isCompact_univ)
  have hlen : ∫⁻ y : UnitAddTorus (Fin 3), ENNReal.ofReal ‖dyadicKernel σ j y‖ ≤
      ENNReal.ofReal (Cσ * 512) := by
    let hfun : (Fin 3 → ℝ) → ℝ≥0∞ := fun w =>
      ENNReal.ofReal ((2 : ℝ) ^ (3 * j) * ‖invFourier3 σ ((2 : ℝ) ^ j • WithLp.toLp 2 w)‖)
    have hfm : Measurable (fun w : Fin 3 → ℝ =>
        invFourier3 σ ((2 : ℝ) ^ j • WithLp.toLp 2 w)) := by
      have hcont : Continuous (invFourier3 σ) := by
        let cb : Set (Fin 3 → ℝ) := Set.pi univ fun _ : Fin 3 => Icc (-2 : ℝ) 2
        have hcb : IsCompact cb := isCompact_univ_pi fun _ => isCompact_Icc
        have hσc : Continuous (fun ξ : Fin 3 → ℝ => σ (WithLp.toLp 2 ξ)) :=
          hσ.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
        obtain ⟨M, hM⟩ := hcb.exists_bound_of_continuousOn hσc.continuousOn
        refine continuous_iff_continuousAt.mpr fun z₀ =>
          continuousAt_of_dominated (bound := cb.indicator fun _ => max M 0)
            (Filter.Eventually.of_forall fun z => (hσc.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const))))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun z => ae_of_all _ fun ξ => by
              rw [norm_mul, norm_exp_imag, mul_one]
              by_cases hξ : ξ ∈ cb
              · rw [Set.indicator_of_mem hξ]; exact (hM ξ hξ).trans (le_max_left M 0)
              · rw [Set.indicator_of_notMem hξ]
                simp only [cb, mem_univ_pi, mem_Icc, not_forall] at hξ
                obtain ⟨i, hi⟩ := hξ
                have habs : 2 ≤ |ξ i| := by
                  by_cases h1 : -2 ≤ ξ i
                  · rw [abs_of_pos (by linarith [not_and.mp hi h1])]; linarith [not_and.mp hi h1]
                  · rw [abs_of_nonpos (by linarith)]; linarith
                rw [hsupp _ (habs.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ξ) i)), norm_zero])
            ((integrable_indicator_iff hcb.isClosed.measurableSet).mpr
              (integrableOn_const (hs := by rw [show cb = Set.Icc (fun _ : Fin 3 => (-2 : ℝ)) (fun _ : Fin 3 => 2) by ext ξ; simp [cb, Pi.le_def], Real.volume_Icc_pi]; simp)))
            (ae_of_all _ fun ξ => (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_finsetSum _ fun i _ => continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)))))).continuousAt)
      exact (hcont.comp ((continuous_const_smul _).comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)))).measurable
    have hhm : Measurable hfun := (measurable_const.mul hfm.norm).ennreal_ofReal
    rw [lintegral_torus3_eq_iter _ ((continuous_dyadicKernel σ j).norm.measurable.ennreal_ofReal)]
    have hpt_le : ∀ y : Fin 3 → ℝ,
        ENNReal.ofReal ‖dyadicKernel σ j (fun i => (y i : UnitAddCircle))‖ ≤
          ∑' n : Fin 3 → ℤ, hfun (fun i => y i - (n i : ℝ)) := by
      intro y
      rw [hpoisson y]
      have hs := dyadicKernel_summable_shifted hCσ_nn hCσ j y
      calc ENNReal.ofReal ‖∑' n : Fin 3 → ℤ,
              ((2 : ℝ) ^ (3 * j) : ℂ) *
                invFourier3 σ ((2 : ℝ) ^ j • WithLp.toLp 2 fun i => y i - (n i : ℝ))‖
          ≤ ENNReal.ofReal (∑' n : Fin 3 → ℤ,
              ‖((2 : ℝ) ^ (3 * j) : ℂ) *
                invFourier3 σ ((2 : ℝ) ^ j • WithLp.toLp 2 fun i => y i - (n i : ℝ))‖) :=
            ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
        _ = ∑' n : Fin 3 → ℤ, hfun (fun i => y i - (n i : ℝ)) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
            refine tsum_congr fun n => ?_
            dsimp only [hfun]
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_ofNat]
    calc ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ y₂ in Ioc (0 : ℝ) 1,
            ENNReal.ofReal ‖dyadicKernel σ j (fun i => (![y₀, y₁, y₂] i : UnitAddCircle))‖
        ≤ ∫⁻ y₀ in Ioc (0 : ℝ) 1, ∫⁻ y₁ in Ioc (0 : ℝ) 1, ∫⁻ y₂ in Ioc (0 : ℝ) 1,
            ∑' n : Fin 3 → ℤ, hfun (fun i => ![y₀, y₁, y₂] i - (n i : ℝ)) :=
          lintegral_mono fun y₀ => lintegral_mono fun y₁ => lintegral_mono fun y₂ => hpt_le ![y₀, y₁, y₂]
      _ = ∫⁻ w : Fin 3 → ℝ, hfun w := lintegral_torus3_tsum_shift_eq hfun hhm
      _ = ∫⁻ z : Fin 3 → ℝ, ENNReal.ofReal ‖invFourier3 σ (WithLp.toLp 2 z)‖ := by
          have hsc : ∀ (c : ℝ), 0 < c → ∀ F : (Fin 3 → ℝ) → ℝ≥0∞,
              ∫⁻ w : Fin 3 → ℝ, ENNReal.ofReal (c ^ 3) * F (c • w) = ∫⁻ z : Fin 3 → ℝ, F z := by
            intro c hc F
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            have hmap : ∫⁻ w : Fin 3 → ℝ, F (c • w) =
                ∫⁻ z : Fin 3 → ℝ, F z ∂Measure.map (fun w : Fin 3 → ℝ => c • w) volume :=
              (lintegral_map_equiv F
                (Homeomorph.smul (isUnit_iff_ne_zero.2 hc.ne').unit).toMeasurableEquiv).symm
            rw [hmap, Measure.map_addHaar_smul volume hc.ne']
            have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
            rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos hc 3)), lintegral_smul_measure,
                smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc.le 3),
                mul_inv_cancel₀ (pow_pos hc 3).ne', ENNReal.ofReal_one, one_mul]
          have heq : hfun = fun w : Fin 3 → ℝ =>
              ENNReal.ofReal (((2 : ℝ) ^ j) ^ 3) *
                ENNReal.ofReal ‖invFourier3 σ (WithLp.toLp 2 ((2 : ℝ) ^ j • w))‖ := by
            funext w; dsimp only [hfun]
            rw [ENNReal.ofReal_mul (by positivity)]
            congr 2; rw [← pow_mul, mul_comm]
          rw [heq]
          exact hsc ((2 : ℝ) ^ j) (by positivity)
            (fun z => ENNReal.ofReal ‖invFourier3 σ (WithLp.toLp 2 z)‖)
      _ ≤ ∫⁻ z : Fin 3 → ℝ, ENNReal.ofReal (Cσ * ((1 + ‖WithLp.toLp 2 z‖ ^ 2) ^ 2)⁻¹) :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by
            simpa only [div_eq_mul_inv] using hCσ (WithLp.toLp 2 z))
      _ = ENNReal.ofReal Cσ *
            ∫⁻ z : Fin 3 → ℝ, ENNReal.ofReal (((1 + ‖WithLp.toLp 2 z‖ ^ 2) ^ 2)⁻¹) := by
          simp_rw [ENNReal.ofReal_mul hCσ_nn]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Cσ * 512 :=
          mul_le_mul_of_nonneg_left lintegral_inv_one_add_norm_sq_sq_le bot_le
      _ = ENNReal.ofReal (Cσ * 512) := by
          rw [ENNReal.ofReal_mul hCσ_nn]; norm_num
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ Cσ * 512),
      ofReal_integral_eq_lintegral_ofReal hker_int (ae_of_all _ fun _ => norm_nonneg _)]
  exact hlen

/-! ## Beale–Kato–Majda Logarithmic Sobolev Inequality -/

/-- Explicit high-frequency Fourier tail bound for `∇ u` in `ℓ¹(ℤ³)` for `5 < 2 * s`. -/
theorem tsum_high_freq_grad_le {s : ℝ} (hs : 5 < 2 * s) (u : PeriodicSobolevVec 3 s)
    (ℓ : Fin 3) (J : ℕ) :
    let ε : ℝ := (s - 5 / 2) / 2
    let Ctail : ℝ :=
      Real.sqrt (∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ (-(3 / 2 + ε)))
    ∑' k : Fin 3 → ℤ,
        (if (2 : ℝ) ^ J < ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖
         then ‖torusFreq k‖ * ‖(u ℓ).coeff k‖ else 0) ≤
      Ctail * (2 : ℝ) ^ (-ε * J) * ‖u‖ := by
  intro ε Ctail
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hsum_tail : Summable fun k : Fin 3 → ℤ =>
      (1 + ‖torusFreq k‖ ^ 2) ^ (-(3 / 2 + ε)) :=
    summable_one_add_norm_torusFreq_sq_rpow_neg (by norm_num; linarith)
  have hcs := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (f := fun k : Fin 3 → ℤ =>
      if (2 : ℝ) ^ J < ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖
      then sobolevWeight (-(s - 1)) k else 0)
    (g := fun k : Fin 3 → ℤ => sobolevWeight s k * ‖(u ℓ).coeff k‖)
    (fun k => by split_ifs; exact sobolevWeight_nonneg _ _; exact le_rfl)
    (fun k => mul_nonneg (sobolevWeight_nonneg s k) (norm_nonneg _))
    (Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (by split_ifs; exact sobolevWeight_nonneg _ _; exact le_rfl) _) (fun k => by
      split_ifs
      · rw [Real.rpow_two, sobolevWeight_sq]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_torusFreq_sq k)
          (by dsimp only [ε]; linarith)
      · rw [Real.rpow_two]; norm_num; exact Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le _) hsum_tail)
    ((PeriodicSobolev.summable_norm_sq (u ℓ)).congr fun k => by
      rw [Real.rpow_two, mul_pow, sobolevWeight_sq])
  have hle_prod : ∀ k : Fin 3 → ℤ,
      (if (2 : ℝ) ^ J < ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖
       then ‖torusFreq k‖ * ‖(u ℓ).coeff k‖ else 0) ≤
      (if (2 : ℝ) ^ J < ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖
       then sobolevWeight (-(s - 1)) k else 0) * (sobolevWeight s k * ‖(u ℓ).coeff k‖) := by
    intro k
    split_ifs
    · have hw : sobolevWeight (-(s - 1)) k * sobolevWeight s k = sobolevWeight 1 k := by
        rw [← sobolevWeight_add]; congr 1; ring
      calc ‖torusFreq k‖ * ‖(u ℓ).coeff k‖
          ≤ sobolevWeight 1 k * ‖(u ℓ).coeff k‖ :=
            mul_le_mul_of_nonneg_right (norm_torusFreq_le_sobolevWeight_one k) (norm_nonneg _)
        _ = sobolevWeight (-(s - 1)) k * (sobolevWeight s k * ‖(u ℓ).coeff k‖) := by
            rw [← mul_assoc, hw]
    · simp
  have hleft_sum : Summable fun k : Fin 3 → ℤ =>
      if (2 : ℝ) ^ J < ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖
      then ‖torusFreq k‖ * ‖(u ℓ).coeff k‖ else 0 :=
    Summable.of_nonneg_of_le
      (fun k => by split_ifs; exact mul_nonneg (norm_nonneg _) (norm_nonneg _); exact le_rfl)
      hle_prod hcs.1
  have hA : ∑' k : Fin 3 → ℤ,
      (if (2 : ℝ) ^ J < ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖
       then sobolevWeight (-(s - 1)) k else 0) ^ (2 : ℝ) ≤
      (2 : ℝ) ^ (-2 * ε * J) * ∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ (-(3 / 2 + ε)) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ (hsum_tail.mul_left _)
    · split_ifs with hk
      · rw [Real.rpow_two, sobolevWeight_sq]
        have hpos : 0 < 1 + ‖torusFreq k‖ ^ 2 := one_add_norm_torusFreq_sq_pos k
        have hexp : -(s - 1) = -ε + -(3 / 2 + ε) := by dsimp only [ε]; ring
        rw [hexp, Real.rpow_add hpos]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hpos.le _)
        have hlow : (2 : ℝ) ^ (2 * J) ≤ 1 + ‖torusFreq k‖ ^ 2 := by
          have hnorm : ‖torusFreq k‖ = 2 * Real.pi * ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖ := by
            have hsq : ‖torusFreq k‖ ^ 2 = (2 * Real.pi * ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖) ^ 2 := by
              rw [norm_torusFreq_sq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [Real.norm_eq_abs, sq_abs, mul_pow]
            exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
          have h1 : (2 : ℝ) ^ J ≤ ‖torusFreq k‖ := by
            rw [hnorm]
            have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
            calc (2 : ℝ) ^ J ≤ ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖ := hk.le
              _ ≤ 2 * Real.pi * ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖ :=
                  le_mul_of_one_le_left (norm_nonneg _) h2pi
          have h2 : (2 : ℝ) ^ (2 * J) ≤ ‖torusFreq k‖ ^ 2 := by
            rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 2
          linarith
        calc (1 + ‖torusFreq k‖ ^ 2) ^ (-ε)
            ≤ ((2 : ℝ) ^ (2 * J)) ^ (-ε) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
          _ = (2 : ℝ) ^ (-2 * ε * J) := by
              rw [← Real.rpow_natCast (2 : ℝ) (2 * J), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; push_cast; ring
      · rw [Real.rpow_two]; norm_num; exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le _)
    · exact Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (by split_ifs; exact sobolevWeight_nonneg _ _; exact le_rfl) _) (fun k => by
        split_ifs
        · rw [Real.rpow_two, sobolevWeight_sq]
          exact Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_torusFreq_sq k)
            (by dsimp only [ε]; linarith)
        · rw [Real.rpow_two]; norm_num; exact Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le _) hsum_tail
  have hB : ∑' k : Fin 3 → ℤ, (sobolevWeight s k * ‖(u ℓ).coeff k‖) ^ (2 : ℝ) = ‖u ℓ‖ ^ 2 := by
    rw [PeriodicSobolev.norm_sq_eq_tsum]
    refine tsum_congr fun k => by rw [Real.rpow_two, mul_pow, sobolevWeight_sq]
  calc ∑' k : Fin 3 → ℤ,
          (if (2 : ℝ) ^ J < ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖
           then ‖torusFreq k‖ * ‖(u ℓ).coeff k‖ else 0)
      ≤ ∑' k : Fin 3 → ℤ,
          (if (2 : ℝ) ^ J < ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖
           then sobolevWeight (-(s - 1)) k else 0) * (sobolevWeight s k * ‖(u ℓ).coeff k‖) :=
        hleft_sum.tsum_le_tsum hle_prod hcs.1
    _ ≤ (∑' k : Fin 3 → ℤ,
            (if (2 : ℝ) ^ J < ‖WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖
             then sobolevWeight (-(s - 1)) k else 0) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∑' k : Fin 3 → ℤ, (sobolevWeight s k * ‖(u ℓ).coeff k‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        hcs.2
    _ ≤ ((2 : ℝ) ^ (-2 * ε * J) *
            ∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ (-(3 / 2 + ε))) ^ (1 / (2 : ℝ)) *
          (‖u ℓ‖ ^ 2) ^ (1 / (2 : ℝ)) := by
        rw [hB]
        refine mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (tsum_nonneg fun k => Real.rpow_nonneg (by split_ifs; exact sobolevWeight_nonneg _ _; exact le_rfl) _) hA (by norm_num))
          (Real.rpow_nonneg (sq_nonneg _) _)
    _ = Ctail * (2 : ℝ) ^ (-ε * J) * ‖u ℓ‖ := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg (u ℓ)),
            Real.sqrt_mul (Real.rpow_nonneg (by norm_num) _)]
        have h2pow : Real.sqrt ((2 : ℝ) ^ (-2 * ε * J)) = (2 : ℝ) ^ (-ε * J) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [h2pow]; dsimp only [Ctail]; ring
    _ ≤ Ctail * (2 : ℝ) ^ (-ε * J) * ‖u‖ := by
        gcongr; exact PiLp.norm_apply_le u ℓ

/-- Constant in the Beale–Kato–Majda logarithmic Sobolev inequality on `𝕋³`. -/
def bkmLogSobolevConst (s : ℝ) : ℝ :=
  if _hs : 5 < 2 * s then
    let Ck : Fin 3 → Fin 3 → Fin 3 → ℝ := fun m ℓ p =>
      (exists_dyadicKernel_L1_bound (contDiff_biotSavartShell m ℓ p)
        (fun _ h => biotSavartShell_eq_zero_of_norm_ge m ℓ p h)).choose
    let Clow : ℝ := ∑ m : Fin 3, ∑ ℓ : Fin 3, ∑ p : Fin 3, Ck m ℓ p
    let ε : ℝ := (s - 5 / 2) / 2
    let Ctail : ℝ := 9 * Real.sqrt (∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ (-(3 / 2 + ε)))
    max (Clow * max 2 (1 / (ε * Real.log 2))) Ctail + 1
  else 1

theorem bkmLogSobolevConst_pos (s : ℝ) : 0 < bkmLogSobolevConst s := by
  unfold bkmLogSobolevConst
  split_ifs with _hs
  · positivity
  · norm_num

/-- **Beale–Kato–Majda Logarithmic Sobolev Inequality on `𝕋³`** (Beale–Kato–Majda 1984):
for every `s > 5/2` and every divergence-free `u ∈ H^s(𝕋³)³`,
`‖∇ u‖_{L^∞} ≤ C_BKM(s) * (1 + ‖curl u‖_{L^∞} * (1 + log (1 + ‖u‖_{H^s})))`. -/
theorem bkm_log_sobolev {s : ℝ} (hs : 5 < 2 * s)
    {u : PeriodicSobolevVec 3 s} (hdiv : IsDivFree u) :
    gradInfNorm hs u ≤
      bkmLogSobolevConst s * (1 + curlInfNorm hs u * (1 + Real.log (1 + ‖u‖))) := by
  let Ck : Fin 3 → Fin 3 → Fin 3 → ℝ := fun m ℓ p =>
    (exists_dyadicKernel_L1_bound (contDiff_biotSavartShell m ℓ p)
      (fun _ h => biotSavartShell_eq_zero_of_norm_ge m ℓ p h)).choose
  have hCk_nn : ∀ m ℓ p, 0 ≤ Ck m ℓ p := fun m ℓ p =>
    (exists_dyadicKernel_L1_bound (contDiff_biotSavartShell m ℓ p)
      (fun _ h => biotSavartShell_eq_zero_of_norm_ge m ℓ p h)).choose_spec.1
  have hCk : ∀ m ℓ p j, ∫ y : UnitAddTorus (Fin 3), ‖dyadicKernel (biotSavartShell m ℓ p) j y‖ ≤ Ck m ℓ p :=
    fun m ℓ p j => (exists_dyadicKernel_L1_bound (contDiff_biotSavartShell m ℓ p)
      (fun _ h => biotSavartShell_eq_zero_of_norm_ge m ℓ p h)).choose_spec.2 j
  let ε : ℝ := (s - 5 / 2) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Ctail : ℝ := Real.sqrt (∑' k : Fin 3 → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ (-(3 / 2 + ε)))
  let J : ℕ := Nat.ceil (Real.log (1 + ‖u‖) / (ε * Real.log 2))
  let hs1 : 3 < 2 * (s - 1) := by linarith
  let u1 : PeriodicSobolevVec 3 (s - 1 + 1) := inclusionVec (by linarith : s - 1 + 1 ≤ s) u
  have hdiv1 : IsDivFree u1 := isDivFree_inclusionVec _ hdiv
  let ω : PeriodicSobolevVec 3 (s - 1) := curlCLM (s - 1) u1
  have hnorm_mf : ∀ (k : Fin 3 → ℤ) (x : UnitAddTorus (Fin 3)),
      ‖UnitAddTorus.mFourier k x‖ = 1 := fun k x => by
    simp [UnitAddTorus.mFourier, fourier_apply, norm_prod]
  have hterm : ∀ m ℓ : Fin 3,
      ‖toContinuousMapCLM hs1 (partialDerivCLM m (s - 1) (u1 ℓ))‖ ≤
        (J + 1 : ℝ) * (∑ p : Fin 3, Ck m ℓ p) * curlInfNorm hs u + Ctail := by
    intro m ℓ
    have hCk_sum_nn : 0 ≤ ∑ p : Fin 3, Ck m ℓ p := Finset.sum_nonneg fun p _ => hCk_nn m ℓ p
    rw [ContinuousMap.norm_le _ (add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) hCk_sum_nn) (curlInfNorm_nonneg hs u))
      (Real.sqrt_nonneg _))]
    intro x
    let g : PeriodicSobolev 3 (s - 1) := partialDerivCLM m (s - 1) (u1 ℓ)
    have hsum_g := hasSum_toContinuousMapCLM_apply hs1 g x
    let low : ℂ := ∑ k ∈ freqCube 3 (2 ^ (J + 1)),
      ((dyadicCutoff ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) : ℝ) : ℂ) *
        (g.coeff k * UnitAddTorus.mFourier k x)
    let high : ℂ := ∑' k : Fin 3 → ℤ,
      ((1 - dyadicCutoff ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) : ℝ) : ℂ) *
        (g.coeff k * UnitAddTorus.mFourier k x)
    have hsg : Summable fun k : Fin 3 → ℤ => ‖g.coeff k * UnitAddTorus.mFourier k x‖ :=
      (summable_norm_coeff hs1 g).congr fun k => by rw [norm_mul, hnorm_mf, mul_one]
    have hsplit : toContinuousMapCLM hs1 g x = low + high := by
      rw [← hsum_g.tsum_eq]
      have hlow_tsum : low = ∑' k : Fin 3 → ℤ,
          ((dyadicCutoff ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) : ℝ) : ℂ) *
            (g.coeff k * UnitAddTorus.mFourier k x) := by
        refine (tsum_eq_sum fun k hk => ?_).symm
        have hgt : 2 ≤ ‖(2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)‖ := by
          simp only [mem_freqCube_iff, not_forall, not_le] at hk
          obtain ⟨i, hi⟩ := hk
          have h1 : (2 : ℝ) ^ (J + 1) ≤ |(k i : ℝ)| := by exact_mod_cast hi.le
          have h2 : 2 ≤ |((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) i| := by
            simp only [PiLp.smul_apply, smul_eq_mul, abs_mul,
              abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
            have hmul : (2 : ℝ) ^ (-(J : ℤ)) * (2 : ℝ) ^ (J + 1) = 2 := by
              rw [pow_succ, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
            calc (2 : ℝ) = (2 : ℝ) ^ (-(J : ℤ)) * (2 : ℝ) ^ (J + 1) := hmul.symm
              _ ≤ (2 : ℝ) ^ (-(J : ℤ)) * |(k i : ℝ)| :=
                  mul_le_mul_of_nonneg_left h1 (zpow_nonneg (by norm_num) _)
          exact h2.trans (by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) i)
        rw [dyadicCutoff_eq_zero_of_norm_ge hgt]; simp
      have hsl : Summable fun k : Fin 3 → ℤ =>
          ((dyadicCutoff ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) : ℝ) : ℂ) *
            (g.coeff k * UnitAddTorus.mFourier k x) :=
        Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [norm_mul, Complex.norm_of_nonneg (dyadicCutoff_nonneg _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (dyadicCutoff_le_one _)) hsg
      have hsh : Summable fun k : Fin 3 → ℤ =>
          ((1 - dyadicCutoff ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) : ℝ) : ℂ) *
            (g.coeff k * UnitAddTorus.mFourier k x) :=
        Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [norm_mul, Complex.norm_of_nonneg (by linarith [dyadicCutoff_le_one ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ))])]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [dyadicCutoff_nonneg ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ))])) hsg
      rw [hlow_tsum, ← hsl.tsum_add hsh]
      refine tsum_congr fun k => by push_cast; ring
    have hlow_eq : low = ∑ j ∈ Finset.range (J + 1), ∑ p : Fin 3,
        ∫ y : UnitAddTorus (Fin 3),
          dyadicKernel (biotSavartShell m ℓ p) j y * toContinuousMapCLM hs1 (ω p) (x - y) := by
      have hconv : ∀ j ∈ Finset.range (J + 1), ∀ p : Fin 3,
          ∫ y : UnitAddTorus (Fin 3),
              dyadicKernel (biotSavartShell m ℓ p) j y * toContinuousMapCLM hs1 (ω p) (x - y) =
            ∑ k ∈ freqCube 3 (2 ^ (J + 1)),
              biotSavartShell m ℓ p ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) *
                ((ω p).coeff k * UnitAddTorus.mFourier k x) := by
        intro j hj p
        have hj_le : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : freqCube 3 (2 ^ (j + 1)) ⊆ freqCube 3 (2 ^ (J + 1)) := fun k hk => by
          rw [mem_freqCube_iff] at hk ⊢; intro i
          exact (hk i).trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hj_le))
        unfold dyadicKernel
        have hrew_sum : (fun y : UnitAddTorus (Fin 3) =>
            (∑ k ∈ freqCube 3 (2 ^ (j + 1)),
              biotSavartShell m ℓ p ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) *
                UnitAddTorus.mFourier k y) * toContinuousMapCLM hs1 (ω p) (x - y)) =
            fun y : UnitAddTorus (Fin 3) => ∑ k ∈ freqCube 3 (2 ^ (j + 1)),
              biotSavartShell m ℓ p ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) *
                (UnitAddTorus.mFourier k y * toContinuousMapCLM hs1 (ω p) (x - y)) := by
          funext y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hrew_sum]
        have hint_term : ∀ k ∈ freqCube 3 (2 ^ (j + 1)),
            Integrable (fun y : UnitAddTorus (Fin 3) =>
              biotSavartShell m ℓ p ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) *
                (UnitAddTorus.mFourier k y * toContinuousMapCLM hs1 (ω p) (x - y))) volume := fun k _ =>
          integrableOn_univ.mp (((UnitAddTorus.mFourier k).continuous.mul
            ((toContinuousMapCLM hs1 (ω p)).continuous.comp (continuous_const.sub continuous_id))).const_mul _
            |>.continuousOn.integrableOn_compact isCompact_univ)
        rw [integral_finsetSum (freqCube 3 (2 ^ (j + 1))) hint_term]
        have hfc : ∀ k : Fin 3 → ℤ,
            ∫ y : UnitAddTorus (Fin 3),
                UnitAddTorus.mFourier k y * toContinuousMapCLM hs1 (ω p) (x - y) =
              (ω p).coeff k * UnitAddTorus.mFourier k x := fun k => by
          have hsub_int : ∫ y : UnitAddTorus (Fin 3),
                UnitAddTorus.mFourier k y * toContinuousMapCLM hs1 (ω p) (x - y) =
              ∫ z : UnitAddTorus (Fin 3),
                UnitAddTorus.mFourier k (x - z) * toContinuousMapCLM hs1 (ω p) z := by
            have hmp := (Measure.measurePreserving_sub_left (volume : Measure (UnitAddTorus (Fin 3))) x)
            simpa only [sub_sub_cancel] using
              (hmp.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding
                (fun z => UnitAddTorus.mFourier k (x - z) * toContinuousMapCLM hs1 (ω p) z))
          rw [hsub_int]
          have heq : (fun z => UnitAddTorus.mFourier k (x - z) * toContinuousMapCLM hs1 (ω p) z) =
              fun z => UnitAddTorus.mFourier k x *
                (UnitAddTorus.mFourier (-k) z * toContinuousMapCLM hs1 (ω p) z) := by
            funext z
            have hmf_sub : UnitAddTorus.mFourier k (x - z) =
                UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) z := by
              simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply, sub_eq_add_neg]
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [Pi.add_apply, Pi.neg_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
                  zsmul_neg, ← neg_zsmul, ← Pi.neg_apply]
            rw [hmf_sub, mul_assoc]
          rw [heq, integral_const_mul]
          have hcf := mFourierCoeff_toContinuousMapCLM hs1 (ω p) k
          unfold UnitAddTorus.mFourierCoeff at hcf
          simp only [smul_eq_mul] at hcf
          rw [hcf, mul_comm]
        have h1 : ∑ k ∈ freqCube 3 (2 ^ (j + 1)),
              ∫ y : UnitAddTorus (Fin 3),
                biotSavartShell m ℓ p ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) *
                  (UnitAddTorus.mFourier k y * toContinuousMapCLM hs1 (ω p) (x - y)) =
            ∑ k ∈ freqCube 3 (2 ^ (j + 1)),
              biotSavartShell m ℓ p ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) *
                ((ω p).coeff k * UnitAddTorus.mFourier k x) :=
          Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, hfc k]
        rw [h1]
        refine Finset.sum_subset hsub fun k _ hk => ?_
        have hge : 2 ≤ ‖(2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)‖ := by
          simp only [mem_freqCube_iff, not_forall, not_le] at hk
          obtain ⟨i, hi⟩ := hk
          have h1 : (2 : ℝ) ^ (j + 1) ≤ |(k i : ℝ)| := by exact_mod_cast hi.le
          have h2 : 2 ≤ |((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) i| := by
            simp only [PiLp.smul_apply, smul_eq_mul, abs_mul,
              abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
            have hmul : (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ (j + 1) = 2 := by
              rw [pow_succ, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
            calc (2 : ℝ) = (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ (j + 1) := hmul.symm
              _ ≤ (2 : ℝ) ^ (-(j : ℤ)) * |(k i : ℝ)| :=
                  mul_le_mul_of_nonneg_left h1 (zpow_nonneg (by norm_num) _)
          exact h2.trans (by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) i)
        rw [biotSavartShell_eq_zero_of_norm_ge m ℓ p hge, zero_mul]
      rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun p _ => hconv j hj p]
      calc ∑ k ∈ freqCube 3 (2 ^ (J + 1)),
              ((dyadicCutoff ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) : ℝ) : ℂ) *
                (g.coeff k * UnitAddTorus.mFourier k x)
          = ∑ k ∈ freqCube 3 (2 ^ (J + 1)), ∑ j ∈ Finset.range (J + 1), ∑ p : Fin 3,
              biotSavartShell m ℓ p ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) *
                ((ω p).coeff k * UnitAddTorus.mFourier k x) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k = 0
            · subst hk
              have hg0 : g.coeff 0 = 0 := by simp [g]
              rw [hg0, zero_mul, mul_zero]
              refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ => ?_).symm
              have hz : ‖(2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 (fun i : Fin 3 => ((0 : Fin 3 → ℤ) i : ℝ))‖ = 0 := by
                simp; rfl
              simp only [biotSavartShell, biotSavartSymbol, ite_eq_left hz, Complex.ofReal_zero, zero_mul]
            · have hbs : g.coeff k = ∑ p : Fin 3,
                  ((biotSavartSymbol m ℓ p (WithLp.toLp 2 fun i => (k i : ℝ)) : ℝ) : ℂ) * (ω p).coeff k := by
                simpa [g, ω] using grad_coeff_eq_biot_savart hdiv1 m ℓ hk
              rw [← sum_dyadicShell_eq J hk, Complex.ofReal_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hbs, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              unfold biotSavartShell
              rw [biotSavartSymbol_scale m ℓ p (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
              push_cast; ring
        _ = ∑ j ∈ Finset.range (J + 1), ∑ k ∈ freqCube 3 (2 ^ (J + 1)), ∑ p : Fin 3,
              biotSavartShell m ℓ p ((2 : ℝ) ^ (-(j : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) *
                ((ω p).coeff k * UnitAddTorus.mFourier k x) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hlow_bound : ‖low‖ ≤ (J + 1 : ℝ) * (∑ p : Fin 3, Ck m ℓ p) * curlInfNorm hs u := by
      rw [hlow_eq]
      calc ‖∑ j ∈ Finset.range (J + 1), ∑ p : Fin 3,
              ∫ y : UnitAddTorus (Fin 3),
                dyadicKernel (biotSavartShell m ℓ p) j y * toContinuousMapCLM hs1 (ω p) (x - y)‖
          ≤ ∑ j ∈ Finset.range (J + 1), ∑ p : Fin 3,
              ‖∫ y : UnitAddTorus (Fin 3),
                dyadicKernel (biotSavartShell m ℓ p) j y * toContinuousMapCLM hs1 (ω p) (x - y)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ j ∈ Finset.range (J + 1), ∑ p : Fin 3, Ck m ℓ p * curlInfNorm hs u := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => ?_
            calc ‖∫ y : UnitAddTorus (Fin 3),
                    dyadicKernel (biotSavartShell m ℓ p) j y * toContinuousMapCLM hs1 (ω p) (x - y)‖
                ≤ ∫ y : UnitAddTorus (Fin 3),
                    ‖dyadicKernel (biotSavartShell m ℓ p) j y‖ * curlInfNorm hs u := by
                  refine (norm_integral_le_integral_norm _).trans ?_
                  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                    ((integrableOn_univ.mp ((continuous_dyadicKernel _ j).norm.continuousOn.integrableOn_compact isCompact_univ)).mul_const _)
                    (ae_of_all _ fun y => ?_)
                  dsimp only
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_left (norm_apply_le_linfNormVec hs1 ω (x - y) p) (norm_nonneg _)
              _ = (∫ y : UnitAddTorus (Fin 3), ‖dyadicKernel (biotSavartShell m ℓ p) j y‖) * curlInfNorm hs u :=
                  integral_mul_const _ _
              _ ≤ Ck m ℓ p * curlInfNorm hs u :=
                  mul_le_mul_of_nonneg_right (hCk m ℓ p j) (curlInfNorm_nonneg hs u)
        _ = (J + 1 : ℝ) * (∑ p : Fin 3, Ck m ℓ p) * curlInfNorm hs u := by
            rw [← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hhigh_bound : ‖high‖ ≤ Ctail := by
      have hsh : Summable fun k : Fin 3 → ℤ =>
          ‖((1 - dyadicCutoff ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ)) : ℝ) : ℂ) *
            (g.coeff k * UnitAddTorus.mFourier k x)‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [norm_mul, Complex.norm_of_nonneg (by linarith [dyadicCutoff_le_one ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ))])]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [dyadicCutoff_nonneg ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ))])) hsg
      have htail_le : ‖high‖ ≤ ∑' k : Fin 3 → ℤ,
          (if (2 : ℝ) ^ J < ‖WithLp.toLp 2 fun i : Fin 3 => (k i : ℝ)‖
           then ‖torusFreq k‖ * ‖(u ℓ).coeff k‖ else 0) := by
        refine (norm_tsum_le_tsum_norm hsh).trans ?_
        refine hsh.tsum_le_tsum (fun k => ?_) ?_
        · by_cases hk : (2 : ℝ) ^ J < ‖WithLp.toLp 2 fun i : Fin 3 => (k i : ℝ)‖
          · rw [ite_eq_left hk, norm_mul, norm_mul, hnorm_mf, mul_one,
                Complex.norm_of_nonneg (by linarith [dyadicCutoff_le_one ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ))])]
            refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [dyadicCutoff_nonneg ((2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i => (k i : ℝ))])).trans ?_
            simp only [g, u1, coeff_partialDerivCLM, coeff_inclusionVec, norm_mul,
              Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (torusFreq k) m) (norm_nonneg _)
          · rw [ite_eq_right hk]
            have hle1 : ‖(2 : ℝ) ^ (-(J : ℤ)) • WithLp.toLp 2 fun i : Fin 3 => (k i : ℝ)‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)]
              have : (2 : ℝ) ^ (-(J : ℤ)) * (2 : ℝ) ^ J = 1 := by
                rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
              calc (2 : ℝ) ^ (-(J : ℤ)) * ‖WithLp.toLp 2 fun i : Fin 3 => (k i : ℝ)‖
                  ≤ (2 : ℝ) ^ (-(J : ℤ)) * (2 : ℝ) ^ J :=
                    mul_le_mul_of_nonneg_left (not_lt.mp hk) (zpow_nonneg (by norm_num) _)
                _ = 1 := this
            rw [dyadicCutoff_eq_one_of_norm_le hle1]; simp
        · refine Summable.of_nonneg_of_le
            (fun k => by split_ifs; exact mul_nonneg (norm_nonneg _) (norm_nonneg _); exact le_rfl)
            (fun k => by split_ifs; exact le_rfl; exact mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (fun k => mul_le_mul_of_nonneg_right (norm_torusFreq_le_sobolevWeight_one k) (norm_nonneg _))
              (by
                have h := summable_norm_coeff hs1 (PeriodicSobolev.ofCoeff (s - 1)
                  (fun k => ((sobolevWeight 1 k : ℝ) : ℂ) * (u ℓ).coeff k)
                  ((PeriodicSobolev.memℓp_weighted_iff (s - 1) _).mpr <|
                    (u ℓ).summable_norm_sq.congr fun k => by
                      rw [norm_mul, Complex.norm_real,
                          Real.norm_of_nonneg (sobolevWeight_nonneg 1 k),
                          mul_pow, ← mul_assoc, sobolevWeight_sq,
                          mul_comm ((1 + ‖torusFreq k‖ ^ 2) ^ (s - 1)),
                          ← Real.rpow_add (one_add_norm_torusFreq_sq_pos k)]
                      congr 2; ring))
                exact h.congr fun k => by
                  rw [PeriodicSobolev.coeff_ofCoeff, norm_mul,
                      Complex.norm_of_nonneg (sobolevWeight_nonneg 1 k)]))
      have ht := tsum_high_freq_grad_le hs u ℓ J
      have hJ_exp : (2 : ℝ) ^ (-ε * J) * ‖u‖ ≤ 1 := by
        have hJ_ge : Real.log (1 + ‖u‖) / (ε * Real.log 2) ≤ (J : ℝ) := Nat.le_ceil _
        have hlog_le : Real.log (1 + ‖u‖) ≤ ε * (J : ℝ) * Real.log 2 := by
          have := (div_le_iff₀ (mul_pos hε hlog2)).mp hJ_ge; linarith
        have hpow_ge : 1 + ‖u‖ ≤ (2 : ℝ) ^ (ε * J) := by
          rw [← Real.exp_log (by linarith [norm_nonneg u] : 0 < 1 + ‖u‖),
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact Real.exp_le_exp.mpr (by linarith)
        have hneg : (2 : ℝ) ^ (-ε * J) = ((2 : ℝ) ^ (ε * J))⁻¹ := by
          rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        rw [hneg, inv_mul_le_iff₀ (by positivity), mul_one]
        linarith
      calc ‖high‖ ≤ Ctail * (2 : ℝ) ^ (-ε * J) * ‖u‖ := htail_le.trans ht
        _ = Ctail * ((2 : ℝ) ^ (-ε * J) * ‖u‖) := by ring
        _ ≤ Ctail * 1 := mul_le_mul_of_nonneg_left hJ_exp (Real.sqrt_nonneg _)
        _ = Ctail := mul_one _
    rw [hsplit]
    exact (norm_add_le low high).trans (add_le_add hlow_bound hhigh_bound)
  have hJ_bound : (J + 1 : ℝ) ≤ max 2 (1 / (ε * Real.log 2)) * (1 + Real.log (1 + ‖u‖)) := by
    have hlog_nn : 0 ≤ Real.log (1 + ‖u‖) := Real.log_nonneg (by linarith [norm_nonneg u])
    have hceil : (J : ℝ) ≤ Real.log (1 + ‖u‖) / (ε * Real.log 2) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hlog_nn (mul_pos hε hlog2).le)).le
    have h1 : (2 : ℝ) ≤ max 2 (1 / (ε * Real.log 2)) := le_max_left _ _
    have h2 : 1 / (ε * Real.log 2) ≤ max 2 (1 / (ε * Real.log 2)) := le_max_right _ _
    have hdiv : Real.log (1 + ‖u‖) / (ε * Real.log 2) = (1 / (ε * Real.log 2)) * Real.log (1 + ‖u‖) := by
      ring
    rw [hdiv] at hceil
    have hmul : (1 / (ε * Real.log 2)) * Real.log (1 + ‖u‖) ≤
        max 2 (1 / (ε * Real.log 2)) * Real.log (1 + ‖u‖) :=
      mul_le_mul_of_nonneg_right h2 hlog_nn
    linarith
  have hClow_nn : 0 ≤ ∑ m : Fin 3, ∑ ℓ : Fin 3, ∑ p : Fin 3, Ck m ℓ p :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun p _ => hCk_nn m ℓ p
  unfold gradInfNorm bkmLogSobolevConst
  rw [dite_eq_left hs]
  have hsum : ∑ m : Fin 3, ∑ ℓ : Fin 3, ‖toContinuousMapCLM hs1 (partialDerivCLM m (s - 1) (u1 ℓ))‖ ≤
      (J + 1 : ℝ) * (∑ m : Fin 3, ∑ ℓ : Fin 3, ∑ p : Fin 3, Ck m ℓ p) * curlInfNorm hs u + 9 * Ctail := by
    calc _ ≤ ∑ m : Fin 3, ∑ ℓ : Fin 3,
            ((J + 1 : ℝ) * (∑ p : Fin 3, Ck m ℓ p) * curlInfNorm hs u + Ctail) :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun ℓ _ => hterm m ℓ
      _ = (J + 1 : ℝ) * (∑ m : Fin 3, ∑ ℓ : Fin 3, ∑ p : Fin 3, Ck m ℓ p) * curlInfNorm hs u + 9 * Ctail := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; simp; ring
  have hC1 : (∑ m : Fin 3, ∑ ℓ : Fin 3, ∑ p : Fin 3, Ck m ℓ p) * max 2 (1 / (ε * Real.log 2)) ≤
      max ((∑ m : Fin 3, ∑ ℓ : Fin 3, ∑ p : Fin 3, Ck m ℓ p) * max 2 (1 / (ε * Real.log 2))) (9 * Ctail) + 1 := by
    linarith [le_max_left ((∑ m : Fin 3, ∑ ℓ : Fin 3, ∑ p : Fin 3, Ck m ℓ p) * max 2 (1 / (ε * Real.log 2))) (9 * Ctail)]
  have hC2 : 9 * Ctail ≤
      max ((∑ m : Fin 3, ∑ ℓ : Fin 3, ∑ p : Fin 3, Ck m ℓ p) * max 2 (1 / (ε * Real.log 2))) (9 * Ctail) + 1 := by
    linarith [le_max_right ((∑ m : Fin 3, ∑ ℓ : Fin 3, ∑ p : Fin 3, Ck m ℓ p) * max 2 (1 / (ε * Real.log 2))) (9 * Ctail)]
  have hterm1 : (J + 1 : ℝ) * (∑ m : Fin 3, ∑ ℓ : Fin 3, ∑ p : Fin 3, Ck m ℓ p) * curlInfNorm hs u ≤
      ((∑ m : Fin 3, ∑ ℓ : Fin 3, ∑ p : Fin 3, Ck m ℓ p) * max 2 (1 / (ε * Real.log 2))) *
        (curlInfNorm hs u * (1 + Real.log (1 + ‖u‖))) := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJ_bound hClow_nn) (curlInfNorm_nonneg hs u)
    linarith
  refine hsum.trans ?_
  have hlog_nn : 0 ≤ Real.log (1 + ‖u‖) := Real.log_nonneg (by linarith [norm_nonneg u])
  have hc_nn : 0 ≤ curlInfNorm hs u * (1 + Real.log (1 + ‖u‖)) :=
    mul_nonneg (curlInfNorm_nonneg hs u) (by linarith)
  nlinarith

/-- Corollary including the `L²` vorticity term (matching the classical statement
`‖∇ u‖_{L^∞} ≤ C (1 + ‖ω‖_{L^∞} (1 + log⁺(1 + ‖u‖_{H^s})) + ‖ω‖_{L²})`). -/
theorem bkm_log_sobolev_with_L2 {s : ℝ} (hs : 5 < 2 * s)
    {u : PeriodicSobolevVec 3 s} (hdiv : IsDivFree u) :
    gradInfNorm hs u ≤
      bkmLogSobolevConst s *
        (1 + curlInfNorm hs u * (1 + max 0 (Real.log (1 + ‖u‖))) +
          ‖inclusionVec (by linarith : (0 : ℝ) ≤ s - 1) (curlVec u)‖) := by
  have hlog : max 0 (Real.log (1 + ‖u‖)) = Real.log (1 + ‖u‖) :=
    max_eq_right (Real.log_nonneg (by linarith [norm_nonneg u]))
  rw [hlog]
  refine (bkm_log_sobolev hs hdiv).trans
    (mul_le_mul_of_nonneg_left
      (by linarith [norm_nonneg (inclusionVec (by linarith : (0 : ℝ) ≤ s - 1) (curlVec u))])
      (bkmLogSobolevConst_pos s).le)

end

end TruthMines.Core.Analysis.FluidKinetic.NavierStokes
