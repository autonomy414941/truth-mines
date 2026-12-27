module

public import TruthMines.Results.HeckePhaseLaw.Statement
public import Mathlib.Analysis.Fourier.AddCircle

/-! # Fourier estimates for scalar measurements on a circle -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.HeckePhaseLaw

open Filter Topology Set
open scoped ComplexConjugate

open Finset MeasureTheory AddCircle

abbrev Angle := AddCircle (1 : ℝ)

lemma norm_wave (n : ℤ) (x : Angle) : ‖fourier n x‖ = 1 := Circle.norm_coe _

lemma add_wave (n : ℤ) (x y : Angle) :
    fourier n (x+y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

lemma coeff_le {f : Angle → ℂ} {M : ℝ} (n : ℤ) (h : ∀ t, ‖f t‖ ≤ M) :
    ‖fourierCoeff f n‖ ≤ M := by
  unfold fourierCoeff
  have hi : ∀ᵐ t : Angle ∂haarAddCircle, ‖fourier (-n) t • f t‖ ≤ M := by
    apply ae_of_all
    intro t
    rw [norm_smul, norm_wave, one_mul]
    exact h t
  simpa using norm_integral_le_of_norm_le_const hi

lemma coeff_diff {f g : Angle → ℂ} (hf : Continuous f) (hg : Continuous g)
    {M : ℝ} (n : ℤ) (h : ∀ t, ‖f t - g t‖ ≤ M) :
    ‖fourierCoeff f n - fourierCoeff g n‖ ≤ M := by
  unfold fourierCoeff
  have i1 : Integrable (fun t => fourier (-n) t • f t) haarAddCircle :=
    ((fourier _).continuous.smul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun t => fourier (-n) t • g t) haarAddCircle :=
    ((fourier _).continuous.smul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub i1 i2]
  simp only [← smul_sub]
  exact coeff_le (f := fun t => f t - g t) n h

def poly (S : Finset ℤ) (c : ℤ → ℂ) (t : Angle) : ℂ :=
  ∑ n ∈ S, c n * fourier n t

lemma cont_poly (S : Finset ℤ) (c : ℤ → ℂ) : Continuous (poly S c) :=
  continuous_finsetSum _ (fun n _ => continuous_const.mul (fourier n).continuous)

lemma coeff_sum {ι : Type*} (S : Finset ι) (u : ι → ℂ) (e : ι → ℤ) (k : ℤ) :
    fourierCoeff (fun t : Angle => ∑ n ∈ S, u n * fourier (e n) t) k =
      ∑ n ∈ S, if k = e n then u n else 0 := by
  let f := fun n => fun t : Angle => u n * fourier (e n) t
  have hi (n) (_ : n ∈ S) : Integrable (f n) haarAddCircle :=
    (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show (fun t : Angle => ∑ n ∈ S, u n * fourier (e n) t) = ∑ n ∈ S, f n by
    ext t; simp [f], fourierCoeff.sum S f hi, Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  simp only [f, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  split <;> simp

lemma coeff_poly (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    fourierCoeff (poly S c) k = if k ∈ S then c k else 0 := by
  unfold poly
  simpa only [id_eq, sum_ite_eq] using coeff_sum S c id k

end TruthMines.Results.HeckePhaseLaw
