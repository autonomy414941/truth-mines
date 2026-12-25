/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.HarishChandraIntegral
public import TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NoncommRing

/-! # The HCIZ integral on actual unitary groups and Hermitian matrices

The scalar-times-SU(N) decomposition proves compactness and equality
of the normalized U(N) and SU(N) orbital integrals by Haar Fubini.
The usual spectral determinant formula applies to all Hermitian inputs.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open BigOperators Matrix Finset _root_.MeasureTheory Set Metric
open scoped Matrix
open CompactGraph SUNWeylIntegration
variable {N : ℕ}

/-- The actual full unitary HCIZ integral. -/
def hcizUN [NeZero N] (t : ℂ) (A B : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ g : UN N, Complex.exp (t*(A*g.val*B*g.valᴴ).trace) ∂unHaar N

private theorem phase_orbit_cancel {z : ℂ} (hz : ‖z‖=1)
    (U B : Matrix (Fin N) (Fin N) ℂ) :
    (z • U)*B*(z • U)ᴴ = U*B*Uᴴ := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : z*star z=1 := by rw [complex_mul_star_eq_norm_sq,hz]; norm_num
  rw [h,one_smul]

/-- Equality of the two actual normalized orbital integrals. No
measurable choice of the phase decomposition is needed. -/
theorem hcizUN_eq_hcizSUN [NeZero N] (t : ℂ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    hcizUN t A B = hcizSUN t A B := by
  let f (U : UN N) := Complex.exp (t*(A*U.val*B*U.valᴴ).trace)
  let F (v : SUN N) (U : UN N) := f (sunUnitaryInclusion N v * U)
  have cf : Continuous f := by
    apply Complex.continuous_exp.comp
    apply continuous_const.mul
    exact (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul
      continuous_subtype_val.star).matrix_trace
  have cF : Continuous (Function.uncurry F) := cf.comp
    (((continuous_sunUnitaryInclusion N).comp continuous_fst).mul continuous_snd)
  have hu (U : UN N) : (∫ v : SUN N, F v U ∂sunHaar N) = hcizSUN t A B := by
    obtain ⟨z,w,hz,hU⟩ := SUNSchurWeingarten.scalar_times_sun (NeZero.pos N) U.prop
    have he (v : SUN N) :
        F v U = Complex.exp (t*(A*(v*w).val*B*(v*w).valᴴ).trace) := by
      change Complex.exp (t*(A*(v.val*U.val)*B*(v.val*U.val)ᴴ).trace) = _
      rw [hU,Matrix.mul_smul]
      have h := phase_orbit_cancel hz (v.val*w.val) B
      change Complex.exp (t*(A*(z • (v.val*w.val))*B*(z • (v.val*w.val))ᴴ).trace) =
        Complex.exp (t*(A*(v.val*w.val)*B*(v.val*w.val)ᴴ).trace)
      simp only [Matrix.mul_assoc] at h ⊢
      rw [h]
    simp_rw [he]
    exact integral_mul_right_eq_self (μ:=sunHaar N)
      (fun v : SUN N => Complex.exp (t*(A*v.val*B*v.valᴴ).trace)) w
  have hv (v : SUN N) : (∫ U : UN N, F v U ∂unHaar N) = hcizUN t A B :=
    integral_mul_left_eq_self (μ:=unHaar N) f (sunUnitaryInclusion N v)
  calc hcizUN t A B = ∫ v : SUN N, ∫ U : UN N, F v U ∂unHaar N ∂sunHaar N := by simp_rw [hv]; simp
    _ = ∫ U : UN N, ∫ v : SUN N, F v U ∂sunHaar N ∂unHaar N :=
      integral_integral_swap_of_hasCompactSupport cF (HasCompactSupport.of_compactSpace _)
    _ = _ := by simp_rw [hu]; simp

/-- The full ordinary U(N) formula on arbitrary complex diagonal
spectral data, including repeated roots. -/
theorem hcizUN_diagonal [NeZero N] (t : ℂ) (x y : Fin N → ℂ) :
    t^(N*(N-1)/2) * (Matrix.vandermonde x).det * (Matrix.vandermonde y).det *
      hcizUN t (diagonal x) (diagonal y) =
        (∏ i : Fin N, (i.val.factorial:ℂ)) *
          (Matrix.of fun i j : Fin N => Complex.exp (t*x i*y j)).det := by
  rw [hcizUN_eq_hcizSUN]
  exact hcizSUN_diagonal (NeZero.pos N) t x y

private theorem hcizSUN_conj_invariance (t : ℂ) (v w : SUN N)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    hcizSUN t (v.val*A*v.valᴴ) (w.val*B*w.valᴴ) = hcizSUN t A B := by
  let f (g : SUN N) := Complex.exp (t*(A*g.val*B*g.valᴴ).trace)
  have he (g : SUN N) :
      Complex.exp (t*((v.val*A*v.valᴴ)*g.val*(w.val*B*w.valᴴ)*g.valᴴ).trace) =
        f (v⁻¹*g*w) := by
    unfold f
    have h : (v⁻¹*g*w).val = v.valᴴ*g.val*w.val := rfl
    rw [h,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    congr 1
    congr 1
    calc
      ((v.val*A*v.valᴴ)*g.val*(w.val*B*w.valᴴ)*g.valᴴ).trace =
          (v.val*(A*v.valᴴ*g.val*w.val*B*w.valᴴ*g.valᴴ)).trace := by
        congr 1
        noncomm_ring
      _ = ((A*v.valᴴ*g.val*w.val*B*w.valᴴ*g.valᴴ)*v.val).trace :=
        Matrix.trace_mul_comm _ _
      _ = (A*(v.valᴴ*g.val*w.val)*B*(w.valᴴ*(g.valᴴ*v.val))).trace := by
        congr 1
        noncomm_ring
  unfold hcizSUN
  simp_rw [he]
  calc (∫ g : SUN N, f (v⁻¹*g*w) ∂sunHaar N) =
      ∫ g : SUN N, f (g*w) ∂sunHaar N :=
      integral_mul_left_eq_self (μ:=sunHaar N) (fun g : SUN N => f (g*w)) v⁻¹
    _ = _ := integral_mul_right_eq_self (μ:=sunHaar N) f w

private theorem hermitian_sun_diagonal (hN : 0<N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    ∃ v : SUN N, A = v.val * diagonal (fun i => (hA.eigenvalues i:ℂ)) * v.valᴴ := by
  let U : UN N := hA.eigenvectorUnitary
  have h : A = U.val * diagonal (fun i => (hA.eigenvalues i:ℂ)) * U.valᴴ := hA.spectral_theorem
  obtain ⟨z,v,hz,hU⟩ := SUNSchurWeingarten.scalar_times_sun hN U.prop
  rw [hU] at h
  exact ⟨v,h.trans (phase_orbit_cancel hz v.val _)⟩

/-- Harish–Chandra–Itzykson–Zuber for all actual Hermitian matrices,
using their full Mathlib spectral eigenvalue enumeration. The
denominator-free equality is valid at repeated eigenvalues and t=0. -/
theorem hcizSUN_hermitian (hN : 0<N) (t : ℂ)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    t^(N*(N-1)/2) *
      (Matrix.vandermonde (fun i => (hA.eigenvalues i:ℂ))).det *
      (Matrix.vandermonde (fun i => (hB.eigenvalues i:ℂ))).det *
        hcizSUN t A B =
      (∏ i : Fin N, (i.val.factorial:ℂ)) *
        (Matrix.of fun i j : Fin N => Complex.exp (t*(hA.eigenvalues i:ℂ)*(hB.eigenvalues j:ℂ))).det := by
  obtain ⟨v,ha⟩ := hermitian_sun_diagonal hN hA
  obtain ⟨w,hb⟩ := hermitian_sun_diagonal hN hB
  let a := fun i => (hA.eigenvalues i:ℂ)
  let b := fun i => (hB.eigenvalues i:ℂ)
  have h : hcizSUN t A B = hcizSUN t (diagonal a) (diagonal b) := by
    calc hcizSUN t A B = hcizSUN t (v.val*diagonal a*v.valᴴ) (w.val*diagonal b*w.valᴴ) :=
      congrArg₂ (hcizSUN t) ha hb
      _ = _ := hcizSUN_conj_invariance t v w _ _
  rw [h]
  exact hcizSUN_diagonal hN t a b

/-- The classical HCIZ theorem for the full actual U(N) probability
Haar measure, with every Hermitian input and repeated eigenvalue. -/
theorem hcizUN_hermitian [NeZero N] (t : ℂ)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    t^(N*(N-1)/2) *
      (Matrix.vandermonde (fun i => (hA.eigenvalues i:ℂ))).det *
      (Matrix.vandermonde (fun i => (hB.eigenvalues i:ℂ))).det *
        hcizUN t A B =
      (∏ i : Fin N, (i.val.factorial:ℂ)) *
        (Matrix.of fun i j : Fin N => Complex.exp (t*(hA.eigenvalues i:ℂ)*(hB.eigenvalues j:ℂ))).det := by
  rw [hcizUN_eq_hcizSUN]
  exact hcizSUN_hermitian (NeZero.pos N) t hA hB

/-- The conventional determinant quotient on the regular spectra. -/
theorem hcizUN_hermitian_div [NeZero N] (t : ℂ) (ht : t≠0)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : Function.Injective hA.eigenvalues) (hb : Function.Injective hB.eigenvalues) :
    hcizUN t A B =
      ((∏ i : Fin N, (i.val.factorial:ℂ)) *
        (Matrix.of fun i j : Fin N => Complex.exp (t*(hA.eigenvalues i:ℂ)*(hB.eigenvalues j:ℂ))).det) /
      (t^(N*(N-1)/2) *
        (Matrix.vandermonde (fun i => (hA.eigenvalues i:ℂ))).det *
        (Matrix.vandermonde (fun i => (hB.eigenvalues i:ℂ))).det) := by
  have hdA := Matrix.det_vandermonde_ne_zero_iff.mpr (Complex.ofReal_injective.comp ha)
  have hdB := Matrix.det_vandermonde_ne_zero_iff.mpr (Complex.ofReal_injective.comp hb)
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht) hdA) hdB)).mpr
  rw [mul_comm]
  exact hcizUN_hermitian t hA hB

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
