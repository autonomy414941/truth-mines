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

open TruthMines.Core.LinearAlgebra

open BigOperators Matrix Finset _root_.MeasureTheory Set Metric
open scoped Matrix
open CompactGraph SUNWeylIntegration CompactHarmonic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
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
  have cf : Continuous f := by
    apply Complex.continuous_exp.comp
    apply continuous_const.mul
    exact (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul
      continuous_subtype_val.star).matrix_trace
  change (∫ U, f U ∂unHaar N) = _
  rw [integral_unPhaseProduct f cf]
  have he (z : UN 1) (g : SUN N) : f (unPhaseProductHom N (z,g)) =
      Complex.exp (t*(A*g.val*B*g.valᴴ).trace) := by
    change Complex.exp (t*(A*(un1Entry z • g.val)*B*(un1Entry z • g.val)ᴴ).trace) = _
    have hh := phase_orbit_cancel (un1Entry_norm z) g.val B
    simp only [Matrix.mul_assoc] at hh ⊢
    rw [hh]
  simp_rw [he]
  simp [hcizSUN]

/-- The Schur orbital average on the full normalized unitary group.
The central scalar phases cancel exactly, as for the HCIZ integrand. -/
theorem matrixSchur_orbit_UN [NeZero N] (s : SchurPartition N)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∫ U : UN N, matrixSchur s (A*U.val*B*U.valᴴ) ∂unHaar N) =
      matrixSchur s A * matrixSchur s B /
        ((irrepOfIndex (NeZero.pos N) (partitionIndex (NeZero.pos N) s)).dimension:ℂ) := by
  let f (U : UN N) := matrixSchur s (A*U.val*B*U.valᴴ)
  have hf : Continuous f :=
    (continuous_matrixSchur s).comp
      (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul continuous_subtype_val.star)
  change (∫ U, f U ∂unHaar N)=_
  rw [integral_unPhaseProduct f hf]
  have he (z : UN 1) (g : SUN N) : f (unPhaseProductHom N (z,g)) =
      matrixSchur s (A*g.val*B*g.valᴴ) := by
    change matrixSchur s (A*(un1Entry z • g.val)*B*(un1Entry z • g.val)ᴴ) = _
    have hh := phase_orbit_cancel (un1Entry_norm z) g.val B
    simp only [Matrix.mul_assoc] at hh ⊢
    rw [hh]
  simp_rw [he]
  simpa using matrixSchur_orbit (NeZero.pos N) s A B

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

/-- The left spectral reduction of the full HCIZ integral, including
repeated eigenvalues and an arbitrary right matrix. -/
theorem hcizUN_left_spectral [NeZero N] (t : ℂ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (B : Matrix (Fin N) (Fin N) ℂ) :
    hcizUN t A B=hcizUN t (diagonal (fun i=>(hA.eigenvalues i:ℂ))) B := by
  rw [hcizUN_eq_hcizSUN,hcizUN_eq_hcizSUN]
  obtain ⟨v,ha⟩ := hermitian_sun_diagonal (NeZero.pos N) hA
  have h := hcizSUN_conj_invariance t v (1:SUN N) (diagonal (fun i=>(hA.eigenvalues i:ℂ))) B
  change hcizSUN t (v.val*diagonal (fun i=>(hA.eigenvalues i:ℂ))*v.valᴴ)
    ((1:Matrix (Fin N) (Fin N) ℂ)*B*(1:Matrix (Fin N) (Fin N) ℂ)ᴴ)=_ at h
  rw [one_mul,Matrix.conjTranspose_one,mul_one,← ha] at h
  exact h

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
