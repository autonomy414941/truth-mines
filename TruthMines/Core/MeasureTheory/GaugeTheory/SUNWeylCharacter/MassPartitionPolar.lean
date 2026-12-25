/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.MassPartitionBessel
public import TruthMines.Core.InformationTheory.Quantum.UhlmannFidelity
import Mathlib.Tactic.NoncommRing

/-! # Full complex mass-matrix covariance

The existing actual square-matrix unitary polar decomposition and
spectral square root reduce the charged compact-group partition integral
to the nonnegative singular spectrum, with its exact determinant phase.
Singular complex masses at nonzero charge have zero partition integral;
no phase is assigned by division at a zero determinant.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open BigOperators Matrix Finset _root_.MeasureTheory Classical
open scoped Matrix MatrixOrder ComplexOrder
open TruthMines.Core.InformationTheory.Quantum
open SUNWeylIntegration SU2WilsonBessel
variable {N : ℕ}

/-- Full biunitary covariance of the actual mass partition integral,
including every integer determinant charge. -/
theorem qcdMassPartition_biunitary [NeZero N] (ν : ℤ)
    (M : Matrix (Fin N) (Fin N) ℂ) (L R : UN N) :
    qcdMassPartition ν (L.val*M*R.val) =
      (L.val.det*R.val.det)^ν * qcdMassPartition ν M := by
  let A := L.val*M*R.val
  let f (U : UN N) := U.val.det^ν * Complex.exp ((1/2:ℂ)*((Aᴴ*U.val).trace+(U.valᴴ*A).trace))
  have hL : L.valᴴ*L.val=1 := Matrix.mem_unitaryGroup_iff'.mp L.prop
  have hR : R.val*R.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp R.prop
  have hc (B : Matrix (Fin N) (Fin N) ℂ) : (R.valᴴ*B*R.val).trace=B.trace := by
    rw [Matrix.trace_mul_cycle,hR,one_mul]
  have he (U : UN N) : f (L*U*R) =
      (L.val.det*R.val.det)^ν *
        (U.val.det^ν*Complex.exp ((1/2:ℂ)*((Mᴴ*U.val).trace+(U.valᴴ*M).trace))) := by
    have ha : (Aᴴ*(L*U*R).val).trace=(Mᴴ*U.val).trace := by
      change (((L.val*M*R.val)ᴴ)*(L.val*U.val*R.val)).trace = _
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
      rw [show R.valᴴ*(Mᴴ*L.valᴴ)*(L.val*U.val*R.val)=
        R.valᴴ*Mᴴ*(L.valᴴ*L.val)*U.val*R.val by noncomm_ring]
      rw [hL,mul_one,show R.valᴴ*Mᴴ*U.val*R.val=R.valᴴ*(Mᴴ*U.val)*R.val by noncomm_ring,hc]
    have hb : ((L*U*R).valᴴ*A).trace=(U.valᴴ*M).trace := by
      change (((L.val*U.val*R.val)ᴴ)*(L.val*M*R.val)).trace = _
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
      rw [show R.valᴴ*(U.valᴴ*L.valᴴ)*(L.val*M*R.val)=
        R.valᴴ*U.valᴴ*(L.valᴴ*L.val)*M*R.val by noncomm_ring]
      rw [hL,mul_one,show R.valᴴ*U.valᴴ*M*R.val=R.valᴴ*(U.valᴴ*M)*R.val by noncomm_ring,hc]
    dsimp only [f]
    rw [ha,hb]
    change (L.val*U.val*R.val).det^ν * _ = _
    rw [Matrix.det_mul,Matrix.det_mul,mul_zpow,mul_zpow,mul_zpow]
    ring
  change (∫ U, f U ∂unHaar N) = _
  calc (∫ U, f U ∂unHaar N) = ∫ U, f (U*R) ∂unHaar N :=
      (integral_mul_right_eq_self (μ:=unHaar N) f R).symm
    _ = ∫ U, f (L*U*R) ∂unHaar N :=
      (integral_mul_left_eq_self (μ:=unHaar N) (fun U : UN N => f (U*R)) L).symm
    _ = _ := by simp_rw [he]; rw [integral_const_mul]; rfl

/-- The full singular value family of a complex mass matrix, enumerated
using the native Mathlib Hermitian spectrum of its left Gram matrix. -/
def massSingularValues (M : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues i)

theorem massSingularValues_nonneg (M : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    0≤massSingularValues M i := Real.sqrt_nonneg _

private theorem mass_polar_spectrum (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ L R : UN N, M=L.val*massDiagonal (massSingularValues M)*R.val := by
  obtain ⟨W,hW,hM⟩ := exists_unitary_polar_right M
  let L : UN N := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian.eigenvectorUnitary
  let R : UN N := L⁻¹ * ⟨W,hW⟩
  refine ⟨L,R,?_⟩
  have hspec := cfc_sqrt_eq_spectral (Matrix.posSemidef_self_mul_conjTranspose M)
  change CFC.sqrt (M*Mᴴ)=L.val*massDiagonal (massSingularValues M)*L.valᴴ at hspec
  nth_rw 1 [hM]
  rw [hspec]
  change L.val*massDiagonal (massSingularValues M)*L.valᴴ*W =
    L.val*massDiagonal (massSingularValues M)*(L.valᴴ*W)
  noncomm_ring

private theorem mass_polar_phase [NeZero N] (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ z : ℂ, ‖z‖=1 ∧
      M.det = z*(∏ i : Fin N,(massSingularValues M i:ℂ)) ∧
      ∀ ν : ℤ, qcdMassPartition ν M =
        z^ν*qcdMassPartition ν (massDiagonal (massSingularValues M)) := by
  obtain ⟨L,R,hM⟩ := mass_polar_spectrum M
  let z := L.val.det*R.val.det
  have hL : ‖L.val.det‖=1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary L.prop)
  have hR : ‖R.val.det‖=1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary R.prop)
  refine ⟨z,by simp [z,hL,hR],?_,?_⟩
  · nth_rw 1 [hM]
    rw [Matrix.det_mul,Matrix.det_mul,massDiagonal,Matrix.det_diagonal]
    dsimp [z]
    ring
  · intro ν
    nth_rw 1 [hM]
    exact qcdMassPartition_biunitary ν _ L R

/-- At zero charge, every complex mass matrix, even singular, is
evaluated by its nonnegative singular spectrum. -/
theorem qcdMassPartition_complex_zero [NeZero N] (M : Matrix (Fin N) (Fin N) ℂ) :
    qcdMassPartition 0 M =
      qcdMassPartition 0 (massDiagonal (massSingularValues M)) := by
  obtain ⟨z,hz,hd,hq⟩ := mass_polar_phase M
  simpa using hq 0

/-- For every nonsingular complex mass matrix the exact determinant phase
multiplies the nonnegative singular-spectrum integral. -/
theorem qcdMassPartition_complex_regular [NeZero N] (ν : ℤ)
    (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.det≠0) :
    qcdMassPartition ν M = (M.det/(‖M.det‖:ℂ))^ν *
      qcdMassPartition ν (massDiagonal (massSingularValues M)) := by
  obtain ⟨z,hz,hd,hq⟩ := mass_polar_phase M
  have hprod : 0≤∏ i : Fin N, massSingularValues M i :=
    Finset.prod_nonneg fun i _ => massSingularValues_nonneg M i
  have hn : ‖M.det‖=∏ i : Fin N,massSingularValues M i := by
    rw [hd,norm_mul,hz,one_mul,← Complex.ofReal_prod,Complex.norm_real,Real.norm_of_nonneg hprod]
  have he : z=M.det/(‖M.det‖:ℂ) := by
    apply (eq_div_iff (by exact_mod_cast (norm_ne_zero_iff.mpr hM))).2
    rw [hn,Complex.ofReal_prod]
    exact hd.symm
  rw [hq,he]

/-- At every nonzero charge a singular complex mass matrix has zero
partition integral. This follows from the exact absolute Schur series,
without assigning an arbitrary determinant phase at zero. -/
theorem qcdMassPartition_complex_singular [NeZero N] (ν : ℤ)
    (M : Matrix (Fin N) (Fin N) ℂ) (hν : ν≠0) (hM : M.det=0) :
    qcdMassPartition ν M=0 := by
  obtain ⟨z,hz,hd,hq⟩ := mass_polar_phase M
  have hz0 : z≠0 := by intro he; rw [he,norm_zero] at hz; norm_num at hz
  have hm : (∏ i : Fin N,(massSingularValues M i:ℂ))=0 := by
    rw [hM] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left hz0
  have hν' : ν.natAbs≠0 := by omega
  have ht (s : TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.SchurPartition N) :
      chargedSchurTerm ν.natAbs (1/2) (fun i => (massSingularValues M i:ℂ))
        (fun i => (massSingularValues M i:ℂ)) s=0 := by
    simp [chargedSchurTerm,Matrix.det_diagonal,hm,zero_pow hν']
  have h := (qcdMassPartition_schur ν (massSingularValues M)).1
  have hfun : chargedSchurTerm ν.natAbs (1/2) (fun i => (massSingularValues M i:ℂ))
      (fun i => (massSingularValues M i:ℂ)) = (fun _ => 0) := funext ht
  rw [hfun] at h
  have h0 : qcdMassPartition ν (massDiagonal (massSingularValues M))=0 := h.unique hasSum_zero
  rw [hq,h0,mul_zero]

/-- The complete denominator-free mass-partition determinant for every
complex mass matrix. The regular phase is evaluated only when the
matrix determinant is nonzero. At a singular mass matrix the zero-charge
formula is retained and every other charge is exactly zero. -/
theorem qcdMassPartition_complex_bessel [NeZero N] (ν : ℤ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    let m := massSingularValues M
    let numerator := (2:ℂ)^(N*(N-1)/2)*(∏ i : Fin N,(i.val.factorial:ℂ)) *
      (Matrix.of fun i j : Fin N => (m i:ℂ)^j.val *
        (modifiedBesselI (ν.natAbs+j.val) (m i):ℂ)).det
    (Matrix.vandermonde fun i => (m i:ℂ)^2).det*qcdMassPartition ν M =
      if M.det=0 then (if ν=0 then numerator else 0)
      else (M.det/(‖M.det‖:ℂ))^ν*numerator := by
  dsimp only
  by_cases hM : M.det=0
  · rw [ite_eq_left hM]
    by_cases hν : ν=0
    · subst ν
      rw [ite_eq_left rfl,qcdMassPartition_complex_zero]
      exact qcdMassPartition_bessel 0 _
    · rw [ite_eq_right hν,qcdMassPartition_complex_singular ν M hν hM,mul_zero]
  · rw [ite_eq_right hM,qcdMassPartition_complex_regular ν M hM]
    rw [← mul_assoc,mul_comm (Matrix.vandermonde _).det _,mul_assoc,qcdMassPartition_bessel]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
