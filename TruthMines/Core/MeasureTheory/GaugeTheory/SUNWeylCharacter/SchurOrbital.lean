/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.MatrixSchurCharacter
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NoncommRing

/-! # The Schur orbital product identity

Genuine compact Schur orthogonality gives the orbital product formula
on actual unitary matrices. A polynomial identity in both independent
sets of diagonal entries then extends the result to arbitrary complex
diagonals, including all coincident eigenvalues.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open BigOperators Finset Matrix _root_.MeasureTheory
open scoped Matrix
open SUNWeylIntegration CompactHarmonic CompactGraph
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
variable {N : ℕ}

/-- Schur's orbital averaging identity for the already existing actual
irreducible representations. -/
theorem irrepCharacter_orbital_product (a : IrrepClass (SUN N)) (x y : SUN N) :
    (∫ g, irrepCharacter a (x*g*y*g⁻¹) ∂sunHaar N) =
      irrepCharacter a x * irrepCharacter a y / (a.dimension:ℂ) := by
  classical
  let ρ := a.representative.matrices
  let F (i j : Fin a.dimension) (g : SUN N) :=
    (ρ x).val i j * rawIrrepCoefficient a j i (g*y*g⁻¹)
  have hF (i j : Fin a.dimension) : Integrable (F i j) (sunHaar N) :=
    (continuous_const.mul ((rawIrrepCoefficient a j i).continuous.comp
      ((continuous_id.mul continuous_const).mul continuous_inv))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have ht (g : SUN N) :
      irrepCharacter a (x*g*y*g⁻¹) = ∑ i : Fin a.dimension, ∑ j : Fin a.dimension, F i j g := by
    rw [show x*g*y*g⁻¹=x*(g*y*g⁻¹) by group]
    simp only [irrepCharacter_apply,F,rawIrrepCoefficient_apply,ρ,map_mul,Submonoid.coe_mul,
      Matrix.trace,Matrix.diag,Matrix.mul_apply]
  simp_rw [ht]
  rw [integral_finsetSum]
  · have hh (i : Fin a.dimension) :
        (∫ g, ∑ j : Fin a.dimension, F i j g ∂sunHaar N) =
          ∑ j : Fin a.dimension, (ρ x).val i j *
            ((if j=i then (a.dimension:ℂ)⁻¹ else 0) * irrepCharacter a y) := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        change (∫ g, (ρ x).val i j * rawIrrepCoefficient a j i (g*y*g⁻¹) ∂sunHaar N) = _
        rw [integral_const_mul, ← orbitalAverage_apply, orbitalAverage_rawCoefficient]
      · exact fun j _ => hF i j
    simp_rw [hh]
    have hs (i : Fin a.dimension) :
        (∑ j : Fin a.dimension, (ρ x).val i j *
          ((if j=i then (a.dimension:ℂ)⁻¹ else 0) * irrepCharacter a y)) =
          (ρ x).val i i * ((a.dimension:ℂ)⁻¹ * irrepCharacter a y) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    simp_rw [hs, ← Finset.sum_mul]
    have he : (∑ i : Fin a.dimension, (ρ x).val i i) = irrepCharacter a x := by
      simp only [irrepCharacter_apply, Matrix.trace, Matrix.diag, ρ]
    rw [he]
    ring
  · intro i _
    exact integrable_finsetSum _ fun j _ => hF i j

/-- Schur orbital multiplication on native unitary matrices, without
assuming either input belongs to the special unitary subgroup. -/
theorem matrixSchur_orbit_unitary (hN : 0<N) (s : SchurPartition N)
    {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin N) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (∫ g : SUN N, matrixSchur s (A*g.val*B*g.valᴴ) ∂sunHaar N) =
      matrixSchur s A * matrixSchur s B /
        ((irrepOfIndex hN (partitionIndex hN s)).dimension:ℂ) := by
  obtain ⟨a,x,_,rfl⟩ := SUNSchurWeingarten.scalar_times_sun hN hA
  obtain ⟨b,y,_,rfl⟩ := SUNSchurWeingarten.scalar_times_sun hN hB
  have hp (g : SUN N) : (a • x.val)*g.val*(b • y.val)*g.valᴴ =
      (a*b) • (x*g*y*g⁻¹).val := by
    change (a • x.val)*g.val*(b • y.val)*g.valᴴ = (a*b) • (x.val*g.val*y.val*g.valᴴ)
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm b a]
  simp_rw [hp, matrixSchur_smul_sun hN, matrixSchur_sun_character hN]
  rw [integral_const_mul, irrepCharacter_orbital_product, mul_pow]
  ring

private theorem diagonal_mem_unitary_of_norm_one (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖=1) :
    diagonal z ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases he : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    change z i * star (z i) = 1
    have h := complex_mul_star_eq_norm_sq (z i)
    rw [hz i] at h
    norm_num at h
    exact h
  · simp [Matrix.diagonal, he]

private def entryFunction (i j : Fin N) : C(SUN N,ℂ) :=
  ⟨fun g => g.val i j, (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)⟩

private theorem integral_polynomial_eval {I : Type*}
    (p : MvPolynomial I C(SUN N,ℂ)) (z : I → ℂ) :
    MvPolynomial.eval z (∑ m ∈ p.support,
      MvPolynomial.monomial m (∫ g, p.coeff m g ∂sunHaar N)) =
      ∫ g, MvPolynomial.eval₂ (ContinuousMap.evalAlgHom ℂ ℂ g).toRingHom z p ∂sunHaar N := by
  classical
  rw [map_sum]
  simp_rw [MvPolynomial.eval_monomial]
  have hp (g : SUN N) :
      MvPolynomial.eval₂ (ContinuousMap.evalAlgHom ℂ ℂ g).toRingHom z p =
        ∑ m ∈ p.support, p.coeff m g * m.prod (fun i e => z i ^ e) := by
    conv_lhs => rw [p.as_sum]
    rw [MvPolynomial.eval₂_sum]
    simp only [MvPolynomial.eval₂_monomial]
    rfl
  simp_rw [hp]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const]
  · intro m _
    exact ((p.coeff m).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The exact complex diagonal Schur orbital product, continued
polynomially from the actual unitary case. No hypothesis of distinct
eigenvalues, positivity, or a norm-one diagonal remains. -/
theorem matrixSchur_orbit_diagonal (hN : 0<N) (s : SchurPartition N)
    (x y : Fin N → ℂ) :
    (∫ g : SUN N, matrixSchur s (diagonal x*g.val*diagonal y*g.valᴴ) ∂sunHaar N) =
      MvPolynomial.eval x (schurPolynomial s) * MvPolynomial.eval y (schurPolynomial s) /
        ((irrepOfIndex hN (partitionIndex hN s)).dimension:ℂ) := by
  classical
  let I := Sum (Fin N) (Fin N)
  let D := (irrepOfIndex hN (partitionIndex hN s)).dimension
  let R := C(SUN N,ℂ)
  let P := MvPolynomial I R
  let A : Matrix (Fin N) (Fin N) P := diagonal fun i => MvPolynomial.X (Sum.inl i)
  let B : Matrix (Fin N) (Fin N) P := diagonal fun i => MvPolynomial.X (Sum.inr i)
  let U : Matrix (Fin N) (Fin N) P := Matrix.of fun i j => MvPolynomial.C (entryFunction i j)
  let Uad : Matrix (Fin N) (Fin N) P := Matrix.of fun i j => MvPolynomial.C (star (entryFunction j i))
  let p := matrixSchur s (A*U*B*Uad)
  let q : MvPolynomial I ℂ := ∑ m ∈ p.support,
    MvPolynomial.monomial m (∫ g, p.coeff m g ∂sunHaar N)
  let qR : MvPolynomial I ℂ :=
    matrixSchur s (diagonal fun i => MvPolynomial.X (Sum.inl i)) *
      matrixSchur s (diagonal fun i => MvPolynomial.X (Sum.inr i)) *
        MvPolynomial.C ((D:ℂ)⁻¹)
  have he (z : I → ℂ) (g : SUN N) :
      MvPolynomial.eval₂ (ContinuousMap.evalAlgHom ℂ ℂ g).toRingHom z p =
        matrixSchur s (diagonal (fun i => z (Sum.inl i))*g.val*
          diagonal (fun i => z (Sum.inr i))*g.valᴴ) := by
    let E := MvPolynomial.eval₂Hom (ContinuousMap.evalAlgHom ℂ ℂ g).toRingHom z
    change E (matrixSchur s (A*U*B*Uad)) = _
    rw [matrixSchur_map, Matrix.map_mul,Matrix.map_mul,Matrix.map_mul]
    have hA : A.map E = diagonal (fun i => z (Sum.inl i)) := by
      ext i j
      by_cases h : i=j <;> simp [A,E,Matrix.diagonal,h]
    have hB : B.map E = diagonal (fun i => z (Sum.inr i)) := by
      ext i j
      by_cases h : i=j <;> simp [B,E,Matrix.diagonal,h]
    have hU : U.map E = g.val := by
      ext i j
      simp [U,E,entryFunction]
    have hUa : Uad.map E = g.valᴴ := by
      ext i j
      simp only [Uad,E,Matrix.map_apply,Matrix.of_apply,MvPolynomial.eval₂Hom_C,
        Matrix.conjTranspose_apply]
      change (star (entryFunction j i)) g = star (g.val j i)
      rw [ContinuousMap.star_apply]
      rfl
    rw [hA,hB,hU,hUa]
  have hq (z : I → ℂ) : MvPolynomial.eval z q =
      ∫ g : SUN N, matrixSchur s (diagonal (fun i => z (Sum.inl i))*g.val*
        diagonal (fun i => z (Sum.inr i))*g.valᴴ) ∂sunHaar N := by
    rw [integral_polynomial_eval]
    simp_rw [he]
  have hqR (z : I → ℂ) : MvPolynomial.eval z qR =
      matrixSchur s (diagonal (fun i => z (Sum.inl i))) *
        matrixSchur s (diagonal (fun i => z (Sum.inr i))) / (D:ℂ) := by
    dsimp only [qR]
    simp only [map_mul,matrixSchur_map,MvPolynomial.eval_C]
    have hm (f : Fin N → I) :
        (diagonal (fun i => MvPolynomial.X (f i) : Fin N → MvPolynomial I ℂ)).map
          (MvPolynomial.eval z) = diagonal (fun i => z (f i)) := by
      ext i j
      by_cases h : i=j <;> simp [Matrix.diagonal,h]
    rw [hm,hm,div_eq_mul_inv]
  have hpol : q = qR := by
    apply MvPolynomial.funext_set (fun _ : I => {u : ℂ | ‖u‖=1})
      (fun _ => TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.infinite_unit_circle)
    intro z hz
    rw [hq,hqR]
    exact matrixSchur_orbit_unitary hN s
      (diagonal_mem_unitary_of_norm_one _ (fun i => hz (Sum.inl i) (Set.mem_univ _)))
      (diagonal_mem_unitary_of_norm_one _ (fun i => hz (Sum.inr i) (Set.mem_univ _)))
  let z : I → ℂ := Sum.elim x y
  have h := congrArg (MvPolynomial.eval z) hpol
  rw [hq,hqR] at h
  change (∫ g : SUN N, matrixSchur s (diagonal x*g.val*diagonal y*g.valᴴ) ∂sunHaar N) =
    matrixSchur s (diagonal x)*matrixSchur s (diagonal y)/(D:ℂ) at h
  simpa only [matrixSchur_diagonal hN] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
