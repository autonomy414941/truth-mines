/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.SchurOrbital
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.SchurExponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-! # Harish–Chandra–Itzykson–Zuber orbital integral

The actual normalized special-unitary orbital integral has the exact
classical determinant formula (Forrester, *Log-Gases and Random
Matrices*, eq. 11.103). The denominator-free expression holds for
all complex diagonal spectral pairs, even at collisions.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open BigOperators Matrix Finset _root_.MeasureTheory
open scoped Matrix
open SUNWeylIntegration CompactGraph CompactHarmonic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
variable {N : ℕ}

/-- The genuine special-unitary orbital integral with probability Haar. -/
def hcizSUN (t : ℂ) (A B : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ g : SUN N, Complex.exp (t*(A*g.val*B*g.valᴴ).trace) ∂sunHaar N

private theorem sum_descent (N : ℕ) :
    (∑ i : Fin N, descentExponents i) = N*(N-1)/2 := by
  have h : (∑ i : Fin N, descentExponents i) = ∑ i : Fin N, i.val :=
    Fintype.sum_equiv Fin.revPerm _ _ fun i => by
      simp only [descentExponents, Fin.revPerm_apply, Fin.val_rev]
      omega
  rw [h]
  change (∑ i : Fin N, (fun j : ℕ => j) i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => j), Finset.sum_range_id]

private theorem schur_degree_factorials (s : SchurPartition N) :
    (∏ i : Fin N, ((s.val i+descentExponents i).factorial:ℂ)) =
      ∏ i : Fin N, ((schurExponent s i).factorial:ℂ) := by
  apply Fintype.prod_equiv Fin.revPerm
  intro i
  simp only [schurExponent,Fin.revPerm_apply,Fin.rev_rev,descentExponents,Fin.val_rev]
  congr 2
  omega

open scoped Matrix.Norms.L2Operator in
private theorem hasSum_integralSchur (hN : 0<N) (t : ℂ) (ht : t≠0) (x y : Fin N → ℂ) :
    HasSum (fun s : SchurPartition N =>
      t^(∑ i,s.val i) * (∏ i : Fin N, (i.val.factorial:ℂ)) *
        MvPolynomial.eval x (schurPolynomial s) * MvPolynomial.eval y (schurPolynomial s) /
        ∏ i : Fin N, ((schurExponent s i).factorial:ℂ))
      (hcizSUN t (diagonal x) (diagonal y)) := by
  classical
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let A := diagonal x
  let B := diagonal y
  let F (s : SchurPartition N) (g : SUN N) :=
    t^(∑ i,s.val i) * schurTaylorWeight s * matrixSchur s (A*g.val*B*g.valᴴ)
  let r := ‖A‖*‖B‖
  have hnorm (g : SUN N) : ‖A*g.val*B*g.valᴴ‖ ≤ r := by
    have hU : ‖g.val‖=1 :=
      CStarRing.norm_of_mem_unitary (Matrix.mem_specialUnitaryGroup_iff.mp g.prop).1
    have hU' : ‖g.valᴴ‖=1 := by rw [← Matrix.star_eq_conjTranspose,norm_star,hU]
    calc ‖A*g.val*B*g.valᴴ‖ ≤ ‖A*g.val*B‖ * ‖g.valᴴ‖ := norm_mul_le ..
      _ ≤ (‖A*g.val‖*‖B‖)*‖g.valᴴ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _)
      _ ≤ (‖A‖*‖g.val‖*‖B‖)*‖g.valᴴ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
          (norm_nonneg _)
      _ = r := by rw [hU,hU',mul_one,mul_one]
  obtain ⟨C,hC,hb⟩ := matrixSchur_taylor_bound hN t
    (show 0≤r by positivity) (show r<r+1 by linarith)
  let M (s : SchurPartition N) := C * (‖schurTaylorWeight s‖ * (‖t‖*(r+1))^(∑ i,s.val i))
  have hM : Summable M := (summable_schurTaylor_majorant _ (by positivity)).mul_left C
  have hi (s : SchurPartition N) : Integrable (F s) (sunHaar N) := by
    have hcont : Continuous (fun g : SUN N => A*g.val*B*g.valᴴ) :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).mul continuous_subtype_val.star
    exact (continuous_const.mul ((continuous_matrixSchur s).comp hcont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn : Summable (fun s => ∫ g : SUN N, ‖F s g‖ ∂sunHaar N) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hM
    intro s
    have hm := integral_mono (hi s).norm (integrable_const (M s))
      (fun g => hb s _ (hnorm g))
    simpa using hm
  have h := hasSum_integral_of_summable_integral_norm hi hn
  have hp (g : SUN N) : (∑' s, F s g) =
      Complex.exp (t*(A*g.val*B*g.valᴴ).trace) :=
    (hasSum_exp_matrixSchur hN t ht _).tsum_eq
  simp_rw [hp] at h
  have hI (s : SchurPartition N) : (∫ g : SUN N, F s g ∂sunHaar N) =
      t^(∑ i,s.val i) * (∏ i : Fin N, (i.val.factorial:ℂ)) *
        MvPolynomial.eval x (schurPolynomial s) * MvPolynomial.eval y (schurPolynomial s) /
        ∏ i : Fin N, ((schurExponent s i).factorial:ℂ) := by
    change (∫ g : SUN N, (t^(∑ i,s.val i) * schurTaylorWeight s) *
      matrixSchur s (diagonal x*g.val*diagonal y*g.valᴴ) ∂sunHaar N) = _
    rw [integral_const_mul,matrixSchur_orbit_diagonal hN s,schurTaylorWeight_dimension hN]
    have hd : ((irrepOfIndex hN (partitionIndex hN s)).dimension:ℂ)≠0 := by
      exact_mod_cast Nat.succ_ne_zero ((irrepOfIndex hN (partitionIndex hN s)).representative.dimensionMinusOne)
    field_simp [hd]
  simp_rw [hI] at h
  exact h

private theorem det_exp_series (t : ℂ) (x y : Fin N → ℂ) :
    HasSum (fun s : SchurPartition N =>
      MvPolynomial.eval x (polynomialAlternant s.val) *
      MvPolynomial.eval y (polynomialAlternant s.val) *
        (t^(∑ i, (s.val i+descentExponents i)) /
          ∏ i : Fin N, ((schurExponent s i).factorial:ℂ)))
      (Matrix.of fun i j : Fin N => Complex.exp (t*x i*y j)).det := by
  let e := schurToStrictAntiEquiv N
  let u (i : Fin N) (r : ℕ) := x i^r
  let v (j : Fin N) (r : ℕ) := (t*y j)^r / (r.factorial:ℂ)
  have hterm (i j : Fin N) (r : ℕ) : u i r * v j r =
      (t*x i*y j)^r/(r.factorial:ℂ) := by
    simp only [u,v,mul_pow]
    ring
  have hs (i j : Fin N) : Summable (fun r => ‖u i r*v j r‖) := by
    simp_rw [hterm,norm_div,norm_pow,Complex.norm_natCast]
    exact Real.summable_pow_div_factorial _
  have hb := (TruthMines.Core.LinearAlgebra.infinite_cauchy_binet u v hs).1
  have hm : (Matrix.of fun i j : Fin N => ∑' r,u i r*v j r) =
      Matrix.of fun i j : Fin N => Complex.exp (t*x i*y j) := by
    ext i j
    change (∑' r,u i r*v j r)=_
    simp_rw [hterm,Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
  rw [hm] at hb
  have hh := e.hasSum_iff.mpr hb
  have he (s : SchurPartition N) :
      (Matrix.of fun i j : Fin N => u i ((e s).val j)).det *
        (Matrix.of fun i j : Fin N => v i ((e s).val j)).det =
      MvPolynomial.eval x (polynomialAlternant s.val) *
        MvPolynomial.eval y (polynomialAlternant s.val) *
        (t^(∑ i,(s.val i+descentExponents i)) /
          ∏ i : Fin N, ((schurExponent s i).factorial:ℂ)) := by
    let k (i : Fin N) := s.val i+descentExponents i
    change (Matrix.of fun i j : Fin N => x i^k j).det *
      (Matrix.of fun i j : Fin N => (t*y i)^k j / ((k j).factorial:ℂ)).det = _
    have hv : (Matrix.of fun i j : Fin N => (t*y i)^k j / ((k j).factorial:ℂ)) =
        (Matrix.of fun i j : Fin N => y i^k j) *
          diagonal (fun i => t^k i / ((k i).factorial:ℂ)) := by
      ext i j
      rw [Matrix.mul_diagonal]
      simp only [Matrix.of_apply,mul_pow]
      ring
    rw [hv,Matrix.det_mul,Matrix.det_diagonal, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, schur_degree_factorials s]
    change _ = MvPolynomial.eval x (polynomialAlternant s.val) *
      MvPolynomial.eval y (polynomialAlternant s.val) *
      (t^(∑ i,k i) / ∏ i : Fin N, ((schurExponent s i).factorial:ℂ))
    rw [← eval_polynomialAlternant_eq_det, ← eval_polynomialAlternant_eq_det]
    ring
  simpa only [Function.comp_def,he] using hh

/-- The HCIZ numerator identity at all complex diagonal spectral pairs.
There is no distinctness or nonvanishing eigenvalue requirement. -/
theorem hcizSUN_diagonal (hN : 0<N) (t : ℂ) (x y : Fin N → ℂ) :
    t^(N*(N-1)/2) * (Matrix.vandermonde x).det * (Matrix.vandermonde y).det *
      hcizSUN t (diagonal x) (diagonal y) =
        (∏ i : Fin N, (i.val.factorial:ℂ)) *
          (Matrix.of fun i j : Fin N => Complex.exp (t*x i*y j)).det := by
  by_cases ht : t=0
  · subst t
    by_cases hn : N=1
    · subst N
      simp [hcizSUN,Matrix.vandermonde]
    · have hn' : 1<N := by omega
      have hpos : 0< N*(N-1)/2 := by
        rw [← sum_descent]
        have h : descentExponents (⟨0,hN⟩ : Fin N) ≤ ∑ i : Fin N, descentExponents i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        apply lt_of_lt_of_le (b := descentExponents (⟨0,hN⟩ : Fin N)) ?_ h
        simp only [descentExponents,Nat.sub_zero]
        exact Nat.sub_pos_of_lt hn'
      have hd : (Matrix.of fun i j : Fin N => Complex.exp (0*x i*y j)).det=0 := by
        apply Matrix.det_zero_of_row_eq (i:=⟨0,hN⟩) (j:=⟨1,hn'⟩)
        · intro h
          have := congrArg Fin.val h
          simp at this
        · funext k; simp
      rw [zero_pow hpos.ne',hd]
      ring
  · let Δx := MvPolynomial.eval x (polynomialAlternant (0:Fin N → ℕ))
    let Δy := MvPolynomial.eval y (polynomialAlternant (0:Fin N → ℕ))
    let C := ∏ i : Fin N, (i.val.factorial:ℂ)
    have ha := (hasSum_integralSchur hN t ht x y).mul_left
      (t^(N*(N-1)/2)*Δx*Δy)
    have hb := (det_exp_series t x y).mul_left C
    have he (s : SchurPartition N) :
        (t^(N*(N-1)/2)*Δx*Δy) *
          (t^(∑ i,s.val i)*C*MvPolynomial.eval x (schurPolynomial s) *
            MvPolynomial.eval y (schurPolynomial s) /
            ∏ i : Fin N, ((schurExponent s i).factorial:ℂ)) =
        C * (MvPolynomial.eval x (polynomialAlternant s.val) *
          MvPolynomial.eval y (polynomialAlternant s.val) *
          (t^(∑ i,(s.val i+descentExponents i)) /
            ∏ i : Fin N, ((schurExponent s i).factorial:ℂ))) := by
      have hx := congrArg (MvPolynomial.eval x) (schurPolynomial_bialternant s)
      have hy := congrArg (MvPolynomial.eval y) (schurPolynomial_bialternant s)
      rw [map_mul] at hx hy
      rw [hx,hy,Finset.sum_add_distrib,sum_descent,pow_add]
      dsimp [Δx,Δy]
      ring
    change HasSum (fun s => (t^(N*(N-1)/2)*Δx*Δy) *
      (t^(∑ i,s.val i)*C*MvPolynomial.eval x (schurPolynomial s) *
        MvPolynomial.eval y (schurPolynomial s) /
        ∏ i : Fin N, ((schurExponent s i).factorial:ℂ))) _ at ha
    simp_rw [he] at ha
    have h := ha.unique hb
    have hd := eval_polynomialAlternant_zero_mul_self x y
    change Δx*Δy=(Matrix.vandermonde x).det*(Matrix.vandermonde y).det at hd
    simpa only [mul_assoc,hd] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
