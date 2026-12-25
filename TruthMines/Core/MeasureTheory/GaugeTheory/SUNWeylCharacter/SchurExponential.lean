/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.MatrixSchurCharacter
public import TruthMines.Core.LinearAlgebra.Matrix.InfiniteCauchyBinet
import TruthMines.Core.Analysis.FiniteProductSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The absolutely convergent Schur expansion of the exponential trace

The coefficients are the Vandermonde of the ordinary shifted partition
exponents divided by their factorials. The same infinite Cauchy–Binet
identity used for the ordinary Cauchy–Schur series supplies the exact
exponential series; absolute factorial bounds include repeated roots.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open BigOperators Matrix Finset Filter Topology Polynomial
open scoped Matrix Polynomial
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

variable {N : ℕ}

/-- Increasing shifted partition exponents, reverse of the
descending alternant exponents. -/
def schurExponent (s : SchurPartition N) (i : Fin N) : ℕ :=
  s.val (Fin.revPerm i) + i.val

theorem schurExponent_strictMono (s : SchurPartition N) : StrictMono (schurExponent s) := by
  intro i j hij
  have hrev : Fin.revPerm j ≤ Fin.revPerm i := by
    change (Fin.revPerm j).val ≤ (Fin.revPerm i).val
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  exact Nat.add_lt_add_of_le_of_lt (s.property hrev) hij

theorem schurExponent_injective : Function.Injective (@schurExponent N) := by
  intro s t h
  apply Subtype.ext
  funext i
  have he := congrFun h (Fin.revPerm i)
  simp [schurExponent] at he
  omega

theorem sum_schurExponent (s : SchurPartition N) :
    (∑ i, schurExponent s i) = (∑ i, s.val i) + ∑ i : Fin N, i.val := by
  simp only [schurExponent, Finset.sum_add_distrib]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl

/-- The product of shifted exponent factorials does not depend on
the choice of ascending or descending enumeration, including an
additional uniform nonnegative shift of the exponents. -/
theorem schur_degree_factorials_shift (s : SchurPartition N) (d : ℕ) :
    (∏ i : Fin N, ((s.val i+descentExponents i+d).factorial:ℂ)) =
      ∏ i : Fin N, ((schurExponent s i+d).factorial:ℂ) := by
  apply Fintype.prod_equiv Fin.revPerm
  intro i
  simp only [schurExponent,Fin.revPerm_apply,Fin.rev_rev,descentExponents,Fin.val_rev]
  congr 2
  omega

/-- The original unshifted product of shifted partition exponent factorials. -/
theorem schur_degree_factorials (s : SchurPartition N) :
    (∏ i : Fin N, ((s.val i+descentExponents i).factorial:ℂ)) =
      ∏ i : Fin N, ((schurExponent s i).factorial:ℂ) := by
  simpa only [Nat.add_zero] using schur_degree_factorials_shift s 0

/-- The Vandermonde-over-factorials coefficient in the classical
exponential Schur series. -/
def schurTaylorWeight (s : SchurPartition N) : ℂ :=
  (Matrix.vandermonde fun i => (schurExponent s i:ℂ)).det /
    ∏ i : Fin N, ((schurExponent s i).factorial : ℂ)

theorem schurTaylorWeight_dimension (hN : 0<N) (s : SchurPartition N) :
    schurTaylorWeight s = ((irrepOfIndex hN (partitionIndex hN s)).dimension:ℂ) *
      (∏ i : Fin N, (i.val.factorial:ℂ)) / ∏ i : Fin N, ((schurExponent s i).factorial:ℂ) := by
  have hdim := weyl_dimension_formula hN (partitionIndex hN s)
  change ((irrepOfIndex hN (partitionIndex hN s)).dimension:ℂ) =
    (∏ i : Fin N, ∏ j ∈ Ioi i, (((partitionIndex hN s).exp j:ℂ)-
      ((partitionIndex hN s).exp i:ℂ))) / ∏ i : Fin N, (i.val.factorial:ℂ) at hdim
  have he (i j : Fin N) : (schurExponent s j:ℂ)-(schurExponent s i:ℂ) =
      ((partitionIndex hN s).exp j:ℂ)-((partitionIndex hN s).exp i:ℂ) := by
    have hi := congrArg (fun x : ℕ => (x:ℂ)) (partitionIndex_exp hN s i)
    have hj := congrArg (fun x : ℕ => (x:ℂ)) (partitionIndex_exp hN s j)
    push_cast at hi hj
    unfold schurExponent
    push_cast
    rw [← hi, ← hj]
    ring
  have hf : (∏ i : Fin N, (i.val.factorial:ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero i.val
  rw [schurTaylorWeight,Matrix.det_vandermonde]
  simp_rw [he]
  rw [hdim,div_mul_cancel₀ _ hf]

private theorem norm_binomial_det_le (k : Fin N → ℕ) :
    ‖(Matrix.of fun i j : Fin N => ((k j).choose i.val:ℂ)).det‖ ≤
      (N.factorial:ℝ) * ∏ j : Fin N, (2:ℝ)^k j := by
  rw [Matrix.det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ •
      ∏ i : Fin N, (Matrix.of fun a b : Fin N => ((k b).choose a.val:ℂ)) (σ i) i‖
    ≤ ∑ σ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign σ •
      ∏ i : Fin N, (Matrix.of fun a b : Fin N => ((k b).choose a.val:ℂ)) (σ i) i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin N), ∏ i : Fin N, (2:ℝ)^k i := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Units.smul_def,zsmul_eq_mul,norm_mul,norm_prod]
      have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖=1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs,one_mul]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      simpa only [Matrix.of_apply,Complex.norm_natCast] using
        (show ((k i).choose (σ i).val:ℝ) ≤ (2:ℝ)^k i from by exact_mod_cast Nat.choose_le_two_pow _ _)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
      nsmul_eq_mul]

theorem norm_schurTaylorWeight_le (s : SchurPartition N) :
    ‖schurTaylorWeight s‖ ≤
      ((N.factorial:ℝ) * ∏ i : Fin N, (i.val.factorial:ℝ)) *
        ∏ i : Fin N, (2:ℝ)^schurExponent s i / ((schurExponent s i).factorial:ℝ) := by
  rw [schurTaylorWeight, ← factorials_mul_binomial_det, norm_div,norm_mul,norm_prod,norm_prod]
  simp only [Complex.norm_natCast]
  rw [Finset.prod_div_distrib]
  have hf : 0 < ∏ i : Fin N, ((schurExponent s i).factorial:ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (schurExponent s i)
  apply (div_le_iff₀ hf).2
  rw [mul_assoc, div_mul_cancel₀ _ hf.ne']
  calc (∏ i : Fin N, (i.val.factorial:ℝ)) *
      ‖(Matrix.of fun i j : Fin N => ((schurExponent s j).choose i.val:ℂ)).det‖
    ≤ (∏ i : Fin N, (i.val.factorial:ℝ)) *
        ((N.factorial:ℝ) * ∏ j : Fin N, (2:ℝ)^schurExponent s j) :=
      mul_le_mul_of_nonneg_left (norm_binomial_det_le _) (by positivity)
    _ = _ := by ring

/-- The factorial majorant converges at every finite radius. -/
theorem summable_schurTaylor_majorant (T : ℝ) (hT : 0≤T) :
    Summable (fun s : SchurPartition N => ‖schurTaylorWeight s‖ * T^(∑ i, s.val i)) := by
  let C : ℝ := (N.factorial:ℝ) * ∏ i : Fin N, (i.val.factorial:ℝ)
  let R : ℝ := 2*(1+T)
  have hR : 0≤R := by positivity
  have hs := (TruthMines.Core.Analysis.summable_norm_prod_and_tsum
    (fun (_ : Fin N) (r : ℕ) => R^r / (r.factorial:ℝ))
    (fun _ => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤R^_ / (Nat.factorial _:ℝ))]
        using Real.summable_pow_div_factorial R)).1
  have hs' : Summable (fun k : Fin N → ℕ => ∏ i, R^(k i) / ((k i).factorial:ℝ)) := by
    refine hs.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((hs'.comp_injective schurExponent_injective).mul_left C)
  intro s
  have hm : (∑ i, s.val i) ≤ ∑ i, schurExponent s i := by rw [sum_schurExponent]; omega
  have hpow : T^(∑ i, s.val i) ≤ (1+T)^(∑ i, schurExponent s i) :=
    (pow_le_pow_left₀ hT (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) hm)
  calc ‖schurTaylorWeight s‖ * T^(∑ i, s.val i)
    ≤ (C * ∏ i : Fin N, (2:ℝ)^schurExponent s i / ((schurExponent s i).factorial:ℝ)) *
      (1+T)^(∑ i, schurExponent s i) :=
      mul_le_mul (norm_schurTaylorWeight_le s) hpow (by positivity) (by positivity)
    _ = C * ∏ i : Fin N, R^schurExponent s i / ((schurExponent s i).factorial:ℝ) := by
      dsimp [R]
      simp_rw [mul_pow,Finset.prod_div_distrib,Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      ring

private def shiftedExpCoeff (t : ℂ) (d r : ℕ) : ℂ :=
  (t^d)⁻¹ * (r.descFactorial d : ℂ) * (t^r / (r.factorial:ℂ))

private theorem shiftedExpCoeff_zero {t : ℂ} {d r : ℕ} (h : r<d) :
    shiftedExpCoeff t d r = 0 := by
  simp [shiftedExpCoeff, Nat.descFactorial_of_lt h]

private theorem shiftedExpCoeff_add {t : ℂ} (ht : t≠0) (d r : ℕ) :
    shiftedExpCoeff t d (r+d) = t^r / (r.factorial:ℂ) := by
  have hf : (r.factorial:ℂ)*((r+d).descFactorial d:ℂ) = ((r+d).factorial:ℂ) := by
    exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (n:=r+d) (k:=d) (by omega))
  have hd : ((r+d).descFactorial d:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : d≤r+d)).ne'
  rw [shiftedExpCoeff,pow_add, ← hf]
  field_simp [ht, hd, show (r.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero r]

private theorem shiftedExp_series {t : ℂ} (ht : t≠0) (z : ℂ) (d : ℕ) :
    HasSum (fun r => z^r * shiftedExpCoeff t d r) (z^d * Complex.exp (t*z)) ∧
      Summable (fun r => ‖z^r * shiftedExpCoeff t d r‖) := by
  have hterm (r : ℕ) : z^(r+d) * shiftedExpCoeff t d (r+d) =
      z^d * ((t*z)^r / (r.factorial:ℂ)) := by
    rw [shiftedExpCoeff_add ht, pow_add, mul_pow]
    ring
  have hh : HasSum (fun r : ℕ => z^(r+d) * shiftedExpCoeff t d (r+d))
      (z^d * Complex.exp (t*z)) := by
    simp_rw [hterm]
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (t*z)).mul_left (z^d)
  have hzero : ∑ r ∈ Finset.range d, z^r * shiftedExpCoeff t d r = 0 :=
    Finset.sum_eq_zero fun r hr => by rw [shiftedExpCoeff_zero (Finset.mem_range.mp hr),mul_zero]
  have hfull : HasSum (fun r : ℕ => z^r * shiftedExpCoeff t d r)
      (z^d * Complex.exp (t*z)) := by
    have h := HasSum.sum_range_add
      (f := fun r : ℕ => z^r * shiftedExpCoeff t d r) (k := d) hh
    simpa only [hzero,zero_add] using h
  have hs : Summable (fun r : ℕ => ‖z^(r+d) * shiftedExpCoeff t d (r+d)‖) := by
    simp_rw [hterm,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    exact (Real.summable_pow_div_factorial ‖t*z‖).mul_left _
  have hs' := HasSum.sum_range_add
    (f := fun r : ℕ => ‖z^r * shiftedExpCoeff t d r‖) (k := d) hs.hasSum
  exact ⟨hfull, hs'.summable⟩

private theorem descent_rev (i : Fin N) : descentExponents (Fin.revPerm i) = i.val := by
  simp only [descentExponents, Fin.revPerm_apply, Fin.val_rev]
  omega

private theorem det_shiftedExpCoeff {t : ℂ} (ht : t≠0) (s : SchurPartition N) :
    (Matrix.of fun i j : Fin N =>
      shiftedExpCoeff t (descentExponents i) (s.val j + descentExponents j)).det =
      t^(∑ i, s.val i) * schurTaylorWeight s := by
  let k (j : Fin N) := s.val j + descentExponents j
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j =>
    ((k j).descFactorial (descentExponents i):ℂ)
  have hM : (Matrix.of fun i j : Fin N => shiftedExpCoeff t (descentExponents i) (k j)) =
      (diagonal (fun i => (t^descentExponents i)⁻¹) * M) *
        diagonal (fun j => t^(k j)/(k j).factorial) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  have hv : M.det = (Matrix.vandermonde fun i => (schurExponent s i:ℂ)).det := by
    rw [← Matrix.det_reindex_self Fin.revPerm M]
    have hr : Matrix.reindex Fin.revPerm Fin.revPerm M =
        (Matrix.of fun i j : Fin N => (descPochhammer ℂ i.val).eval (schurExponent s j:ℂ)) := by
      ext i j
      simp only [M,Matrix.reindex_apply,Fin.revPerm_symm,Matrix.submatrix_apply,Matrix.of_apply,descent_rev,
        descPochhammer_eval_eq_descFactorial, k, schurExponent]
    rw [hr, ← Matrix.det_transpose]
    exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i : Fin N => (schurExponent s i:ℂ)) (fun i => descPochhammer ℂ i.val)
      (fun i => descPochhammer_natDegree ℂ i.val) (fun i => monic_descPochhammer ℂ i.val)).symm
  have hf : (∏ i : Fin N, ((k i).factorial:ℂ)) =
      ∏ i : Fin N, ((schurExponent s i).factorial:ℂ) :=
    schur_degree_factorials s
  change (Matrix.of fun i j : Fin N => shiftedExpCoeff t (descentExponents i) (k j)).det = _
  rw [hM,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,hv,
    Finset.prod_inv_distrib,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum,hf,schurTaylorWeight]
  have hk : (∑ i, k i) = (∑ i, s.val i) + ∑ i : Fin N, descentExponents i := by
    simp only [k,Finset.sum_add_distrib]
  rw [hk,pow_add]
  have ht' : t^(∑ i : Fin N, descentExponents i)≠0 := pow_ne_zero _ ht
  field_simp [ht']

private theorem exp_schur_injective (t : ℂ) (ht : t≠0) (z : Fin N → ℂ)
    (hz : Function.Injective z) :
    HasSum (fun s : SchurPartition N => t^(∑ i,s.val i) * schurTaylorWeight s *
      MvPolynomial.eval z (schurPolynomial s)) (Complex.exp (t*∑ i,z i)) := by
  classical
  let d (i : Fin N) := descentExponents i
  let e := schurToStrictAntiEquiv N
  let Δ := MvPolynomial.eval z (polynomialAlternant (0 : Fin N → ℕ))
  have hΔ : Δ≠0 := by
    dsimp only [Δ]
    rw [eval_polynomialAlternant_zero_eq_sign_vandermonde]
    apply mul_ne_zero
    · rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n:=N))) with h | h <;> simp [h]
    · exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hb := TruthMines.Core.LinearAlgebra.infinite_cauchy_binet
    (fun i r => z i^r) (fun j r => shiftedExpCoeff t (d j) r)
    (fun i j => (shiftedExp_series ht (z i) (d j)).2)
  have hleft : (Matrix.of fun i j : Fin N => ∑' r, z i^r * shiftedExpCoeff t (d j) r).det =
      Δ * Complex.exp (t*∑ i,z i) := by
    have he (i j : Fin N) := (shiftedExp_series ht (z i) (d j)).1.tsum_eq
    simp_rw [he]
    have hm : (Matrix.of fun i j : Fin N => z i^(d j)*Complex.exp (t*z i)) =
        diagonal (fun i => Complex.exp (t*z i)) *
          (Matrix.of fun i j : Fin N => z i^d j) := by
      ext i j
      rw [diagonal_mul]
      exact mul_comm _ _
    rw [hm,det_mul,det_diagonal,← Complex.exp_sum,← Finset.mul_sum]
    have hD : (Matrix.of fun i j : Fin N => z i^d j).det = Δ := by
      simp only [Δ,eval_polynomialAlternant_eq_det,Pi.zero_apply,zero_add,d]
    rw [hD,mul_comm]
  have hh (s : SchurPartition N) :
      (Matrix.of fun i j : Fin N => z i^(e s).val j).det *
        (Matrix.of fun i j : Fin N => shiftedExpCoeff t (d i) ((e s).val j)).det =
      Δ * (t^(∑ i,s.val i) * schurTaylorWeight s * MvPolynomial.eval z (schurPolynomial s)) := by
    change (Matrix.of fun i j : Fin N => z i^(s.val j+descentExponents j)).det *
      (Matrix.of fun i j : Fin N => shiftedExpCoeff t (descentExponents i) (s.val j+descentExponents j)).det = _
    rw [← eval_polynomialAlternant_eq_det,det_shiftedExpCoeff ht]
    have h := congrArg (MvPolynomial.eval z) (schurPolynomial_bialternant s)
    rw [map_mul] at h
    rw [h]
    ring
  have h := e.hasSum_iff.mpr hb.1
  change HasSum (fun s : SchurPartition N =>
    (Matrix.of fun i j : Fin N => z i^(e s).val j).det *
      (Matrix.of fun i j : Fin N => shiftedExpCoeff t (d i) ((e s).val j)).det) _ at h
  simp_rw [hh,hleft] at h
  have ha := h.mul_left Δ⁻¹
  simpa only [← mul_assoc,inv_mul_cancel₀ hΔ,one_mul] using ha

private theorem schurTaylor_polydisk_bound (t : ℂ) {r R : ℝ}
    (hr : 0≤r) (hR : r<R) :
    ∃ C ≥ 0, ∀ (s : SchurPartition N) (z : Fin N → ℂ),
      (∀ i, ‖z i‖≤r) →
      ‖t^(∑ i,s.val i) * schurTaylorWeight s * MvPolynomial.eval z (schurPolynomial s)‖ ≤
        C * (‖schurTaylorWeight s‖ * (‖t‖*R)^(∑ i,s.val i)) := by
  obtain ⟨C,hC,hb⟩ := schur_uniform_bound (n:=N) hr hR
  refine ⟨C,hC,fun s z hz => ?_⟩
  simp only [norm_mul,norm_pow]
  calc ‖t‖^(∑ i,s.val i) * ‖schurTaylorWeight s‖ *
      ‖MvPolynomial.eval z (schurPolynomial s)‖
    ≤ ‖t‖^(∑ i,s.val i) * ‖schurTaylorWeight s‖ * (C * R^(∑ i,s.val i)) :=
      mul_le_mul_of_nonneg_left (hb s z hz) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The exact ordinary Schur exponential expansion at arbitrary complex
diagonal entries, including all collisions. -/
theorem hasSum_exp_schur (t : ℂ) (ht : t≠0) (z : Fin N → ℂ) :
    HasSum (fun s : SchurPartition N => t^(∑ i,s.val i) * schurTaylorWeight s *
      MvPolynomial.eval z (schurPolynomial s)) (Complex.exp (t*∑ i,z i)) := by
  let r : ℝ := ∑ i, ‖z i‖
  have hr : 0≤r := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hz (i : Fin N) : ‖z i‖≤r := Finset.single_le_sum (fun j _ => norm_nonneg (z j))
    (Finset.mem_univ i)
  obtain ⟨xm,hinj,hxm,hxt⟩ := exists_injective_approx z hz (show r<r+1 by linarith)
  obtain ⟨C,hC,hb⟩ := schurTaylor_polydisk_bound (N:=N) t
    (show 0≤r+1 by linarith) (show r+1<r+2 by linarith)
  let F (s : SchurPartition N) (w : Fin N → ℂ) :=
    t^(∑ i,s.val i) * schurTaylorWeight s * MvPolynomial.eval w (schurPolynomial s)
  let M (s : SchurPartition N) := C * (‖schurTaylorWeight s‖ * (‖t‖*(r+2))^(∑ i,s.val i))
  have hM : Summable M := (summable_schurTaylor_majorant _ (by positivity)).mul_left C
  have hsum : Summable (fun s : SchurPartition N => ‖F s z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun s => hb s z fun i => (hz i).trans (by linarith)) hM
  have hL : Tendsto (fun m => ∑' s : SchurPartition N, F s (xm m))
      atTop (𝓝 (∑' s : SchurPartition N, F s z)) := by
    apply tendsto_tsum_of_dominated_convergence hM
    · intro s
      exact tendsto_const_nhds.mul (((MvPolynomial.continuous_eval (schurPolynomial s)).tendsto z).comp hxt)
    · exact Filter.Eventually.of_forall fun m s => hb s (xm m) (hxm m)
  have hseq (m : ℕ) : (∑' s : SchurPartition N, F s (xm m)) =
      Complex.exp (t*∑ i,xm m i) := (exp_schur_injective t ht _ (hinj m)).tsum_eq
  have hR : Tendsto (fun m => Complex.exp (t*∑ i,xm m i)) atTop (𝓝 (Complex.exp (t*∑ i,z i))) :=
    (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hxt) i))
  have hh := tendsto_nhds_unique hL (hR.congr fun m => (hseq m).symm)
  exact hh ▸ hsum.of_norm.hasSum

/-- The exponential of the actual matrix trace, without assuming the
matrix is diagonalizable or normal. -/
theorem hasSum_exp_matrixSchur (hN : 0<N) (t : ℂ) (ht : t≠0)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    HasSum (fun s : SchurPartition N => t^(∑ i,s.val i) * schurTaylorWeight s * matrixSchur s A)
      (Complex.exp (t*A.trace)) := by
  obtain ⟨z,hz⟩ := exists_charpoly_diagonal A
  simpa only [matrixSchur_eq_eval_of_charpoly hN _ hz,trace_eq_sum_of_charpoly_diagonal hz]
    using hasSum_exp_schur t ht z

open scoped Matrix.Norms.L2Operator in
/-- Uniform factorial domination on every bounded family of genuine
complex matrices. No continuous choice of eigenvalues is used. -/
theorem matrixSchur_taylor_bound (hN : 0<N) (t : ℂ) {r R : ℝ}
    (hr : 0≤r) (hR : r<R) :
    ∃ C ≥ 0, ∀ (s : SchurPartition N) (A : Matrix (Fin N) (Fin N) ℂ),
      ‖A‖≤r →
      ‖t^(∑ i,s.val i) * schurTaylorWeight s * matrixSchur s A‖ ≤
        C * (‖schurTaylorWeight s‖ * (‖t‖*R)^(∑ i,s.val i)) := by
  obtain ⟨C,hC,hb⟩ := schurTaylor_polydisk_bound (N:=N) t hr hR
  refine ⟨C,hC,fun s A hA => ?_⟩
  obtain ⟨z,hz⟩ := exists_charpoly_diagonal A
  rw [matrixSchur_eq_eval_of_charpoly hN s hz]
  exact hb s z fun i => (charpoly_diagonal_norm_le hz i).trans hA

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
