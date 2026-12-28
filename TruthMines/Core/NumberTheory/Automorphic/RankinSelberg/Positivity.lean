module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Multiset.Bind
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TruthMines.Core.NumberTheory.Arith.Place.Defs

/-! # Coefficients of unramified Rankin–Selberg Euler products

At each unramified finite place the input is the two actual multisets of
Satake eigenvalues, with their multiplicities; no bound on their norms is
assumed. This file does not assert that arbitrary local data are automorphic.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ComplexOrder
open NumberField

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

/-- The formal geometric series attached to a Satake eigenvalue product. -/
def geometric (z : ℂ) : PowerSeries ℂ := PowerSeries.mk fun n => z ^ n

@[simp] theorem coeff_geometric (z : ℂ) (n : ℕ) :
    PowerSeries.coeff n (geometric z) = z ^ n := PowerSeries.coeff_mk _ _

/-- This is the reciprocal of the actual degree-one Euler denominator. -/
theorem geometric_mul_denominator (z : ℂ) :
    geometric z * (1 - PowerSeries.C z * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale z) (PowerSeries.mk_one_mul_one_sub_eq_one (S := ℂ))
  simpa [PowerSeries.rescale_mk, PowerSeries.rescale_X, geometric, Pi.one_def] using h

/-- A product contains every pair of eigenvalues, including repeated pairs. -/
def eigenProducts (a b : Multiset ℂ) : Multiset ℂ :=
  ((a ×ˢ b) : Multiset (ℂ × ℂ)).map fun p => p.1 * star p.2

/-- Reciprocal Euler factor for the pair of local multisets. -/
def eulerSeries (a b : Multiset ℂ) : PowerSeries ℂ :=
  ((eigenProducts a b).map geometric).prod

/-- The matrix of genuine coefficients, indexed by any family of Satake data. -/
def localMatrix {ι : Type*} (a : ι → Multiset ℂ) (k : ℕ) : Matrix ι ι ℂ :=
  fun i j => PowerSeries.coeff k (eulerSeries (a i) (a j))

@[simp] private theorem constant_geometric (z : ℂ) :
    PowerSeries.constantCoeff (geometric z) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geometric, pow_zero]

private theorem product_mul_polynomial (s : Multiset ℂ) :
    (s.map geometric).prod *
      (((s.map fun z => (1 : Polynomial ℂ) - Polynomial.C z * Polynomial.X).prod :
        Polynomial ℂ) : PowerSeries ℂ) = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
    rw [mul_mul_mul_comm, geometric_mul_denominator, one_mul, ih]

/-- The actual Satake Euler polynomial clears the reciprocal local series. -/
theorem eulerSeries_mul_polynomial (a b : Multiset ℂ) :
    eulerSeries a b *
      ((((eigenProducts a b).map fun z => (1 : Polynomial ℂ) - Polynomial.C z * Polynomial.X).prod :
        Polynomial ℂ) : PowerSeries ℂ) = 1 := product_mul_polynomial _

private theorem constant_product (s : Multiset ℂ) :
    PowerSeries.constantCoeff (s.map geometric).prod = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simpa only [Multiset.map_cons, Multiset.prod_cons, map_mul,
      constant_geometric, one_mul] using ih

@[simp] theorem constant_eulerSeries (a b : Multiset ℂ) :
    PowerSeries.constantCoeff (eulerSeries a b) = 1 := constant_product _

@[simp] theorem localMatrix_zero_apply {ι : Type*} (a : ι → Multiset ℂ) (i j : ι) :
    localMatrix a 0 i j = 1 := by
  simp [localMatrix, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The coefficient at a nonzero integral ideal, from its distinct prime places
and their actual multiplicities. All data at primes away from the ideal are ignored. -/
def idealMatrix {K ι : Type*} [Field K] [NumberField K]
    (a : ι → Arith.FinPlace K → Multiset ℂ) (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    Matrix ι ι ℂ := fun i j =>
  ∏ v ∈ (Ideal.finite_factors hI).toFinset,
    localMatrix (fun t => a t v) (multiplicity v.asIdeal I) i j

private theorem ones_posSemidef (ι : Type*) [Fintype ι] :
    (Matrix.of fun (_ _ : ι) => (1 : ℂ)).PosSemidef := by
  convert Matrix.posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℂ)) using 1
  ext i j
  simp [Matrix.vecMulVec]

private theorem prod_posSemidef {ι v : Type*} [Fintype ι] (s : Finset v)
    (m : v → Matrix ι ι ℂ) (hm : ∀ p ∈ s, (m p).PosSemidef) :
    (Matrix.of fun i j => ∏ p ∈ s, m p i j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ones_posSemidef ι
  | insert p s hp ih =>
    have h := (hm p (Finset.mem_insert_self p s)).hadamard
      (ih fun q hq => hm q (Finset.mem_insert_of_mem hq))
    simpa only [Finset.prod_insert hp, Matrix.hadamard, Matrix.of_apply] using h

private def shifted (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => z ^ (n + 1))

private theorem derivative_geometric (z : ℂ) :
    PowerSeries.derivative (geometric z) = shifted z * geometric z := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_geometric, PowerSeries.coeff_mul]
  calc
    z ^ (n + 1) * (n + 1 : ℂ) =
        ∑ _p ∈ Finset.antidiagonal n, z ^ (n + 1) := by simp [mul_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [shifted, PowerSeries.coeff_mk, coeff_geometric, ← pow_add]
      congr 1
      have h := Finset.mem_antidiagonal.mp hp
      omega

private theorem derivative_product (s : Multiset ℂ) :
    PowerSeries.derivative (s.map geometric).prod =
      (s.map shifted).sum * (s.map geometric).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Derivation.leibniz, smul_eq_mul, derivative_geometric, ih]
    ring

/-- The power trace of a local Satake multiset. -/
def powerTrace (a : Multiset ℂ) (n : ℕ) : ℂ := (a.map (· ^ n)).sum

@[simp] private theorem powerTrace_cons (x : ℂ) (a : Multiset ℂ) (n : ℕ) :
    powerTrace (x ::ₘ a) n = x ^ n + powerTrace a n := by simp [powerTrace]

private theorem trace_row (x : ℂ) (b : Multiset ℂ) (n : ℕ) :
    powerTrace (b.map fun y => x * star y) n = x ^ n * star (powerTrace b n) := by
  induction b using Multiset.induction_on with
  | empty => simp [powerTrace]
  | cons y b ih =>
    rw [Multiset.map_cons, powerTrace_cons, powerTrace_cons, star_add, mul_add, ih, mul_pow,
      star_pow]

/-- Power traces of the actual Hermitian pair eigenvalues factor. -/
theorem trace_eigenProducts (a b : Multiset ℂ) (n : ℕ) :
    powerTrace (eigenProducts a b) n = powerTrace a n * star (powerTrace b n) := by
  induction a using Multiset.induction_on with
  | empty => simp [eigenProducts, powerTrace]
  | cons x a ih =>
    have hs : eigenProducts (x ::ₘ a) b =
        (b.map fun y => x * star y) + eigenProducts a b := by
      simp only [eigenProducts, Multiset.cons_product, Multiset.map_add,
        Multiset.map_map, Function.comp_def]
    have ha (u v : Multiset ℂ) : powerTrace (u + v) n = powerTrace u n + powerTrace v n := by
      simp [powerTrace]
    rw [hs, ha, trace_row, ih, powerTrace_cons, add_mul]

private theorem coeff_shifted_sum (s : Multiset ℂ) (n : ℕ) :
    PowerSeries.coeff n (s.map shifted).sum = powerTrace s (n + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp [powerTrace]
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, map_add, shifted, PowerSeries.coeff_mk,
      powerTrace_cons] at ih ⊢
    rw [ih]

/-- Newton recurrence for the entries of the actual reciprocal Euler product. -/
theorem localMatrix_succ {ι : Type*} (a : ι → Multiset ℂ) (n : ℕ) (i j : ι) :
    localMatrix a (n + 1) i j * (n + 1 : ℂ) =
      ∑ m ∈ Finset.range (n + 1), (powerTrace (a i) (m + 1) * star (powerTrace (a j) (m + 1))) *
        localMatrix a (n - m) i j := by
  have h := congrArg (PowerSeries.coeff n) (derivative_product (eigenProducts (a i) (a j)))
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [coeff_shifted_sum, trace_eigenProducts, localMatrix, eulerSeries] using h

/-- Every coefficient of the unramified local Rankin–Selberg product is
a positive semidefinite matrix, with no bound on the eigenvalues. -/
theorem localMatrix_posSemidef {ι : Type*} [Fintype ι] (a : ι → Multiset ℂ) (k : ℕ) :
    (localMatrix a k).PosSemidef := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      convert ones_posSemidef ι using 1
      ext i j
      exact localMatrix_zero_apply a i j
    | succ n =>
      let v (m : ℕ) (i : ι) := powerTrace (a i) (m + 1)
      let M (m : ℕ) := Matrix.hadamard (Matrix.vecMulVec (v m) (star (v m))) (localMatrix a (n - m))
      let S := ∑ m ∈ Finset.range (n + 1), M m
      have hS : S.PosSemidef := Matrix.posSemidef_sum _ fun m _ =>
        (Matrix.posSemidef_vecMulVec_self_star (v m)).hadamard (ih (n - m) (by omega))
      have hEntry (i j : ι) : S i j = localMatrix a (n + 1) i j * (n + 1 : ℂ) := by
        simpa only [S, Matrix.sum_apply, M, Matrix.hadamard_apply, Matrix.vecMulVec,
          Matrix.of_apply, Pi.star_apply, v] using (localMatrix_succ a n i j).symm
      have hEq : localMatrix a (n + 1) = ((n : ℝ) + 1)⁻¹ • S := by
        ext i j
        rw [Matrix.smul_apply, hEntry, RCLike.real_smul_eq_coe_mul]
        push_cast
        have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        field_simp
      rw [hEq]
      exact hS.smul (show 0 ≤ ((n : ℝ) + 1)⁻¹ by positivity)

/-- Positive semidefiniteness of the unramified Rankin–Selberg coefficient
matrix at every nonzero integral ideal of a number field. -/
theorem idealMatrix_posSemidef {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (a : ι → Arith.FinPlace K → Multiset ℂ) (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    (idealMatrix a I hI).PosSemidef := by
  apply prod_posSemidef
  exact fun v _ => localMatrix_posSemidef _ _

private theorem entry_bound {ι : Type*} {M : Matrix ι ι ℂ} (h : M.PosSemidef) (i j : ι) :
    ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
  classical
  have hd := (h.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at hd
  change 0 ≤ M i i * M j j - M i j * M j i at hd
  have hre := (Complex.le_def.mp (sub_nonneg.mp hd)).1
  rw [← h.isHermitian.apply j i, Complex.star_def, Complex.mul_conj'] at hre
  have hi := (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).2.symm
  have hj := (Complex.nonneg_iff.mp (h.diag_nonneg (i := j))).2.symm
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  simpa [Complex.mul_re, hi, hj] using hre

/-- Two-family coefficient comparison at a nonzero integral ideal. -/
theorem norm_idealMatrix_sq_le {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (a : ι → Arith.FinPlace K → Multiset ℂ) (I : Ideal (𝓞 K)) (hI : I ≠ 0) (i j : ι) :
    ‖idealMatrix a I hI i j‖ ^ 2 ≤
      (idealMatrix a I hI i i).re * (idealMatrix a I hI j j).re :=
  entry_bound (idealMatrix_posSemidef a I hI) i j

/-- The coefficient at the unit ideal is one, even off the matrix diagonal. -/
@[simp] theorem idealMatrix_top_apply {K ι : Type*} [Field K] [NumberField K]
    (a : ι → Arith.FinPlace K → Multiset ℂ) (i j : ι) :
    idealMatrix a ⊤ top_ne_bot i j = 1 := by
  classical
  simp [idealMatrix]

/-- Weighted coefficient comparison for two vectors on a finite family. -/
theorem weighted_idealMatrix_sq_le {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (a : ι → Arith.FinPlace K → Multiset ℂ) (I : Ideal (𝓞 K)) (hI : I ≠ 0)
    (x y : ι → ℂ) :
    ‖dotProduct (star x) ((idealMatrix a I hI).mulVec y)‖ ^ 2 ≤
      (dotProduct (star x) ((idealMatrix a I hI).mulVec x)).re *
        (dotProduct (star y) ((idealMatrix a I hI).mulVec y)).re := by
  classical
  let B : Matrix ι (Fin 2) ℂ := Matrix.of fun i t => ![x i, y i] t
  let M := idealMatrix a I hI
  have h := (idealMatrix_posSemidef a I hI).conjTranspose_mul_mul_same B
  have hEntry (r t : Fin 2) :
      (B.conjTranspose * M * B) r t =
        dotProduct (star (fun i => B i r)) (M.mulVec fun i => B i t) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
  simpa only [hEntry, B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, M]
    using entry_bound h 0 1

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
