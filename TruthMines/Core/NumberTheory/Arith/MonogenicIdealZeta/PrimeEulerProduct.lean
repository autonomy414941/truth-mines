-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.LocalIdealZeta
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.PrimeCoefficients
public import Mathlib.NumberTheory.NumberField.DedekindZeta
import TruthMines.Core.NumberTheory.Arith.Artin.DedekindNonvanishing
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Analytic evaluation of the averaged monogenic prime series and its Euler product -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open TruthMines.Core.Combinatorics.GaussianBinomial
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory
open NumberField Polynomial IsDedekindDomain UniqueFactorizationMonoid Function Filter
open scoped BigOperators Classical Polynomial Topology

variable {K : Type} [Field K] [NumberField K]

/-- The actual Dirichlet term of each averaged prime-power series. -/
def primeSeriesTerm (n : ℕ) (c : 𝓞 K) (z : ℂ) (v : FinPlace K) (k : ℕ) : ℂ :=
  averagedPrimeCoeff n c v k * (v.asIdeal.absNorm : ℂ) ^ (-(k : ℂ) * z)

def primeFactorValue (n : ℕ) (c : 𝓞 K) (z : ℂ) (v : FinPlace K) : ℂ :=
  (∏ j ∈ Finset.Icc 2 n,
      (1 - (v.asIdeal.absNorm : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
      (1 - (v.asIdeal.absNorm : ℂ) ^ (-((j : ℂ) * z)))) *
    qBinom (multiplicity v.asIdeal (Ideal.span {c})) (n - 1)
      ((v.asIdeal.absNorm : ℂ) ^ (-z))

theorem primeSeries_hasSum {n : ℕ} (hn : 2 ≤ n) {c : 𝓞 K} (hc : c ≠ 0)
    {z : ℂ} (hz : 0 < z.re) (v : FinPlace K) :
    HasSum (primeSeriesTerm n c z v) (primeFactorValue n c z v) := by
  have hc' : algebraMap (𝓞 K) (PrimeDVR v) c ≠ 0 :=
    by simpa only [map_zero] using (IsLocalization.injective (PrimeDVR v) v.asIdeal.primeCompl_le_nonZeroDivisors).ne hc
  have h := localAveragedReducedIdealZeta_hasSum (PrimeDVR v) hn hc'
    (primeRep v) (primeRep_mk v) z hz
  change HasSum (fun k => averagedPrimeCoeff n c v k * (v.asIdeal.absNorm : ℂ) ^ (-(k : ℂ) * z)) _
  simpa only [averagedPrimeCoeff, averagedLocalReducedIdealCoeff, primeFactorValue,
    primeDVR_residueCard, primeDVR_det_multiplicity v hc] using h

theorem primeFactor_hasProd {n : ℕ} (_hn : 2 ≤ n) {c : 𝓞 K} (hc : c ≠ 0)
    {z : ℂ} (hz : (1 : ℝ) / 2 < z.re) :
    HasProd (primeFactorValue n c z)
      ((∏ j ∈ Finset.Icc 2 n, NumberField.dedekindZeta K ((j : ℂ) * z) /
        NumberField.dedekindZeta K ((((j - 1 : ℕ) : ℂ) * z) + 1)) *
        ∏' v : FinPlace K, qBinom (multiplicity v.asIdeal (Ideal.span {c})) (n - 1)
          ((v.asIdeal.absNorm : ℂ) ^ (-z))) := by
  have hre1 (j : ℕ) (hj : j ∈ Finset.Icc 2 n) : 1 < ((j : ℂ) * z).re := by
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    nlinarith
  have hre2 (j : ℕ) (hj : j ∈ Finset.Icc 2 n) : 1 < ((((j - 1 : ℕ) : ℂ) * z) + 1).re := by
    have hj' : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast
      (show 1 ≤ j - 1 by have := (Finset.mem_Icc.mp hj).1; omega)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    nlinarith
  have H (j : ℕ) (hj : j ∈ Finset.Icc 2 n) :
      HasProd (fun v : FinPlace K =>
        (1 - (v.asIdeal.absNorm : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
        (1 - (v.asIdeal.absNorm : ℂ) ^ (-((j : ℂ) * z))))
        (NumberField.dedekindZeta K ((j : ℂ) * z) /
          NumberField.dedekindZeta K ((((j - 1 : ℕ) : ℂ) * z) + 1)) := by
    refine ((Artin.Dedekind.euler K (hre1 j hj)).div₀
      (Artin.Dedekind.euler K (hre2 j hj)) (Artin.Dedekind.dedekindZeta_ne_zero_right (hre2 j hj))).congr_fun ?_
    intro v
    simp [Artin.Dedekind.weight, div_eq_mul_inv, mul_comm]
  let bad := (idealExponents (Ideal.span {c})).support
  let Q (v : FinPlace K) := qBinom (multiplicity v.asIdeal (Ideal.span {c})) (n - 1)
    ((v.asIdeal.absNorm : ℂ) ^ (-z))
  have HQ : Multipliable Q := multipliable_of_ne_finset_one (s := bad) fun v hv => by
    have hzero := Finsupp.notMem_support_iff.mp hv
    unfold Q
    rw [← idealExponents_apply (Ideal.span_singleton_eq_bot.not.mpr hc), hzero, qBinom_zero_left]
  exact (hasProd_prod H).mul HQ.hasProd

theorem ideal_weight_eq_prod (e : FinPlace K →₀ ℕ) (z : ℂ) :
    ((idealFromExponents e).absNorm : ℂ) ^ (-z) =
      ∏ v ∈ e.support, (v.asIdeal.absNorm : ℂ) ^ (-(e v : ℂ) * z) := by
  rw [idealFromExponents_norm, Nat.cast_prod]
  have H (s : Finset (FinPlace K)) :
      (∏ v ∈ s, ((v.asIdeal.absNorm ^ e v : ℕ) : ℂ)) ^ (-z) =
        ∏ v ∈ s, (v.asIdeal.absNorm : ℂ) ^ (-(e v : ℂ) * z) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv, ← Nat.cast_prod,
        Complex.natCast_mul_natCast_cpow, Nat.cast_prod, ih, Nat.cast_pow,
        ← Complex.natCast_cpow_natCast_mul]
      congr 2
      ring
  exact H e.support

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
