-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.HigherRankBeyondEndoscopy.GlobalDecomposition
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.PrimeCoefficients
public import TruthMines.Core.NumberTheory.Arith.Prime.Summable
public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind
public import TruthMines.Core.Analysis.FiniteProductSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Fintype.Option

/-! # The all-rank global averaged monogenic ideal-zeta series -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.HigherRankBeyondEndoscopy

open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local

open NumberField Polynomial IsDedekindDomain UniqueFactorizationMonoid Function Filter
open scoped BigOperators Classical Polynomial Topology
open TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K]

/-- The global average in the formal statement, before analytic weighting. -/
def globalAverage (K : Type) [Field K] [NumberField K] (n : ℕ) (c : 𝓞 K)
    (rep : ∀ m : Ideal (𝓞 K), (𝓞 K ⧸ m) → 𝓞 K) (m : Ideal (𝓞 K)) : ℂ :=
  ((m.absNorm : ℂ) ^ (n - 1))⁻¹ *
    ∑' α : Fin (n - 1) → (𝓞 K ⧸ m),
      (globalReducedIdealCoeff K n (fun i => rep m (α i)) c m : ℂ)

set_option maxHeartbeats 800000 in
theorem globalAverage_eq_prod (n : ℕ) (c : 𝓞 K)
    (rep : ∀ m : Ideal (𝓞 K), (𝓞 K ⧸ m) → 𝓞 K)
    (hrep : ∀ m x, Ideal.Quotient.mk m (rep m x) = x)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    globalAverage K n c rep m =
      ∏ v ∈ (idealExponents m).support, averagedPrimeCoeff n c v (idealExponents m v) := by
  let e := idealExponents m
  let B := ∀ v : e.support, Fin (n - 1) →
    (PrimeDVR v.1 ⧸ IsLocalRing.maximalIdeal (PrimeDVR v.1) ^ e v.1)
  let E : (Fin (n - 1) → (𝓞 K ⧸ m)) ≃ B := residueTupleEquiv hm (n - 1)
  let A (v : e.support) (α : Fin (n - 1) →
      PrimeDVR v.1 ⧸ IsLocalRing.maximalIdeal (PrimeDVR v.1) ^ e v.1) : ℂ :=
    localReducedIdealCoeff (PrimeDVR v.1) n (fun i => primeRep v.1 (e v.1) (α i))
      (algebraMap (𝓞 K) (PrimeDVR v.1) c) (e v.1)
  have hmod : ∀ (α : Fin (n - 1) → (𝓞 K ⧸ m)) (v : e.support),
      localReducedIdealCoeff (PrimeDVR v.1) n
        (fun i => algebraMap (𝓞 K) (PrimeDVR v.1) (rep m (α i)))
        (algebraMap (𝓞 K) (PrimeDVR v.1) c) (e v.1) =
      localReducedIdealCoeff (PrimeDVR v.1) n (fun i => primeRep v.1 (e v.1) (E α v i))
        (algebraMap (𝓞 K) (PrimeDVR v.1) c) (e v.1) := by
    intro α v
    apply localReducedIdealCoeff_congr_mod n (e v.1)
    · intro i
      rw [primeRep_mk, ← residueCRT_mk hm, hrep]
      rfl
    · rfl
  have hnorm : (m.absNorm : ℂ) ^ (n - 1) =
      ∏ v : e.support, (v.1.asIdeal.absNorm : ℂ) ^ ((n - 1) * e v.1) := by
    rw [← idealFromExponents_exponents hm, idealFromExponents_norm, Nat.cast_prod, ← Finset.prod_pow]
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm]
  have : Finite (𝓞 K ⧸ m) := Ring.HasFiniteQuotients.finiteQuotient hm
  let := Fintype.ofFinite (𝓞 K ⧸ m)
  let (v : e.support) := Fintype.ofFinite
    (PrimeDVR v.1 ⧸ IsLocalRing.maximalIdeal (PrimeDVR v.1) ^ e v.1)
  unfold globalAverage
  simp_rw [globalReducedIdealCoeff_eq_prod n _ c hm, Int.cast_prod]
  have hsum : (∑' α : Fin (n - 1) → (𝓞 K ⧸ m),
      ∏ v ∈ e.support, (localReducedIdealCoeff (PrimeDVR v) n
        (fun i => algebraMap (𝓞 K) (PrimeDVR v) (rep m (α i)))
        (algebraMap (𝓞 K) (PrimeDVR v) c) (e v) : ℂ)) =
      ∏ v : e.support, ∑' α, A v α := by
    simp_rw [← Finset.prod_coe_sort e.support]
    trans ∑' α : Fin (n - 1) → (𝓞 K ⧸ m), ∏ v : e.support, A v (E α v)
    · exact tsum_congr fun α => Finset.prod_congr rfl fun v _ => congrArg Int.cast (hmod α v)
    calc
      _ = ∑' b : B, ∏ v, A v (b v) := E.tsum_eq (fun b : B => ∏ v, A v (b v))
      _ = _ := by
        rw [tsum_fintype]
        simp_rw [tsum_fintype]
        exact (Fintype.prod_sum A).symm
  rw [hsum, hnorm, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ v : e.support, averagedPrimeCoeff n c v.1 (e v.1) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      unfold averagedPrimeCoeff averagedLocalReducedIdealCoeff
      rw [primeDVR_residueCard]
    _ = _ := Finset.prod_coe_sort e.support (fun v => averagedPrimeCoeff n c v (e v))

end TruthMines.Results.HigherRankBeyondEndoscopy
