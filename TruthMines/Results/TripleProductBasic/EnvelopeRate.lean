/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.BudgetInvariant

/-!
# Uniform geometric margin and the budget at nonnegative degree
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

open Filter Topology

@[expose] public def Rate (P : Parameters) (R t : ℝ) : Prop :=
  ‖P.X‖ * R ^ 3 ≤ t ^ 16 ∧ (∀ i, ‖P.Y i‖ * R ≤ t ^ 16) ∧
  ∀ i, ‖P.Z (rootQ v) i‖ * R ^ 2 ≤ t ^ 16

variable {v} {P : Parameters} {R t : ℝ}

public lemma rate_exists (hX : ‖P.X‖ * R ^ 3 < 1)
    (hY : ∀ i, ‖P.Y i‖ * R < 1) (hZ : ∀ i, ‖P.Z (rootQ v) i‖ * R ^ 2 < 1) :
    ∃ t, 0 < t ∧ t < 1 ∧ Rate v P R t := by
  have he (a : ℝ) (ha : a < 1) : ∀ᶠ t : ℝ in 𝓝[<] 1, a ≤ t ^ 16 := by
    have hc : Continuous (fun t : ℝ => t ^ 16) := continuous_id.pow 16
    exact ((hc.continuousWithinAt (s := Set.Iio 1) (x := 1)).eventually
      (le_mem_nhds (by simpa using ha : a < (1 : ℝ)^16)))
  have hy : ∀ᶠ t : ℝ in 𝓝[<] 1, ∀ i, ‖P.Y i‖ * R ≤ t ^ 16 :=
    eventually_all.mpr fun i => he _ (hY i)
  have hz : ∀ᶠ t : ℝ in 𝓝[<] 1, ∀ i, ‖P.Z (rootQ v) i‖ * R ^ 2 ≤ t ^ 16 :=
    eventually_all.mpr fun i => he _ (hZ i)
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t := (lt_mem_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds
  have hj : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  exact (ht.and (hj.and ((he _ hX).and (hy.and hz)))).exists

public lemma budget_small (hR : 0 < R) (ht : 0 < t) (hr : Rate v P R t)
    (x : Base) {p : ℤ} (hp : 0 ≤ p) :
    P.budget v R x p * rootQ v ^ (-(size x.T : ℤ)) ≤ (t^16) ^ (p.toNat + x.mass) := by
  have hs := root_pos v
  have he : P.budget v R x p * rootQ v ^ (-(size x.T : ℤ)) =
      (‖P.X‖ * R^3) ^ p.toNat *
      ∏ i, ((‖P.Y i‖*R)^x.κ i * (‖P.Z (rootQ v) i‖*R^2)^x.T i) := by
    have he (i) : ‖P.Z (rootQ v) i‖ * rootQ v * R ^ 2 =
        ‖P.Z (rootQ v) i‖ * R ^ 2 * rootQ v := by ring
    simp only [Parameters.budget,he,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,
      zpow_neg,zpow_natCast,size]
    conv_lhs => rw [← Int.toNat_of_nonneg hp,zpow_natCast,mul_pow]
    field_simp
  rw [he,pow_add,Base.mass,← prod_pow_eq_pow_sum]
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) hr.1 _) _
    (prod_nonneg fun _ _ => by positivity) (by positivity)
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hr.2.1 i) _)
    (pow_le_pow_left₀ (by positivity) (hr.2.2 i) _) (by positivity) (by positivity)

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
