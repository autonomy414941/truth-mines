module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.Deriv
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoPrimitiveTwist
import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic continuation, functional equation, and root-number parity of weight-two cusp-form L-functions

For every level `N ≥ 1` and every native Mathlib weight-two cusp form `f : CuspForm (Gamma0 N) 2`,
this module packages and extends `ModularForm.Λ`, `ModularForm.L`, and
`WeightTwoPrimitiveTwist.normalizedCompletion` to establish:

1. **Absolute convergence on `Re(s) > 3/2`:** Combining Mathlib's mean-square cusp-form bound
   `CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le` with dyadic Cauchy–Schwarz yields
   `LSeriesSummable (weightTwoCoeffs f) s` and `LSeriesSummable (twist ψ (weightTwoCoeffs f)) s`
   for every `s` with `3 / 2 < s.re` and every Dirichlet character `ψ` (without requiring
   Ramanujan–Petersson or Hasse bounds).
2. **Entire continuation and agreement on `Re(s) > 3/2`:** Both `completedL f` and `analyticL f`
   (and their primitive Dirichlet twists `twistedCompletedL f ψ`, `twistedAnalyticL f ψ`) are
   entire on `ℂ` and agree with the corresponding `LSeries` on `{s : ℂ | 3 / 2 < s.re}` via the
   identity principle from `2 < s.re`.
3. **Fricke functional equation:** Specializing `WeightTwoPrimitiveTwist.normalizedCompletion`
   at conductor `q = 1` gives `completedL f s = (-ε) * N^(1 - s) * completedL f (2 - s)` and
   `normalizedCompletedL f (2 - s) = (-ε) * normalizedCompletedL f s` whenever
   `IsFrickeEigenform f ε` (`ε ∈ {1, -1}` and `frickeMate f = ε • f`, so the global root number is
   `w = -ε`).
4. **Root-number parity at `s = 1`:** For `f ≠ 0` with `IsFrickeEigenform f ε`,
   `analyticOrderAt (analyticL f) 1` is finite and satisfies
   `(-1 : ℂ) ^ (analyticOrderAt (analyticL f) 1).toNat = -ε`. In particular `ε = 1` (root number
   `-1`) forces `analyticL f 1 = 0`.
5. **Primitive Dirichlet twists:** For primitive `ψ : DirichletCharacter ℂ q` with `q.Coprime N`,
   we prove unit-modulus twisted root numbers, the conductor-normalized functional equation
   relating `ψ` and `ψ⁻¹`, and the quadratic twist root-number formula `w_ψ = (-ε) * ψ (-N)`
   with its parity theorem at `s = 1`.

No modularity theorem for elliptic curves is asserted here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoAnalyticL

open Complex Filter Set Topology UpperHalfPlane CongruenceSubgroup
open scoped BigOperators MatrixGroups ModularForm
open TruthMines.Core.NumberTheory.Automorphic.HeckeConverse
open TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoAdditiveTwist
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTwist
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTwist.FrickeCompanion
open TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoPrimitiveTwist.AnalyticCompletion

theorem hk2 : (0 : ℤ) < 2 := by norm_num

private theorem archimedeanFactor_analyticAt_one (D : ℕ) [NeZero D] :
    AnalyticAt ℂ
      (fun s : ℂ ↦ (D : ℂ) ^ (s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s) 1 := by
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re}) (fun s hs ↦ ?_)
    (hU.mem_nhds (by norm_num))
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (D : ℂ) ^ (z / 2)) s :=
    (differentiable_id.div_const 2).const_cpow (.inl hD) s
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) ^ (-z)) s :=
    differentiable_id.neg.const_cpow (.inl h2pi) s
  have h3 : DifferentiableAt ℂ Complex.Gamma s :=
    Complex.differentiableAt_Gamma s fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp at hre
      have hs_re : 0 < s.re := hs
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  exact ((h1.mul h2).mul h3).differentiableWithinAt

private theorem archimedeanFactor_one_ne_zero (D : ℕ) [NeZero D] :
    (D : ℂ) ^ ((1 : ℂ) / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1 ≠ 0 := by
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hD))
      (Complex.cpow_ne_zero_iff.mpr (.inl h2pi)))
    (by simp [Complex.Gamma_one])

private theorem isPrimitive_one_mod_one : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one]

/-- Parity of the order of vanishing at `s = 1` for a nonzero entire function `L` whose product
with a nonvanishing analytic factor satisfies `u (2 - s) * L (2 - s) = w * (u s * L s)` on a
neighborhood of `1`. -/
private theorem parity_of_local_reflection {L u : ℂ → ℂ} {w : ℂ}
    (hL : Differentiable ℂ L) (hL_ne : ∃ s : ℂ, L s ≠ 0)
    (hu : AnalyticAt ℂ u 1) (hu_ne : u 1 ≠ 0)
    (hfe : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ), u (2 - s) * L (2 - s) = w * (u s * L s)) :
    analyticOrderAt L 1 ≠ ⊤ ∧ (-1 : ℂ) ^ (analyticOrderAt L 1).toNat = w := by
  have hL_an : AnalyticOnNhd ℂ L Set.univ := hL.differentiableOn.analyticOnNhd isOpen_univ
  have hne_top : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    have hall : Set.EqOn L 0 Set.univ :=
      hL_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
        (Set.mem_univ (1 : ℂ)) (analyticOrderAt_eq_top.mp htop)
    obtain ⟨s, hs⟩ := hL_ne
    exact hs (hall (Set.mem_univ s))
  refine ⟨hne_top, ?_⟩
  let r : ℕ := (analyticOrderAt L 1).toNat
  have hr : analyticOrderAt L 1 = (r : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  have hord_prod : analyticOrderAt (u * L) 1 = (r : ℕ∞) := by
    rw [analyticOrderAt_mul hu (hL_an 1 (Set.mem_univ 1)),
      hu.analyticOrderAt_eq_zero.mpr hu_ne, zero_add, hr]
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ :=
    (hu.mul (hL_an 1 (Set.mem_univ 1))).analyticOrderAt_eq_natCast.mp hord_prod
  have hmap : Tendsto (fun s : ℂ ↦ (2 : ℂ) - s) (𝓝 1) (𝓝 1) := by
    have ht : Tendsto (fun s : ℂ ↦ (2 : ℂ) - s) (𝓝 1) (𝓝 ((2 : ℂ) - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    rwa [show (2 : ℂ) - 1 = 1 by norm_num] at ht
  have hcont_sub : ContinuousAt (fun s : ℂ ↦ g (2 - s)) 1 :=
    (show ContinuousAt g ((2 : ℂ) - 1) by
      simpa [show (2 : ℂ) - 1 = 1 by norm_num] using hg_an.continuousAt).comp
      (continuous_const.sub continuous_id).continuousAt
  have hev_punc : ∀ᶠ s : ℂ in 𝓝[≠] (1 : ℂ), (-1 : ℂ) ^ r * g (2 - s) = w * g s := by
    filter_upwards [hg_eq.filter_mono nhdsWithin_le_nhds,
      (hmap.eventually hg_eq).filter_mono nhdsWithin_le_nhds,
      hfe.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs1 hs2 hfs hne
    have h1 : u s * L s = (s - 1) ^ r * g s := by simpa [smul_eq_mul] using hs1
    have h2 : u (2 - s) * L (2 - s) = (2 - s - 1) ^ r * g (2 - s) := by
      simpa [smul_eq_mul] using hs2
    rw [h1, h2, show (2 : ℂ) - s - 1 = -(s - 1) by ring, neg_eq_neg_one_mul, mul_pow] at hfs
    apply mul_left_cancel₀ (pow_ne_zero r (sub_ne_zero.mpr hne))
    linear_combination hfs
  have htL : Tendsto (fun s : ℂ ↦ (-1 : ℂ) ^ r * g (2 - s)) (𝓝[≠] 1)
      (𝓝 ((-1 : ℂ) ^ r * g 1)) := by
    simpa [show (2 : ℂ) - 1 = 1 by norm_num] using
      (hcont_sub.tendsto.mono_left nhdsWithin_le_nhds).const_mul ((-1 : ℂ) ^ r)
  have htR : Tendsto (fun s : ℂ ↦ w * g s) (𝓝[≠] 1) (𝓝 (w * g 1)) :=
    (hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul w
  exact mul_right_cancel₀ hg_ne (tendsto_nhds_unique htL (htR.congr' (hev_punc.mono fun _ h ↦ h.symm)))

section Convergence

/-- Dyadic Cauchy–Schwarz turns a quadratic mean-square coefficient bound into absolute
`L`-series convergence on the open half-plane `3 / 2 < s.re`. -/
theorem lseriesSummable_of_mean_sq_bound {a : ℕ → ℂ}
    (hbound : ∃ C : ℝ, ∀ M : ℕ, ∑ n ∈ Finset.range M, ‖a n‖ ^ 2 ≤ C * (M : ℝ) ^ 2)
    {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) : LSeriesSummable a s := by
  obtain ⟨C₀, hC₀⟩ := hbound
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hC (M : ℕ) : ∑ n ∈ Finset.range M, ‖a n‖ ^ 2 ≤ C * (M : ℝ) ^ 2 :=
    (hC₀ M).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (sq_nonneg _))
  let σ : ℝ := s.re
  have hσ_pos : 0 < σ := by linarith
  let r : ℝ := (2 : ℝ) ^ ((3 / 2 : ℝ) - σ)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hblock (m : ℕ) :
      ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖LSeries.term a s n‖ ≤
        (2 * Real.sqrt C) * r ^ m := by
    have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hcard : ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).card : ℝ) = (2 ^ m : ℝ) := by
      have : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Ico, pow_succ]
        omega
      exact_mod_cast this
    have hterm : ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖LSeries.term a s n‖ ≤
        (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖a n‖) / (2 ^ m : ℝ) ^ σ := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_lo : 2 ^ m ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hn_lo
      rw [LSeries.term_of_ne_zero hn_pos.ne', norm_div, Complex.norm_natCast_cpow_of_pos hn_pos]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hpow_pos _)
        (Real.rpow_le_rpow hpow_pos.le (by exact_mod_cast hn_lo) hσ_pos.le)
    have hsq : (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖a n‖) ^ 2 ≤
        ((2 * Real.sqrt C) * (2 ^ m : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (2 ^ m) (2 ^ (m + 1)))
        (fun n ↦ ‖a n‖) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, hcard] at hcs
      have hsub : ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖a n‖ ^ 2 ≤
          ∑ n ∈ Finset.range (2 ^ (m + 1)), ‖a n‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
          (fun _ _ _ ↦ sq_nonneg _)
      have h2m1 : ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2 = 4 * (2 ^ m : ℝ) ^ 2 := by
        push_cast [pow_succ]; ring
      have h32 : ((2 ^ m : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (2 ^ m : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast ((2 ^ m : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hpow_pos.le]
        norm_num
      calc (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖a n‖) ^ 2
          ≤ (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖a n‖ ^ 2) * (2 ^ m : ℝ) := hcs
        _ ≤ (C * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) * (2 ^ m : ℝ) :=
            mul_le_mul_of_nonneg_right (hsub.trans (hC (2 ^ (m + 1)))) hpow_pos.le
        _ = 4 * C * (2 ^ m : ℝ) ^ 3 := by rw [h2m1]; ring
        _ = ((2 * Real.sqrt C) * (2 ^ m : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hC_nn, h32]; ring
    have hsum_le : ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖a n‖ ≤
        (2 * Real.sqrt C) * (2 ^ m : ℝ) ^ (3 / 2 : ℝ) :=
      le_of_sq_le_sq hsq (by positivity)
    have hpow_ratio : (2 ^ m : ℝ) ^ (3 / 2 : ℝ) / (2 ^ m : ℝ) ^ σ = r ^ m := by
      rw [← Real.rpow_sub hpow_pos, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_natCast r m]
      dsimp only [r]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    calc ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖LSeries.term a s n‖
        ≤ ((2 * Real.sqrt C) * (2 ^ m : ℝ) ^ (3 / 2 : ℝ)) / (2 ^ m : ℝ) ^ σ :=
          hterm.trans (div_le_div_of_nonneg_right hsum_le (by positivity))
      _ = (2 * Real.sqrt C) * ((2 ^ m : ℝ) ^ (3 / 2 : ℝ) / (2 ^ m : ℝ) ^ σ) := by ring
      _ = (2 * Real.sqrt C) * r ^ m := by rw [hpow_ratio]
  have hdyadic (K : ℕ) :
      ∑ n ∈ Finset.range (2 ^ K), ‖LSeries.term a s n‖ =
        ∑ m ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖LSeries.term a s n‖ := by
    induction K with
    | zero => simp [LSeries.term]
    | succ K ih =>
      rw [Finset.sum_range_succ, ← ih,
        Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ K))]
  have hnorm_summable : Summable (fun n ↦ ‖LSeries.term a s n‖) := by
    refine summable_of_sum_range_le (c := (2 * Real.sqrt C) / (1 - r))
      (fun _ ↦ norm_nonneg _) fun M ↦ ?_
    have hM_le : M ≤ 2 ^ M := (Nat.lt_two_pow_self).le
    have h1 : ∑ n ∈ Finset.range M, ‖LSeries.term a s n‖ ≤
        ∑ n ∈ Finset.range (2 ^ M), ‖LSeries.term a s n‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM_le) (fun _ _ _ ↦ norm_nonneg _)
    have hgeom : ∑ m ∈ Finset.range M, r ^ m ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt.ne]
      have hpos : 0 < 1 - r := sub_pos.mpr hr_lt
      calc (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) := by
            field_simp [sub_ne_zero.mpr hr_lt.ne, hpos.ne']; ring
        _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn M]) hpos.le
        _ = (1 - r)⁻¹ := one_div _
    calc ∑ n ∈ Finset.range M, ‖LSeries.term a s n‖
        ≤ ∑ m ∈ Finset.range M,
            ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ‖LSeries.term a s n‖ :=
          h1.trans_eq (hdyadic M)
      _ ≤ ∑ m ∈ Finset.range M, (2 * Real.sqrt C) * r ^ m :=
          Finset.sum_le_sum fun m _ ↦ hblock m
      _ = (2 * Real.sqrt C) * ∑ m ∈ Finset.range M, r ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * Real.sqrt C) * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (2 * Real.sqrt C) / (1 - r) := (div_eq_mul_inv _ _).symm
  exact hnorm_summable.of_norm

variable {N q : ℕ} [NeZero N] [NeZero q]

theorem weightTwoCoeffs_zero (f : CuspForm (Gamma0 N) 2) : weightTwoCoeffs f 0 = 0 := by
  unfold weightTwoCoeffs
  rw [← strictWidthInfty_Gamma0 (N := N),
    qExpansion_coeff_zero (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty_pos
      (ModularFormClass.analyticAt_cuspFunction_zero f
        (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty_pos
        (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty_mem_strictPeriods)
      (SlashInvariantFormClass.periodic_comp_ofComplex f
        (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty_mem_strictPeriods)]
  exact (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero

theorem exists_sum_range_norm_sq_weightTwoCoeffs_le (f : CuspForm (Gamma0 N) 2) :
    ∃ C : ℝ, ∀ M : ℕ, ∑ n ∈ Finset.range M, ‖weightTwoCoeffs f n‖ ^ 2 ≤ C * (M : ℝ) ^ 2 := by
  simpa only [weightTwoCoeffs, strictWidthInfty_Gamma0] using
    (CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le (k := 2) f)

theorem lseriesSummable_weightTwoCoeffs (f : CuspForm (Gamma0 N) 2)
    {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) : LSeriesSummable (weightTwoCoeffs f) s :=
  lseriesSummable_of_mean_sq_bound (exists_sum_range_norm_sq_weightTwoCoeffs_le f) hs

theorem abscissaOfAbsConv_weightTwoCoeffs_le (f : CuspForm (Gamma0 N) 2) :
    LSeries.abscissaOfAbsConv (weightTwoCoeffs f) ≤ ((3 / 2 : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hs ↦
    lseriesSummable_weightTwoCoeffs f (by simpa using hs)

omit [NeZero q] in
theorem lseriesSummable_twist_weightTwoCoeffs (f : CuspForm (Gamma0 N) 2)
    (ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    LSeriesSummable (twist ψ (weightTwoCoeffs f)) s := by
  refine (lseriesSummable_weightTwoCoeffs f hs).norm.of_norm_bounded fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, twist, norm_div, norm_mul]
    have hψ : ‖ψ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ (n : ZMod q)
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) hψ) (norm_nonneg _)

omit [NeZero q] in
theorem abscissaOfAbsConv_twist_weightTwoCoeffs_le (f : CuspForm (Gamma0 N) 2)
    (ψ : DirichletCharacter ℂ q) :
    LSeries.abscissaOfAbsConv (twist ψ (weightTwoCoeffs f)) ≤ ((3 / 2 : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hs ↦
    lseriesSummable_twist_weightTwoCoeffs f ψ (by simpa using hs)

/-- Uniqueness of Dirichlet-series coefficients from vanishing on a right half-plane. -/
theorem eq_zero_of_LSeries_eq_zero {a : ℕ → ℂ} {σ₀ : ℝ}
    (ha0 : a 0 = 0) (hs : LSeriesSummable a σ₀)
    (hz : ∀ s : ℂ, σ₀ < s.re → LSeries a s = 0) : ∀ n : ℕ, a n = 0 := by
  let σ : ℝ := max σ₀ 0
  have hσ_ge : σ₀ ≤ σ := le_max_left _ _
  have hσ_sum : LSeriesSummable a (σ : ℂ) := hs.of_re_le_re (by simpa using hσ_ge)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖LSeries.term a (σ : ℂ) k‖) := hσ_sum.norm
  let S : ℝ := ∑' k : ℕ, ‖LSeries.term a (σ : ℂ) k‖
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · simpa [hn0] using ha0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hbound (t : ℝ) (ht : σ < t) :
        ‖a n‖ ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ (t - σ) * ((n : ℝ) ^ σ * S) := by
      have htσ₀ : σ₀ < t := lt_of_le_of_lt hσ_ge ht
      have hts : LSeriesSummable a (t : ℂ) := hs.of_re_le_re (by simpa using htσ₀.le)
      have h0 : LSeries a (t : ℂ) = 0 := hz (t : ℂ) (by simpa using htσ₀)
      have hts_eq :
          a n + ∑' k : ℕ, (if n < k then (n : ℂ) ^ (t : ℂ) * LSeries.term a (t : ℂ) k else 0) =
            0 := by
        have hmul := hts.hasSum.mul_left ((n : ℂ) ^ (t : ℂ))
        change HasSum (fun i : ℕ ↦ (n : ℂ) ^ (t : ℂ) * LSeries.term a (t : ℂ) i)
          ((n : ℂ) ^ (t : ℂ) * LSeries a (t : ℂ)) at hmul
        rw [h0, mul_zero] at hmul
        have hsplit : (fun k : ℕ ↦ (n : ℂ) ^ (t : ℂ) * LSeries.term a (t : ℂ) k) =
            fun k : ℕ ↦ (if k = n then a n else 0) +
              (if n < k then (n : ℂ) ^ (t : ℂ) * LSeries.term a (t : ℂ) k else 0) := by
          funext k
          rcases lt_trichotomy k n with hlt | rfl | hgt
          · rw [ite_eq_right hlt.ne, ite_eq_right (not_lt.mpr hlt.le), add_zero]
            simp [LSeries.term, ih k hlt]
          · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl k), add_zero,
              LSeries.term_of_ne_zero hn0, mul_div_cancel₀ _
                (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn0)))]
          · rw [ite_eq_right hgt.ne', ite_eq_left hgt, zero_add]
        rw [hsplit] at hmul
        have htail := hmul.sub (hasSum_ite_eq n (a n))
        simp only [add_sub_cancel_left, zero_sub] at htail
        linear_combination htail.tsum_eq
      have htail_eq :
          a n = -(∑' k : ℕ, if n < k then (n : ℂ) ^ (t : ℂ) * LSeries.term a (t : ℂ) k else 0) :=
        eq_neg_of_add_eq_zero_left hts_eq
      have hpoint (k : ℕ) :
          ‖if n < k then (n : ℂ) ^ (t : ℂ) * LSeries.term a (t : ℂ) k else 0‖ ≤
            ((n : ℝ) / ((n : ℝ) + 1)) ^ (t - σ) * ((n : ℝ) ^ σ * ‖LSeries.term a (σ : ℂ) k‖) := by
        split_ifs with hnk
        · have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans hn_pos (by exact_mod_cast hnk)
          have hk_ne : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hn0) hnk.le)
          have hratio : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity)
              (by exact_mod_cast Nat.succ_le_of_lt hnk)
          rw [LSeries.term_of_ne_zero hk_ne, LSeries.term_of_ne_zero hk_ne,
            norm_mul, norm_div, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk_ne),
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk_ne)]
          simp only [Complex.ofReal_re]
          have hfac : (n : ℝ) ^ t / (k : ℝ) ^ t =
              ((n : ℝ) / (k : ℝ)) ^ (t - σ) * ((n : ℝ) ^ σ / (k : ℝ) ^ σ) := by
            rw [Real.div_rpow hn_pos.le hk_pos.le, Real.rpow_sub hn_pos, Real.rpow_sub hk_pos]
            field_simp [(Real.rpow_pos_of_pos hn_pos σ).ne', (Real.rpow_pos_of_pos hk_pos σ).ne']
          have h1 : ((n : ℝ) / (k : ℝ)) ^ (t - σ) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ (t - σ) :=
            Real.rpow_le_rpow (by positivity) hratio (sub_pos.mpr ht).le
          calc (n : ℝ) ^ t * (‖a k‖ / (k : ℝ) ^ t)
              = ((n : ℝ) ^ t / (k : ℝ) ^ t) * ‖a k‖ := by ring
            _ = ((n : ℝ) / (k : ℝ)) ^ (t - σ) * ((n : ℝ) ^ σ * (‖a k‖ / (k : ℝ) ^ σ)) := by
                rw [hfac]; ring
            _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ (t - σ) * ((n : ℝ) ^ σ * (‖a k‖ / (k : ℝ) ^ σ)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
        · rw [norm_zero]; positivity
      have hdom : Summable (fun k : ℕ ↦
          ((n : ℝ) / ((n : ℝ) + 1)) ^ (t - σ) * ((n : ℝ) ^ σ * ‖LSeries.term a (σ : ℂ) k‖)) :=
        (hnorm_sum.mul_left _).mul_left _
      have htail_sum : Summable (fun k : ℕ ↦
          if n < k then (n : ℂ) ^ (t : ℂ) * LSeries.term a (t : ℂ) k else 0) :=
        hdom.of_norm_bounded hpoint
      rw [htail_eq, norm_neg]
      calc ‖∑' k : ℕ, if n < k then (n : ℂ) ^ (t : ℂ) * LSeries.term a (t : ℂ) k else 0‖
          ≤ ∑' k : ℕ, ‖if n < k then (n : ℂ) ^ (t : ℂ) * LSeries.term a (t : ℂ) k else 0‖ :=
            norm_tsum_le_tsum_norm htail_sum.norm
        _ ≤ ∑' k : ℕ,
              ((n : ℝ) / ((n : ℝ) + 1)) ^ (t - σ) * ((n : ℝ) ^ σ * ‖LSeries.term a (σ : ℂ) k‖) :=
            htail_sum.norm.tsum_le_tsum hpoint hdom
        _ = ((n : ℝ) / ((n : ℝ) + 1)) ^ (t - σ) * ((n : ℝ) ^ σ * S) := by
            rw [tsum_mul_left, tsum_mul_left]
    have hlt_one : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have htend : Tendsto
        (fun t : ℝ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ (t - σ) * ((n : ℝ) ^ σ * S)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t - σ) atTop atTop :=
        tendsto_atTop_add_const_right _ (-σ) tendsto_id
      have h2 : Tendsto (fun u : ℝ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ u) atTop (𝓝 0) :=
        tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_pos hn_pos (by linarith : 0 < (n : ℝ) + 1)]) hlt_one
      have h3 : Tendsto (fun t : ℝ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ (t - σ)) atTop (𝓝 0) :=
        h2.comp h1
      simpa only [zero_mul] using h3.mul_const ((n : ℝ) ^ σ * S)
    have hle : ‖a n‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend (by
      filter_upwards [eventually_gt_atTop σ] with t ht
      exact hbound t ht)
    exact norm_le_zero_iff.mp hle

end Convergence

section Untwisted

variable {N : ℕ} [NeZero N]

/-- The completed `L`-function `Λ(f, s) = (2π)^(-s) Γ(s) L(f, s)` of a weight-two cusp form
on `Γ₀(N)`, reusing Mathlib's `ModularForm.Λ`. -/
abbrev completedL (f : CuspForm (Gamma0 N) 2) : ℂ → ℂ := ModularForm.Λ hk2 f

/-- The entire uncompleted `L`-function `L(f, s)` of a weight-two cusp form on `Γ₀(N)`,
reusing Mathlib's `ModularForm.L`. -/
abbrev analyticL (f : CuspForm (Gamma0 N) 2) : ℂ → ℂ := ModularForm.L hk2 f

/-- The conductor-normalized completed `L`-function `Λ*(f, s) = N^(s/2) Λ(f, s)`. -/
def normalizedCompletedL (f : CuspForm (Gamma0 N) 2) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * completedL f s

/-- The global root number `-ε` associated to a Fricke eigenvalue `ε ∈ {1, -1}`. -/
def frickeRootNumber (ε : ℂ) : ℂ := -ε

/-- `f` is a Fricke eigenform of eigenvalue `ε ∈ {1, -1}`, i.e. `frickeMate f = ε • f`
(equivalently `f ∣[2] W_N = ε • f`). Its global root number in `Λ*(f, 2 - s) = w Λ*(f, s)`
is `w = -ε`. -/
def IsFrickeEigenform (f : CuspForm (Gamma0 N) 2) (ε : ℂ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ frickeMate f = ε • f

theorem isFrickeEigenform_iff_slash (f : CuspForm (Gamma0 N) 2) (ε : ℂ) :
    IsFrickeEigenform f ε ↔
      (ε = 1 ∨ ε = -1) ∧ (f : ℍ → ℂ) ∣[(2 : ℤ)] (fricke N).toGL = ε • (f : ℍ → ℂ) := by
  unfold IsFrickeEigenform
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    rw [← frickeMate_coe, h]
    rfl
  · intro h
    apply CuspForm.ext
    intro z
    exact congrFun ((frickeMate_coe f).trans h) z

theorem differentiable_completedL (f : CuspForm (Gamma0 N) 2) :
    Differentiable ℂ (completedL f) :=
  CuspForm.differentiable_Λ hk2 f

theorem differentiable_analyticL (f : CuspForm (Gamma0 N) 2) :
    Differentiable ℂ (analyticL f) :=
  CuspForm.differentiable_L hk2 f

theorem differentiable_normalizedCompletedL (f : CuspForm (Gamma0 N) 2) :
    Differentiable ℂ (normalizedCompletedL f) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcpow : Differentiable ℂ (fun s : ℂ ↦ (N : ℂ) ^ (s / 2)) :=
    (differentiable_id.div_const 2).const_cpow (.inl hN)
  exact hcpow.mul (differentiable_completedL f)

theorem completedL_eq_archimedean_mul_analyticL (f : CuspForm (Gamma0 N) 2)
    {s : ℂ} (hs : 0 < s.re) :
    completedL f s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * analyticL f s := by
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hpow : ((2 * Real.pi : ℝ) : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl h2pi)
  change ModularForm.Λ hk2 f s = _
  rw [show analyticL f s = ModularForm.Λ hk2 f s * (2 / Complex.Gammaℂ s) from rfl,
    Complex.Gammaℂ]
  push_cast at h2pi hpow ⊢
  field_simp [h2pi, hG, hpow]

theorem analyticL_eq_LSeries_of_two_lt_re (f : CuspForm (Gamma0 N) 2)
    {s : ℂ} (hs : 2 < s.re) : analyticL f s = LSeries (weightTwoCoeffs f) s := by
  have H := CuspForm.hasSum_L hk2 f (s := s) (by convert hs using 1; norm_num)
  rw [strictWidthInfty_Gamma0, Complex.ofReal_one, Complex.one_cpow, one_mul] at H
  have H' : HasSum (LSeries.term (weightTwoCoeffs f) s) (analyticL f s) := by
    refine H.congr_fun fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; norm_num at hs
      simp [LSeries.term, Complex.zero_cpow hs0]
    · simp [LSeries.term_of_ne_zero hn, weightTwoCoeffs]
  exact H'.tsum_eq.symm

/-- Exact agreement of `analyticL f` with `LSeries (weightTwoCoeffs f)` on the entire
half-plane `3 / 2 < s.re`, proved by the identity principle from dyadic mean-square convergence. -/
theorem analyticL_eq_LSeries (f : CuspForm (Gamma0 N) 2)
    {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) : analyticL f s = LSeries (weightTwoCoeffs f) s := by
  let U : Set ℂ := {w : ℂ | (3 / 2 : ℝ) < w.re}
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (3 / 2)).isPreconnected
  have ha1 : AnalyticOnNhd ℂ (analyticL f) U :=
    ((differentiable_analyticL f).differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have ha2 : AnalyticOnNhd ℂ (LSeries (weightTwoCoeffs f)) U :=
    (LSeries_analyticOnNhd (weightTwoCoeffs f)).mono fun w hw ↦
      lt_of_le_of_lt (abscissaOfAbsConv_weightTwoCoeffs_le f) (by exact_mod_cast hw)
  have h3 : (3 : ℂ) ∈ U := by simp [U]
  have hev : analyticL f =ᶠ[𝓝 (3 : ℂ)] LSeries (weightTwoCoeffs f) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with w hw
    exact analyticL_eq_LSeries_of_two_lt_re f hw
  exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hU_conn h3 hev hs

theorem hasSum_analyticL_of_three_halves_lt_re (f : CuspForm (Gamma0 N) 2)
    {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    HasSum (fun n : ℕ ↦ weightTwoCoeffs f n / (n : ℂ) ^ s) (analyticL f s) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; norm_num at hs
  rw [analyticL_eq_LSeries f hs]
  refine (lseriesSummable_weightTwoCoeffs f hs).hasSum.congr_fun fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term, Complex.zero_cpow hs0]
  · simp [LSeries.term_of_ne_zero hn]

theorem completedL_eq_dirichletCompletion (f : CuspForm (Gamma0 N) 2)
    {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    completedL f s = dirichletCompletion (weightTwoCoeffs f) s := by
  rw [completedL_eq_archimedean_mul_analyticL f (by linarith), analyticL_eq_LSeries f hs]
  rfl

/-- At conductor `q = 1`, `WeightTwoPrimitiveTwist.normalizedCompletion` reduces identically
to Mathlib's `ModularForm.Λ`. -/
theorem normalizedCompletion_one_eq_completedL (f : CuspForm (Gamma0 N) 2) (s : ℂ) :
    normalizedCompletion f (1 : DirichletCharacter ℂ 1) s = completedL f s := by
  have h1 : AnalyticOnNhd ℂ (normalizedCompletion f (1 : DirichletCharacter ℂ 1)) Set.univ :=
    (differentiable_normalizedCompletion f _).differentiableOn.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ (completedL f) Set.univ :=
    (differentiable_completedL f).differentiableOn.analyticOnNhd isOpen_univ
  have hev : normalizedCompletion f (1 : DirichletCharacter ℂ 1) =ᶠ[𝓝 (3 : ℂ)] completedL f := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with w hw
    rw [normalizedCompletion_eq_dirichletCompletion f _ isPrimitive_one_mod_one hw,
      completedL_eq_dirichletCompletion f (by linarith)]
    congr 1
    funext n
    simp [twist, MulChar.one_apply (Subsingleton.elim (n : ZMod 1) 1 ▸ isUnit_one)]
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ (Set.mem_univ (3 : ℂ)) hev
    (Set.mem_univ s)

theorem completedL_functionalEquation (f : CuspForm (Gamma0 N) 2) (s : ℂ) :
    completedL f s = -((N : ℂ) ^ (1 - s)) * completedL (frickeMate f) (2 - s) := by
  have h := normalizedCompletion_functionalEquation f (Nat.coprime_one_left N)
    (1 : DirichletCharacter ℂ 1) isPrimitive_one_mod_one s
  rw [normalizedCompletion_one_eq_completedL, inv_one,
    normalizedCompletion_one_eq_completedL] at h
  have hgs : gaussSum (1 : DirichletCharacter ℂ 1) ZMod.stdAddChar = 1 := by
    rw [gaussSum, Finset.univ_unique, Finset.sum_singleton]
    have h1 : ∀ x : ZMod 1, (1 : DirichletCharacter ℂ 1) x * ZMod.stdAddChar x = 1 := fun x ↦ by
      rw [show x = 1 from Subsingleton.elim _ _, MulChar.one_apply isUnit_one,
        show (1 : ZMod 1) = 0 from Subsingleton.elim _ _, AddChar.map_zero_eq_one, mul_one]
    exact h1 _
  have hroot : twistRoot 2 (1 : DirichletCharacter ℂ N) (1 : DirichletCharacter ℂ 1) = -1 := by
    unfold twistRoot
    have h1N : (1 : DirichletCharacter ℂ N) ((1 : ℕ) : ZMod N) = 1 := by
      simp [MulChar.one_apply (isUnit_one : IsUnit (1 : ZMod N))]
    have h11 : (1 : DirichletCharacter ℂ 1) (N : ZMod 1) = 1 :=
      MulChar.one_apply (Subsingleton.elim (N : ZMod 1) 1 ▸ isUnit_one)
    rw [hgs, h1N, h11]
    norm_num [Complex.I_sq]
  simpa only [hroot, one_pow, mul_one, neg_one_mul] using h

theorem completedL_smul (c : ℂ) (f : CuspForm (Gamma0 N) 2) (s : ℂ) :
    completedL (c • f) s = c * completedL f s := by
  rw [completedL, completedL, CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
  change mellin (fun t : ℝ ↦ c • f (ofComplex (Complex.I * (t : ℂ)))) s = _
  rw [mellin_const_smul, smul_eq_mul]

/-- Fricke functional equation for `completedL`: for `f ∣[2] W_N = ε • f`,
`Λ(f, s) = (-ε) * N^(1 - s) * Λ(f, 2 - s)`. -/
theorem completedL_functionalEquation_of_fricke {f : CuspForm (Gamma0 N) 2} {ε : ℂ}
    (hε : IsFrickeEigenform f ε) (s : ℂ) :
    completedL f s = frickeRootNumber ε * (N : ℂ) ^ (1 - s) * completedL f (2 - s) := by
  rw [completedL_functionalEquation f s, hε.2, completedL_smul, frickeRootNumber]
  ring

/-- Conductor-normalized Fricke functional equation:
`Λ*(f, 2 - s) = (-ε) * Λ*(f, s)` where `Λ*(f, s) = N^(s/2) Λ(f, s)`. -/
theorem normalizedCompletedL_functionalEquation_of_fricke {f : CuspForm (Gamma0 N) 2} {ε : ℂ}
    (hε : IsFrickeEigenform f ε) (s : ℂ) :
    normalizedCompletedL f (2 - s) = frickeRootNumber ε * normalizedCompletedL f s := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hfe := completedL_functionalEquation_of_fricke hε (2 - s)
  rw [show (2 : ℂ) - (2 - s) = s by ring] at hfe
  unfold normalizedCompletedL
  rw [hfe]
  have hpow : (N : ℂ) ^ ((2 - s) / 2) * (N : ℂ) ^ (1 - (2 - s)) = (N : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ hN]
    congr 1; ring
  calc (N : ℂ) ^ ((2 - s) / 2) * (frickeRootNumber ε * (N : ℂ) ^ (1 - (2 - s)) * completedL f s)
      = frickeRootNumber ε *
          (((N : ℂ) ^ ((2 - s) / 2) * (N : ℂ) ^ (1 - (2 - s))) * completedL f s) := by ring
    _ = frickeRootNumber ε * ((N : ℂ) ^ (s / 2) * completedL f s) := by rw [hpow]

theorem normalizedCompletedL_functionalEquation_of_fricke_symm {f : CuspForm (Gamma0 N) 2} {ε : ℂ}
    (hε : IsFrickeEigenform f ε) (s : ℂ) :
    normalizedCompletedL f s = frickeRootNumber ε * normalizedCompletedL f (2 - s) := by
  simpa only [show (2 : ℂ) - (2 - s) = s by ring] using
    normalizedCompletedL_functionalEquation_of_fricke hε (2 - s)

theorem analyticL_one_eq_zero_of_rootNumber_neg_one {f : CuspForm (Gamma0 N) 2} {ε : ℂ}
    (hε : IsFrickeEigenform f ε) (hw : frickeRootNumber ε = -1) :
    analyticL f 1 = 0 := by
  have hfe := normalizedCompletedL_functionalEquation_of_fricke hε 1
  rw [show (2 : ℂ) - 1 = 1 by norm_num, hw] at hfe
  have hΛ : normalizedCompletedL f 1 = 0 := by linear_combination hfe / 2
  have hN : (N : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (by positivity)))
  have hG : Complex.Gamma (1 : ℂ) ≠ 0 := by simp [Complex.Gamma_one]
  unfold normalizedCompletedL at hΛ
  rw [completedL_eq_archimedean_mul_analyticL f (by norm_num)] at hΛ
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hΛ).resolve_left hN)).resolve_left (mul_ne_zero h2pi hG)

/-- A weight-two cusp form on `Γ₀(N)` vanishes identically iff its `L`-function does. -/
theorem analyticL_eq_zero_iff (f : CuspForm (Gamma0 N) 2) :
    (∀ s : ℂ, analyticL f s = 0) ↔ f = 0 := by
  constructor
  · intro hz
    have hcoeff : ∀ n : ℕ, weightTwoCoeffs f n = 0 :=
      eq_zero_of_LSeries_eq_zero (weightTwoCoeffs_zero f)
        (lseriesSummable_weightTwoCoeffs f (by norm_num : (3 / 2 : ℝ) < 2))
        (fun s hs ↦ by rw [← analyticL_eq_LSeries f (by linarith), hz s])
    apply CuspForm.ext
    intro z
    have hs := ModularForm.hasSum_qExpansion f
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty_pos
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty_mem_strictPeriods z
    rw [strictWidthInfty_Gamma0] at hs
    have hzero : HasSum
        (fun n : ℕ ↦ (qExpansion 1 f).coeff n • Function.Periodic.qParam 1 (z : ℂ) ^ n) 0 := by
      have : (fun n : ℕ ↦ (qExpansion 1 f).coeff n • Function.Periodic.qParam 1 (z : ℂ) ^ n) = 0 := by
        funext n; change weightTwoCoeffs f n * _ = 0; rw [hcoeff n, zero_mul]
      rw [this]; exact hasSum_zero
    exact hs.unique hzero
  · rintro rfl s
    rw [analyticL, ModularForm.L, CuspForm.Λ_eq_mellin]
    change mellin (fun _ : ℝ ↦ (0 : ℂ)) s * _ = 0
    simp [mellin]

/-- **Root-number parity theorem at `s = 1`**: for any nonzero Fricke eigenform `f` of eigenvalue
`ε ∈ {1, -1}` (root number `w = -ε`), the analytic order of vanishing of `analyticL f` at `s = 1`
is finite and satisfies `(-1)^ord_{s=1}(L(f, s)) = -ε`. -/
theorem rootNumber_parity_of_fricke {f : CuspForm (Gamma0 N) 2} {ε : ℂ}
    (hf : f ≠ 0) (hε : IsFrickeEigenform f ε) :
    analyticOrderAt (analyticL f) 1 ≠ ⊤ ∧
      (-1 : ℂ) ^ (analyticOrderAt (analyticL f) 1).toNat = frickeRootNumber ε := by
  have hne : ∃ s : ℂ, analyticL f s ≠ 0 := by
    by_contra h
    push Not at h
    exact hf ((analyticL_eq_zero_iff f).mp h)
  let u : ℂ → ℂ := fun s ↦
    (N : ℂ) ^ (s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s
  have hev : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ),
      u (2 - s) * analyticL f (2 - s) = frickeRootNumber ε * (u s * analyticL f s) := by
    have hU : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 2} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hU.mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re ∧ (1 : ℂ).re < 2)] with s hs
    have h1 : u s * analyticL f s = normalizedCompletedL f s := by
      unfold normalizedCompletedL
      rw [completedL_eq_archimedean_mul_analyticL f hs.1]
      dsimp [u]; ring
    have h2 : u (2 - s) * analyticL f (2 - s) = normalizedCompletedL f (2 - s) := by
      have hs' : 0 < (2 - s).re := by
        have h2re : (2 : ℂ).re = 2 := by norm_num
        rw [Complex.sub_re, h2re]; linarith [hs.2]
      unfold normalizedCompletedL
      rw [completedL_eq_archimedean_mul_analyticL f hs']
      dsimp [u]; ring
    rw [h1, h2]
    exact normalizedCompletedL_functionalEquation_of_fricke hε s
  exact parity_of_local_reflection (differentiable_analyticL f) hne
    (archimedeanFactor_analyticAt_one N) (archimedeanFactor_one_ne_zero N) hev

theorem even_analyticOrderAt_iff_of_fricke {f : CuspForm (Gamma0 N) 2} {ε : ℂ}
    (hf : f ≠ 0) (hε : IsFrickeEigenform f ε) :
    Even (analyticOrderAt (analyticL f) 1).toNat ↔ frickeRootNumber ε = 1 := by
  have hp := (rootNumber_parity_of_fricke hf hε).2
  rcases hε.1 with rfl | rfl
  · simp [frickeRootNumber] at hp ⊢
    refine ⟨fun hev ↦ by rw [hev.neg_one_pow] at hp; norm_num at hp,
      fun h ↦ by norm_num at h⟩
  · simp [frickeRootNumber] at hp ⊢
    exact Nat.even_iff.mpr (by
      by_contra hodd
      have ho : Odd (analyticOrderAt (analyticL f) 1).toNat :=
        Nat.odd_iff.mpr (by omega)
      rw [ho.neg_one_pow] at hp
      norm_num at hp)

theorem odd_analyticOrderAt_iff_of_fricke {f : CuspForm (Gamma0 N) 2} {ε : ℂ}
    (hf : f ≠ 0) (hε : IsFrickeEigenform f ε) :
    Odd (analyticOrderAt (analyticL f) 1).toNat ↔ frickeRootNumber ε = -1 := by
  rw [← Nat.not_even_iff_odd, even_analyticOrderAt_iff_of_fricke hf hε]
  rcases hε.1 with rfl | rfl <;> norm_num [frickeRootNumber]

end Untwisted

section Twisted

variable {N q : ℕ} [NeZero N] [NeZero q]

/-- The completed twisted `L`-function `Λ(f, ψ, s)`, reusing
`WeightTwoPrimitiveTwist.normalizedCompletion`. -/
abbrev twistedCompletedL (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  normalizedCompletion f ψ

/-- The entire uncompleted twisted `L`-function `L(f, ψ, s)`. -/
def twistedAnalyticL (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  normalizedCompletion f ψ s * (2 / Complex.Gammaℂ s)

/-- The conductor-normalized twisted completion `Λ*(f, ψ, s) = (N q^2)^(s/2) Λ(f, ψ, s)`. -/
def twistedNormalizedCompletedL (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q)
    (s : ℂ) : ℂ :=
  ((N * q ^ 2 : ℕ) : ℂ) ^ (s / 2) * normalizedCompletion f ψ s

/-- The root factor in the twisted functional equation of a Fricke eigenform of sign `ε`. -/
def twistedFrickeRootNumber (N : ℕ) {q : ℕ} [NeZero q] (ε : ℂ)
    (ψ : DirichletCharacter ℂ q) : ℂ :=
  frickeRootNumber ε * ψ (N : ZMod q) * gaussSum ψ ZMod.stdAddChar ^ 2 / q

theorem differentiable_twistedCompletedL (f : CuspForm (Gamma0 N) 2)
    (ψ : DirichletCharacter ℂ q) : Differentiable ℂ (twistedCompletedL f ψ) :=
  differentiable_normalizedCompletion f ψ

theorem differentiable_twistedAnalyticL (f : CuspForm (Gamma0 N) 2)
    (ψ : DirichletCharacter ℂ q) : Differentiable ℂ (twistedAnalyticL f ψ) := by
  unfold twistedAnalyticL
  simp only [div_eq_mul_inv]
  have hG : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) := by
    have : (fun s : ℂ ↦ (Complex.Gammaℂ s)⁻¹) =
        fun s : ℂ ↦ (2 : ℂ)⁻¹ * (((2 * Real.pi : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹) := by
      funext s
      rw [Complex.Gammaℂ]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
      have hinv : (((2 * Real.pi : ℝ) : ℂ) ^ (-s))⁻¹ = ((2 * Real.pi : ℝ) : ℂ) ^ s := by
        rw [Complex.cpow_neg, inv_inv]
      push_cast at h2pi hinv ⊢
      simp only [mul_inv_rev, hinv]
      ring
    rw [this]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    exact (differentiable_const _).mul
      ((differentiable_id.const_cpow (.inl h2pi)).mul Complex.differentiable_one_div_Gamma)
  exact (differentiable_normalizedCompletion f ψ).mul ((differentiable_const 2).mul hG)

theorem differentiable_twistedNormalizedCompletedL (f : CuspForm (Gamma0 N) 2)
    (ψ : DirichletCharacter ℂ q) : Differentiable ℂ (twistedNormalizedCompletedL f ψ) := by
  have hD : ((N * q ^ 2 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 (NeZero.ne q)))
  exact ((differentiable_id.div_const 2).const_cpow (.inl hD)).mul
    (differentiable_normalizedCompletion f ψ)

theorem twistedCompletedL_eq_archimedean_mul_twistedAnalyticL
    (f : CuspForm (Gamma0 N) 2) (ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    twistedCompletedL f ψ s =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * twistedAnalyticL f ψ s := by
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hpow : ((2 * Real.pi : ℝ) : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl h2pi)
  unfold twistedCompletedL twistedAnalyticL
  rw [Complex.Gammaℂ]
  push_cast at h2pi hpow ⊢
  field_simp [h2pi, hG, hpow]

theorem twistedCompletedL_eq_dirichletCompletion (f : CuspForm (Gamma0 N) 2)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    twistedCompletedL f ψ s = dirichletCompletion (twist ψ (weightTwoCoeffs f)) s := by
  let U : Set ℂ := {w : ℂ | (3 / 2 : ℝ) < w.re}
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (3 / 2)).isPreconnected
  have ha1 : AnalyticOnNhd ℂ (twistedCompletedL f ψ) U :=
    ((differentiable_twistedCompletedL f ψ).differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ _)
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have ha_arch : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) ^ (-w) * Complex.Gamma w) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) (isOpen_lt continuous_const Complex.continuous_re)
    have hw_re : (0 : ℝ) < w.re := by linarith [show (3 / 2 : ℝ) < w.re from hw]
    exact ((differentiable_id.neg.const_cpow (.inl h2pi) w).mul
      (Complex.differentiableAt_Gamma w fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)).differentiableWithinAt
  have ha_ls : AnalyticOnNhd ℂ (LSeries (twist ψ (weightTwoCoeffs f))) U :=
    (LSeries_analyticOnNhd _).mono fun w hw ↦
      lt_of_le_of_lt (abscissaOfAbsConv_twist_weightTwoCoeffs_le f ψ) (by exact_mod_cast hw)
  have ha2 : AnalyticOnNhd ℂ (dirichletCompletion (twist ψ (weightTwoCoeffs f))) U :=
    ha_arch.mul ha_ls
  have h3 : (3 : ℂ) ∈ U := by simp [U]
  have hev : twistedCompletedL f ψ =ᶠ[𝓝 (3 : ℂ)]
      dirichletCompletion (twist ψ (weightTwoCoeffs f)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with w hw
    exact normalizedCompletion_eq_dirichletCompletion f ψ hψ hw
  exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hU_conn h3 hev hs

theorem twistedAnalyticL_eq_LSeries (f : CuspForm (Gamma0 N) 2)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    twistedAnalyticL f ψ s = LSeries (twist ψ (weightTwoCoeffs f)) s := by
  have hs0 : 0 < s.re := by linarith
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hpow : ((2 * Real.pi : ℝ) : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl h2pi)
  have hcomp := twistedCompletedL_eq_dirichletCompletion f ψ hψ hs
  rw [twistedCompletedL_eq_archimedean_mul_twistedAnalyticL f ψ hs0, dirichletCompletion] at hcomp
  exact mul_left_cancel₀ (mul_ne_zero hpow hG) hcomp

theorem twistedAnalyticL_one_eq_analyticL (f : CuspForm (Gamma0 N) 2) (s : ℂ) :
    twistedAnalyticL f (1 : DirichletCharacter ℂ 1) s = analyticL f s := by
  unfold twistedAnalyticL analyticL ModularForm.L
  rw [normalizedCompletion_one_eq_completedL]

theorem normalizedCompletion_smul (c : ℂ) (f : CuspForm (Gamma0 N) 2)
    (ψ : DirichletCharacter ℂ q) (s : ℂ) :
    normalizedCompletion (c • f) ψ s = c * normalizedCompletion f ψ s := by
  unfold normalizedCompletion weightedCompletion
  have hterm (x : ZMod q) :
      ModularForm.Λ hk2 (additiveTranslate (c • f) (atResidue x)) s =
        c * ModularForm.Λ hk2 (additiveTranslate f (atResidue x)) s := by
    rw [CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
    have hfun : (fun t : ℝ ↦
        additiveTranslate (c • f) (atResidue x) (ofComplex (Complex.I * (t : ℂ)))) =
        fun t : ℝ ↦ c • additiveTranslate f (atResidue x) (ofComplex (Complex.I * (t : ℂ))) := by
      funext t
      rw [additiveTranslate_apply, additiveTranslate_apply]
      rfl
    rw [hfun, mellin_const_smul, smul_eq_mul]
  calc (∑ x : ZMod q, ψ⁻¹ x * ModularForm.Λ hk2 (additiveTranslate (c • f) (atResidue x)) s) /
        gaussSum ψ⁻¹ ZMod.stdAddChar
      = (c * ∑ x : ZMod q, ψ⁻¹ x * ModularForm.Λ hk2 (additiveTranslate f (atResidue x)) s) /
        gaussSum ψ⁻¹ ZMod.stdAddChar := by
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hterm]; ring
    _ = c * ((∑ x : ZMod q, ψ⁻¹ x * ModularForm.Λ hk2 (additiveTranslate f (atResidue x)) s) /
        gaussSum ψ⁻¹ ZMod.stdAddChar) := by ring

theorem twistedCompletedL_functionalEquation_of_fricke {f : CuspForm (Gamma0 N) 2} {ε : ℂ}
    (hε : IsFrickeEigenform f ε) (hcop : q.Coprime N)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (s : ℂ) :
    twistedCompletedL f ψ s =
      twistedFrickeRootNumber N ε ψ * ((N * q ^ 2 : ℕ) : ℂ) ^ (1 - s) *
        twistedCompletedL f ψ⁻¹ (2 - s) := by
  have h := normalizedCompletion_functionalEquation f hcop ψ hψ s
  rw [hε.2, normalizedCompletion_smul] at h
  have hroot : twistRoot 2 (1 : DirichletCharacter ℂ N) ψ * ε = twistedFrickeRootNumber N ε ψ := by
    have hqu : IsUnit (q : ZMod N) := by simpa using (ZMod.unitOfCoprime q hcop).isUnit
    unfold twistRoot twistedFrickeRootNumber frickeRootNumber
    rw [MulChar.one_apply hqu, Complex.I_sq]
    ring
  calc twistedCompletedL f ψ s
      = twistRoot 2 (1 : DirichletCharacter ℂ N) ψ * ((N * q ^ 2 : ℕ) : ℂ) ^ (1 - s) *
          (ε * twistedCompletedL f ψ⁻¹ (2 - s)) := h
    _ = (twistRoot 2 (1 : DirichletCharacter ℂ N) ψ * ε) * ((N * q ^ 2 : ℕ) : ℂ) ^ (1 - s) *
          twistedCompletedL f ψ⁻¹ (2 - s) := by ring
    _ = twistedFrickeRootNumber N ε ψ * ((N * q ^ 2 : ℕ) : ℂ) ^ (1 - s) *
          twistedCompletedL f ψ⁻¹ (2 - s) := by rw [hroot]

theorem twistedNormalizedCompletedL_functionalEquation_of_fricke
    {f : CuspForm (Gamma0 N) 2} {ε : ℂ} (hε : IsFrickeEigenform f ε) (hcop : q.Coprime N)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) (s : ℂ) :
    twistedNormalizedCompletedL f ψ s =
      twistedFrickeRootNumber N ε ψ * twistedNormalizedCompletedL f ψ⁻¹ (2 - s) := by
  have hD : ((N * q ^ 2 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 (NeZero.ne q)))
  have hfe := twistedCompletedL_functionalEquation_of_fricke hε hcop ψ hψ s
  unfold twistedNormalizedCompletedL
  change ((N * q ^ 2 : ℕ) : ℂ) ^ (s / 2) * twistedCompletedL f ψ s =
    twistedFrickeRootNumber N ε ψ *
      (((N * q ^ 2 : ℕ) : ℂ) ^ ((2 - s) / 2) * twistedCompletedL f ψ⁻¹ (2 - s))
  rw [hfe]
  have hpow : ((N * q ^ 2 : ℕ) : ℂ) ^ (s / 2) * ((N * q ^ 2 : ℕ) : ℂ) ^ (1 - s) =
      ((N * q ^ 2 : ℕ) : ℂ) ^ ((2 - s) / 2) := by
    rw [← Complex.cpow_add _ _ hD]; congr 1; ring
  calc ((N * q ^ 2 : ℕ) : ℂ) ^ (s / 2) *
        (twistedFrickeRootNumber N ε ψ * ((N * q ^ 2 : ℕ) : ℂ) ^ (1 - s) *
          twistedCompletedL f ψ⁻¹ (2 - s))
      = twistedFrickeRootNumber N ε ψ *
          ((((N * q ^ 2 : ℕ) : ℂ) ^ (s / 2) * ((N * q ^ 2 : ℕ) : ℂ) ^ (1 - s)) *
            twistedCompletedL f ψ⁻¹ (2 - s)) := by ring
    _ = twistedFrickeRootNumber N ε ψ *
          (((N * q ^ 2 : ℕ) : ℂ) ^ ((2 - s) / 2) * twistedCompletedL f ψ⁻¹ (2 - s)) := by rw [hpow]

omit [NeZero N] in
/-- The twisted root number of a primitive character coprime to `N` has unit modulus. -/
theorem norm_twistedFrickeRootNumber_eq_one {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hcop : q.Coprime N) (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) :
    ‖twistedFrickeRootNumber N ε ψ‖ = 1 := by
  have hstar_gs : starRingEnd ℂ (gaussSum ψ ZMod.stdAddChar) =
      ψ (-1) * gaussSum ψ⁻¹ ZMod.stdAddChar := by
    simp only [gaussSum, map_sum, Finset.mul_sum]
    have hconj : ∀ x : ZMod q,
        starRingEnd ℂ (ψ x * ZMod.stdAddChar x) = ψ⁻¹ x * ZMod.stdAddChar (-x) := by
      intro x
      rw [map_mul]
      have h1 : starRingEnd ℂ (ψ x) = ψ⁻¹ x := by
        by_cases hx : IsUnit x
        · have hn : ‖ψ x‖ = 1 := by
            simpa [hx.unit_spec] using DirichletCharacter.unit_norm_eq_one ψ hx.unit
          rw [MulChar.inv_apply_eq_inv']
          exact (Complex.inv_eq_conj hn).symm
        · rw [MulChar.map_nonunit ψ hx, MulChar.map_nonunit ψ⁻¹ hx, map_zero]
      have h2 : starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
        have hx := ZMod.stdAddChar_coe (N := q) (x.val : ℤ)
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hx
        have hnx := ZMod.stdAddChar_coe (N := q) (-(x.val : ℤ))
        simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] at hnx
        rw [hx, hnx, ← Complex.exp_conj]
        congr 1
        have hconj_val : starRingEnd ℂ (x.cast : ℂ) = (x.cast : ℂ) := by
          rw [ZMod.cast_eq_val]; exact map_natCast _ _
        simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, hconj_val, map_ofNat]
      rw [h1, h2]
    rw [Finset.sum_congr rfl fun x _ ↦ hconj x]
    have heq := Fintype.sum_equiv (Equiv.neg (ZMod q))
      (fun x : ZMod q ↦ ψ⁻¹ x * ZMod.stdAddChar (-x))
      (fun y : ZMod q ↦ ψ⁻¹ (-y) * ZMod.stdAddChar y)
      (fun x ↦ by simp)
    rw [heq]
    have hinv_neg : ψ⁻¹ (-1 : ZMod q) = ψ (-1) := by
      rw [MulChar.inv_apply_eq_inv']
      have hsq : ψ (-1) * ψ (-1) = 1 := by rw [← map_mul]; simp
      exact (eq_inv_of_mul_eq_one_left hsq).symm
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show -y = (-1 : ZMod q) * y by ring, map_mul, hinv_neg]
    ring
  have hgs_norm_sq : ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
    have hmul : gaussSum ψ ZMod.stdAddChar * starRingEnd ℂ (gaussSum ψ ZMod.stdAddChar) = (q : ℂ) := by
      rw [hstar_gs, mul_left_comm, Translation.gauss_product_primitive ψ hψ]
      have hsq : ψ (-1) * ψ (-1) = 1 := by rw [← map_mul]; simp
      linear_combination (q : ℂ) * hsq
    have hre := congrArg Complex.re hmul
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.natCast_re] at hre
    exact hre
  have hψN : ‖ψ (N : ZMod q)‖ = 1 := by
    have hu : IsUnit (N : ZMod q) := by simpa using (ZMod.unitOfCoprime N hcop.symm).isUnit
    simpa [hu.unit_spec] using DirichletCharacter.unit_norm_eq_one ψ hu.unit
  have hw_norm : ‖frickeRootNumber ε‖ = 1 := by
    rcases hε with rfl | rfl <;> simp [frickeRootNumber]
  unfold twistedFrickeRootNumber
  rw [norm_div, norm_mul, norm_mul, norm_pow, hw_norm, hψN, hgs_norm_sq, Complex.norm_natCast,
    one_mul, one_mul, div_self (Nat.cast_ne_zero.mpr (NeZero.ne q))]

omit [NeZero N] in
/-- For a quadratic primitive character (`ψ⁻¹ = ψ`), the twisted root number simplifies to
`(-ε) * ψ (-N)`. -/
theorem twistedFrickeRootNumber_quadratic {ε : ℂ} {ψ : DirichletCharacter ℂ q}
    (hψ : ψ.IsPrimitive) (hquad : ψ⁻¹ = ψ) :
    twistedFrickeRootNumber N ε ψ = frickeRootNumber ε * ψ (-(N : ZMod q)) := by
  have hprod := Translation.gauss_product_primitive ψ hψ
  rw [hquad, ← sq] at hprod
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold twistedFrickeRootNumber
  rw [hprod, show -(N : ZMod q) = (-1 : ZMod q) * (N : ZMod q) by ring, map_mul]
  field_simp [hq]

theorem twistedNormalizedCompletedL_functionalEquation_quadratic
    {f : CuspForm (Gamma0 N) 2} {ε : ℂ} (hε : IsFrickeEigenform f ε) (hcop : q.Coprime N)
    {ψ : DirichletCharacter ℂ q} (hψ : ψ.IsPrimitive) (hquad : ψ⁻¹ = ψ) (s : ℂ) :
    twistedNormalizedCompletedL f ψ (2 - s) =
      (frickeRootNumber ε * ψ (-(N : ZMod q))) * twistedNormalizedCompletedL f ψ s := by
  have h := twistedNormalizedCompletedL_functionalEquation_of_fricke hε hcop ψ hψ (2 - s)
  rw [show (2 : ℂ) - (2 - s) = s by ring, hquad, twistedFrickeRootNumber_quadratic hψ hquad] at h
  exact h

theorem twistedAnalyticL_one_eq_zero_of_quadratic_rootNumber_neg_one
    {f : CuspForm (Gamma0 N) 2} {ε : ℂ}
    (hε : IsFrickeEigenform f ε) (hcop : q.Coprime N)
    {ψ : DirichletCharacter ℂ q} (hψ : ψ.IsPrimitive) (hquad : ψ⁻¹ = ψ)
    (hw : frickeRootNumber ε * ψ (-(N : ZMod q)) = -1) :
    twistedAnalyticL f ψ 1 = 0 := by
  have hfe := twistedNormalizedCompletedL_functionalEquation_quadratic hε hcop hψ hquad 1
  rw [show (2 : ℂ) - 1 = 1 by norm_num, hw] at hfe
  have hΛ : twistedNormalizedCompletedL f ψ 1 = 0 := by linear_combination hfe / 2
  have hD : ((N * q ^ 2 : ℕ) : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 (NeZero.ne q)))))
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (by positivity)))
  have hG : Complex.Gamma (1 : ℂ) ≠ 0 := by simp [Complex.Gamma_one]
  unfold twistedNormalizedCompletedL at hΛ
  rw [show normalizedCompletion f ψ 1 = twistedCompletedL f ψ 1 from rfl,
    twistedCompletedL_eq_archimedean_mul_twistedAnalyticL f ψ (by norm_num)] at hΛ
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hΛ).resolve_left hD)).resolve_left (mul_ne_zero h2pi hG)

theorem analyticOrderAt_twistedAnalyticL_one_eq_inv {f : CuspForm (Gamma0 N) 2} {ε : ℂ}
    (hε : IsFrickeEigenform f ε) (hcop : q.Coprime N)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) :
    analyticOrderAt (twistedAnalyticL f ψ) 1 = analyticOrderAt (twistedAnalyticL f ψ⁻¹) 1 := by
  let : NeZero (N * q ^ 2) := ⟨Nat.mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 (NeZero.ne q))⟩
  let u : ℂ → ℂ := fun s ↦
    ((N * q ^ 2 : ℕ) : ℂ) ^ (s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s
  have hu : AnalyticAt ℂ u 1 := archimedeanFactor_analyticAt_one (N * q ^ 2)
  have hu_ne : u 1 ≠ 0 := archimedeanFactor_one_ne_zero (N * q ^ 2)
  have heq_ord (χ : DirichletCharacter ℂ q) :
      analyticOrderAt (twistedNormalizedCompletedL f χ) 1 =
        analyticOrderAt (twistedAnalyticL f χ) 1 := by
    have hev : twistedNormalizedCompletedL f χ =ᶠ[𝓝 (1 : ℂ)] u * twistedAnalyticL f χ := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (0 : ℝ) < (1 : ℂ).re)] with s hs
      change ((N * q ^ 2 : ℕ) : ℂ) ^ (s / 2) * twistedCompletedL f χ s = _
      rw [twistedCompletedL_eq_archimedean_mul_twistedAnalyticL f χ hs]
      dsimp [u]; ring
    rw [analyticOrderAt_congr hev,
      analyticOrderAt_mul hu ((differentiable_twistedAnalyticL f χ).analyticAt 1),
      hu.analyticOrderAt_eq_zero.mpr hu_ne, zero_add]
  rw [← heq_ord ψ, ← heq_ord ψ⁻¹]
  have hfe : twistedNormalizedCompletedL f ψ =
      (fun _ : ℂ ↦ twistedFrickeRootNumber N ε ψ) *
        (twistedNormalizedCompletedL f ψ⁻¹ ∘ fun s : ℂ ↦ (2 : ℂ) - s) :=
    funext (twistedNormalizedCompletedL_functionalEquation_of_fricke hε hcop ψ hψ)
  have hw_ne : twistedFrickeRootNumber N ε ψ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_twistedFrickeRootNumber_eq_one hε.1 hcop ψ hψ]; norm_num)
  have hder : deriv (fun s : ℂ ↦ (2 : ℂ) - s) 1 ≠ 0 := by simp
  rw [hfe, analyticOrderAt_mul (f := fun _ : ℂ ↦ twistedFrickeRootNumber N ε ψ)
    (g := twistedNormalizedCompletedL f ψ⁻¹ ∘ fun s : ℂ ↦ (2 : ℂ) - s) analyticAt_const
    (((differentiable_twistedNormalizedCompletedL f ψ⁻¹).comp
      (differentiable_const 2 |>.sub differentiable_id)).analyticAt 1),
    analyticAt_const.analyticOrderAt_eq_zero.mpr hw_ne, zero_add]
  simpa only [show (2 : ℂ) - 1 = 1 by norm_num] using
    analyticOrderAt_comp_of_deriv_ne_zero (f := twistedNormalizedCompletedL f ψ⁻¹)
      (g := fun s : ℂ ↦ (2 : ℂ) - s) (by fun_prop) hder

/-- Root-number parity theorem for primitive quadratic twists at `s = 1`. -/
theorem twisted_rootNumber_parity_of_quadratic {f : CuspForm (Gamma0 N) 2} {ε : ℂ}
    (hε : IsFrickeEigenform f ε) (hcop : q.Coprime N)
    {ψ : DirichletCharacter ℂ q} (hψ : ψ.IsPrimitive) (hquad : ψ⁻¹ = ψ)
    (hnz : ∃ n : ℕ, n.Coprime q ∧ weightTwoCoeffs f n ≠ 0) :
    analyticOrderAt (twistedAnalyticL f ψ) 1 ≠ ⊤ ∧
      (-1 : ℂ) ^ (analyticOrderAt (twistedAnalyticL f ψ) 1).toNat =
        frickeRootNumber ε * ψ (-(N : ZMod q)) := by
  let : NeZero (N * q ^ 2) := ⟨Nat.mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 (NeZero.ne q))⟩
  have hL_ne : ∃ s : ℂ, twistedAnalyticL f ψ s ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcoeff : ∀ n : ℕ, twist ψ (weightTwoCoeffs f) n = 0 :=
      eq_zero_of_LSeries_eq_zero (by simp [twist, weightTwoCoeffs_zero])
        (lseriesSummable_twist_weightTwoCoeffs f ψ (by norm_num : (3 / 2 : ℝ) < 2))
        (fun s hs ↦ by rw [← twistedAnalyticL_eq_LSeries f ψ hψ (by linarith), hall s])
    obtain ⟨n, hnq, hfn⟩ := hnz
    have hψn : ψ (n : ZMod q) ≠ 0 :=
      MulChar.apply_ne_zero_iff.mpr (by simpa using (ZMod.unitOfCoprime n hnq).isUnit)
    exact mul_ne_zero hψn hfn (hcoeff n)
  let u : ℂ → ℂ := fun s ↦
    ((N * q ^ 2 : ℕ) : ℂ) ^ (s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s
  have hev : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ),
      u (2 - s) * twistedAnalyticL f ψ (2 - s) =
        (frickeRootNumber ε * ψ (-(N : ZMod q))) * (u s * twistedAnalyticL f ψ s) := by
    have hU : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 2} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hU.mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re ∧ (1 : ℂ).re < 2)] with s hs
    have h1 : u s * twistedAnalyticL f ψ s = twistedNormalizedCompletedL f ψ s := by
      change _ = ((N * q ^ 2 : ℕ) : ℂ) ^ (s / 2) * twistedCompletedL f ψ s
      rw [twistedCompletedL_eq_archimedean_mul_twistedAnalyticL f ψ hs.1]
      dsimp [u]; ring
    have h2 : u (2 - s) * twistedAnalyticL f ψ (2 - s) =
        twistedNormalizedCompletedL f ψ (2 - s) := by
      have hs' : 0 < (2 - s).re := by
        have h2re : (2 : ℂ).re = 2 := by norm_num
        rw [Complex.sub_re, h2re]; linarith [hs.2]
      change _ = ((N * q ^ 2 : ℕ) : ℂ) ^ ((2 - s) / 2) * twistedCompletedL f ψ (2 - s)
      rw [twistedCompletedL_eq_archimedean_mul_twistedAnalyticL f ψ hs']
      dsimp [u]; ring
    rw [h1, h2]
    exact twistedNormalizedCompletedL_functionalEquation_quadratic hε hcop hψ hquad s
  exact parity_of_local_reflection (differentiable_twistedAnalyticL f ψ) hL_ne
    (archimedeanFactor_analyticAt_one (N * q ^ 2)) (archimedeanFactor_one_ne_zero (N * q ^ 2)) hev

end Twisted

end TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoAnalyticL
